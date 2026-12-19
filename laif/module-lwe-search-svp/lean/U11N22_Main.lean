import Mathlib
import U11N22_SmoothSub
import U11N22_IpCompat
import U11N22_NonVac
import U11N22_Ext

/-!
# Smooth sublattice and slot inner-product compatibility from `SolverExp`

Assembles the results of `U11N22_SmoothSub`, `U11N22_IpCompat`, and `U11N22_NonVac`:

* `smoothSub_of_solverExp`: proves `U11N19.SmoothSubStmt S m_exp ε_smooth` from
  `SampleCountEq S m_exp` and `SmoothWindowAt S ε_smooth`, discharging `‖S.E.Jμ μ‖ ≤ √2`
  unconditionally from `S.slotData`, `S.hslotData_ip`, and `S.hslotData_m_le`, and scaling
  smoothness from `S.σ_lo / 2` to `S.E.σ0 / 2` via `smoothAt_mono`;
* `smoothSub_of_fact23e`: combines `U11N12.Fact23e` and `Lemma32c` with `BasisSmoothWindow` to
  yield both an accurate discrete Gaussian sampler (`U11M3.Accurate`) and `U11N19.SmoothSubStmt`;
* `ipCompat_of_solverExp_N2`: for `N = 2`, proves `U11N19.IpCompatStmt S` and `U11N11.I_KG S.E`
  from `SlotAdjointAlign S`, discharging the noise-span condition unconditionally;
* `ipCompat_of_solverExp`: for general `N`, proves `U11N19.IpCompatStmt S` and `U11N11.I_KG S.E`
  from `NoiseSpanCompat S` and `SlotAdjointAlign S`;
* `ipCompat_impossible_of_three_le`: proves that `U11N19.IpCompatStmt S` is false whenever
  `3 ≤ N`, because `(0, S.E.e)` lies in a two-dimensional slot space;
* `nonvac_U11N22_main`: concrete non-vacuity on the `ℤ` instance (`U11N15.latZ`, `U11N19.SF_Z16`)
  together with failing cases for every named hypothesis;
* `SolverExp2` (module `U11N22_Ext`): the solver experiment with the sample count equation, the
  smoothing basis window, the slot adjoint alignment, and a separate noise generator; it proves
  `smoothSub_of_ext`, the corrected `IpCompatStmt2` (`ipCompat2_of_ext`), and `kg_of_ext`, with
  non-vacuity `nonvac_ext_Z` and failing cases.

## Assuming

* `U11N12.Fact23e`: Fact 2.3(e) discrete Gaussian sampling above the orthogonalized basis
  threshold;
* `Lemma32c`: Lemma 3.2(c) combined with Fact 2.3(d)(iii), smoothness of a lattice from an
  orthogonalized basis bound.
-/

noncomputable section

open Finset Classical MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace U11N22

/-- Proves `U11N19.SmoothSubStmt S m_exp ε_smooth` from `SampleCountEq S m_exp` and
`SmoothWindowAt S ε_smooth`, with `‖S.E.Jμ μ‖ ≤ √2` proved unconditionally from `S.slotData`. -/
theorem smoothSub_of_solverExp {n N : ℕ} (S : U11N19.SolverExp n N)
    {m_exp : ℕ} {ε_smooth : ℝ}
    (hm : SampleCountEq S m_exp) (hsw : SmoothWindowAt S ε_smooth) :
    U11N19.SmoothSubStmt S m_exp ε_smooth :=
  smoothSubStmt_of_smoothWindow S hm hsw

/-- Produces both an accurate sampler `U11M3.Accurate X samp` (from `U11N12.Fact23e`) and
`U11N19.SmoothSubStmt S m_exp ε_smooth` (from `Lemma32c`, `SampleCountEq`, and
`BasisSmoothWindow`). -/
theorem smoothSub_of_fact23e
    (h23e : U11N12.Fact23e) (h32c : Lemma32c)
    {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P)
    {n N : ℕ} (S : U11N19.SolverExp n N)
    {m_exp : ℕ} {ε_smooth B1 B_mod : ℝ}
    (hε0 : 0 < ε_smooth) (hε12 : ε_smooth ≤ 1 / 12)
    (hgs_mod : ∀ i : Fin X.r, ‖InnerProductSpace.gramSchmidt ℝ X.b i‖ ≤ B_mod)
    (hm : SampleCountEq S m_exp) (hb : BasisSmoothWindow S ε_smooth B1) :
    (∃ samp : U11M3.Sampler X, ∀ (N_calls : ℕ),
      U11M3.Accurate X samp
        (B_mod * Real.sqrt (Real.log (2 * (X.r : ℝ) + 4) / Real.pi) / (P.q : ℝ))
        S.σ_hi N_calls) ∧
    U11N19.SmoothSubStmt S m_exp ε_smooth :=
  accurate_and_smoothSub_of_fact23e h23e h32c X S hε0 hε12 hgs_mod hm hb

/-- For `N = 2`, proves `U11N19.IpCompatStmt S` and `U11N11.I_KG S.E` from `SlotAdjointAlign S`. -/
theorem ipCompat_of_solverExp_N2 {n : ℕ} (S : U11N19.SolverExp n 2)
    (halign : SlotAdjointAlign S) :
    U11N19.IpCompatStmt S ∧ U11N11.I_KG S.E :=
  ipCompatStmt_of_N_eq_two S halign

/-- For general `N`, proves `U11N19.IpCompatStmt S` and `U11N11.I_KG S.E` from
`NoiseSpanCompat S` and `SlotAdjointAlign S`. -/
theorem ipCompat_of_solverExp {n N : ℕ} (S : U11N19.SolverExp n N)
    (hnoise : NoiseSpanCompat S) (halign : SlotAdjointAlign S) :
    U11N19.IpCompatStmt S ∧ U11N11.I_KG S.E :=
  ipCompatStmt_of_hyp S hnoise halign

/-- For `3 ≤ N`, `U11N19.IpCompatStmt S` is false for every `S : U11N19.SolverExp n N`. -/
theorem ipCompat_impossible_of_three_le {n N : ℕ} (hN : 3 ≤ N) (S : U11N19.SolverExp n N) :
    ¬ U11N19.IpCompatStmt S :=
  not_ipCompatStmt_of_three_le hN S

/-- Combined concrete non-vacuity on the `ℤ` instance (`U11N15.latZ`, `U11N19.SF_Z16`) and
failing cases for `SmoothSubStmt` and `IpCompatStmt`. -/
theorem nonvac_U11N22_main
    (h23e : U11N12.Fact23e) (h32c : Lemma32c)
    (r : ℝ) (samp : U11M3.Sampler U11N15.latZ) (i : ℕ) (j : Fin 1) (u : Fin 1 → U11G.VS 16) :
    U11N19.SmoothSubStmt (U11N19.SF_Z16 r samp i j u) 1 U11N18.epsSmNV ∧
    U11N19.IpCompatStmt (U11N19.SF_Z16 r samp i j 0) ∧
    U11N11.I_KG (U11N19.SF_Z16 r samp i j 0).E ∧
    ¬ U11N19.SmoothSubStmt exSolverExpUnsmooth 1 U11N18.epsSmNV ∧
    ¬ U11N19.SmoothSubStmt (U11N19.exSolverExp 0) 2 U11N18.epsSmNV ∧
    ¬ U11N19.IpCompatStmt (U11N19.exSolverExp e0_16) := by
  have hs := nonvac_smoothSub_Z h23e h32c r samp i j u
  have hi := nonvac_ipCompat_Z r samp i j
  have hf1 := failing_smoothSub_unsmooth (by unfold U11N18.epsSmNV; norm_num : U11N18.epsSmNV < 1)
  have hf2 := failing_smoothSub_wrong_m
  have hf3 := failing_ipCompat_nonzero_offset
  exact ⟨hs.2.1, hi.2.1, hi.2.2, hf1.2, hf2, hf3.2⟩

end U11N22

end
