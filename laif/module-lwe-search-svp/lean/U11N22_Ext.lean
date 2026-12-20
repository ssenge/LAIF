import Mathlib
import U11N12_Slot
import U11N22_SmoothSub
import U11N22_IpCompat
import U11N22_NonVac

/-!
# Extended solver experiment: sample count, smooth sublattice, slot alignment, noise generator

`SolverExp2 n N` extends `U11N19.SolverExp n N` by the definitional data that the slot experiment
of [1, Sections 20 to 21] carries by construction:

* the sample count equation `E.m = m_exp`;
* a basis `bX` of the smoothing sublattice `X_smooth` with orthogonalized norms at most `B1` and
  `√(ln(2.001 / ε) / π) * B1 ≤ σ_lo / 2` (the width window of the discrete Gaussian sampler);
* the slot adjoint alignment `T_μ e = P_i ū_μ` for every `μ ∈ [0, hh N]`;
* a noise generator `eCoord` with zero first block whose rotation orbit contains every noise vector
  `(0, r)`, with `E_i` the orthogonal projection onto the `P`-image of that orbit.

The noise generator is separated from the slot vector `(0, e)`: for `N ≥ 3` the orbit of `(0, e)`
is two-dimensional and cannot contain the noise subspace, so the compatibility statement
`IpCompatStmt2` uses the orbit of `eCoord` for the noise condition.

* `smoothSub_of_ext`: `U11N19.SmoothSubStmt S.toSolverExp m_exp ε_smooth`;
* `IpCompatStmt2`, `ipCompat2_of_ext`: corrected slot compatibility, true for every `N`;
* `kg_of_ext`: `U11N11.I_KG S.E`;
* non-vacuity on the `ℤ` instance with `N = 2` and failing cases.

## Assuming

* `U11N12.Fact23e`: Fact 2.3(e) discrete Gaussian sampling above the orthogonalized basis
  threshold;
* `Lemma32c`: Lemma 3.2(c) together with Fact 2.3(d)(iii).
-/

noncomputable section

open Real MeasureTheory Set Filter Topology U11G U11H3
open scoped RealInnerProductSpace ENNReal

namespace U11N22

/-! ## The extended structure -/

/-- A solver experiment with the sample count equation `E.m = m_exp`, a basis of `X_smooth` whose
orthogonalized norms are at most `B1` with `√(ln(2.001 / ε_smooth) / π) * B1 ≤ σ_lo / 2`, the slot
adjoint alignment `(slotData μ).T e = P_i ū_μ`, and a noise generator `eCoord` with zero first block
whose rotation orbit contains `0 ⊕ ℝ^N` and whose `P`-image carries the orthogonal projection `E_i`. -/
structure SolverExp2 (n N : ℕ) extends U11N19.SolverExp n N where
  m_exp : ℕ
  hm_exp : E.m = m_exp
  ε_smooth : ℝ
  hε_smooth0 : 0 < ε_smooth
  hε_smooth12 : ε_smooth ≤ 1 / 12
  B1 : ℝ
  hB1 : 0 ≤ B1
  rX : ℕ
  bX : Fin rX → U11G.VS n
  hbX : LinearIndependent ℝ bX
  hX_smooth_basis : X_smooth = Submodule.span ℤ (Set.range bX)
  hbX_gs : ∀ i : Fin rX, ‖InnerProductSpace.gramSchmidt ℝ bX i‖ ≤ B1
  hbX_window : Real.sqrt (Real.log (2.001 / ε_smooth) / Real.pi) * B1 ≤ σ_lo / 2
  halign : ∀ μ ∈ Set.Icc (0 : ℝ) (U11G.hh N), (slotData μ).T E.e = E.Pi (E.ubar μ)
  eCoord : U11G.ES n N
  heCoord : (WithLp.ofLp eCoord).1 = 0
  hnoiseGen : ∀ r : U11G.RN N, U11M6.toES n N (0, r) ∈ U11V2.coordPart E.R eCoord
  hEi_gen : U11V2.IsOrthProj E.Ei.toLinearMap ((U11V2.coordPart E.R eCoord).map E.P)

/-! ## Smooth sublattice -/

/-- The basis data of `S` is a `BasisSmoothWindow` for `S.ε_smooth` and `S.B1`. -/
theorem basisWindow_of_ext {n N : ℕ} (S : SolverExp2 n N) :
    BasisSmoothWindow S.toSolverExp S.ε_smooth S.B1 :=
  ⟨S.hB1, S.rX, S.bX, S.hbX, S.hX_smooth_basis, S.hbX_gs, S.hbX_window⟩

/-- `U11N19.SmoothSubStmt S.toSolverExp m_exp ε_smooth`: the sample count equation, the bound
`‖J_μ‖ ≤ √2` on `[0, hh N]` (from the slot data), and an `(E.σ0 / 2)`-smooth sublattice of `E.X`
spanning `E.spanX` (from Lemma 3.2(c) and the width window). -/
theorem smoothSub_of_ext (h32c : Lemma32c) {n N : ℕ} (S : SolverExp2 n N)
    {m_exp : ℕ} {ε_smooth : ℝ} (hm : S.m_exp = m_exp) (hε : S.ε_smooth = ε_smooth) :
    U11N19.SmoothSubStmt S.toSolverExp m_exp ε_smooth := by
  subst hm
  subst hε
  exact (smoothSubStmt_of_basis h32c S.toSolverExp S.hε_smooth0 S.hε_smooth12 S.hm_exp
    (basisWindow_of_ext S)).2

/-- Together with Fact 2.3(e): an accurate discrete Gaussian sampler on `[·, S.σ_hi]` for a module
lattice `X` with orthogonalized norms at most `B_mod`, and the smooth sublattice statement. -/
theorem accurate_and_smoothSub_of_ext
    (h23e : U11N12.Fact23e) (h32c : Lemma32c)
    {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P)
    {n N : ℕ} (S : SolverExp2 n N) {B_mod : ℝ}
    (hgs_mod : ∀ i : Fin X.r, ‖InnerProductSpace.gramSchmidt ℝ X.b i‖ ≤ B_mod) :
    (∃ samp : U11M3.Sampler X, ∀ (N_calls : ℕ),
      U11M3.Accurate X samp
        (B_mod * Real.sqrt (Real.log (2 * (X.r : ℝ) + 4) / Real.pi) / (P.q : ℝ))
        S.σ_hi N_calls) ∧
    U11N19.SmoothSubStmt S.toSolverExp S.m_exp S.ε_smooth :=
  accurate_and_smoothSub_of_fact23e h23e h32c X S.toSolverExp S.hε_smooth0 S.hε_smooth12
    hgs_mod S.hm_exp (basisWindow_of_ext S)

/-! ## Slot compatibility with a separate noise generator -/

/-- Corrected slot compatibility of a slot experiment `E`: there is `ec` with zero first block whose
rotation orbit contains every noise vector `(0, r)`, `E.Ei` is the orthogonal projection onto the
`E.P`-image of that orbit, and `⟨E.ipm (E.Pi E.u0) w, E.e⟩ = ⟨w, E.Pi E.u0⟩` for all `w`. -/
def IpSlotCompat2 {n N : ℕ} (E : U11M6.Exp n N) : Prop :=
  ∃ ec : U11G.ES n N, (WithLp.ofLp ec).1 = 0 ∧
    (∀ r : U11G.RN N, U11M6.toES n N (0, r) ∈ U11V2.coordPart E.R ec) ∧
    U11V2.IsOrthProj E.Ei.toLinearMap ((U11V2.coordPart E.R ec).map E.P) ∧
    (∀ w : U11G.VS n, inner ℝ (E.ipm (E.Pi E.u0) w) E.e = inner ℝ w (E.Pi E.u0))

/-- Corrected open fact on a `SolverExp2`: `IpSlotCompat2 S.E`. -/
def IpCompatStmt2 {n N : ℕ} (S : SolverExp2 n N) : Prop :=
  IpSlotCompat2 S.E

/-- The slot adjoint alignment gives the inner-product identity, and the noise generator of the
structure gives `IpCompatStmt2`. -/
theorem ipCompat2_of_ext {n N : ℕ} (S : SolverExp2 n N) : IpCompatStmt2 S :=
  ⟨S.eCoord, S.heCoord, S.hnoiseGen, S.hEi_gen,
    ip_inner_e_of_slotAdjointAlign S.toSolverExp S.halign⟩

/-- The original compatibility implies the corrected one, with the noise generator `(0, e)`. -/
theorem ipSlotCompat2_of_ipSlotCompat {n N : ℕ} (E : U11M6.Exp n N)
    (h : U11N19.IpSlotCompat E) : IpSlotCompat2 E :=
  ⟨U11M6.toES n N (0, E.e), by simp [U11M6.toES], h.1, E.hEi, h.2⟩

/-- For `N = 2` the original and the corrected compatibility agree. -/
theorem ipSlotCompat2_iff_of_N_eq_two {n : ℕ} (E : U11M6.Exp n 2) :
    IpSlotCompat2 E ↔ U11N19.IpSlotCompat E := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, hip⟩ := h
    exact ⟨hnoise_of_N_eq_two E, hip⟩
  · exact ipSlotCompat2_of_ipSlotCompat E

/-- For `3 ≤ N` the noise generator is separated from the slot vector: the orbit of `eCoord` is not
contained in the orbit of `(0, e)`. -/
theorem noiseGen_not_le_slotOrbit_of_three_le {n N : ℕ} (hN : 3 ≤ N) (S : SolverExp2 n N) :
    ¬ U11V2.coordPart S.E.R S.eCoord ≤
      U11V2.coordPart S.E.R (U11M6.toES n N (0, S.E.e)) := by
  intro hle
  exact not_ipSlotCompat_of_three_le hN S.E
    ⟨fun r => hle (S.hnoiseGen r), ip_inner_e_of_slotAdjointAlign S.toSolverExp S.halign⟩

/-- The original `U11N19.IpCompatStmt` is false on the base experiment of every `SolverExp2` with
`3 ≤ N`, while `IpCompatStmt2` holds. -/
theorem ipCompat_old_false_new_true_of_three_le {n N : ℕ} (hN : 3 ≤ N) (S : SolverExp2 n N) :
    ¬ U11N19.IpCompatStmt S.toSolverExp ∧ IpCompatStmt2 S :=
  ⟨not_ipCompatStmt_of_three_le hN S.toSolverExp, ipCompat2_of_ext S⟩

/-! ## The slot identity `I_KG` with a separate noise generator -/

private def projRSlotX (n N : ℕ) : ES n N →L[ℝ] ES n N :=
  (U11M6.toESL n N) ∘L
    ((0 : ES n N →L[ℝ] VS n).prod (WithLp.sndL 2 ℝ (VS n) (RN N)))

private lemma projRSlotX_apply {n N : ℕ} (x : ES n N) :
    projRSlotX n N x = U11M6.toES n N (0, (WithLp.ofLp x).2) := rfl

private lemma R_comm_projRSlotX {n N : ℕ} (E : U11M6.Exp n N) :
    Commute E.R (projRSlotX n N).toLinearMap := by
  apply LinearMap.ext
  intro x
  change E.R (projRSlotX n N x) = projRSlotX n N (E.R x)
  have h1 := E.R_block 0 (WithLp.ofLp x).2
  have h2 := E.R_block (WithLp.ofLp x).1 (WithLp.ofLp x).2
  have hx : U11M6.toES n N ((WithLp.ofLp x).1, (WithLp.ofLp x).2) = x := rfl
  rw [hx] at h2
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · have := congrArg Prod.fst h1
    simpa [U11M6.ofES, projRSlotX_apply, U11M6.toES] using this
  · have ha := congrArg Prod.snd h1
    have hb := congrArg Prod.snd h2
    simpa [U11M6.ofES, projRSlotX_apply, U11M6.toES] using ha.trans hb.symm

private lemma snd_gammaOp_e0X {n N : ℕ} (E : U11M6.Exp n N) (ec : ES n N)
    (hnoise : ∀ r : RN N, U11M6.toES n N (0, r) ∈ U11V2.coordPart E.R ec)
    (hEi' : U11V2.IsOrthProj E.Ei.toLinearMap ((U11V2.coordPart E.R ec).map E.P))
    {μ : ℝ} (hμ : μ ∈ Icc 0 (hh N)) :
    (WithLp.ofLp (U11M6.gammaOp E μ (U11M6.toES n N (0, E.e)))).2 =
      ((1 / 2 : ℝ) * trE (E.Ei ∘L U11M6.gammaOp E μ)) • E.e := by
  set e0 : ES n N := U11M6.toES n N (0, E.e)
  set Γ : ES n N →L[ℝ] ES n N := U11M6.gammaOp E μ
  have hc : Commute Γ.toLinearMap E.R := by
    rw [show Γ = E.gammaOp μ from (U11N12.exp_gammaOp_eq E μ).symm]
    exact U11M6.gamma_comm_R E μ
  have hEG : E.Ei ∘L Γ ∘L E.Ei = ((1 / 2 : ℝ) * trE (E.Ei ∘L Γ)) • E.Ei :=
    U11N12.adapt_EGE E μ hμ
  have hEi_e0 : E.Ei e0 = e0 := E.Ei_e
  have he0_mem : e0 ∈ U11V2.slotSpace E.R (Real.cos (U11V2.theta N E.j)) := by
    have hm := E.hEi.1 e0
    change E.Ei e0 ∈ _ at hm
    rw [hEi_e0] at hm
    obtain ⟨z, _, hPz⟩ := Submodule.mem_map.1 hm
    rw [← hPz]
    exact E.hP.1 z
  have hΓe0_mem : Γ e0 ∈ U11V2.slotSpace E.R (Real.cos (U11V2.theta N E.j)) :=
    U11V2.Gam_mem hc he0_mem
  have hproj_mem : projRSlotX n N (Γ e0) ∈
      U11V2.slotSpace E.R (Real.cos (U11V2.theta N E.j)) :=
    U11V2.Gam_mem (R_comm_projRSlotX E).symm hΓe0_mem
  have hEi_proj : E.Ei (projRSlotX n N (Γ e0)) = projRSlotX n N (Γ e0) := by
    have h1 : E.P (projRSlotX n N (Γ e0)) = projRSlotX n N (Γ e0) := E.hP.2.1 _ hproj_mem
    have h2 : projRSlotX n N (Γ e0) ∈ (U11V2.coordPart E.R ec).map E.P :=
      Submodule.mem_map.2 ⟨projRSlotX n N (Γ e0), hnoise _, h1⟩
    exact hEi'.2.1 _ h2
  have hsplit : Γ e0 = U11M6.toES n N ((WithLp.ofLp (Γ e0)).1, 0) + projRSlotX n N (Γ e0) := by
    apply (WithLp.ext_iff 2).2
    exact Prod.ext (by simp [projRSlotX_apply, U11M6.toES]) (by simp [projRSlotX_apply, U11M6.toES])
  have hEi_lhs : E.Ei (Γ e0) = projRSlotX n N (Γ e0) := by
    conv_lhs => rw [hsplit]
    rw [map_add, (E.Ei_noise _).1, zero_add, hEi_proj]
  have hEi_rhs : E.Ei (Γ e0) = ((1 / 2 : ℝ) * trE (E.Ei ∘L Γ)) • e0 := by
    have h := DFunLike.congr_fun hEG e0
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, hEi_e0] at h
    exact h
  have hEq : projRSlotX n N (Γ e0) = ((1 / 2 : ℝ) * trE (E.Ei ∘L Γ)) • e0 :=
    hEi_lhs.symm.trans hEi_rhs
  have h2 := congrArg (fun z => (WithLp.ofLp z).2) hEq
  simpa only [projRSlotX_apply, WithLp.ofLp_smul, Prod.smul_snd, e0, U11M6.toES,
    WithLp.ofLp_toLp] using h2

/-- The slot identity `I_KG` for a slot experiment with a noise generator `ec` (zero first block is
not needed here) whose rotation orbit contains every noise vector and whose `P`-image carries
`E_i`, and with `⟨E.ipm (E.Pi E.u0) w, E.e⟩ = ⟨w, E.Pi E.u0⟩`. -/
theorem adapt_KG_ext {n N : ℕ} (E : U11M6.Exp n N) (ec : ES n N)
    (hnoise : ∀ r : RN N, U11M6.toES n N (0, r) ∈ U11V2.coordPart E.R ec)
    (hEi' : U11V2.IsOrthProj E.Ei.toLinearMap ((U11V2.coordPart E.R ec).map E.P))
    (hip_e : ∀ w : VS n, inner ℝ (E.ipm (E.Pi E.u0) w) E.e = inner ℝ w (E.Pi E.u0)) :
    U11N11.I_KG E := by
  intro μ hμ
  set x : ES n N := U11M6.gammaOp E μ (WithLp.toLp 2 ((0 : VS n), E.e))
  have hsnd : (WithLp.ofLp x).2 = ((1 / 2 : ℝ) * trE (E.Ei ∘L U11M6.gammaOp E μ)) • E.e :=
    snd_gammaOp_e0X E ec hnoise hEi' hμ
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]
  have hK : inner ℝ (E.Kmap w) x =
      inner ℝ w (WithLp.ofLp x).1 - inner ℝ (E.ipm (E.u0 - E.Pi E.u0) w) (WithLp.ofLp x).2 := by
    simp only [U11M6.Exp.Kmap, U11M6.Kof, ContinuousLinearMap.comp_apply, U11M6.toESL_apply,
      U11M6.toES, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.neg_apply, WithLp.prod_inner_apply, inner_neg_left]
    ring
  have hJ : inner ℝ (E.Jμ μ w) x =
      inner ℝ w (WithLp.ofLp x).1 -
        inner ℝ (E.ipm (E.u0 - (1 - Real.exp (-μ)) • E.Pi E.u0) w) (WithLp.ofLp x).2 := by
    simp only [U11M6.Exp.Jμ, U11M6.Jof, U11M6.ubarOf, ContinuousLinearMap.comp_apply,
      U11M6.toESL_apply, U11M6.toES, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.neg_apply, WithLp.prod_inner_apply, inner_neg_left]
    ring
  have hub : E.u0 - (1 - Real.exp (-μ)) • E.Pi E.u0 =
      (E.u0 - E.Pi E.u0) + Real.exp (-μ) • E.Pi E.u0 := by
    rw [sub_smul, one_smul]; abel
  rw [hK, hJ, hub, map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, inner_add_left, real_inner_smul_left, hsnd]
  simp_rw [real_inner_smul_right]
  rw [hip_e w]
  ring

/-- `I_KG E` from the corrected compatibility `IpSlotCompat2 E`. -/
theorem kg_of_ipSlotCompat2 {n N : ℕ} (E : U11M6.Exp n N) (h : IpSlotCompat2 E) :
    U11N11.I_KG E := by
  obtain ⟨ec, _, hnoise, hEi', hip⟩ := h
  exact adapt_KG_ext E ec hnoise hEi' hip

/-- `U11N11.I_KG S.E` for every `S : SolverExp2 n N`, for every `N`. -/
theorem kg_of_ext {n N : ℕ} (S : SolverExp2 n N) : U11N11.I_KG S.E :=
  kg_of_ipSlotCompat2 S.E (ipCompat2_of_ext S)

/-! ## Non-vacuity on the `ℤ` instance with `N = 2` -/

lemma exSolverExp_zero_align : SlotAdjointAlign (U11N19.exSolverExp 0) := by
  intro μ _
  change (0 : U11G.VS 16) = ContinuousLinearMap.id ℝ (U11G.VS 16)
    (U11M6.ubarOf (ContinuousLinearMap.id ℝ (U11G.VS 16)) 0 μ)
  simp [U11M6.ubarOf]

/-- The concrete `SolverExp2 16 2` on the `ℤ` instance with slot offset `0`, `m_exp = 1`,
`X_smooth = 0`, and noise generator `(0, e)`. -/
def exSolverExp2 : SolverExp2 16 2 where
  toSolverExp := U11N19.exSolverExp 0
  m_exp := 1
  hm_exp := rfl
  ε_smooth := U11N18.epsSmNV
  hε_smooth0 := by unfold U11N18.epsSmNV; norm_num
  hε_smooth12 := by unfold U11N18.epsSmNV; norm_num
  B1 := 0
  hB1 := le_rfl
  rX := 0
  bX := Fin.elim0
  hbX := linearIndependent_empty_type
  hX_smooth_basis := by simp [U11N19.exSolverExp]
  hbX_gs := fun i => Fin.elim0 i
  hbX_window := by
    rw [mul_zero]
    exact (half_pos (U11N19.exSolverExp 0).hσ_lo).le
  halign := exSolverExp_zero_align
  eCoord := U11M6.toES 16 2 (0, (U11N19.exSolverExp 0).E.e)
  heCoord := by simp [U11M6.toES]
  hnoiseGen := hnoise_of_N_eq_two (U11N19.exSolverExp 0).E
  hEi_gen := (U11N19.exSolverExp 0).E.hEi

/-- Non-vacuity on the `ℤ` instance with `N = 2`: the smooth sublattice statement, the corrected
compatibility, `I_KG`, and an accurate sampler from Fact 2.3(e) all hold. The case `N ≥ 3` is
covered by `ipCompat_old_false_new_true_of_three_le` for any given `S : SolverExp2 n N`. -/
theorem nonvac_ext_Z (h23e : U11N12.Fact23e) (h32c : Lemma32c) :
    U11N19.SmoothSubStmt exSolverExp2.toSolverExp 1 U11N18.epsSmNV ∧
    IpCompatStmt2 exSolverExp2 ∧
    U11N11.I_KG exSolverExp2.E ∧
    (∃ samp' : U11M3.Sampler U11N15.latZ, ∀ N_calls : ℕ,
      U11M3.Accurate U11N15.latZ samp'
        (1 * Real.sqrt (Real.log (2 * (U11N15.latZ.r : ℝ) + 4) / Real.pi) / (U11N15.Pz.q : ℝ))
        exSolverExp2.σ_hi N_calls) := by
  have h := accurate_and_smoothSub_of_ext h23e h32c U11N15.latZ exSolverExp2 latZ_gs_le_one
  exact ⟨smoothSub_of_ext h32c exSolverExp2 rfl rfl, ipCompat2_of_ext exSolverExp2,
    kg_of_ext exSolverExp2, h.1⟩

/-! ## Failing cases -/

/-- Failing case: no `SolverExp2` has base experiment `exSolverExpUnsmooth` with `m_exp = 1` and any
`ε_smooth < 1`, since that experiment has no smooth sublattice. -/
theorem failing_ext_unsmooth (h32c : Lemma32c) {ε : ℝ} (hε : ε < 1) :
    ¬ ∃ S : SolverExp2 16 2, S.toSolverExp = exSolverExpUnsmooth ∧ S.m_exp = 1 ∧ S.ε_smooth = ε := by
  rintro ⟨S, hS, hm, he⟩
  have h := smoothSub_of_ext h32c S hm he
  rw [hS] at h
  exact (failing_smoothSub_unsmooth hε).2 h

/-- Failing case: no `SolverExp2` has base experiment `exSolverExp 0` with `m_exp = 2`, since that
experiment has `E.m = 1`. -/
theorem failing_ext_wrong_m :
    ¬ ∃ S : SolverExp2 16 2, S.toSolverExp = U11N19.exSolverExp 0 ∧ S.m_exp = 2 := by
  rintro ⟨S, hS, hm⟩
  have h : (U11N19.exSolverExp 0).E.m = S.m_exp := by
    rw [← hS]
    exact S.hm_exp
  rw [hm] at h
  change (1 : ℕ) = 2 at h
  omega

/-- Failing case: no `SolverExp2` has base experiment `exSolverExp e0_16`, since the slot adjoint
alignment fails at the offset `e_0`. -/
theorem failing_ext_nonzero_offset :
    ¬ ∃ S : SolverExp2 16 2, S.toSolverExp = U11N19.exSolverExp e0_16 := by
  rintro ⟨S, hS⟩
  have h : SlotAdjointAlign (U11N19.exSolverExp e0_16) := by
    rw [← hS]
    exact S.halign
  exact failing_ipCompat_nonzero_offset.1 h

/-- Failing case: at the offset `e_0` the corrected compatibility fails for `exSolverExp e0_16`,
because `ipm = 0` while `Pi u0 = e_0`. -/
theorem failing_ipSlotCompat2_nonzero_offset :
    ¬ IpSlotCompat2 (U11N19.exSolverExp e0_16).E := by
  rintro ⟨_, _, _, _, hip⟩
  exact failing_ipCompat_nonzero_offset.2
    ⟨hnoise_of_N_eq_two (U11N19.exSolverExp e0_16).E, hip⟩

end U11N22

end
