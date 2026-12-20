import Mathlib
import U11N24_Main
import U11N22_Ext
import U11N20_Main
import U11N21_Main
import U11N23_Main
import U11NV_Main

/-!
# Closing assembly of Theorem 5(a) for conductors `c = 2^j`, `c ≥ 32`

`ClosedSolverInst2` is `U11N19.ClosedSolverInst` with the solver experiments of
`U11N22.SolverExp2`. Of the six open facts of the earlier instance, five are no longer fields; they
are derived:

* `GapStmt` from the solver advantage `SolverAdv` and the parameter relation `GapParam`
  (`U11N20.gap_of_advantage`);
* `Prop209cStmt` from `U11H3.Fact23a`, `U11H3.LinearImages`, the smooth sublattice statement and a
  smoothness window for the lattice basis `b_X` (`prop209c_of_ext`, using Lemma 3.2(c));
* `SmoothSubStmt` from the data of `SolverExp2` (`U11N22.smoothSub_of_ext`);
* `IpCompatStmt` is replaced by `IpCompatStmt2` and the identity `I_KG` is derived by
  `U11N22.kg_of_ext`;
* `NearMoMStmt` from the Algorithm 21.11 batches `U11N23.nearBatches` built from per-slot sampler
  data (`U11N23.nearMoMStmt_of_data`).

`thm5a_final` is `MlweC.Thm5aStmt (RedFinal C1 Ce)`: for every parameter set over a conductor
`c = 2^j` with `j ≥ 5` and every `ClosedSolverInst2` the recursion succeeds with probability at least
`1 - ε1` and the output factor is at most the stated bound. The reduction predicate quantifies over
all instances. The existence of an instance with the explicit parameter choices of `U11N24` enters
only the existence statement `thm5a_final_nonvac` (through `GeomBuilder2`). No `ClosedSolverInst2` is
constructed: the experiment examples with `N_slot = 2` are components, and for one sample
(`m_exp = 1`) `SolverAdv` requires `N_slot ≥ 3`.

## Remaining named hypotheses

Classical statements, hypotheses of `thm5a_final`:

* `U11N12.Lemma53c`, `U11N12.Fact23bTail`, `U11N16.Fact23cDGauss`;
* `U11N18.LinearImagesAll`, `U11N18.Cor54aAll`, `U11N18.Lemma205All`;
* `U11N22.Lemma32c` (Lemma 3.2(c) with Fact 2.3(d)(iii));
* `U11H3.Fact23a` (Fact 2.3(a)(i)) and `U11H3.LinearImages` (Lemma 3.2, linear images), used for
  Proposition 20.9(c);
* the output interface `U11M7.QInterface` of Theorem 19.6(b) is a field `Q` of every instance (it
  needs `8 ≤ n`, `R = 2^a`, rank at least one for its construction, see `thm5a_final_nonvac`).

Sampler and solver premises, fields of `ClosedSolverInst2`:

* `hAdv` (`SolverAdv`: acceptance at least `0.9 δ` on `[α/√2, α]^N` and at most `δ/10` once some
  slot rate is at least `α √(2 N)`) and `hGapParam` (`ϖ ≤ ln((1 + 0.9 δ)/(1 + δ/10))`);
* `hSF_m`, `hSF_ε`: the sample count and smoothing level of each experiment agree with the instance;
* `hε_sm_third`: `ε' = (1 + ε_smooth)^n - 1 ≤ 1/3`;
* `hBX_gs`, `hBX_lo`, `hBX_end`: an orthogonalized-basis bound `B` for `b_X` with
  `√(ln(2.001/ε)/π) B ≤ σ_lo/2` and `≤ σplus/2` (smoothness of the sample lattice);
* `slotBatch`: the per-slot sampler and experiment data of Algorithm 21.11;
* `hnearP`: the near-orthogonality predicate of the round data is the one built from the experiments.

The smooth regime is a definition, not a hypothesis: `ClosedSolverInst2.HSmooth` is the set of rounds
`r` such that for every accurate sampler and every slot the experiment is smooth and `spanX = ⊤`
(`SmoothSpanStmt`). The reduction is thus asserted for the instance quantified over rounds in the
smooth regime, as in Lemma 2.13(e). The statement `Exp.Smooth ∧ spanX = ⊤` is not derived from the
data of `SolverExp2`, since `Exp.Smooth` is an unconstrained proposition and `spanX = ⊤` needs the
lattice rank `rX = n`.

At the `ℤ` experiment the solver advantage fails (`failing_solverAdv_Z`): its acceptance is constant,
so `SolverAdv` is exercised only through `U11N20.nonvac_adv_core` and `GapParam` through
`U11N20.nonvac_gapParam_Z`.
-/

noncomputable section

namespace U11N25

/-! ## Solver-experiment families and the slot-experiment data -/

/-- Families of extended solver experiments indexed by `(r, S, i, j, u)`. -/
abbrev SFam2 {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) (S_cnt n_slot N_slot : ℕ) :=
  (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
    (Fin S_cnt → U11G.VS n_slot) → U11N22.SolverExp2 n_slot N_slot

/-- The family of base solver experiments underlying `SF`. -/
abbrev baseSF {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {S_cnt n_slot N_slot : ℕ}
    (SF : SFam2 X S_cnt n_slot N_slot) :
    (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11N19.SolverExp n_slot N_slot :=
  fun r S i j u => (SF r S i j u).toSolverExp

/-- Family-level data of `U11N23` for the experiments `(SF r S i j u).E` over the round family
`roundFamilyOf F0 (baseSF SF)`, with the identities `I_DerivF`, `I_EGE` from `U11N19` and `I_KG`
from `U11N22.kg_of_ext`, and the bound `‖J_μ‖ ≤ √2` from the slot data. -/
def dataOf {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (F0 : U11N15.ConcreteRoundFamily P X R Q S_cnt n_slot d_lat)
    (SF : SFam2 X S_cnt n_slot N_slot) (σplus : ℝ)
    (hn : 16 ≤ n_slot) (hNs : 2 ≤ N_slot) (hθ0 : 0 < F0.θ0) (hε0 : 0 < F0.ε0)
    (hε1 : F0.ε0 ≤ 1 / 4)
    (sd : ∀ r S i j u, i < F0.I → U11Q.tn u ≤ 1 →
      U11N23.SlotData (SF r S i j u).E (U11N19.derivF_of_exp (SF r S i j u).E)
        (U11N19.ege_of_exp (SF r S i j u).E) (U11N22.kg_of_ext (SF r S i j u))
        F0.θ0 σplus F0.ε0) :
    U11N23.Data P X R Q S_cnt n_slot N_slot d_lat where
  F := U11N19.roundFamilyOf F0 (baseSF SF)
  EF := fun r S i j u => (SF r S i j u).E
  hD := fun r S i j u => U11N19.derivF_of_exp (SF r S i j u).E
  hEGE := fun r S i j u => U11N19.ege_of_exp (SF r S i j u).E
  hKG := fun r S i j u => U11N22.kg_of_ext (SF r S i j u)
  σplus := σplus
  hn_slot := by omega
  hN_slot := hNs
  hθ0 := hθ0
  hε0 := hε0
  hε1 := hε1
  hJ := fun r S i j u _ _ => U11N22.Jμ_norm_le_on_Icc (SF r S i j u).toSolverExp
  slotData := fun r S i j u hi hu => sd r S i j u hi hu

/-- The Algorithm 21.11 batches `U11N23.nearBatches` of `dataOf`. -/
def nbOf {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (F0 : U11N15.ConcreteRoundFamily P X R Q S_cnt n_slot d_lat)
    (SF : SFam2 X S_cnt n_slot N_slot) (σplus : ℝ)
    (hn : 16 ≤ n_slot) (hNs : 2 ≤ N_slot) (hθ0 : 0 < F0.θ0) (hε0 : 0 < F0.ε0)
    (hε1 : F0.ε0 ≤ 1 / 4)
    (sd : ∀ r S i j u, i < F0.I → U11Q.tn u ≤ 1 →
      U11N23.SlotData (SF r S i j u).E (U11N19.derivF_of_exp (SF r S i j u).E)
        (U11N19.ege_of_exp (SF r S i j u).E) (U11N22.kg_of_ext (SF r S i j u))
        F0.θ0 σplus F0.ε0)
    (r : ℝ) (S : U11M3.Sampler X) (i : ℕ) (j : Fin S_cnt)
    (u : Fin S_cnt → U11G.VS n_slot) :
    U11N18.NearMoMBatches n_slot N_slot F0.θ0 (U11N18.varpiOf N_slot F0.θ0) F0.ε0 :=
  U11N23.nearBatches (dataOf F0 SF σplus hn hNs hθ0 hε0 hε1 sd) r S i j u

/-! ## Proposition 20.9(c) for `SolverExp2` -/

/-- Proposition 20.9(c) at the step-2 endpoints and along the slot segment for `S : SolverExp2 n N`
with sample count `m_exp` and smoothing level `ε_sm`, from `U11H3.Fact23a`,
`U11H3.LinearImages`, Lemma 3.2(c), the smooth sublattice statement of `S`, a bound `B` on the
orthogonalized basis `b_X` with `√(ln(2.001/ε_sm)/π) B ≤ σ_lo/2` and `≤ σplus/2`, and
`(1 + ε_sm)^n - 1 ≤ 1/3`. -/
theorem prop209c_of_ext (h32c : U11N22.Lemma32c) (hF : U11H3.Fact23a)
    (hLI : U11H3.LinearImages) {n N : ℕ} (S : U11N22.SolverExp2 n N)
    {m_exp : ℕ} {ε_sm σplus B : ℝ} (hm : S.m_exp = m_exp) (hε : S.ε_smooth = ε_sm)
    (hσplus : 0 < σplus) (hB0 : 0 ≤ B)
    (hgs : ∀ k : Fin n, ‖InnerProductSpace.gramSchmidt ℝ S.b_X k‖ ≤ B)
    (hwlo : Real.sqrt (Real.log (2.001 / ε_sm) / Real.pi) * B ≤ S.σ_lo / 2)
    (hwend : Real.sqrt (Real.log (2.001 / ε_sm) / Real.pi) * B ≤ σplus / 2)
    (hε3 : U11H2.epsP ε_sm n ≤ 1 / 3) :
    U11N19.Prop209cStmt S.toSolverExp σplus (m_exp : ℝ) (U11H2.epsP ε_sm n) := by
  subst hm
  subst hε
  have hε0 : 0 < S.ε_smooth := S.hε_smooth0
  have hε12 : S.ε_smooth ≤ 1 / 12 := S.hε_smooth12
  have hSS : U11N18.ExpSmoothSub S.E S.m_exp S.ε_smooth :=
    U11N22.smoothSub_of_ext h32c S (m_exp := S.m_exp) (ε_smooth := S.ε_smooth) rfl rfl
  refine U11N21.prop209c_of_solver_expSmoothSub hF hLI S.toSolverExp hSS hε0.le hε3 hσplus ?_ ?_
  · intro _
    exact U11N22.smoothAt_mono (half_pos S.hσ_lo) (by linarith [S.hσ_range.1])
      (h32c S.b_X S.hb_X hε0 hε12 hB0 hgs hwlo)
  · exact h32c S.b_X S.hb_X hε0 hε12 hB0 hgs hwend

/-! ## The closed instance with extended solver experiments -/

/-- Concrete decoder-branch reduction instance built on a base round family `F0` and a family
`SF` of extended solver experiments (`U11N22.SolverExp2`). The facts `GapStmt`, `Prop209cStmt`,
`SmoothSubStmt`, `IpCompatStmt2` (through `I_KG`) and `NearMoMStmt` are derived (see
`ClosedSolverInst2.toConcreteClosedInst''`); the fields `hAdv`, `hGapParam` (solver advantage and its
gap parameter), `hSF_m`, `hSF_ε`, `hε_sm_third`, `hBX_*` (smoothness window of the sample lattice),
`hσplus`, `slotBatch` (per-slot sampler data) and `hnearP` are the explicit premises described in the
module docstring. The smooth regime `HSmooth` is the definition `ClosedSolverInst2.HSmooth`. -/
structure ClosedSolverInst2 (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) where
  [hN : NeZero P.N]
  X : U11M3.ModLat P
  R : ℕ
  Q : U11M7.QInterface X R
  S_cnt : ℕ
  [hS_cnt : NeZero S_cnt]
  n_slot : ℕ
  N_slot : ℕ
  d_lat : ℕ
  F0 : U11N15.ConcreteRoundFamily P X R Q S_cnt n_slot d_lat
  SF : SFam2 X S_cnt n_slot N_slot
  hOffset : U11N19.LinkedOffsets (baseSF SF)
  S0 : U11M3.Sampler X
  r0 : ℝ
  ε1 : ℝ
  σplus : ℝ
  m_exp : ℕ
  ε_smooth : ℝ
  hr0 : 0 < r0
  hε1 : 0 ≤ ε1
  hε0_def : F0.ε0 = ε1 / (4 * (U11N9.roundCount
    (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)) (P.q : ℝ) r0 : ℝ))
  hS0 : U11M3.Accurate X S0 (r0 / (P.q : ℝ)) F0.hi F0.N
  hstep_eq : F0.step = fun r => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ))
  hrMin_eq : F0.rMin = (P.q : ℝ)
  hθ0 : 0 < F0.θ0
  hd0 : 0 < F0.d0
  hB : 0 < F0.B
  hf0 : 0 < F0.f0
  hf0_003 : F0.f0 ≤ 0.003
  hε0 : 0 < F0.ε0
  hε1_bd : F0.ε0 ≤ 1 / 4
  hIB : 2.1 * F0.B * F0.d0 ≤ 4 ^ F0.I
  hN1 : 2 * Real.log (5 / F0.ε0) / F0.f0 ≤ (F0.N1 : ℝ)
  hq0 : F0.q0 ≤ F0.f0 / 2
  hdim : U11N12.H221 P.n F0.N F0.f0
  hf0N : 3 * F0.f0 * Real.sqrt (F0.N : ℝ) ≤ 1 / 32
  hspos : ∀ r, F0.rMin ≤ r → 0 < F0.sOf r
  hlo : ∀ r, F0.rMin ≤ r → 1 / F0.sOf r ≤ (P.q : ℝ) * (F0.step r / (P.q : ℝ))
  hDiscr_step : ∀ r, F0.rMin ≤ r →
    ∀ σ, F0.step r / (P.q : ℝ) ≤ σ → σ ≤ F0.hi → U11M7.Discr X R ((P.q : ℝ) * σ)
  hDiscr_sqrt2 : ∀ r, F0.rMin ≤ r → U11M7.Discr X R (Real.sqrt 2 / F0.sOf r)
  hSlotSpec : ∀ r, F0.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F0.hi F0.N →
    ∃ _SS : U11N16.SlotConcSpec F0.hR (F0.spec r S) (F0.sOf r) F0.f0 F0.d0,
      F0.f0 / 10 +
        U11N15.truncWeights (U11M7.groupG X R) (F0.sOf r)
          (U11N15.keptBall X R F0.hR (F0.spec r S).ρ) none ≤ F0.q0
  hgs_lb : ∀ r, F0.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F0.hi F0.N →
    ∃ m0 : ℝ, 0 < m0 ∧
      (∀ j : Fin d_lat, m0 ≤ ‖InnerProductSpace.gramSchmidt ℝ (F0.spec r S).b j‖) ∧
      Real.sqrt (S_cnt : ℝ) / m0 ≤ F0.B
  hMomSpec : ∀ r, F0.rMin ≤ r → ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F0.hi F0.N →
    Nonempty (U11N16.MomSpec F0.hR (F0.spec r S) F0.θ0 F0.d0
      (F0.ε0 / (5 * ((F0.I : ℝ) + 1) * (F0.N1 : ℝ)))
      ((U11N19.roundFamilyOf F0 (baseSF SF)).Θs r S)
      ((U11N19.roundFamilyOf F0 (baseSF SF)).As r S) F0.I)
  hn_slot : 16 ≤ n_slot
  hN_slot : 2 ≤ N_slot
  h2N_slot : 2 * N_slot ≤ n_slot
  hm_exp : 1 ≤ m_exp
  hε_sm0 : 0 < ε_smooth
  hε_sm1 : ε_smooth < 1
  hε_sm_half : U11H2.epsP ε_smooth n_slot ≤ 1 / 2
  hε_sm_third : U11H2.epsP ε_smooth n_slot ≤ 1 / 3
  hε_small : U11H2.epsP ε_smooth n_slot ≤
    U11N18.varpiOf N_slot F0.θ0 /
      (100000 * (n_slot : ℝ) ^ 3 * (m_exp : ℝ) * U11G.hh N_slot)
  hσplus : 0 < σplus
  slotBatch : ∀ r S i j u, i < F0.I → U11Q.tn u ≤ 1 →
    U11N23.SlotData (SF r S i j u).E (U11N19.derivF_of_exp (SF r S i j u).E)
      (U11N19.ege_of_exp (SF r S i j u).E) (U11N22.kg_of_ext (SF r S i j u))
      F0.θ0 σplus F0.ε0
  hnearP : (U11N15.decoderRoundData_concrete (U11N19.roundFamilyOf F0 (baseSF SF))).nearP =
    U11N13.segNearP (U11N15.decoderRoundData_concrete (U11N19.roundFamilyOf F0 (baseSF SF)))
      (fun r S i j u => U11N18.nearOrthModelOf (SF r S i j u).E
        (U11N19.derivF_of_exp (SF r S i j u).E)
        (U11N19.ege_of_exp (SF r S i j u).E)
        (U11N22.kg_of_ext (SF r S i j u))
        F0.θ0 σplus F0.ε0
        (nbOf F0 SF σplus hn_slot hN_slot hθ0 hε0 hε1_bd slotBatch r S i j u))
  hSF_m : ∀ r S i j u, U11Q.tn u ≤ 1 → (SF r S i j u).m_exp = m_exp
  hSF_ε : ∀ r S i j u, U11Q.tn u ≤ 1 → (SF r S i j u).ε_smooth = ε_smooth
  hAdv : ∀ r S i j u, U11Q.tn u ≤ 1 → U11N19.SolverAdv (SF r S i j u).toSolverExp
  hGapParam : ∀ r S i j u, U11Q.tn u ≤ 1 →
    U11N20.GapParam (SF r S i j u).δ (U11N18.varpiOf N_slot F0.θ0)
  BX : ℝ
  hBX0 : 0 ≤ BX
  hBX_gs : ∀ r S i j u, U11Q.tn u ≤ 1 →
    ∀ k : Fin n_slot, ‖InnerProductSpace.gramSchmidt ℝ (SF r S i j u).b_X k‖ ≤ BX
  hBX_lo : ∀ r S i j u, U11Q.tn u ≤ 1 →
    Real.sqrt (Real.log (2.001 / ε_smooth) / Real.pi) * BX ≤ (SF r S i j u).σ_lo / 2
  hBX_end : Real.sqrt (Real.log (2.001 / ε_smooth) / Real.pi) * BX ≤ σplus / 2

/-- The set of rounds in the smooth regime of an instance: `r` is smooth when, for every accurate
sampler `S` at `r / q` and all slots with `‖u‖ ≤ 1`, the slot experiment `(SF r S i j u).E` is smooth
and its lattice span `spanX` is the whole space. This is the smooth regime entering Lemma 2.13(e);
`SmoothSpanStmt` holds on it by definition. -/
def ClosedSolverInst2.HSmooth {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (i : ClosedSolverInst2 C1 Ce c P) : ℝ → Prop :=
  letI := i.hN
  letI := i.hS_cnt
  fun r => ∀ S, U11M3.Accurate i.X S (r / (P.q : ℝ)) i.F0.hi i.F0.N →
    ∀ i' j u, U11Q.tn u ≤ 1 → U11N19.SmoothSpanStmt (i.SF r S i' j u).toSolverExp

/-- The linked `U11N15.ConcreteRoundFamily` constructed from `i.F0` and `i.SF`. -/
def ClosedSolverInst2.F {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (i : ClosedSolverInst2 C1 Ce c P) :
    letI := i.hN
    letI := i.hS_cnt
    U11N15.ConcreteRoundFamily P i.X i.R i.Q i.S_cnt i.n_slot i.d_lat :=
  letI := i.hN
  letI := i.hS_cnt
  U11N19.roundFamilyOf i.F0 (baseSF i.SF)

/-- The underlying slot-experiment family `EF r S i' j u := (i.SF r S i' j u).E`. -/
def ClosedSolverInst2.EF {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (i : ClosedSolverInst2 C1 Ce c P) :
    letI := i.hN
    (r : ℝ) → (S : U11M3.Sampler i.X) → ℕ → Fin i.S_cnt →
      (Fin i.S_cnt → U11G.VS i.n_slot) → U11M6.Exp i.n_slot i.N_slot :=
  letI := i.hN
  fun r S i' j u => (i.SF r S i' j u).E

/-- Converts a `ClosedSolverInst2` to `U11N18.ConcreteClosedInst''`, deriving `hD`, `hEGE`, `hKG`,
`hExpLink`, `NB`, `hSmoothSub`, `hExpGap`, `hExpProp209cEnd`, `hNearMoMValid` and `hc_seg` from the
data of the experiments, Lemma 3.2(c), `U11H3.Fact23a` and `U11H3.LinearImages`; `hsm_seg` and
`hspan_seg` hold by the definition of `ClosedSolverInst2.HSmooth`. -/
def ClosedSolverInst2.toConcreteClosedInst'' {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (h32c : U11N22.Lemma32c) (hFa : U11H3.Fact23a) (hLI3 : U11H3.LinearImages)
    (i : ClosedSolverInst2 C1 Ce c P) :
    U11N18.ConcreteClosedInst'' C1 Ce c P :=
  letI := i.hN
  letI := i.hS_cnt
  { hN := i.hN
    X := i.X
    R := i.R
    Q := i.Q
    S_cnt := i.S_cnt
    hS_cnt := i.hS_cnt
    n_slot := i.n_slot
    N_slot := i.N_slot
    d_lat := i.d_lat
    F := i.F
    EF := i.EF
    hD := fun r S i' j u => U11N19.derivF_of_exp (i.SF r S i' j u).E
    hEGE := fun r S i' j u => U11N19.ege_of_exp (i.SF r S i' j u).E
    hKG := fun r S i' j u => U11N22.kg_of_ext (i.SF r S i' j u)
    NB := nbOf i.F0 i.SF i.σplus i.hn_slot i.hN_slot i.hθ0 i.hε0 i.hε1_bd i.slotBatch
    HSmooth := i.HSmooth
    S0 := i.S0
    r0 := i.r0
    ε1 := i.ε1
    σplus := i.σplus
    m_exp := i.m_exp
    ε_smooth := i.ε_smooth
    hr0 := i.hr0
    hε1 := i.hε1
    hε0_def := i.hε0_def
    hS0 := i.hS0
    hstep_eq := i.hstep_eq
    hrMin_eq := i.hrMin_eq
    hθ0 := i.hθ0
    hd0 := i.hd0
    hB := i.hB
    hf0 := i.hf0
    hf0_003 := i.hf0_003
    hε0 := i.hε0
    hε1_bd := i.hε1_bd
    hIB := i.hIB
    hN1 := i.hN1
    hq0 := i.hq0
    hdim := i.hdim
    hf0N := i.hf0N
    hspos := i.hspos
    hlo := i.hlo
    hDiscr_step := i.hDiscr_step
    hDiscr_sqrt2 := i.hDiscr_sqrt2
    hSlotSpec := i.hSlotSpec
    hgs_lb := i.hgs_lb
    hMomSpec := i.hMomSpec
    hnearP := i.hnearP
    hn_slot := i.hn_slot
    hN_slot := i.hN_slot
    h2N_slot := i.h2N_slot
    hm_exp := i.hm_exp
    hε_sm0 := i.hε_sm0
    hε_sm1 := i.hε_sm1
    hε_sm_half := i.hε_sm_half
    hε_small := i.hε_small
    hExpLink := U11N19.explink_of_construction i.F0 (baseSF i.SF)
      (fun r S i' j u => U11N19.derivF_of_exp (i.SF r S i' j u).E)
      (fun r S i' j u => U11N19.ege_of_exp (i.SF r S i' j u).E)
      (fun r S i' j u => U11N22.kg_of_ext (i.SF r S i' j u))
      i.hOffset
    hSmoothSub := fun r S i' j u hu =>
      U11N22.smoothSub_of_ext h32c (i.SF r S i' j u) (i.hSF_m r S i' j u hu)
        (i.hSF_ε r S i' j u hu)
    hExpGap := fun r S i' j u hu =>
      U11N20.gap_of_advantage (i.SF r S i' j u).toSolverExp (i.hAdv r S i' j u hu)
        (i.hGapParam r S i' j u hu)
    hExpProp209cEnd := fun r S i' j u _ hu =>
      (prop209c_of_ext h32c hFa hLI3 (i.SF r S i' j u) (i.hSF_m r S i' j u hu)
        (i.hSF_ε r S i' j u hu) i.hσplus i.hBX0 (i.hBX_gs r S i' j u hu)
        (i.hBX_lo r S i' j u hu) i.hBX_end i.hε_sm_third).1
    hNearMoMValid := fun r S i' j u hi hu =>
      U11N23.nearMoMStmt_of_data
        (dataOf i.F0 i.SF i.σplus i.hn_slot i.hN_slot i.hθ0 i.hε0 i.hε1_bd i.slotBatch)
        r S i' j u hi hu
    hc_seg := fun r _ _ S _ i' j u hu =>
      (prop209c_of_ext h32c hFa hLI3 (i.SF r S i' j u) (i.hSF_m r S i' j u hu)
        (i.hSF_ε r S i' j u hu) i.hσplus i.hBX0 (i.hBX_gs r S i' j u hu)
        (i.hBX_lo r S i' j u hu) i.hBX_end i.hε_sm_third).2
    hsm_seg := fun _ _ hsm S hS i' j u hu => (hsm S hS i' j u hu).1
    hspan_seg := fun _ _ hsm S hS i' j u hu => (hsm S hS i' j u hu).2 }

/-! ## The reduction predicate and the final theorem -/

/-- Reduction predicate for `c = 2^j`, `j ≥ 5`: for every `ClosedSolverInst2` the `(l - 1)`-step
recursion `Reach` on `U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete i.F)` succeeds with
probability at least `1 - i.ε1`, and the final output factor is at most `F_bd`. -/
def RedFinal (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) (F_bd : ℝ) : Prop :=
  (∃ j : ℕ, 5 ≤ j ∧ c = 2 ^ j) →
  ∀ i : ClosedSolverInst2 C1 Ce c P,
    letI := i.hN
    letI := i.hS_cnt
    let ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)
    let l := U11N9.roundCount ct (P.q : ℝ) i.r0
    1 - i.ε1 ≤
      U11N9.Reach (U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete i.F))
        (U11N9.clampStep (P.q : ℝ) ct) (l - 1) (max i.r0 (P.q : ℝ)) i.S0 ∧
    Real.sqrt (2 * (P.n : ℝ)) * (1 / MlweC.sw C1 (MlweC.kappa Ce P) P 1) ≤ F_bd

/-- **Theorem 5(a)** for conductors `c = 2^j`, `j ≥ 5`, with no fact of the experiments assumed:
the reduction `RedFinal C1 Ce` holds for every `ClosedSolverInst2`, from the classical hypotheses
`Lemma53c`, `Fact23bTail`, `Fact23cDGauss`, `LinearImagesAll`, `Cor54aAll`, `Lemma205All`,
`Lemma32c`, `U11H3.Fact23a` and `U11H3.LinearImages`. -/
theorem thm5a_final
    (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail) (hF23c : U11N16.Fact23cDGauss)
    (hLI : U11N18.LinearImagesAll) (hC : U11N18.Cor54aAll) (hL : U11N18.Lemma205All)
    (h32c : U11N22.Lemma32c) (hFa : U11H3.Fact23a) (hLI3 : U11H3.LinearImages)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    MlweC.Thm5aStmt (RedFinal C1 Ce) := by
  obtain ⟨C, hCpos, hRed⟩ := U11N18.thm5a_concrete'' h53 hBtail hF23c hLI hC hL hC1 hCe
  exact ⟨C, hCpos, fun c P hc hbound _ i =>
    hRed c P hc hbound (i.toConcreteClosedInst'' h32c hFa hLI3)⟩

/-! ## Existence statements, examples and failing cases -/

/-- The explicit parameter choices of `U11N24` for a `ClosedSolverInst2`. -/
def Chosen2 {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par} (i : ClosedSolverInst2 C1 Ce c P) : Prop :=
  letI := i.hN
  letI := i.hS_cnt
  i.F0.f0 = U11N24.f0Of i.F0.N ∧ i.F0.q0 = i.F0.f0 / 2 ∧ i.ε1 = 1 ∧
  i.F0.N1 = U11N24.N1Of i.F0.ε0 i.F0.f0 ∧ i.F0.I = U11N24.IOf i.F0.B i.F0.d0 ∧
  i.ε_smooth = U11N24.epsSmOf i.n_slot i.N_slot i.m_exp i.F0.θ0

/-- Hypothesis on the geometric data, used only for the existence of an instance: for a sample count
`Nsmp` with `1 ≤ Nsmp` and `Nsmp 2^{-n} ≤ 1/32`, a `ClosedSolverInst2` with the explicit choices and
`R = 2^a`. -/
def GeomBuilder2 (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) : Prop :=
  ∃ Nsmp : ℕ, 1 ≤ Nsmp ∧ (Nsmp : ℝ) * ((1 : ℝ) / 2) ^ P.n ≤ 1 / 32 ∧
    ∃ i : ClosedSolverInst2 C1 Ce c P,
      (letI := i.hN; letI := i.hS_cnt; i.F0.N = Nsmp) ∧ Chosen2 i ∧ ∃ a : ℕ, i.R = 2 ^ a

/-- Existence of an instance with the explicit parameter choices, `R = 2^a`, and `0 < f0 ≤ 0.003`,
for `c = 2^j`, `j ≥ 5`, `8 ≤ n`, rank at least one, from `GeomBuilder2`. -/
theorem thm5a_final_nonvac {C1 Ce : ℝ} (j : ℕ) (P : MlweC.Par) (_hj : 5 ≤ j)
    (_hc : MlweC.Cond (2 ^ j) P) (_hn : 8 ≤ P.n) (_hd : 1 ≤ P.d)
    (hG : GeomBuilder2 C1 Ce (2 ^ j) P) :
    ∃ i : ClosedSolverInst2 C1 Ce (2 ^ j) P, Chosen2 i ∧ (∃ a : ℕ, i.R = 2 ^ a) ∧
      (letI := i.hN; letI := i.hS_cnt; 0 < i.F0.f0 ∧ i.F0.f0 ≤ 0.003) := by
  obtain ⟨Nsmp, _, _, i, _, hch, ha⟩ := hG
  refine ⟨i, hch, ha, ?_, ?_⟩
  · exact i.hf0
  · exact i.hf0_003

/-- Real parameters of `U11NV` (`c = 32`, `n = 16`, rank one, `q = 257`): the conductor and
dimension conditions hold and the arithmetic conditions of the explicit parameter choices are
satisfiable for one sample (no instance is constructed). -/
theorem nonvac_numeric (B d0 : ℝ) :
    MlweC.Cond 32 U11NV.par16 ∧ U11NV.par16.d = 1 ∧ U11NV.par16.n = 16 ∧
    U11N24.ArithOK 16 1 (U11N24.N1Of (1 / (4 * ((1 : ℕ) : ℝ))) (U11N24.f0Of 1))
      (U11N24.IOf B d0) 1 (U11N24.f0Of 1) (U11N24.f0Of 1 / 2) (1 / (4 * ((1 : ℕ) : ℝ))) 1 B d0 :=
  ⟨U11NV.realParams_satisfy.1, U11NV.realParams_satisfy.2.2.1,
    U11NV.realParams_satisfy.2.2.2.1, U11N24.arith_nonvac B d0⟩

/-- Example on the `ℤ` experiment (`N = 2`, `n = 16`), a component: the smooth sublattice statement, the
corrected slot compatibility with `I_KG`, Proposition 20.9(c) and the median-of-means validity hold,
the gap parameter relation holds at `ϖ = ln((1 + 0.9 δ)/(1 + δ/10))`, and the solver advantage is
violated by the constant acceptance of this experiment. -/
theorem nonvac_experiment_Z (h23e : U11N12.Fact23e) (h32c : U11N22.Lemma32c) :
    U11N19.SmoothSubStmt U11N22.exSolverExp2.toSolverExp 1 U11N18.epsSmNV ∧
    U11N22.IpCompatStmt2 U11N22.exSolverExp2 ∧
    U11N11.I_KG U11N22.exSolverExp2.E ∧
    U11N19.Prop209cStmt (U11N19.exSolverExp 0) 1 (1 : ℝ) (U11H2.epsP U11N18.epsSmNV 16) ∧
    U11N19.NearMoMStmt (U11N19.exSolverExp 0) (U11G.theta0 2 1) 1 (1 / 4)
      U11N18.zeroNearBatches ∧
    U11N20.GapParam (U11N19.exSolverExp 0).δ (U11N20.varpiAdv (U11N19.exSolverExp 0)) ∧
    ¬ U11N19.SolverAdv (U11N19.exSolverExp 0) := by
  obtain ⟨hSm, hIp, hKG, _⟩ := U11N22.nonvac_ext_Z h23e h32c
  obtain ⟨_, _, _, h209, hMoM, _⟩ := U11N19.nonvac_Z_solver 0
  exact ⟨hSm, hIp, hKG, h209, hMoM, le_rfl, (U11N19.failing_exSolverExp_gap 0 one_pos).2⟩

/-- Failing case: the solver advantage fails at the `ℤ` experiment with constant acceptance. -/
theorem failing_solverAdv_Z : ¬ U11N19.SolverAdv U11N22.exSolverExp2.toSolverExp :=
  (U11N19.failing_exSolverExp_gap 0 one_pos).2

/-- Failing case: a gap parameter above the advantage gap violates `GapParam`. -/
theorem failing_gapParam {n N : ℕ} (S : U11N19.SolverExp n N) {ϖ : ℝ}
    (h : U11N20.varpiAdv S < ϖ) : ¬ U11N20.GapParam S.δ ϖ :=
  U11N20.not_gapParam_of_gt S h

/-- Failing case: the arithmetic conditions fail for `f0 = 1`. -/
theorem failing_arith_f0 {n Nsmp N1 I l : ℕ} {q0 ε0 ε1 B d0 : ℝ} :
    ¬ U11N24.ArithOK n Nsmp N1 I l 1 q0 ε0 ε1 B d0 :=
  U11N24.arith_fails_f0

/-- Failing case: no instance has slot dimension below `16`. -/
theorem failing_inst2_small_slot {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (i : ClosedSolverInst2 C1 Ce c P) : ¬ i.n_slot < 16 :=
  not_lt.2 i.hn_slot

/-- Failing case: no instance has a nonpositive step-2 width. -/
theorem failing_inst2_sigmaplus {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (i : ClosedSolverInst2 C1 Ce c P) : ¬ i.σplus ≤ 0 :=
  not_le.2 i.hσplus

end U11N25

end
