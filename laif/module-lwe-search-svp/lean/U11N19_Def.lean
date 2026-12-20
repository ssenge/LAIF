import Mathlib
import U11N12_Slot
import U11N18_Main
import U11N18_NonVac

/-!
# Solver-backed slot experiments, open facts, `ExpLink` by construction, and `ClosedSolverInst`

Formalizes the solver-backed slot-experiment interface for the Module-LWE to approximate search SVP
reduction ([1, Sections 20 to 21]):

* `SolverExp n N`: bundles a slot experiment `E : U11M6.Exp n N` together with its solver and
  sample-space data (slot offset, noise rate `α`, advantage `δ`, slot width schedule `χ`,
  pure-noise acceptance `a_T`, `U11H3.SlotData`, experiment and pure-noise laws `U11H3.expLaw` and
  `U11H3.noiseLaw`, test acceptance `φ_test`, sampler window, and smoothing sublattice) and the
  definitional equations linking `E`'s fields to this data;
* `IpSlotCompat`, `derivF_of_exp`, `ege_of_exp`, and `kg_of_ipSlotCompat`: unconditional discharge
  of `I_DerivF` and `I_EGE` via `U11N12.adapt_DerivF` / `U11N12.adapt_EGE`, and discharge of `I_KG`
  from `IpSlotCompat` via `U11N12.adapt_KG`;
* Statements of the six open facts on `S : SolverExp n N`: `GapStmt`, `Prop209cStmt`,
  `SmoothSubStmt`, `IpCompatStmt`, `NearMoMStmt`, and `SmoothSpanStmt`;
* `roundFamilyOf`, `LinkedOffsets`, and `explink_of_construction`: constructs `ConcreteRoundFamily`
  with `Θs` and `As` defined directly from the solver-experiment family and proves `U11N18.ExpLink`
  by construction;
* `ClosedSolverInst`, `ClosedSolverInst.toConcreteClosedInst''`, `RedSolver`, and
  `thm5a_solver_of_facts`: Theorem 5(a) for solver-backed concrete decoder-branch instances;
* Examples on the `ℤ` lattice (`U11N18.familyZ16`) and `U11N18.exExpOffset`, together
  with failing cases for `GapStmt` and `IpCompatStmt`. The examples at `N = 2` are components: the
  experiment `exSolverExp` has constant acceptance and does not satisfy `SolverAdv`, which for one sample
  (`m_exp = 1`) requires `N_slot ≥ 3`.
-/

noncomputable section

open Finset Classical MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace U11N19

/-! ## (1) Experiment-level helpers, `IpSlotCompat`, and `SolverExp` -/

/-- Segment scalar invariant `Θ` of a slot experiment `E`, definitionally equal to
`(U11N11.slotModel_of_experiment E hD hEGE hKG).Θ` for any proofs `hD, hEGE, hKG`. -/
def expΘ {n N : ℕ} (E : U11M6.Exp n N) : ℝ :=
  (1 / U11G.hh N) * ∫ μ in (0 : ℝ)..U11G.hh N, U11G.trE (E.Ei ∘L U11M6.gammaOp E μ) ^ 2

/-- Embedded segment vector `slotEmb A` of a slot experiment `E`, definitionally equal to
`U11AD.slotEmb seg seg.A` for `seg = U11N11.slotModel_of_experiment E hD hEGE hKG`. -/
def expSlotA {n N : ℕ} (E : U11M6.Exp n N) : U11G.VS n :=
  (Real.sqrt ((N : ℝ) / 2) • E.Pi)
    ((1 / U11G.hh N) • ∫ μ in (0 : ℝ)..U11G.hh N,
      (U11G.trE (E.Ei ∘L U11M6.gammaOp E μ) * Real.exp μ) •
        ContinuousLinearMap.adjoint E.Kmap
          (U11M6.gammaOp E μ (WithLp.toLp 2 ((0 : U11G.VS n), E.e))))

/-- Segment matrix `W` of a slot experiment `E`, definitionally equal to
`(U11N11.slotModel_of_experiment E hD hEGE hKG).W` for any proofs `hD, hEGE, hKG`. -/
def expW {n N : ℕ} (E : U11M6.Exp n N) : U11G.ES n N →L[ℝ] U11G.VS n :=
  (1 / U11G.hh N) • ∫ μ in (0 : ℝ)..U11G.hh N,
    (U11G.trE (E.Ei ∘L U11M6.gammaOp E μ) * Real.exp μ) •
      (ContinuousLinearMap.adjoint (E.Jμ μ) ∘L U11M6.gammaOp E μ)

/-- Compatibility of the rotation `E.R` and module inner product `E.ipm` with the slot idempotent
`E.e` and projection `E.Pi`: the rotation orbit of `(0, E.e)` spans the noise subspace `0 ⊕ ℝ^N`,
and `⟨E.ipm (E.Pi E.u0) w, E.e⟩ = ⟨w, E.Pi E.u0⟩` for all `w : U11G.VS n`. -/
def IpSlotCompat {n N : ℕ} (E : U11M6.Exp n N) : Prop :=
  (∀ r : U11G.RN N, U11M6.toES n N (0, r) ∈ U11V2.coordPart E.R (U11M6.toES n N (0, E.e))) ∧
  (∀ w : U11G.VS n, inner ℝ (E.ipm (E.Pi E.u0) w) E.e = inner ℝ w (E.Pi E.u0))

/-- Discharges `U11N11.I_DerivF E` unconditionally from `U11N12.adapt_DerivF`. -/
theorem derivF_of_exp {n N : ℕ} (E : U11M6.Exp n N) : U11N11.I_DerivF E :=
  U11N12.adapt_DerivF E

/-- Discharges `U11N11.I_EGE E` unconditionally from `U11N12.adapt_EGE`. -/
theorem ege_of_exp {n N : ℕ} (E : U11M6.Exp n N) : U11N11.I_EGE E :=
  U11N12.adapt_EGE E

/-- Discharges `U11N11.I_KG E` from `IpSlotCompat E` via `U11N12.adapt_KG`. -/
theorem kg_of_ipSlotCompat {n N : ℕ} (E : U11M6.Exp n N) (h : IpSlotCompat E) :
    U11N11.I_KG E :=
  U11N12.adapt_KG E h.1 h.2

/-- A slot experiment `E : U11M6.Exp n N` equipped with the underlying solver, pure-noise law, and
sampler data of [1, Sections 20 to 21] and the definitional equations connecting `E` to this data.
The first group (`E`, `slotOffset`, `hu0_slot`) gives the slot experiment and identifies its scaled
slot projection `√(N/2) • E.Pi E.u0` with the target slot offset `slotOffset`; the second group
(`α`, `δ`, `activeCoord`, `χ`, `a_T` and their positivity/range bounds) records the noise parameter,
solver advantage, active slot coordinate, error width schedule `χ_μ` scaling `activeCoord` by `e^μ`
from `α / √2`, and pure-noise acceptance `a_T`; the third group (`slotData`, `SampleSp`, `ν_samp`,
`pa`, `bt`, `b_X`, `q_scale`, `K_exp`, `K_noise`, `toSample`, `φ_test`, together with `hslotData_ip`,
`hslotData_m_le`, `hlnF0_eq`, `hb_eq`, `hP_exp`, `hP_noise`, `hΦ0_eq`, `hFLam_acc`, `hF0_acc`)
specifies the `U11H3.SlotData`, the `U11H3.expLaw` and `U11H3.noiseLaw` probability measures, and
the definitional equations linking `E.ipm`, `E.b`, `E.Φ0`, `E.lnF0`, `U11N18.FLam`, and `a_T` to
the solver test `φ_test`; the fourth group (`σ_lo`, `σ_hi`, `sampErr`, `X_smooth`, `hσ_range`,
`hX_smooth_le`, `hspanX_eq`) records the discrete Gaussian sampler accuracy window containing
`E.σ0` and the smoothing-filtration sublattice `X_smooth ≤ E.X` spanning `E.spanX`.

Window convention: every field that quantifies over the segment parameter `μ : ℝ` (`hχ_pos`,
`hχ_active`, `hslotData_ip`, `hslotData_m_le`, `hlnF0_eq`, `hP_exp`, `hP_noise`, `hFLam_acc`,
`hF0_acc`) holds only for `μ ∈ [0, hh N]`, the segment of the slot model; `hχ_zero` is the single
value `μ = 0`. Outside this window `slotData μ`, `χ μ`, and the laws are unconstrained. In
particular the bound `(slotData μ).m j ≤ 1` and the alignment `T_μ e = Π ū_μ`, where
`Π ū_μ = e^{-μ} Π u0`, are required only on the segment, so `Π u0 ≠ 0` is allowed. -/
structure SolverExp (n N : ℕ) where
  E : U11M6.Exp n N
  slotOffset : U11G.VS n
  hu0_slot : Real.sqrt ((N : ℝ) / 2) • E.Pi E.u0 = slotOffset
  α : ℝ
  hα0 : 0 < α
  hα1 : α < 1
  δ : ℝ
  hδ0 : 0 < δ
  hδ1 : δ ≤ 1
  activeCoord : Fin N
  χ : ℝ → Fin N → ℝ
  hχ_pos : ∀ μ ∈ Set.Icc (0 : ℝ) (U11G.hh N), ∀ j, 0 < χ μ j
  hχ_zero : ∀ j, χ 0 j = α / Real.sqrt 2
  hχ_active : ∀ μ ∈ Set.Icc (0 : ℝ) (U11G.hh N),
    χ μ activeCoord = Real.exp μ * (α / Real.sqrt 2)
  a_T : (Fin N → ℝ) → ℝ
  ha_T_bd : ∀ r, 0 ≤ a_T r ∧ a_T r ≤ 1
  slotData : ℝ → U11H3.SlotData n N
  hslotData_ip : ∀ μ ∈ Set.Icc (0 : ℝ) (U11G.hh N), ∀ (p : U11G.VS n),
    (slotData μ).ip p = E.ipm (E.ubar μ) p
  hslotData_m_le : ∀ μ ∈ Set.Icc (0 : ℝ) (U11G.hh N), ∀ j, (slotData μ).m j ≤ 1
  hlnF0_eq : ∀ μ ∈ Set.Icc (0 : ℝ) (U11G.hh N),
    E.lnF0 μ = Real.log ((1 + a_T ((slotData μ).rate (χ μ))) / 2)
  SampleSp : Type
  [measSampleSp : MeasurableSpace SampleSp]
  ν_samp : Measure SampleSp
  pa : SampleSp → U11H3.Vn n
  bt : SampleSp → U11H3.Rn N
  hpa_meas : Measurable pa
  hbt_meas : Measurable bt
  b_X : Fin n → U11H3.Vn n
  hb_X : LinearIndependent ℝ b_X
  q_scale : ℝ
  hq_scale : 0 < q_scale
  hb_eq : ∀ i, E.b i = q_scale⁻¹ • b_X i
  K_exp : ℝ → ℝ → ℝ≥0∞
  K_noise : ℝ → ℝ≥0∞
  hP_exp : ∀ μ ∈ Set.Icc (0 : ℝ) (U11G.hh N), ∀ l, IsProbabilityMeasure
    (U11H3.expLaw ν_samp (K_exp μ l) (slotData μ) (Real.exp l * E.σ0) (χ μ) b_X pa bt)
  hP_noise : ∀ μ ∈ Set.Icc (0 : ℝ) (U11G.hh N), IsProbabilityMeasure
    (U11H3.noiseLaw ν_samp (K_noise μ) (slotData μ) (χ μ) bt)
  toSample : U11G.VS n × U11G.RN N → SampleSp
  φ_test : (Fin E.m → SampleSp) → ℝ
  hφ_meas : Measurable φ_test
  hφ_bd : ∀ x, 1 / 2 ≤ φ_test x ∧ φ_test x ≤ 1
  hΦ0_eq : ∀ y : Fin E.m → U11G.VS n × U11G.RN N,
    E.Φ0 y = φ_test (fun i => toSample (y i))
  hFLam_acc : ∀ μ ∈ Set.Icc (0 : ℝ) (U11G.hh N), ∀ l, U11N18.FLam E μ l =
    U11H3.accProb
      (U11H3.expLaw ν_samp (K_exp μ l) (slotData μ) (Real.exp l * E.σ0) (χ μ) b_X pa bt) φ_test
  hF0_acc : ∀ μ ∈ Set.Icc (0 : ℝ) (U11G.hh N), (1 + a_T ((slotData μ).rate (χ μ))) / 2 =
    U11H3.accProb (U11H3.noiseLaw ν_samp (K_noise μ) (slotData μ) (χ μ) bt) φ_test
  σ_lo : ℝ
  σ_hi : ℝ
  hσ_lo : 0 < σ_lo
  hσ_range : σ_lo ≤ E.σ0 ∧ E.σ0 ≤ σ_hi
  sampErr : ℝ
  hsampErr : 0 ≤ sampErr
  X_smooth : Submodule ℤ (U11G.VS n)
  hX_smooth_le : X_smooth ≤ E.X
  hspanX_eq : E.spanX = Submodule.span ℝ (X_smooth : Set (U11G.VS n))

attribute [instance] SolverExp.measSampleSp

/-- The left endpoint `0` lies in the experiment window `[0, hh N]` when `0 ≤ hh N`. -/
theorem mem_win_zero {N : ℕ} (h : 0 ≤ U11G.hh N) : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (U11G.hh N) :=
  ⟨le_rfl, h⟩

/-- The right endpoint `hh N` lies in the experiment window `[0, hh N]` when `0 ≤ hh N`. -/
theorem mem_win_hh {N : ℕ} (h : 0 ≤ U11G.hh N) :
    U11G.hh N ∈ Set.Icc (0 : ℝ) (U11G.hh N) :=
  ⟨h, le_rfl⟩

/-- Solver distinguishing advantage (Lemma 2(a) and 2(b)) for the pure-noise acceptance function
`S.a_T`: acceptance is at least `0.9 δ` on `[α / √2, α]^N` and at most `δ / 10` whenever some slot
rate is at least `α √(2 N)`. -/
def SolverAdv {n N : ℕ} (S : SolverExp n N) : Prop :=
  (∀ r : Fin N → ℝ, (∀ j, S.α / Real.sqrt 2 ≤ r j ∧ r j ≤ S.α) → 0.9 * S.δ ≤ S.a_T r) ∧
  (∀ r : Fin N → ℝ, (∃ j, S.α * Real.sqrt (2 * (N : ℝ)) ≤ r j) → S.a_T r ≤ S.δ / 10)

/-! ## (2) Statements of the six open facts on `SolverExp` -/

/-- Open fact 1 (pure-noise endpoint gap): `ϖ ≤ |S.E.lnF0 (hh N) - S.E.lnF0 0|`. -/
def GapStmt {n N : ℕ} (S : SolverExp n N) (ϖ : ℝ) : Prop :=
  U11N18.ExpGap S.E ϖ

/-- Open fact 2 (Proposition 20.9(c) at step-2 endpoints and along the slot segment):
both `U11N18.ExpProp209cEnd S.E σplus m' ε'` and `U11N18.ExpProp209cSeg S.E m' ε'` hold. -/
def Prop209cStmt {n N : ℕ} (S : SolverExp n N) (σplus m' ε' : ℝ) : Prop :=
  U11N18.ExpProp209cEnd S.E σplus m' ε' ∧ U11N18.ExpProp209cSeg S.E m' ε'

/-- Open fact 3 (smooth sublattice and `‖J_μ‖ ≤ √2` along `[0, hh N]`):
`U11N18.ExpSmoothSub S.E m_exp ε_smooth`. -/
def SmoothSubStmt {n N : ℕ} (S : SolverExp n N) (m_exp : ℕ) (ε_smooth : ℝ) : Prop :=
  U11N18.ExpSmoothSub S.E m_exp ε_smooth

/-- Open fact 4 (slot inner-product and rotation compatibility): `IpSlotCompat S.E`. -/
def IpCompatStmt {n N : ℕ} (S : SolverExp n N) : Prop :=
  IpSlotCompat S.E

/-- Open fact 5 (Algorithm 21.11 median-of-means batch validity): `U11N18.NearMoMValid` for the
batch data `B` against the segment invariants `(expΘ S.E, expW S.E)` and step-2 mean matrix
`U11N18.GmOfExp S.E σplus`. -/
def NearMoMStmt {n N : ℕ} (S : SolverExp n N) (θ0 σplus ε0 : ℝ)
    (B : U11N18.NearMoMBatches n N θ0 (U11N18.varpiOf N θ0) ε0) : Prop :=
  U11N18.NearMoMValid B (expΘ S.E) (expW S.E) (U11N18.GmOfExp S.E σplus)

/-- Open fact 6 (smooth-branch full span): `S.E.Smooth ∧ S.E.spanX = ⊤`. -/
def SmoothSpanStmt {n N : ℕ} (S : SolverExp n N) : Prop :=
  S.E.Smooth ∧ S.E.spanX = ⊤

/-! ## (3) `ExpLink` by construction (`roundFamilyOf` and `explink_of_construction`) -/

/-- Builds a `U11N15.ConcreteRoundFamily` from a base family `F0` and a solver-experiment family
`SF` by defining `Θs` and `As` directly from the slot-experiment invariants `expΘ` and `expSlotA`
of `SF`. -/
def roundFamilyOf {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (F0 : U11N15.ConcreteRoundFamily P X R Q S_cnt n_slot d_lat)
    (SF : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → SolverExp n_slot N_slot) :
    U11N15.ConcreteRoundFamily P X R Q S_cnt n_slot d_lat :=
  { F0 with
    Θs := fun r S i j u => expΘ (SF r S i j u).E
    As := fun r S i j u => expSlotA (SF r S i j u).E }

/-- Offset alignment for a solver-experiment family `SF`: whenever `U11Q.tn u ≤ 1`, the experiment
`SF r S i j u` is instantiated at slot offset `u j`. -/
def LinkedOffsets {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {S_cnt n_slot N_slot : ℕ} [NeZero S_cnt]
    (SF : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → SolverExp n_slot N_slot) : Prop :=
  ∀ r S i j u, U11Q.tn u ≤ 1 → (SF r S i j u).slotOffset = u j

/-- Proves `U11N18.ExpLink` by construction for `roundFamilyOf F0 SF`: the `Θs` and `As` matching
equations hold by `rfl`, and the slot-offset matching equation follows from `E.Pi_idem`,
`SolverExp.hu0_slot`, and `LinkedOffsets SF`. -/
theorem explink_of_construction {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (F0 : U11N15.ConcreteRoundFamily P X R Q S_cnt n_slot d_lat)
    (SF : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → SolverExp n_slot N_slot)
    (hD : ∀ r S i j u, U11N11.I_DerivF (SF r S i j u).E)
    (hEGE : ∀ r S i j u, U11N11.I_EGE (SF r S i j u).E)
    (hKG : ∀ r S i j u, U11N11.I_KG (SF r S i j u).E)
    (hOffset : LinkedOffsets SF) :
    U11N18.ExpLink (roundFamilyOf F0 SF) (fun r S i j u => (SF r S i j u).E) hD hEGE hKG := by
  intro r S i j u hu
  refine ⟨rfl, rfl, ?_⟩
  have hPi2 : (SF r S i j u).E.Pi ((SF r S i j u).E.Pi (SF r S i j u).E.u0) =
      (SF r S i j u).E.Pi (SF r S i j u).E.u0 := by
    simpa using DFunLike.congr_fun (SF r S i j u).E.Pi_idem (SF r S i j u).E.u0
  change (Real.sqrt ((N_slot : ℝ) / 2) • (SF r S i j u).E.Pi)
      ((SF r S i j u).E.Pi (SF r S i j u).E.u0) = u j
  rw [smul_apply, hPi2, (SF r S i j u).hu0_slot, hOffset r S i j u hu]

/-! ## (4) `ClosedSolverInst` and `thm5a_solver_of_facts` -/

/-- Solver-backed concrete decoder-branch reduction instance built on a base round family `F0` and
a solver-experiment family `SF` (with `F := roundFamilyOf F0 SF` and `EF r S i j u := (SF r S i j u).E`).
Discharges `hD`, `hEGE`, `hKG`, and `hExpLink` by construction and holds the six open facts
(`hGap`, `hProp209c`, `hSmoothSub`, `hIpCompat`, `hNearMoM`, `hSmoothSpan`) as explicit fields. -/
structure ClosedSolverInst (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) where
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
  SF : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
    (Fin S_cnt → U11G.VS n_slot) → SolverExp n_slot N_slot
  hOffset : LinkedOffsets SF
  NB : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
    (Fin S_cnt → U11G.VS n_slot) →
    U11N18.NearMoMBatches n_slot N_slot F0.θ0 (U11N18.varpiOf N_slot F0.θ0) F0.ε0
  HSmooth : ℝ → Prop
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
      ((roundFamilyOf F0 SF).Θs r S) ((roundFamilyOf F0 SF).As r S) F0.I)
  hIpCompat : ∀ r S i j u, IpCompatStmt (SF r S i j u)
  hnearP : (U11N15.decoderRoundData_concrete (roundFamilyOf F0 SF)).nearP =
    U11N13.segNearP (U11N15.decoderRoundData_concrete (roundFamilyOf F0 SF))
      (fun r S i j u => U11N18.nearOrthModelOf (SF r S i j u).E
        (derivF_of_exp (SF r S i j u).E)
        (ege_of_exp (SF r S i j u).E)
        (kg_of_ipSlotCompat (SF r S i j u).E (hIpCompat r S i j u))
        F0.θ0 σplus F0.ε0 (NB r S i j u))
  hn_slot : 16 ≤ n_slot
  hN_slot : 2 ≤ N_slot
  h2N_slot : 2 * N_slot ≤ n_slot
  hm_exp : 1 ≤ m_exp
  hε_sm0 : 0 < ε_smooth
  hε_sm1 : ε_smooth < 1
  hε_sm_half : U11H2.epsP ε_smooth n_slot ≤ 1 / 2
  hε_small : U11H2.epsP ε_smooth n_slot ≤
    U11N18.varpiOf N_slot F0.θ0 /
      (100000 * (n_slot : ℝ) ^ 3 * (m_exp : ℝ) * U11G.hh N_slot)
  hGap : ∀ r S i j u, U11Q.tn u ≤ 1 →
    GapStmt (SF r S i j u) (U11N18.varpiOf N_slot F0.θ0)
  hProp209c : ∀ r S i j u, U11Q.tn u ≤ 1 →
    Prop209cStmt (SF r S i j u) σplus (m_exp : ℝ) (U11H2.epsP ε_smooth n_slot)
  hSmoothSub : ∀ r S i j u, U11Q.tn u ≤ 1 →
    SmoothSubStmt (SF r S i j u) m_exp ε_smooth
  hNearMoM : ∀ r S i j u, i < F0.I → U11Q.tn u ≤ 1 →
    NearMoMStmt (SF r S i j u) F0.θ0 σplus F0.ε0 (NB r S i j u)
  hSmoothSpan : ∀ r, F0.rMin ≤ r → HSmooth r →
    ∀ S, U11M3.Accurate X S (r / (P.q : ℝ)) F0.hi F0.N →
      ∀ i j u, U11Q.tn u ≤ 1 → SmoothSpanStmt (SF r S i j u)

/-- The linked `U11N15.ConcreteRoundFamily` constructed from `i.F0` and `i.SF`. -/
def ClosedSolverInst.F {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (i : ClosedSolverInst C1 Ce c P) :
    letI := i.hN
    letI := i.hS_cnt
    U11N15.ConcreteRoundFamily P i.X i.R i.Q i.S_cnt i.n_slot i.d_lat :=
  letI := i.hN
  letI := i.hS_cnt
  roundFamilyOf i.F0 i.SF

/-- The underlying slot-experiment family `EF r S i' j u := (i.SF r S i' j u).E`. -/
def ClosedSolverInst.EF {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (i : ClosedSolverInst C1 Ce c P) :
    letI := i.hN
    (r : ℝ) → (S : U11M3.Sampler i.X) → ℕ → Fin i.S_cnt →
      (Fin i.S_cnt → U11G.VS i.n_slot) → U11M6.Exp i.n_slot i.N_slot :=
  letI := i.hN
  fun r S i' j u => (i.SF r S i' j u).E

/-- Converts a `ClosedSolverInst` to `U11N18.ConcreteClosedInst''` by discharging `hD`, `hEGE`,
`hKG` (from `hIpCompat`), and `hExpLink` (by `explink_of_construction`). -/
def ClosedSolverInst.toConcreteClosedInst'' {C1 Ce : ℝ} {c : ℕ} {P : MlweC.Par}
    (i : ClosedSolverInst C1 Ce c P) :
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
    hD := fun r S i' j u => derivF_of_exp (i.SF r S i' j u).E
    hEGE := fun r S i' j u => ege_of_exp (i.SF r S i' j u).E
    hKG := fun r S i' j u => kg_of_ipSlotCompat (i.SF r S i' j u).E (i.hIpCompat r S i' j u)
    NB := i.NB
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
    hExpLink := explink_of_construction i.F0 i.SF
      (fun r S i' j u => derivF_of_exp (i.SF r S i' j u).E)
      (fun r S i' j u => ege_of_exp (i.SF r S i' j u).E)
      (fun r S i' j u => kg_of_ipSlotCompat (i.SF r S i' j u).E (i.hIpCompat r S i' j u))
      i.hOffset
    hSmoothSub := i.hSmoothSub
    hExpGap := i.hGap
    hExpProp209cEnd := fun r S i' j u _ hu => (i.hProp209c r S i' j u hu).1
    hNearMoMValid := i.hNearMoM
    hc_seg := fun r _ _ S _ i' j u hu => (i.hProp209c r S i' j u hu).2
    hsm_seg := fun r hr hsm S hS i' j u hu => (i.hSmoothSpan r hr hsm S hS i' j u hu).1
    hspan_seg := fun r hr hsm S hS i' j u hu => (i.hSmoothSpan r hr hsm S hS i' j u hu).2 }

/-- Reduction predicate for solver-backed concrete decoder-branch instances `ClosedSolverInst C1 Ce`:
for every instance `i`, the `(l - 1)`-step recursion `Reach` on
`U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete i.F)` achieves success probability at
least `1 - i.ε1`, and the final output factor is at most `F_bd`. -/
def RedSolver (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) (F_bd : ℝ) : Prop :=
  ∀ i : ClosedSolverInst C1 Ce c P,
    letI := i.hN
    letI := i.hS_cnt
    let ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)
    let l := U11N9.roundCount ct (P.q : ℝ) i.r0
    1 - i.ε1 ≤
      U11N9.Reach (U11N12.decoderRoundSys (U11N15.decoderRoundData_concrete i.F))
        (U11N9.clampStep (P.q : ℝ) ct) (l - 1) (max i.r0 (P.q : ℝ)) i.S0 ∧
    Real.sqrt (2 * (P.n : ℝ)) * (1 / MlweC.sw C1 (MlweC.kappa Ce P) P 1) ≤ F_bd

/-- Theorem 5(a) for solver-backed concrete decoder-branch instances `RedSolver C1 Ce`, obtained
from `U11N18.thm5a_concrete''` via `ClosedSolverInst.toConcreteClosedInst''`. -/
theorem thm5a_solver_of_facts
    (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail) (hF23c : U11N16.Fact23cDGauss)
    (hLI : U11N18.LinearImagesAll) (hC : U11N18.Cor54aAll) (hL : U11N18.Lemma205All)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    MlweC.Thm5aStmt (RedSolver C1 Ce) := by
  obtain ⟨C, hCpos, hRed⟩ := U11N18.thm5a_concrete'' h53 hBtail hF23c hLI hC hL hC1 hCe
  exact ⟨C, hCpos, fun c P hc hbound i => hRed c P hc hbound i.toConcreteClosedInst''⟩

/-! ## (5) Examples on the `ℤ` lattice (`U11N18_NonVac`) and failing cases -/

/-- Zero `U11H3.SlotData` (with `ip = 0`, `T = 0`, `m = 0`) matching experiments with `ipm = 0`. -/
def zeroSlotData (n N : ℕ) : U11H3.SlotData n N where
  ip := 0
  T := 0
  m := fun _ => 0
  hadj := fun _ _ => by simp
  hslot := fun _ _ => by simp
  hm := fun _ => le_rfl

private lemma liftVec_zero_apply {N : ℕ} (k : Fin N → ℤ) (j : Fin N) :
    U11H3.liftVec (0 : U11H3.Rn N) k j = (k j : ℝ) := by
  unfold U11H3.liftVec
  simp

private lemma zeroSlotData_rate {n N : ℕ} (χ : Fin N → ℝ) (j : Fin N) :
    (zeroSlotData n N).rate χ j = χ j := by
  simp [U11H3.SlotData.rate, zeroSlotData]

private lemma noiseDens_zero_ne_zero {n N : ℕ} (χ : Fin N → ℝ) :
    U11H3.noiseDens (zeroSlotData n N) χ 0 ≠ 0 := by
  have h1 : (1 : ℝ≥0∞) ≤ U11H3.noiseDens (zeroSlotData n N) χ 0 := by
    unfold U11H3.noiseDens
    have h0 : ENNReal.ofReal (Real.exp (-π * ∑ j : Fin N,
        (U11H3.liftVec 0 (0 : Fin N → ℤ) j / (zeroSlotData n N).rate χ j) ^ 2)) = 1 := by
      simp [liftVec_zero_apply]
    rw [← h0]
    exact ENNReal.le_tsum (f := fun k : Fin N → ℤ =>
      ENNReal.ofReal (Real.exp (-π * ∑ j : Fin N,
        (U11H3.liftVec 0 k j / (zeroSlotData n N).rate χ j) ^ 2))) (0 : Fin N → ℤ)
  exact (lt_of_lt_of_le zero_lt_one h1).ne'

private lemma noiseDens_zero_ne_top {n N : ℕ} {χ : Fin N → ℝ} (hχ : ∀ j, 0 < χ j) :
    U11H3.noiseDens (zeroSlotData n N) χ 0 ≠ ⊤ := by
  let bχ : Fin N → U11G.VS N := fun j => (χ j)⁻¹ • (EuclideanSpace.single j (1 : ℝ) : U11G.VS N)
  have hinner_single : ∀ (j i : Fin N) (c : ℝ),
      inner ℝ (EuclideanSpace.single j (1 : ℝ) : U11G.VS N) (c • bχ i) =
        if i = j then c * (χ j)⁻¹ else 0 := by
    intro j i c
    simp only [bχ]
    rw [smul_smul, real_inner_smul_right, EuclideanSpace.inner_single_left, map_one, one_mul,
      PiLp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hbχ : LinearIndependent ℝ bχ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h0 : inner ℝ (EuclideanSpace.single j (1 : ℝ) : U11G.VS N) (∑ i, g i • bχ i) = 0 := by
      rw [hg, inner_zero_right]
    rw [inner_sum] at h0
    simp_rw [hinner_single] at h0
    rw [Finset.sum_ite_eq'] at h0
    simp only [Finset.mem_univ, ↓reduceIte] at h0
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (hχ j).ne')
  have hnorm_sq : ∀ k : Fin N → ℤ,
      ‖U11H3.latPt bχ k‖ ^ 2 = ∑ j : Fin N, ((k j : ℝ) / χ j) ^ 2 := by
    intro k
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcoord : (U11H3.latPt bχ k) j = (k j : ℝ) / χ j := by
      have h1 : inner ℝ (EuclideanSpace.single j (1 : ℝ) : U11G.VS N) (U11H3.latPt bχ k) =
          (U11H3.latPt bχ k) j := by
        rw [EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [← h1, U11H3.latPt, inner_sum]
      simp_rw [hinner_single]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, div_eq_mul_inv]
    rw [hcoord, Real.norm_eq_abs, sq_abs]
  have heq : U11H3.noiseDens (zeroSlotData n N) χ 0 =
      ∑' k : Fin N → ℤ, ENNReal.ofReal (Real.exp (-π * ‖U11H3.latPt bχ k‖ ^ 2)) := by
    unfold U11H3.noiseDens
    refine tsum_congr fun k => ?_
    simp_rw [liftVec_zero_apply, zeroSlotData_rate, hnorm_sq]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
    (U11M6.summable_gauss_lat hbχ Real.pi_pos)]
  exact ENNReal.ofReal_ne_top

private lemma expDens_zero_eq {n N : ℕ} {σ : ℝ} (hσ : 0 < σ) (χ : Fin N → ℝ)
    (b : Fin n → U11H3.Vn n) :
    U11H3.expDens (zeroSlotData n N) σ χ b 0 0 =
      U11H3.noiseDens (zeroSlotData n N) χ 0 *
        ∑' z : Fin n → ℤ, ENNReal.ofReal (Real.exp (-(π * σ⁻¹ ^ 2) * ‖U11H3.latPt b z‖ ^ 2)) := by
  unfold U11H3.expDens U11H3.fiberMass U11H3.noiseDens
  have hinner : ∀ (k : Fin N → ℤ) (z : Fin n → ℤ),
      ENNReal.ofReal (Real.exp (-π * ‖(zeroSlotData n N).J (0 + σ⁻¹ • U11H3.latPt b z) +
          U11H3.yvec n (U11H3.noiseVec χ (U11H3.liftVec 0 k))‖ ^ 2)) =
        ENNReal.ofReal (Real.exp (-π * ∑ j : Fin N,
          (U11H3.liftVec 0 k j / (zeroSlotData n N).rate χ j) ^ 2)) *
        ENNReal.ofReal (Real.exp (-(π * σ⁻¹ ^ 2) * ‖U11H3.latPt b z‖ ^ 2)) := by
    intro k z
    rw [zero_add, U11H3.norm_sq_J_add_yvec,
      show (zeroSlotData n N).ip (σ⁻¹ • U11H3.latPt b z) = 0 from rfl,
      sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hσ), mul_pow,
      U11H3.norm_sq_Rn (U11H3.noiseVec χ (U11H3.liftVec 0 k))]
    have hnoise_sum : ∑ j : Fin N, (U11H3.noiseVec χ (U11H3.liftVec 0 k) j) ^ 2 =
        ∑ j : Fin N, (U11H3.liftVec 0 k j / (zeroSlotData n N).rate χ j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [U11H3.noiseVec, zeroSlotData_rate]
    rw [hnoise_sum, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hinner, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private lemma expDens_zero_ne_zero {n N : ℕ} {σ : ℝ} (hσ : 0 < σ) (χ : Fin N → ℝ)
    (b : Fin n → U11H3.Vn n) :
    U11H3.expDens (zeroSlotData n N) σ χ b 0 0 ≠ 0 := by
  rw [expDens_zero_eq hσ χ b]
  have hz1 : (1 : ℝ≥0∞) ≤
      ∑' z : Fin n → ℤ, ENNReal.ofReal (Real.exp (-(π * σ⁻¹ ^ 2) * ‖U11H3.latPt b z‖ ^ 2)) := by
    have h0 : ENNReal.ofReal (Real.exp (-(π * σ⁻¹ ^ 2) * ‖U11H3.latPt b 0‖ ^ 2)) = 1 := by
      simp [U11H3.latPt]
    rw [← h0]
    exact ENNReal.le_tsum (f := fun z : Fin n → ℤ =>
      ENNReal.ofReal (Real.exp (-(π * σ⁻¹ ^ 2) * ‖U11H3.latPt b z‖ ^ 2))) (0 : Fin n → ℤ)
  exact mul_ne_zero (noiseDens_zero_ne_zero χ) (lt_of_lt_of_le zero_lt_one hz1).ne'

private lemma expDens_zero_ne_top {n N : ℕ} {σ : ℝ} (hσ : 0 < σ) {χ : Fin N → ℝ}
    (hχ : ∀ j, 0 < χ j) {b : Fin n → U11H3.Vn n} (hb : LinearIndependent ℝ b) :
    U11H3.expDens (zeroSlotData n N) σ χ b 0 0 ≠ ⊤ := by
  rw [expDens_zero_eq hσ χ b]
  have hc : 0 < π * σ⁻¹ ^ 2 := by positivity
  have hz_top :
      (∑' z : Fin n → ℤ, ENNReal.ofReal (Real.exp (-(π * σ⁻¹ ^ 2) * ‖U11H3.latPt b z‖ ^ 2))) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
      (U11M6.summable_gauss_lat hb hc)]
    exact ENNReal.ofReal_ne_top
  exact ENNReal.mul_ne_top (noiseDens_zero_ne_top hχ) hz_top

private lemma isProbabilityMeasure_dirac_withDensity {d : ℝ≥0∞} (hd0 : d ≠ 0) (hdtop : d ≠ ⊤) :
    IsProbabilityMeasure ((Measure.dirac ()).withDensity (fun _ : Unit => d⁻¹ * d)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_dirac' () measurable_const]
  exact ENNReal.inv_mul_cancel hd0 hdtop

private lemma accProb_const_one {S : Type*} [MeasurableSpace S] {m : ℕ}
    (P : Measure S) [IsProbabilityMeasure P] :
    U11H3.accProb (m := m) P (fun _ => (1 : ℝ)) = 1 := by
  unfold U11H3.accProb
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Concrete slot width schedule at `α = 1 / 2` in dimension `N = 2`, scaling coordinate `0` by
`e^μ` from `α / √2`. -/
def exChi (μ : ℝ) (j : Fin 2) : ℝ :=
  if j = 0 then Real.exp μ * ((1 / 2 : ℝ) / Real.sqrt 2) else (1 / 2 : ℝ) / Real.sqrt 2

private lemma exChi_pos (μ : ℝ) (j : Fin 2) : 0 < exChi μ j := by
  unfold exChi
  split_ifs <;> positivity

/-- Concrete `SolverExp 16 2` wrapping `U11N18.exExpOffset u0` on the one-point sample space `Unit`
with `α = 1 / 2`, `δ = 1 / 4`, constant acceptance `φ_test ≡ 1`, `a_T ≡ 1`, and `X_smooth = ⊥`. -/
def exSolverExp (u0 : U11G.VS 16) : SolverExp 16 2 where
  E := U11N18.exExpOffset u0
  slotOffset := u0
  hu0_slot := by
    change Real.sqrt (((2 : ℕ) : ℝ) / 2) • (ContinuousLinearMap.id ℝ (U11G.VS 16) u0) = u0
    rw [show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.sqrt_one, one_smul]
    rfl
  α := 1 / 2
  hα0 := by norm_num
  hα1 := by norm_num
  δ := 1 / 4
  hδ0 := by norm_num
  hδ1 := by norm_num
  activeCoord := 0
  χ := exChi
  hχ_pos := fun μ _ => exChi_pos μ
  hχ_zero := fun j => by
    unfold exChi
    split_ifs <;> simp [Real.exp_zero]
  hχ_active := fun μ _ => by simp [exChi]
  a_T := fun _ => 1
  ha_T_bd := fun _ => ⟨zero_le_one, le_rfl⟩
  slotData := fun _ => zeroSlotData 16 2
  hslotData_ip := fun _ _ _ => rfl
  hslotData_m_le := fun _ _ _ => zero_le_one
  hlnF0_eq := fun _ _ => by
    change (0 : ℝ) = Real.log ((1 + 1) / 2)
    rw [show ((1 + 1 : ℝ) / 2) = 1 by norm_num, Real.log_one]
  SampleSp := Unit
  measSampleSp := inferInstance
  ν_samp := Measure.dirac ()
  pa := fun _ => 0
  bt := fun _ => 0
  hpa_meas := measurable_const
  hbt_meas := measurable_const
  b_X := U11M6.exExp.b
  hb_X := U11M6.exExp.hb
  q_scale := 1
  hq_scale := one_pos
  hb_eq := fun i => by simp [U11N18.exExpOffset]
  K_exp := fun μ l =>
    (U11H3.expDens (zeroSlotData 16 2) (Real.exp l * (U11N18.exExpOffset u0).σ0)
      (exChi μ) U11M6.exExp.b 0 0)⁻¹
  K_noise := fun μ => (U11H3.noiseDens (zeroSlotData 16 2) (exChi μ) 0)⁻¹
  hP_exp := fun μ _ l =>
    isProbabilityMeasure_dirac_withDensity
      (expDens_zero_ne_zero (mul_pos (Real.exp_pos l) (U11N18.exExpOffset u0).hσ0)
        (exChi μ) U11M6.exExp.b)
      (expDens_zero_ne_top (mul_pos (Real.exp_pos l) (U11N18.exExpOffset u0).hσ0)
        (exChi_pos μ) U11M6.exExp.hb)
  hP_noise := fun μ _ =>
    isProbabilityMeasure_dirac_withDensity
      (noiseDens_zero_ne_zero (n := 16) (exChi μ))
      (noiseDens_zero_ne_top (n := 16) (exChi_pos μ))
  toSample := fun _ => ()
  φ_test := fun _ => 1
  hφ_meas := measurable_const
  hφ_bd := fun _ => ⟨by norm_num, le_rfl⟩
  hΦ0_eq := fun _ => rfl
  hFLam_acc := fun μ _ l => by
    have : IsProbabilityMeasure (U11H3.expLaw (Measure.dirac ())
        (U11H3.expDens (zeroSlotData 16 2) (Real.exp l * (U11N18.exExpOffset u0).σ0)
          (exChi μ) U11M6.exExp.b 0 0)⁻¹
        (zeroSlotData 16 2) (Real.exp l * (U11N18.exExpOffset u0).σ0)
        (exChi μ) U11M6.exExp.b (fun _ => 0) (fun _ => 0)) :=
      isProbabilityMeasure_dirac_withDensity
        (expDens_zero_ne_zero (mul_pos (Real.exp_pos l) (U11N18.exExpOffset u0).hσ0)
          (exChi μ) U11M6.exExp.b)
        (expDens_zero_ne_top (mul_pos (Real.exp_pos l) (U11N18.exExpOffset u0).hσ0)
          (exChi_pos μ) U11M6.exExp.hb)
    rw [accProb_const_one]
    unfold U11N18.FLam U11N18.FnumLam U11N18.FdenLam
    have h1 : ∀ y, (U11N18.exExpOffset u0).Φ0 y = 1 := fun _ => rfl
    simp_rw [h1, one_mul]
    exact div_self (U11N18.FdenLam_pos (U11N18.exExpOffset u0) μ l).ne'
  hF0_acc := fun μ _ => by
    have : IsProbabilityMeasure (U11H3.noiseLaw (Measure.dirac ())
        (U11H3.noiseDens (zeroSlotData 16 2) (exChi μ) 0)⁻¹
        (zeroSlotData 16 2) (exChi μ) (fun _ => 0)) :=
      isProbabilityMeasure_dirac_withDensity
        (noiseDens_zero_ne_zero (n := 16) (exChi μ))
        (noiseDens_zero_ne_top (n := 16) (exChi_pos μ))
    rw [accProb_const_one]
    norm_num
  σ_lo := 1
  σ_hi := 1
  hσ_lo := one_pos
  hσ_range := ⟨le_rfl, le_rfl⟩
  sampErr := 0
  hsampErr := le_rfl
  X_smooth := ⊥
  hX_smooth_le := le_rfl
  hspanX_eq := by simp [U11N18.exExpOffset]

/-- Solver-experiment family on `U11N15.latZ` (`ℤ`) built from `exSolverExp`. -/
def SF_Z16 : (r : ℝ) → (S : U11M3.Sampler U11N15.latZ) → ℕ → Fin 1 →
    (Fin 1 → U11G.VS 16) → SolverExp 16 2 :=
  fun _ _ _ j u => exSolverExp (u j)

/-- Example on the `ℤ` lattice (`U11N18.familyZ16`) with `exSolverExp` (a component at `N = 2`):
* `LinkedOffsets SF_Z16` holds, and `explink_of_construction` proves `U11N18.ExpLink` for
  `roundFamilyOf U11N18.familyZ16 SF_Z16`;
* `SmoothSubStmt`, `Prop209cStmt`, and `NearMoMStmt` hold for `exSolverExp u0`;
* `IpCompatStmt` holds for `exSolverExp 0`. -/
theorem nonvac_Z_solver (u0 : U11G.VS 16) :
    LinkedOffsets SF_Z16 ∧
    U11N18.ExpLink (roundFamilyOf U11N18.familyZ16 SF_Z16)
      (fun r S i j u => (SF_Z16 r S i j u).E)
      (fun _ _ _ j u => U11N18.exExpOffset_DerivF (u j))
      (fun _ _ _ j u => U11N18.exExpOffset_EGE (u j))
      (fun _ _ _ j u => U11N18.exExpOffset_KG (u j)) ∧
    SmoothSubStmt (exSolverExp u0) 1 U11N18.epsSmNV ∧
    Prop209cStmt (exSolverExp u0) 1 (1 : ℝ) (U11H2.epsP U11N18.epsSmNV 16) ∧
    NearMoMStmt (exSolverExp u0) (U11G.theta0 2 1) 1 (1 / 4) U11N18.zeroNearBatches ∧
    IpCompatStmt (exSolverExp 0) := by
  have hOff : LinkedOffsets SF_Z16 := fun _ _ _ _ _ _ => rfl
  have hLink := explink_of_construction U11N18.familyZ16 SF_Z16
    (fun _ _ _ j u => U11N18.exExpOffset_DerivF (u j))
    (fun _ _ _ j u => U11N18.exExpOffset_EGE (u j))
    (fun _ _ _ j u => U11N18.exExpOffset_KG (u j))
    hOff
  have hSm : SmoothSubStmt (exSolverExp u0) 1 U11N18.epsSmNV :=
    U11N18.exExpOffset_smoothSub u0 U11N18.epsSmNV
  have hε0 : 0 < U11N18.epsSmNV := by unfold U11N18.epsSmNV; norm_num
  have hεP : 0 < U11H2.epsP U11N18.epsSmNV 16 := U11N18.epsP_pos hε0 (by norm_num)
  have h209c : Prop209cStmt (exSolverExp u0) 1 (1 : ℝ) (U11H2.epsP U11N18.epsSmNV 16) := by
    change U11N18.ExpProp209cEnd (U11N18.exExpOffset u0) 1 1 (U11H2.epsP U11N18.epsSmNV 16) ∧
      U11N18.ExpProp209cSeg (U11N18.exExpOffset u0) 1 (U11H2.epsP U11N18.epsSmNV 16)
    constructor
    · intro b
      rw [U11N18.lnFendOfExp_const (U11N18.exExpOffset u0) 1 (fun _ => rfl) b]
      change |(0 : ℝ) - 0| ≤ 3 * 1 * U11H2.epsP U11N18.epsSmNV 16
      rw [sub_self, abs_zero]
      positivity
    · intro _ μ _
      have hF : (U11N18.exExpOffset u0).Fμ μ = 1 := by
        unfold U11M6.Exp.Fμ U11M6.Exp.Fnum U11M6.Exp.Fden
        have h1 : ∀ y, (U11N18.exExpOffset u0).Φ0 y = 1 := fun _ => rfl
        simp_rw [h1, one_mul]
        exact div_self ((U11N18.exExpOffset u0).Fden_pos μ).ne'
      change |Real.log ((U11N18.exExpOffset u0).Fμ μ) - 0| ≤ 3 * 1 * U11H2.epsP U11N18.epsSmNV 16
      rw [hF, Real.log_one, sub_self, abs_zero]
      positivity
  have hMoM : NearMoMStmt (exSolverExp u0) (U11G.theta0 2 1) 1 (1 / 4) U11N18.zeroNearBatches := by
    unfold NearMoMStmt
    have hΘ : expΘ (U11N18.exExpOffset u0) = 0 := U11N18.exExpOffset_slotModel_Θ u0
    have hW : expW (U11N18.exExpOffset u0) = 0 := U11N18.exExpOffset_slotModel_W u0
    have hGm : U11N18.GmOfExp (U11N18.exExpOffset u0) 1 = fun _ => 0 :=
      funext fun b => U11N18.GmOfExp_const (U11N18.exExpOffset u0) 1 1 (fun _ => rfl) b
    change U11N18.NearMoMValid U11N18.zeroNearBatches
      (expΘ (U11N18.exExpOffset u0)) (expW (U11N18.exExpOffset u0))
      (U11N18.GmOfExp (U11N18.exExpOffset u0) 1)
    rw [hΘ, hW, hGm]
    exact U11N18.zeroNearBatches_valid
  have hIp : IpCompatStmt (exSolverExp 0) :=
    ⟨U11N12.exExp_hnoise, U11N12.exExp_hip_e⟩
  exact ⟨hOff, hLink, hSm, h209c, hMoM, hIp⟩

/-- `thm5a_solver_of_facts` at `C1 = 1, Ce = 1`. -/
theorem nonvac_thm5a_solver_of_facts
    (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail) (hF23c : U11N16.Fact23cDGauss)
    (hLI : U11N18.LinearImagesAll) (hC : U11N18.Cor54aAll) (hL : U11N18.Lemma205All) :
    MlweC.Thm5aStmt (RedSolver 1 1) :=
  thm5a_solver_of_facts h53 hBtail hF23c hLI hC hL one_pos one_pos

/-- Failing case 1: for every `u0 : U11G.VS 16` and every `ϖ > 0`, `exSolverExp u0` violates
`GapStmt` (and `SolverAdv`), because its constant pure-noise acceptance `a_T ≡ 1` gives `lnF0 ≡ 0`. -/
theorem failing_exSolverExp_gap (u0 : U11G.VS 16) {ϖ : ℝ} (hϖ : 0 < ϖ) :
    ¬ GapStmt (exSolverExp u0) ϖ ∧ ¬ SolverAdv (exSolverExp u0) := by
  constructor
  · intro h
    unfold GapStmt U11N18.ExpGap at h
    change ϖ ≤ |(0 : ℝ) - 0| at h
    rw [sub_self, abs_zero] at h
    linarith
  · rintro ⟨_, hfar⟩
    have h1 := hfar (fun _ => (1 / 2 : ℝ) * Real.sqrt (2 * ((2 : ℕ) : ℝ))) ⟨0, le_rfl⟩
    change (1 : ℝ) ≤ (1 / 4 : ℝ) / 10 at h1
    norm_num at h1

/-- Failing case 2: at the nonzero offset `u0 = e_0`, `exSolverExp u0` violates `IpCompatStmt`
because `ipm = 0` while `Pi u0 = e_0 ≠ 0`. -/
theorem failing_exSolverExp_ipCompat_nonzero :
    ¬ IpCompatStmt (exSolverExp (EuclideanSpace.single (0 : Fin 16) (1 : ℝ))) := by
  rintro ⟨_, hip⟩
  have h0 := hip (EuclideanSpace.single (0 : Fin 16) (1 : ℝ))
  change inner ℝ ((0 : U11G.VS 16 →ₗ[ℝ] (U11G.VS 16 →L[ℝ] U11G.RN 2)) _ _) U11G.eEx =
    inner ℝ (EuclideanSpace.single (0 : Fin 16) (1 : ℝ))
      (ContinuousLinearMap.id ℝ (U11G.VS 16) (EuclideanSpace.single (0 : Fin 16) (1 : ℝ))) at h0
  simp at h0

end U11N19

end
