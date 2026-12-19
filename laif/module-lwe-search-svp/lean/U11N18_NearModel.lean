import Mathlib
import U11N18_LamPath
import U11N15_Concrete
import U11N14_Fields
import U11AD_Prop209
import U11AD_Dec
import U11Y_Main
import U11M8_Main
import U11N3_FinProb

/-!
# Experiment-built `NearOrthModel` and proofs of `hϖ`, `hmatch`, `hb`, `ha`, `hc`, `hbG`, `hmom`

Constructs `U11N4.NearOrthModel` from a slot experiment `E : U11M6.Exp n N`, the `U11N11`
interfaces `I_DerivF E`, `I_EGE E`, `I_KG E`, a step-2 width `σplus`, and Algorithm 21.11
median-of-means batch data `NearMoMBatches`:

* `varpiOf N θ0 = 2 * hh N * √θ0` uniquely determines `ϖ > 0` with `theta0 N ϖ = θ0`
  (`varpiOf_pos`, `theta0_varpiOf`);
* `prop209b_of_exp` and `prop209bG_of_exp` prove `seg.Prop209b` (via `U11AD.prop209b_of_h2` on
  `U11N11.tripleOfExp`) and `U11N4.I_Prop209b` (via `prop209b_lambda_of_exp`) from the classical
  hypotheses `LinearImagesAll`, `Cor54aAll`, `Lemma205All` and `ExpSmoothSub`;
* `ExpLink` asserts the three non-derivable matching equations connecting `(F.Θs, F.As, u j)` to
  the assembled slot model of `EF`, from which `hmatch_of_expLink` proves all four matching
  equations;
* `ExpGap` and `ExpProp209cEnd` are explicit named hypotheses for the unconstrained `E.lnF0`
  field (with `expProp209cEnd_of_h3` and `prop209c_seg_of_h3` deriving them from
  `U11H3.prop209c_slot` when `U11Y.H3Pt` witnesses are supplied);
* `nearMoM_of_lemma215` proves `U11N4.I_NearMoM` for `nearOrthModelOf` from `U11M8.lemma215` via
  a three-way union bound over the step-1 and step-2 medians of means.
-/

noncomputable section

open Finset Classical MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace U11N18

/-! ## Classical hypotheses quantified over slot dimensions -/

/-- Smoothness under linear images ([1, Lemma 3.2, Linear images]) in all slot dimensions. -/
def LinearImagesAll : Prop :=
  ∀ n N : ℕ, U11H2.LinearImages (U11G.VS n) (U11G.ES n N)

/-- Dual Gaussian mass bound on scaled smooth lattices ([1, Corollary 5.4(a)]) in all slot
dimensions. -/
def Cor54aAll : Prop :=
  ∀ n N : ℕ, U11H2.Cor54a (U11G.ES n N)

/-- Operator norm bound on the second-moment difference ([1, Lemma 20.5]) in all slot
dimensions. -/
def Lemma205All : Prop :=
  ∀ n N : ℕ, U11H2.Lemma205 (U11G.ES n N)

/-! ## Derived gap parameter `varpiOf` and smoothness error `epsP` -/

/-- The unique positive gap parameter `ϖ = 2 h √θ₀` satisfying `theta0 N ϖ = θ₀`. -/
def varpiOf (N : ℕ) (θ0 : ℝ) : ℝ := 2 * U11G.hh N * Real.sqrt θ0

theorem varpiOf_pos {N : ℕ} {θ0 : ℝ} (hN : 2 ≤ N) (hθ0 : 0 < θ0) : 0 < varpiOf N θ0 := by
  unfold varpiOf
  have hh := U11N14.hh_pos_of_two_le hN
  have hsq : 0 < Real.sqrt θ0 := Real.sqrt_pos.2 hθ0
  positivity

theorem theta0_varpiOf {N : ℕ} {θ0 : ℝ} (hN : 2 ≤ N) (hθ0 : 0 < θ0) :
    U11G.theta0 N (varpiOf N θ0) = θ0 := by
  unfold U11G.theta0 varpiOf
  have hh : 0 < U11G.hh N := U11N14.hh_pos_of_two_le hN
  have h2h : 2 * U11G.hh N ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ (Real.sqrt θ0) h2h, Real.sq_sqrt hθ0.le]

theorem epsP_pos {ε : ℝ} {n : ℕ} (hε : 0 < ε) (hn : 1 ≤ n) : 0 < U11H2.epsP ε n := by
  unfold U11H2.epsP
  have hgt : (1 : ℝ) < (1 + ε) ^ n := one_lt_pow₀ (by linarith) (by omega)
  linarith

/-! ## Smooth sublattice hypothesis and proofs of `Prop209b` and `I_Prop209b` -/

/-- Structural smoothness and norm conditions on a slot experiment `E` at sample count `m_exp`
and smoothness level `ε_smooth`:
* `E.m = m_exp`;
* `‖E.Jμ μ‖ ≤ √2` along `[0, hh N]`;
* there exists a sublattice `X' ≤ E.X` spanning `E.spanX` that is `(E.σ0 / 2)`-smooth at level
  `ε_smooth`. -/
def ExpSmoothSub {n N : ℕ} (E : U11M6.Exp n N) (m_exp : ℕ) (ε_smooth : ℝ) : Prop :=
  E.m = m_exp ∧
  (∀ μ ∈ Icc 0 (U11G.hh N), ‖E.Jμ μ‖ ≤ Real.sqrt 2) ∧
  ∃ X' : Submodule ℤ (U11G.VS n),
    X' ≤ E.X ∧
    E.spanX = Submodule.span ℝ (X' : Set (U11G.VS n)) ∧
    U11H2.SmoothAt ε_smooth (E.σ0 / 2) X'

/-- Proves `Prop209b` for the slot model assembled from `E` via `U11N11.slotModel_of_experiment`
and `U11N11.tripleOfExp`, using `U11AD.prop209b_of_h2`. -/
theorem prop209b_of_exp {n N : ℕ}
    (hLI : U11H2.LinearImages (U11G.VS n) (U11G.ES n N))
    (hC : U11H2.Cor54a (U11G.ES n N))
    (hL : U11H2.Lemma205 (U11G.ES n N))
    (E : U11M6.Exp n N)
    (hD : U11N11.I_DerivF E) (hEGE : U11N11.I_EGE E) (hKG : U11N11.I_KG E)
    {m_exp : ℕ} {ε_smooth : ℝ}
    (hε0 : 0 < ε_smooth) (hε1 : ε_smooth < 1) (hε' : U11H2.epsP ε_smooth n ≤ 1 / 2)
    (hS : ExpSmoothSub E m_exp ε_smooth) :
    (U11N11.slotModel_of_experiment E hD hEGE hKG).Prop209b
      (m_exp : ℝ) (U11H2.epsP ε_smooth n) := by
  obtain ⟨hm, hcbar, X', hX'X, hspan, hsm⟩ := hS
  refine U11AD.prop209b_of_h2 hLI hC hL
    (U11N11.slotModel_of_experiment E hD hEGE hKG)
    (U11N11.tripleOfExp E)
    hε0 hε1 hε' E.hσ0
    (fun _ _ _ => hm)
    (fun _ _ _ => rfl)
    (fun μ h0 hh => hcbar μ ⟨h0, hh⟩)
    X'
    (fun _ _ _ => hX'X)
    (rk_le_dim X')
    hsm
    ⟨fun _ _ _ => rfl, fun _ _ => rfl, hspan⟩

/-- Proves `U11N4.I_Prop209b` for `GmOfExp E σplus` from the same `ExpSmoothSub` witness used for
`prop209b_of_exp`. -/
theorem prop209bG_of_exp {n N : ℕ} (hN : 2 ≤ N)
    (hLI : U11H2.LinearImages (U11G.VS n) (U11G.ES n N))
    (hC : U11H2.Cor54a (U11G.ES n N))
    (hL : U11H2.Lemma205 (U11G.ES n N))
    (E : U11M6.Exp n N) (σplus : ℝ) (wok : Prop)
    {m_exp : ℕ} {ε_smooth : ℝ}
    (hε0 : 0 < ε_smooth) (hε1 : ε_smooth < 1) (hε' : U11H2.epsP ε_smooth n ≤ 1 / 2)
    (hS : ExpSmoothSub E m_exp ε_smooth) :
    U11N4.I_Prop209b wok E.spanX (m_exp : ℝ) (U11H2.epsP ε_smooth n) (GmOfExp E σplus) := by
  obtain ⟨hm, hcbar, X', hX'X, hspan, hsm⟩ := hS
  have hh0 : 0 ≤ U11G.hh N := (U11N14.hh_pos_of_two_le hN).le
  have hcbar_b : ∀ b : Bool, ‖E.Jμ (U11N4.NearOrthModel.mu (N := N) b)‖ ≤ Real.sqrt 2 := by
    intro b
    cases b
    · exact hcbar 0 ⟨le_rfl, hh0⟩
    · exact hcbar (U11G.hh N) ⟨hh0, le_rfl⟩
  have h := prop209b_lambda_of_exp hLI hC hL E σplus wok hε0 hε1 hε' hcbar_b X' hX'X hspan hsm
  rwa [hm] at h

/-! ## Named structural hypothesis `ExpLink` and proof of `hmatch` -/

/-- Structural connection between a `U11N15.ConcreteRoundFamily` `F` and a slot-experiment family
`EF`: for every `(r, S, i, j, u)` with `U11Q.tn u ≤ 1`, the assembled slot model
`seg = U11N11.slotModel_of_experiment (EF r S i j u) ...` has segment scalar invariant `seg.Θ`
equal to `F.Θs r S i j u`, embedded segment vector `slotEmb seg seg.A` equal to `F.As r S i j u`,
and embedded slot offset `slotEmb seg (seg.Pi seg.u0)` equal to `u j`. -/
def ExpLink {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (F : U11N15.ConcreteRoundFamily P X R Q S_cnt n_slot d_lat)
    (EF : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11M6.Exp n_slot N_slot)
    (hD : ∀ r S i j u, U11N11.I_DerivF (EF r S i j u))
    (hEGE : ∀ r S i j u, U11N11.I_EGE (EF r S i j u))
    (hKG : ∀ r S i j u, U11N11.I_KG (EF r S i j u)) : Prop :=
  ∀ r S i j u, U11Q.tn u ≤ 1 →
    let seg := U11N11.slotModel_of_experiment (EF r S i j u)
      (hD r S i j u) (hEGE r S i j u) (hKG r S i j u)
    seg.Θ = F.Θs r S i j u ∧
    U11AD.slotEmb seg seg.A = F.As r S i j u ∧
    U11AD.slotEmb seg (seg.Pi seg.u0) = u j

/-- Derives all four matching equations of `hmatch` from `ExpLink` and `theta0_varpiOf`. -/
theorem hmatch_of_expLink {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P} {R : ℕ}
    {Q : U11M7.QInterface X R} {S_cnt n_slot N_slot d_lat : ℕ} [NeZero S_cnt]
    (F : U11N15.ConcreteRoundFamily P X R Q S_cnt n_slot d_lat)
    (EF : (r : ℝ) → (S : U11M3.Sampler X) → ℕ → Fin S_cnt →
      (Fin S_cnt → U11G.VS n_slot) → U11M6.Exp n_slot N_slot)
    (hD : ∀ r S i j u, U11N11.I_DerivF (EF r S i j u))
    (hEGE : ∀ r S i j u, U11N11.I_EGE (EF r S i j u))
    (hKG : ∀ r S i j u, U11N11.I_KG (EF r S i j u))
    (hN : 2 ≤ N_slot) (hθ0 : 0 < F.θ0)
    (hL : ExpLink F EF hD hEGE hKG) :
    ∀ r S i j u, U11Q.tn u ≤ 1 →
      let seg := U11N11.slotModel_of_experiment (EF r S i j u)
        (hD r S i j u) (hEGE r S i j u) (hKG r S i j u)
      F.θ0 = U11G.theta0 N_slot (varpiOf N_slot F.θ0) ∧
      seg.Θ = F.Θs r S i j u ∧
      U11AD.slotEmb seg seg.A = F.As r S i j u ∧
      U11AD.slotEmb seg (seg.Pi seg.u0) = u j := by
  intro r S i j u hu
  obtain ⟨hΘ, hA, hu0⟩ := hL r S i j u hu
  exact ⟨(theta0_varpiOf hN hθ0).symm, hΘ, hA, hu0⟩

/-! ## Named hypotheses for `E.lnF0` (`ExpGap`, `ExpProp209cEnd`) and `U11H3` bridges -/

/-- Endpoint pure-noise gap condition on a slot experiment `E`:
`ϖ ≤ |E.lnF0 (hh N) - E.lnF0 0|`. Cannot be derived from `U11M6.Exp` alone because `E.lnF0` is
an unconstrained field of `U11M6.Exp`. -/
def ExpGap {n N : ℕ} (E : U11M6.Exp n N) (ϖ : ℝ) : Prop :=
  ϖ ≤ |E.lnF0 (U11G.hh N) - E.lnF0 0|

/-- Step-2 endpoint comparison with pure-noise log-acceptance:
`|lnFendOfExp E σplus b - E.lnF0 (mu b)| ≤ 3 m' ε'` for `b ∈ {false, true}`. Cannot be derived
from `U11M6.Exp` alone because `E.lnF0` is unconstrained in `U11M6.Exp` and `U11M6.Exp` carries
no pure-noise law. -/
def ExpProp209cEnd {n N : ℕ} (E : U11M6.Exp n N) (σplus m' ε' : ℝ) : Prop :=
  ∀ b : Bool,
    |lnFendOfExp E σplus b - E.lnF0 (U11N4.NearOrthModel.mu (N := N) b)| ≤ 3 * m' * ε'

/-- Derives `U11N4.I_Prop209c` from `ExpProp209cEnd`. -/
theorem prop209c_of_expProp209cEnd {n N : ℕ} (E : U11M6.Exp n N) (σplus m' ε' : ℝ) (wok : Prop)
    (h : ExpProp209cEnd E σplus m' ε') :
    U11N4.I_Prop209c wok m' ε' (lnFendOfExp E σplus)
      (fun b => E.lnF0 (U11N4.NearOrthModel.mu (N := N) b)) :=
  fun _ b => h b

/-- Derives `ExpProp209cEnd` from `U11H3.prop209c_slot` (via `U11Y.H3Pt.abs_log_le`) when each
step-2 endpoint `b ∈ {false, true}` is witnessed by a `U11Y.H3Pt` pair matching `lnFendOfExp`
and `E.lnF0`. -/
theorem expProp209cEnd_of_h3 {n N : ℕ} {S : Type} [MeasurableSpace S]
    (hF : U11H3.Fact23a) (hLI : U11H3.LinearImages)
    (E : U11M6.Exp n N) (σplus m' ε' : ℝ) (hm' : 0 ≤ m')
    (hpt : ∀ b : Bool, ∃ p : U11Y.H3Pt n N S,
      (p.m : ℝ) = m' ∧ p.ε' ≤ ε' ∧
      lnFendOfExp E σplus b = Real.log p.F ∧
      E.lnF0 (U11N4.NearOrthModel.mu (N := N) b) = Real.log p.F0) :
    ExpProp209cEnd E σplus m' ε' := by
  intro b
  obtain ⟨p, hm, hε, h1, h2⟩ := hpt b
  rw [h1, h2]
  refine (p.abs_log_le hF hLI).trans ?_
  rw [hm]
  have := mul_le_mul_of_nonneg_left hε hm'
  linarith

/-- Derives `seg.Prop209c` for `U11N11.slotModel_of_experiment E ...` from `U11H3.prop209c_slot`
via `U11Y.prop209c_of_h3` when each `μ ∈ [0, hh N]` is witnessed by a `U11Y.H3Pt` pair. -/
theorem prop209c_seg_of_h3 {n N : ℕ} {S : Type} [MeasurableSpace S]
    (hF : U11H3.Fact23a) (hLI : U11H3.LinearImages)
    (E : U11M6.Exp n N)
    (hD : U11N11.I_DerivF E) (hEGE : U11N11.I_EGE E) (hKG : U11N11.I_KG E)
    (m' ε' : ℝ) (hm' : 0 ≤ m')
    (hpt : E.Smooth → ∀ μ ∈ Icc 0 (U11G.hh N), ∃ p : U11Y.H3Pt n N S,
      (p.m : ℝ) = m' ∧ p.ε' ≤ ε' ∧
      E.lnF μ = Real.log p.F ∧ E.lnF0 μ = Real.log p.F0) :
    (U11N11.slotModel_of_experiment E hD hEGE hKG).Prop209c m' ε' :=
  U11Y.prop209c_of_h3 hF hLI (U11N11.slotModel_of_experiment E hD hEGE hKG) m' ε' hm' hpt

/-! ## Algorithm 21.11 median-of-means batch data, `nearOrthModelOf`, and `nearMoM_of_lemma215` -/

lemma frob_smul_nonneg {n N : ℕ} {c : ℝ} (hc : 0 ≤ c) (W : U11G.ES n N →L[ℝ] U11G.VS n) :
    U11G.frob (c • W) = c * U11G.frob W := by
  have hadj : ContinuousLinearMap.adjoint (c • W) = c • ContinuousLinearMap.adjoint W := by
    ext v
    refine ext_inner_right ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, smul_apply,
      real_inner_smul_right, smul_apply, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left]
  have hsq : U11G.frob (c • W) ^ 2 = (c * U11G.frob W) ^ 2 := by
    rw [U11G.frob_sq, mul_pow, U11G.frob_sq, hadj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, norm_smul, Real.norm_of_nonneg hc, mul_pow]
  have h1 : 0 ≤ U11G.frob (c • W) := U11G.frob_nonneg _
  have h2 : 0 ≤ c * U11G.frob W := mul_nonneg hc (U11G.frob_nonneg _)
  exact le_antisymm (le_of_sq_le_sq hsq.le h2) (le_of_sq_le_sq hsq.ge h1)

lemma frobM_smul_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (G : U11N4.Mat n) :
    U11N4.frobM (c • G) = c * U11N4.frobM G := by
  unfold U11N4.frobM
  have hsum : ∑ i : Fin n, ∑ k : Fin n, (c • G) i k ^ 2 =
      c ^ 2 * ∑ i : Fin n, ∑ k : Fin n, G i k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Finite draw space and three median-of-means batch estimators for Algorithm 21.11 at failure
budget `ε0` (each estimator using `p = ε0 / 3`):
* estimator 1 (`batches1`) produces `(Θ', W')` with accuracy `3 * ε1 ≤ scale1 * eps2 θ0 n`;
* estimators 2 and 3 (`batches2 false`, `batches2 true`) produce `G' false` and `G' true` with
  accuracy `3 * ε2 ≤ scale2 * (ϖ / (100 n²))`. -/
structure NearMoMBatches (n N : ℕ) (θ0 ϖ ε0 : ℝ) where
  Ω : Type
  [fin : Fintype Ω]
  wt : Ω → ℝ
  wt_nonneg : ∀ ω, 0 ≤ wt ω
  wt_sum : ∑ ω, wt ω = 1
  d1 : ℕ
  v1 : ℝ
  ε1 : ℝ
  scale1 : ℝ
  hv1 : 0 < v1
  hε1 : 0 < ε1
  scale1_pos : 0 < scale1
  hε1_bd : 3 * ε1 ≤ scale1 * U11F.eps2 θ0 n
  toΘ : U11M8.Euc d1 → ℝ
  toW : U11M8.Euc d1 → U11G.ES n N →L[ℝ] U11G.VS n
  toΘ_lip : ∀ y z, |toΘ y - toΘ z| ≤ ‖y - z‖
  toW_lip : ∀ y z, U11G.frob (toW y - toW z) ≤ ‖y - z‖
  refW1 : Ω → ℝ
  refW1_nonneg : ∀ ω, 0 ≤ refW1 ω
  refW1_sum : ∑ ω, refW1 ω = 1
  Z1 : Ω → U11M8.Euc d1
  batches1 : Ω → Fin (U11M8.momNumBatches (ε0 / 3)) →
    Fin (U11M8.momBatchSize v1 ε1) → U11M8.Euc d1
  batchLaw1 : Fin (U11M8.momNumBatches (ε0 / 3)) →
    Measure (Fin (U11M8.momBatchSize v1 ε1) → U11M8.Euc d1)
  batchLaw1_prob : ∀ k, IsProbabilityMeasure (batchLaw1 k)
  d2 : ℕ
  v2 : ℝ
  ε2 : ℝ
  scale2 : ℝ
  hv2 : 0 < v2
  hε2 : 0 < ε2
  scale2_pos : 0 < scale2
  hε2_bd : 3 * ε2 ≤ scale2 * (ϖ / (100 * (n : ℝ) ^ 2))
  toG : U11M8.Euc d2 → U11N4.Mat n
  toG_lip : ∀ y z, U11N4.frobM (toG y - toG z) ≤ ‖y - z‖
  refW2 : Bool → Ω → ℝ
  refW2_nonneg : ∀ b ω, 0 ≤ refW2 b ω
  refW2_sum : ∀ b, ∑ ω, refW2 b ω = 1
  Z2 : Bool → Ω → U11M8.Euc d2
  batches2 : Bool → Ω → Fin (U11M8.momNumBatches (ε0 / 3)) →
    Fin (U11M8.momBatchSize v2 ε2) → U11M8.Euc d2
  batchLaw2 : Bool → Fin (U11M8.momNumBatches (ε0 / 3)) →
    Measure (Fin (U11M8.momBatchSize v2 ε2) → U11M8.Euc d2)
  batchLaw2_prob : ∀ b k, IsProbabilityMeasure (batchLaw2 b k)

attribute [instance] NearMoMBatches.fin

namespace NearMoMBatches

variable {n N : ℕ} {θ0 ϖ ε0 : ℝ} (B : NearMoMBatches n N θ0 ϖ ε0)

/-- Median-of-means readout `Θ'` on draw `ω`. -/
def Θ' (ω : B.Ω) : ℝ :=
  B.scale1⁻¹ * B.toΘ (U11M8.medOfMeans B.ε1 (fun k => U11M8.batchMean (B.batches1 ω k)))

/-- Median-of-means readout `W'` on draw `ω`. -/
def W' (ω : B.Ω) : U11G.ES n N →L[ℝ] U11G.VS n :=
  B.scale1⁻¹ • B.toW (U11M8.medOfMeans B.ε1 (fun k => U11M8.batchMean (B.batches1 ω k)))

/-- Median-of-means readout `G' b` on draw `ω`. -/
def G' (ω : B.Ω) (b : Bool) : U11N4.Mat n :=
  B.scale2⁻¹ • B.toG (U11M8.medOfMeans B.ε2 (fun k => U11M8.batchMean (B.batches2 b ω k)))

end NearMoMBatches

/-- Statistical validity conditions for the three Algorithm 21.11 median-of-means estimators in
`B : NearMoMBatches`: second-moment bounds, unbiased expectations matching `(Θ, W)` and `Gm b`,
per-batch statistical distance at most `1 / 8` to the i.i.d. reference product, and batch
independence under `B.wt`. -/
def NearMoMValid {n N : ℕ} {θ0 ϖ ε0 : ℝ} (B : NearMoMBatches n N θ0 ϖ ε0)
    (Θ : ℝ) (W : U11G.ES n N →L[ℝ] U11G.VS n) (Gm : Bool → U11N4.Mat n) : Prop :=
  (∑ ω, B.refW1 ω * ‖B.Z1 ω‖ ^ 2 ≤ B.v1) ∧
  (B.toΘ (∑ ω, B.refW1 ω • B.Z1 ω) = B.scale1 * Θ ∧
    B.toW (∑ ω, B.refW1 ω • B.Z1 ω) = B.scale1 • W) ∧
  (∀ k A, MeasurableSet A →
    |(B.batchLaw1 k).real A -
      (Measure.pi fun _ : Fin (U11M8.momBatchSize B.v1 B.ε1) =>
        U11N3.finLaw B.refW1 B.Z1).real A| ≤ 1 / 8) ∧
  (U11N3.finLaw B.wt B.batches1 = Measure.pi B.batchLaw1) ∧
  (∀ b, ∑ ω, B.refW2 b ω * ‖B.Z2 b ω‖ ^ 2 ≤ B.v2) ∧
  (∀ b, B.toG (∑ ω, B.refW2 b ω • B.Z2 b ω) = B.scale2 • Gm b) ∧
  (∀ b k A, MeasurableSet A →
    |(B.batchLaw2 b k).real A -
      (Measure.pi fun _ : Fin (U11M8.momBatchSize B.v2 B.ε2) =>
        U11N3.finLaw (B.refW2 b) (B.Z2 b)).real A| ≤ 1 / 8) ∧
  (∀ b, U11N3.finLaw B.wt (B.batches2 b) = Measure.pi (B.batchLaw2 b))

/-- Constructs a `U11N4.NearOrthModel` from a slot experiment `E`, the `U11N11` interfaces
`hD, hEGE, hKG`, the threshold `θ0`, the step-2 width `σplus`, and Algorithm 21.11 batch data
`B : NearMoMBatches`. -/
def nearOrthModelOf {n N : ℕ} (E : U11M6.Exp n N)
    (hD : U11N11.I_DerivF E) (hEGE : U11N11.I_EGE E) (hKG : U11N11.I_KG E)
    (θ0 σplus ε0 : ℝ)
    (B : NearMoMBatches n N θ0 (varpiOf N θ0) ε0) : U11N4.NearOrthModel n N where
  seg := U11N11.slotModel_of_experiment E hD hEGE hKG
  ϖ := varpiOf N θ0
  σ0 := E.σ0
  σplus := σplus
  Ω := B.Ω
  fin := B.fin
  wt := B.wt
  wt_nonneg := B.wt_nonneg
  wt_sum := B.wt_sum
  Θ' := B.Θ'
  W' := B.W'
  G' := B.G'
  Gm := GmOfExp E σplus
  lnFend := lnFendOfExp E σplus

/-- Pointwise three-way union bound for `0 / w` indicators, kept polymorphic so `whnf` never
unfolds `NearOrthModel`. -/
private lemma ite_zero_le_three {P Q1 Q2 Q3 : Prop} [Decidable P] [Decidable Q1]
    [Decidable Q2] [Decidable Q3] {w : ℝ} (hw : 0 ≤ w) (h : Q1 → Q2 → Q3 → P) :
    (if P then (0 : ℝ) else w) ≤
      (if Q1 then 0 else w) + ((if Q2 then 0 else w) + (if Q3 then 0 else w)) := by
  by_cases h1 : Q1
  · by_cases h2 : Q2
    · by_cases h3 : Q3
      · simp only [h h1 h2 h3, h1, h2, h3, ite_true]
        linarith
      · simp only [h1, h2, h3, ite_true, ite_false, zero_add]
        split_ifs <;> linarith
    · simp only [h1, h2, ite_true, ite_false, zero_add]
      split_ifs <;> linarith
  · simp only [h1, ite_false]
    split_ifs <;> linarith

/-- Proves `U11N4.I_NearMoM` for `nearOrthModelOf` from `U11M8.lemma215` via a three-way union
bound across the step-1 `(Θ', W')` estimator and the two step-2 `G' false`, `G' true` estimators
(each with failure probability at most `ε0 / 3`). -/
theorem nearMoM_of_lemma215 {n N : ℕ} (hN : 2 ≤ N)
    (E : U11M6.Exp n N)
    (hD : U11N11.I_DerivF E) (hEGE : U11N11.I_EGE E) (hKG : U11N11.I_KG E)
    {θ0 σplus ε0 : ℝ} (hθ0 : 0 < θ0) (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1 / 4)
    (B : NearMoMBatches n N θ0 (varpiOf N θ0) ε0)
    (hV : NearMoMValid B
      (U11N11.slotModel_of_experiment E hD hEGE hKG).Θ
      (U11N11.slotModel_of_experiment E hD hEGE hKG).W
      (GmOfExp E σplus)) :
    U11N4.I_NearMoM
      (nearOrthModelOf E hD hEGE hKG θ0 σplus ε0 B).wt
      (nearOrthModelOf E hD hEGE hKG θ0 σplus ε0 B).Good ε0 := by
  classical
  set NM := nearOrthModelOf E hD hEGE hKG θ0 σplus ε0 B
  obtain ⟨hvar1, ⟨hmeanΘ, hmeanW⟩, hbatch1, hindep1, hvar2, hmean2, hbatch2, hindep2⟩ := hV
  have hp0 : 0 < ε0 / 3 := by linarith
  have hp1 : ε0 / 3 < 1 := by linarith
  have hθ0_eq : NM.θ0 = θ0 := by
    unfold U11N4.NearOrthModel.θ0
    exact theta0_varpiOf hN hθ0
  let E1 : B.Ω → Prop := fun ω =>
    |NM.Θ' ω - NM.seg.Θ| ≤ U11F.eps2 NM.θ0 n ∧
      U11G.frob (NM.W' ω - NM.seg.W) ≤ U11F.eps2 NM.θ0 n
  let E2 : Bool → B.Ω → Prop := fun b ω =>
    U11N4.frobM (NM.G' ω b - NM.Gm b) ≤ NM.ϖ / (100 * (n : ℝ) ^ 2)
  have hprob1 : ∑ ω : B.Ω, (if E1 ω then 0 else B.wt ω) ≤ ε0 / 3 := by
    set z1 : U11M8.Euc B.d1 := ∑ ω, B.refW1 ω • B.Z1 ω
    set Bad1 : Set (Fin (U11M8.momNumBatches (ε0 / 3)) →
        Fin (U11M8.momBatchSize B.v1 B.ε1) → U11M8.Euc B.d1) :=
      {X | 3 * B.ε1 < ‖U11M8.medOfMeans B.ε1 (fun k => U11M8.batchMean (X k)) - z1‖}
    have hbad1_meas : MeasurableSet Bad1 := by
      have hm1 : Measurable (fun X : Fin (U11M8.momNumBatches (ε0 / 3)) →
          Fin (U11M8.momBatchSize B.v1 B.ε1) → U11M8.Euc B.d1 =>
          fun k => U11M8.batchMean (X k)) :=
        measurable_pi_iff.mpr fun k => U11M8.measurable_batchMean.comp (measurable_pi_apply k)
      have hcont : Continuous (fun z : U11M8.Euc B.d1 => ‖z - z1‖) :=
        (continuous_id.sub continuous_const).norm
      exact measurableSet_Ioi.preimage
        ((hcont.measurable).comp ((U11M8.measurable_medOfMeans B.ε1).comp hm1))
    have himp1 : ∀ ω : B.Ω, ¬ E1 ω → B.batches1 ω ∈ Bad1 := by
      intro ω hne
      by_contra hnb
      apply hne
      have hdist : ‖U11M8.medOfMeans B.ε1 (fun k => U11M8.batchMean (B.batches1 ω k)) - z1‖ ≤
          3 * B.ε1 := not_lt.mp hnb
      set mom := U11M8.medOfMeans B.ε1 (fun k => U11M8.batchMean (B.batches1 ω k))
      have hsc_pos : 0 < B.scale1 := B.scale1_pos
      have hsc_ne : B.scale1 ≠ 0 := hsc_pos.ne'
      have hdiv_le : B.scale1⁻¹ * (3 * B.ε1) ≤ U11F.eps2 θ0 n :=
        (inv_mul_le_iff₀ hsc_pos).mpr B.hε1_bd
      dsimp only [E1]
      rw [hθ0_eq]
      constructor
      · have hΘ_eq : NM.seg.Θ = B.scale1⁻¹ * B.toΘ z1 := by
          change (U11N11.slotModel_of_experiment E hD hEGE hKG).Θ = _
          rw [hmeanΘ, inv_mul_cancel_left₀ hsc_ne]
        change |B.scale1⁻¹ * B.toΘ mom - NM.seg.Θ| ≤ U11F.eps2 θ0 n
        rw [hΘ_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hsc_pos)]
        calc B.scale1⁻¹ * |B.toΘ mom - B.toΘ z1|
            ≤ B.scale1⁻¹ * ‖mom - z1‖ :=
              mul_le_mul_of_nonneg_left (B.toΘ_lip mom z1) (inv_nonneg.2 hsc_pos.le)
          _ ≤ B.scale1⁻¹ * (3 * B.ε1) :=
              mul_le_mul_of_nonneg_left hdist (inv_nonneg.2 hsc_pos.le)
          _ ≤ U11F.eps2 θ0 n := hdiv_le
      · have hW_eq : NM.seg.W = B.scale1⁻¹ • B.toW z1 := by
          change (U11N11.slotModel_of_experiment E hD hEGE hKG).W = _
          rw [hmeanW, inv_smul_smul₀ hsc_ne]
        have hsub : B.scale1⁻¹ • B.toW mom - B.scale1⁻¹ • B.toW z1 =
            B.scale1⁻¹ • (B.toW mom - B.toW z1) := by
          apply ContinuousLinearMap.ext; intro v
          apply PiLp.ext; intro i
          simp only [_root_.sub_apply, _root_.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul]
          ring
        change U11G.frob (B.scale1⁻¹ • B.toW mom - NM.seg.W) ≤ U11F.eps2 θ0 n
        rw [hW_eq, hsub, frob_smul_nonneg (inv_nonneg.2 hsc_pos.le)]
        calc B.scale1⁻¹ * U11G.frob (B.toW mom - B.toW z1)
            ≤ B.scale1⁻¹ * ‖mom - z1‖ :=
              mul_le_mul_of_nonneg_left (B.toW_lip mom z1) (inv_nonneg.2 hsc_pos.le)
          _ ≤ B.scale1⁻¹ * (3 * B.ε1) :=
              mul_le_mul_of_nonneg_left hdist (inv_nonneg.2 hsc_pos.le)
          _ ≤ U11F.eps2 θ0 n := hdiv_le
    have hle1 : ∑ ω : B.Ω, (if E1 ω then 0 else B.wt ω) ≤
        U11Q.prob B.wt (fun ω => B.batches1 ω ∈ Bad1) := by
      unfold U11Q.prob
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h : E1 ω
      · simp only [h, ite_true]
        exact mul_nonneg (B.wt_nonneg ω) (U11Q.ind_nonneg _)
      · simp only [h, ite_false]
        have hm : B.batches1 ω ∈ Bad1 := himp1 ω h
        simp [U11Q.ind, hm]
    rw [← U11N3.finLaw_real_apply B.wt_nonneg B.batches1 hbad1_meas, hindep1] at hle1
    refine hle1.trans ?_
    let : MeasurableSpace B.Ω := ⊤
    have : DiscreteMeasurableSpace B.Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    let P1 : Measure B.Ω := U11N3.finMeasure B.refW1
    have : IsProbabilityMeasure P1 := U11N3.finMeasure_isProbabilityMeasure B.refW1_nonneg B.refW1_sum
    have : ∀ k, IsProbabilityMeasure (B.batchLaw1 k) := B.batchLaw1_prob
    have hZ1_sq : ∫ ω, ‖B.Z1 ω‖ ^ 2 ∂P1 ≤ B.v1 := by
      rw [U11N3.integral_norm_sq_finMeasure B.refW1_nonneg B.refW1_sum]
      exact hvar1
    have hZ1_mean : ∫ ω, B.Z1 ω ∂P1 = z1 :=
      U11N3.integral_finMeasure B.refW1_nonneg B.refW1_sum B.Z1
    have hZ1_map : P1.map B.Z1 = U11N3.finLaw B.refW1 B.Z1 :=
      U11N3.finMeasure_map_eq_finLaw B.refW1 B.Z1
    have hν1 : ∀ k A, MeasurableSet A →
        |(B.batchLaw1 k).real A -
          (Measure.pi fun _ : Fin (U11M8.momBatchSize B.v1 B.ε1) => P1.map B.Z1).real A| ≤
          1 / 8 := fun k A hA => by rw [hZ1_map]; exact hbatch1 k A hA
    have h215 := U11M8.lemma215 (P := P1) B.hv1 B.hε1 hp0 hp1 MemLp.of_discrete hZ1_sq
      B.batchLaw1 hν1
    rw [hZ1_mean] at h215
    exact h215
  have hprob2 : ∀ b : Bool, ∑ ω : B.Ω, (if E2 b ω then 0 else B.wt ω) ≤ ε0 / 3 := by
    intro b
    set z2 : U11M8.Euc B.d2 := ∑ ω, B.refW2 b ω • B.Z2 b ω
    set Bad2 : Set (Fin (U11M8.momNumBatches (ε0 / 3)) →
        Fin (U11M8.momBatchSize B.v2 B.ε2) → U11M8.Euc B.d2) :=
      {X | 3 * B.ε2 < ‖U11M8.medOfMeans B.ε2 (fun k => U11M8.batchMean (X k)) - z2‖}
    have hbad2_meas : MeasurableSet Bad2 := by
      have hm2 : Measurable (fun X : Fin (U11M8.momNumBatches (ε0 / 3)) →
          Fin (U11M8.momBatchSize B.v2 B.ε2) → U11M8.Euc B.d2 =>
          fun k => U11M8.batchMean (X k)) :=
        measurable_pi_iff.mpr fun k => U11M8.measurable_batchMean.comp (measurable_pi_apply k)
      have hcont : Continuous (fun z : U11M8.Euc B.d2 => ‖z - z2‖) :=
        (continuous_id.sub continuous_const).norm
      exact measurableSet_Ioi.preimage
        ((hcont.measurable).comp ((U11M8.measurable_medOfMeans B.ε2).comp hm2))
    have himp2 : ∀ ω : B.Ω, ¬ E2 b ω → B.batches2 b ω ∈ Bad2 := by
      intro ω hne
      by_contra hnb
      apply hne
      have hdist : ‖U11M8.medOfMeans B.ε2 (fun k => U11M8.batchMean (B.batches2 b ω k)) - z2‖ ≤
          3 * B.ε2 := not_lt.mp hnb
      set mom := U11M8.medOfMeans B.ε2 (fun k => U11M8.batchMean (B.batches2 b ω k))
      have hsc_pos : 0 < B.scale2 := B.scale2_pos
      have hsc_ne : B.scale2 ≠ 0 := hsc_pos.ne'
      have hdiv_le : B.scale2⁻¹ * (3 * B.ε2) ≤ varpiOf N θ0 / (100 * (n : ℝ) ^ 2) :=
        (inv_mul_le_iff₀ hsc_pos).mpr B.hε2_bd
      have hG_eq : NM.Gm b = B.scale2⁻¹ • B.toG z2 := by
        change GmOfExp E σplus b = _
        rw [hmean2 b, inv_smul_smul₀ hsc_ne]
      have hsub : B.scale2⁻¹ • B.toG mom - B.scale2⁻¹ • B.toG z2 =
          B.scale2⁻¹ • (B.toG mom - B.toG z2) := by
        ext i k
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      change U11N4.frobM (B.scale2⁻¹ • B.toG mom - NM.Gm b) ≤
        varpiOf N θ0 / (100 * (n : ℝ) ^ 2)
      rw [hG_eq, hsub, frobM_smul_nonneg (inv_nonneg.2 hsc_pos.le)]
      calc B.scale2⁻¹ * U11N4.frobM (B.toG mom - B.toG z2)
          ≤ B.scale2⁻¹ * ‖mom - z2‖ :=
            mul_le_mul_of_nonneg_left (B.toG_lip mom z2) (inv_nonneg.2 hsc_pos.le)
        _ ≤ B.scale2⁻¹ * (3 * B.ε2) :=
            mul_le_mul_of_nonneg_left hdist (inv_nonneg.2 hsc_pos.le)
        _ ≤ varpiOf N θ0 / (100 * (n : ℝ) ^ 2) := hdiv_le
    have hle2 : ∑ ω : B.Ω, (if E2 b ω then 0 else B.wt ω) ≤
        U11Q.prob B.wt (fun ω => B.batches2 b ω ∈ Bad2) := by
      unfold U11Q.prob
      refine Finset.sum_le_sum fun ω _ => ?_
      by_cases h : E2 b ω
      · simp only [h, ite_true]
        exact mul_nonneg (B.wt_nonneg ω) (U11Q.ind_nonneg _)
      · simp only [h, ite_false]
        have hm : B.batches2 b ω ∈ Bad2 := himp2 ω h
        simp [U11Q.ind, hm]
    rw [← U11N3.finLaw_real_apply B.wt_nonneg (B.batches2 b) hbad2_meas, hindep2 b] at hle2
    refine hle2.trans ?_
    let : MeasurableSpace B.Ω := ⊤
    have : DiscreteMeasurableSpace B.Ω := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    let P2 : Measure B.Ω := U11N3.finMeasure (B.refW2 b)
    have : IsProbabilityMeasure P2 :=
      U11N3.finMeasure_isProbabilityMeasure (B.refW2_nonneg b) (B.refW2_sum b)
    have : ∀ k, IsProbabilityMeasure (B.batchLaw2 b k) := B.batchLaw2_prob b
    have hZ2_sq : ∫ ω, ‖B.Z2 b ω‖ ^ 2 ∂P2 ≤ B.v2 := by
      rw [U11N3.integral_norm_sq_finMeasure (B.refW2_nonneg b) (B.refW2_sum b)]
      exact hvar2 b
    have hZ2_mean : ∫ ω, B.Z2 b ω ∂P2 = z2 :=
      U11N3.integral_finMeasure (B.refW2_nonneg b) (B.refW2_sum b) (B.Z2 b)
    have hZ2_map : P2.map (B.Z2 b) = U11N3.finLaw (B.refW2 b) (B.Z2 b) :=
      U11N3.finMeasure_map_eq_finLaw (B.refW2 b) (B.Z2 b)
    have hν2 : ∀ k A, MeasurableSet A →
        |(B.batchLaw2 b k).real A -
          (Measure.pi fun _ : Fin (U11M8.momBatchSize B.v2 B.ε2) => P2.map (B.Z2 b)).real A| ≤
          1 / 8 := fun k A hA => by rw [hZ2_map]; exact hbatch2 b k A hA
    have h215 := U11M8.lemma215 (P := P2) B.hv2 B.hε2 hp0 hp1 MemLp.of_discrete hZ2_sq
      (B.batchLaw2 b) hν2
    rw [hZ2_mean] at h215
    exact h215
  unfold U11N4.I_NearMoM
  have hpoint : ∀ ω : B.Ω,
      (if NM.Good ω then 0 else B.wt ω) ≤
        (if E1 ω then 0 else B.wt ω) +
          ((if E2 false ω then 0 else B.wt ω) + (if E2 true ω then 0 else B.wt ω)) :=
    fun ω => ite_zero_le_three (B.wt_nonneg ω) fun h1 hf ht =>
      ⟨h1.1, h1.2, fun b => Bool.casesOn b hf ht⟩
  have hsum_le :
      ∑ ω : B.Ω, (if NM.Good ω then 0 else B.wt ω) ≤
        (∑ ω : B.Ω, (if E1 ω then 0 else B.wt ω)) +
          ((∑ ω : B.Ω, (if E2 false ω then 0 else B.wt ω)) +
            (∑ ω : B.Ω, (if E2 true ω then 0 else B.wt ω))) := by
    calc ∑ ω : B.Ω, (if NM.Good ω then 0 else B.wt ω)
        ≤ ∑ ω : B.Ω, ((if E1 ω then 0 else B.wt ω) +
            ((if E2 false ω then 0 else B.wt ω) + (if E2 true ω then 0 else B.wt ω))) :=
          Finset.sum_le_sum fun ω _ => hpoint ω
      _ = _ := by simp only [Finset.sum_add_distrib]
  have h3 : (∑ ω : B.Ω, (if E1 ω then 0 else B.wt ω)) +
      ((∑ ω : B.Ω, (if E2 false ω then 0 else B.wt ω)) +
        (∑ ω : B.Ω, (if E2 true ω then 0 else B.wt ω))) ≤ ε0 := by
    have hf := hprob2 false
    have ht := hprob2 true
    linarith
  exact hsum_le.trans h3

end U11N18

end
