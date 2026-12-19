import Mathlib
import U11Q_Prob
import U11Q_Det
import U11M8_Det

/-!
# Finite probability laws, fibre conditioning, and product factorization

This module bridges finite probability weights (`U11Q.prob`) and measure-theoretic pushforwards
(`MeasureTheory.Measure`), proves fibre conditioning and product factorization for finite spaces,
and records deterministic identities for constant median-of-means batches.
-/

noncomputable section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace U11N3

/-! ### Finite pushforward laws and discrete measures -/

/-- Pushforward measure on a measurable space `β` induced by weights `w : Ω → ℝ` on a finite type
`Ω` and a map `f : Ω → β`. Does not require a `MeasurableSpace` instance on `Ω`. -/
def finLaw {Ω β : Type*} [Fintype Ω] [MeasurableSpace β] (w : Ω → ℝ) (f : Ω → β) : Measure β :=
  ∑ ω : Ω, ENNReal.ofReal (w ω) • Measure.dirac (f ω)

/-- Evaluation of `finLaw w f` on a measurable set equals the `ENNReal` lift of `U11Q.prob`. -/
lemma finLaw_apply {Ω β : Type*} [Fintype Ω] [MeasurableSpace β] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (f : Ω → β) {A : Set β} (hA : MeasurableSet A) :
    finLaw w f A = ENNReal.ofReal (U11Q.prob w (fun ω => f ω ∈ A)) := by
  unfold finLaw U11Q.prob
  rw [Measure.finsetSum_apply]
  have hterm : ∀ ω : Ω,
      (ENNReal.ofReal (w ω) • Measure.dirac (f ω)) A =
        ENNReal.ofReal (w ω * U11Q.ind (f ω ∈ A)) := by
    intro ω
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' (f ω) hA]
    by_cases hmem : f ω ∈ A
    · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      simp [U11Q.ind, hmem]
    · rw [Set.indicator_of_notMem hmem, mul_zero]
      simp [U11Q.ind, hmem]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => mul_nonneg (hw ω) (U11Q.ind_nonneg _))]

/-- Real-valued measure of a measurable set under `finLaw w f` equals `U11Q.prob`. -/
lemma finLaw_real_apply {Ω β : Type*} [Fintype Ω] [MeasurableSpace β] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (f : Ω → β) {A : Set β} (hA : MeasurableSet A) :
    (finLaw w f).real A = U11Q.prob w (fun ω => f ω ∈ A) := by
  rw [Measure.real, finLaw_apply hw f hA, ENNReal.toReal_ofReal (U11Q.prob_nonneg hw _)]

/-- When the finite weights `w` are nonnegative and sum to `1`, `finLaw w f` is a probability
measure. -/
lemma finLaw_isProbabilityMeasure {Ω β : Type*} [Fintype Ω] [MeasurableSpace β] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (f : Ω → β) :
    IsProbabilityMeasure (finLaw w f) := by
  constructor
  rw [finLaw_apply hw f MeasurableSet.univ]
  have hprob : U11Q.prob w (fun ω => f ω ∈ (Set.univ : Set β)) = 1 := by
    unfold U11Q.prob
    simp [U11Q.ind, hw1]
  rw [hprob, ENNReal.ofReal_one]

/-- Pushing forward normalized finite weights along a constant map yields a Dirac measure. -/
lemma finLaw_const {Ω β : Type*} [Fintype Ω] [MeasurableSpace β] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (c : β) :
    finLaw w (fun _ : Ω => c) = Measure.dirac c := by
  ext A hA
  rw [finLaw_apply hw (fun _ => c) hA, Measure.dirac_apply' c hA]
  by_cases hc : c ∈ A
  · rw [Set.indicator_of_mem hc, Pi.one_apply]
    have hprob : U11Q.prob w (fun _ : Ω => c ∈ A) = 1 := by
      unfold U11Q.prob
      simp [U11Q.ind, hc, hw1]
    rw [hprob, ENNReal.ofReal_one]
  · rw [Set.indicator_of_notMem hc]
    have hprob : U11Q.prob w (fun _ : Ω => c ∈ A) = 0 := by
      unfold U11Q.prob
      simp [U11Q.ind, hc]
    rw [hprob, ENNReal.ofReal_zero]

/-- Discrete measure on a finite type `Ω` equipped with a measurable space, induced by weights
`w : Ω → ℝ`. -/
def finMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] (w : Ω → ℝ) : Measure Ω :=
  finLaw w id

/-- `finMeasure w` is a probability measure when `w` is nonnegative and sums to `1`. -/
lemma finMeasure_isProbabilityMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    IsProbabilityMeasure (finMeasure w) :=
  finLaw_isProbabilityMeasure hw hw1 id

/-- Pushing forward `finMeasure w` along any map `f` (on a discrete measurable space) yields
`finLaw w f`. -/
lemma finMeasure_map_eq_finLaw {Ω β : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSpace β] (w : Ω → ℝ) (f : Ω → β) :
    (finMeasure w).map f = finLaw w f := by
  unfold finMeasure finLaw
  rw [Measure.map_finset_sum' (Measurable.of_discrete.aemeasurable)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Measure.map_smul _ (Measurable.of_discrete.aemeasurable),
    Measure.map_dirac' Measurable.of_discrete]
  rfl

/-- Mass of a singleton under `finMeasure w`. -/
lemma finMeasure_real_singleton {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (ω₀ : Ω) :
    (finMeasure w).real {ω₀} = w ω₀ := by
  unfold finMeasure
  rw [finLaw_real_apply hw id (MeasurableSet.of_discrete)]
  unfold U11Q.prob
  rw [Finset.sum_eq_single ω₀]
  · simp [U11Q.ind]
  · intro ω _ hne
    have hmem : ω ∉ ({ω₀} : Set Ω) := by simpa using hne
    simp [U11Q.ind, hmem]
  · intro h
    exact absurd (Finset.mem_univ ω₀) h

/-- Bochner integral with respect to `finMeasure w` equals the finite weighted sum. -/
lemma integral_finMeasure {Ω E : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (f : Ω → E) :
    ∫ ω, f ω ∂(finMeasure w) = ∑ ω, w ω • f ω := by
  have : IsProbabilityMeasure (finMeasure w) := finMeasure_isProbabilityMeasure hw hw1
  have hint : Integrable f (finMeasure w) :=
    (MemLp.of_discrete (μ := finMeasure w) (f := f) (p := 1)).integrable le_rfl
  rw [integral_fintype hint]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [finMeasure_real_singleton hw ω]

/-- Second moment with respect to `finMeasure w` equals the weighted sum of squared norms. -/
lemma integral_norm_sq_finMeasure {Ω E : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [NormedAddCommGroup E]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (f : Ω → E) :
    ∫ ω, ‖f ω‖ ^ 2 ∂(finMeasure w) = ∑ ω, w ω * ‖f ω‖ ^ 2 := by
  simpa [smul_eq_mul] using integral_finMeasure hw hw1 (fun ω => ‖f ω‖ ^ 2)

/-! ### Conditional fibre weights -/

/-- Conditional probability weights on the fibre `{ω | E ω}`, normalized by `U11Q.prob w E`. -/
def fiberWeight {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Prop) (ω : Ω) : ℝ :=
  if E ω then w ω / U11Q.prob w E else 0

lemma fiberWeight_nonneg {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    (E : Ω → Prop) (ω : Ω) : 0 ≤ fiberWeight w E ω := by
  unfold fiberWeight
  split_ifs
  · exact div_nonneg (hw ω) (U11Q.prob_nonneg hw E)
  · exact le_rfl

lemma fiberWeight_sum {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {E : Ω → Prop}
    (hE : 0 < U11Q.prob w E) : ∑ ω, fiberWeight w E ω = 1 := by
  have hsum : ∑ ω, fiberWeight w E ω = U11Q.prob w E / U11Q.prob w E := by
    unfold fiberWeight U11Q.prob
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : E ω
    · simp [h, U11Q.ind]
    · simp [h, U11Q.ind]
  rw [hsum, div_self hE.ne']

lemma fiberWeight_eq_zero_of_not {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Prop) {ω : Ω}
    (h : ¬ E ω) : fiberWeight w E ω = 0 := by
  simp [fiberWeight, h]

/-- Joint probability `P(E ∧ B)` equals the conditional fibre probability `P(B | E)` times `P(E)`.
-/
lemma prob_and_eq_mul_fiberWeight {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) {E : Ω → Prop}
    (hE : 0 < U11Q.prob w E) (B : Ω → Prop) :
    U11Q.prob w (fun ω => E ω ∧ B ω) = U11Q.prob (fiberWeight w E) B * U11Q.prob w E := by
  have hden : U11Q.prob w E ≠ 0 := hE.ne'
  calc U11Q.prob w (fun ω => E ω ∧ B ω)
      = ∑ ω, w ω * U11Q.ind (E ω ∧ B ω) := rfl
    _ = ∑ ω, (fiberWeight w E ω * U11Q.ind (B ω)) * U11Q.prob w E := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : E ω
        · simp only [fiberWeight, h, ↓reduceIte, true_and]
          rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hden]
        · simp [fiberWeight, h, U11Q.ind]
    _ = (∑ ω, fiberWeight w E ω * U11Q.ind (B ω)) * U11Q.prob w E := (Finset.sum_mul ..).symm
    _ = U11Q.prob (fiberWeight w E) B * U11Q.prob w E := rfl

/-- Fibre version specialized to an equality event `g ω = x`, matching `U11Q.fiber_prob`. -/
lemma fiber_sum_eq_mul_fiberWeight {Ω : Type*} [Fintype Ω] {S : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Ω → ℝ) (g : Ω → Fin S → F) (x : Fin S → F)
    (hx : 0 < U11Q.prob w (fun ω => g ω = x)) (B : Ω → Prop) :
    ∑ ω ∈ Finset.univ.filter (fun ω => g ω = x), w ω * U11Q.ind (B ω) =
      U11Q.prob (fiberWeight w (fun ω => g ω = x)) B * U11Q.prob w (fun ω => g ω = x) := by
  rw [U11Q.fiber_prob w g x B]
  exact prob_and_eq_mul_fiberWeight w hx B

/-- Monotonicity of conditional fibre probabilities restricted to points inside the fibre. -/
lemma prob_fiberWeight_mono_on {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {E B₁ B₂ : Ω → Prop} (h : ∀ ω, E ω → B₁ ω → B₂ ω) :
    U11Q.prob (fiberWeight w E) B₁ ≤ U11Q.prob (fiberWeight w E) B₂ := by
  unfold U11Q.prob
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hE : E ω
  · exact mul_le_mul_of_nonneg_left (U11Q.ind_mono (h ω hE)) (fiberWeight_nonneg hw E ω)
  · simp [fiberWeight_eq_zero_of_not w E hE]

/-! ### Product-space factorization and conditional independence -/

/-- When a finite space decomposes as `Ω ≃ Ω₁ × Ω₂` with weight factorization
`w y = w₁ (e y).1 * w₂ (g (e y).1) (e y).2` (where `w₂ x` sums to `1` for every `x`), the joint
probability of `{g (e y).1 = x ∧ P₂ (e y).2}` factors as `P_{w₂ x}(P₂) * P_w(g (e y).1 = x)`. -/
lemma fiber_prob_prod {Ω Ω₁ Ω₂ X : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]
    (e : Ω ≃ Ω₁ × Ω₂) (w : Ω → ℝ) (w₁ : Ω₁ → ℝ) (w₂ : X → Ω₂ → ℝ) (g : Ω₁ → X)
    (hw : ∀ y, w y = w₁ (e y).1 * w₂ (g (e y).1) (e y).2)
    (hw₂ : ∀ x, ∑ v : Ω₂, w₂ x v = 1) (x : X) (P₂ : Ω₂ → Prop) :
    U11Q.prob w (fun y => g (e y).1 = x ∧ P₂ (e y).2) =
      U11Q.prob (w₂ x) P₂ * U11Q.prob w (fun y => g (e y).1 = x) := by
  have hsum : ∀ Q : Ω₁ × Ω₂ → Prop,
      U11Q.prob w (fun y => Q (e y)) =
        ∑ u : Ω₁, ∑ v : Ω₂, w₁ u * w₂ (g u) v * U11Q.ind (Q (u, v)) := by
    intro Q
    unfold U11Q.prob
    calc ∑ y : Ω, w y * U11Q.ind (Q (e y))
        = ∑ y : Ω, w₁ (e y).1 * w₂ (g (e y).1) (e y).2 * U11Q.ind (Q (e y)) :=
          Finset.sum_congr rfl fun y _ => by rw [hw y]
      _ = ∑ z : Ω₁ × Ω₂, w₁ z.1 * w₂ (g z.1) z.2 * U11Q.ind (Q z) :=
          Equiv.sum_comp e (fun z : Ω₁ × Ω₂ => w₁ z.1 * w₂ (g z.1) z.2 * U11Q.ind (Q z))
      _ = ∑ u : Ω₁, ∑ v : Ω₂, w₁ u * w₂ (g u) v * U11Q.ind (Q (u, v)) :=
          Fintype.sum_prod_type _
  have hLHS :
      U11Q.prob w (fun y => g (e y).1 = x ∧ P₂ (e y).2) =
        (∑ u : Ω₁, w₁ u * U11Q.ind (g u = x)) * U11Q.prob (w₂ x) P₂ := by
    rw [hsum (fun z => g z.1 = x ∧ P₂ z.2), Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hgu : g u = x
    · simp only [hgu, true_and, U11Q.ind, ↓reduceIte, mul_one, U11Q.prob]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    · simp [hgu, U11Q.ind]
  have hRHS_prob :
      U11Q.prob w (fun y => g (e y).1 = x) = ∑ u : Ω₁, w₁ u * U11Q.ind (g u = x) := by
    rw [hsum (fun z => g z.1 = x)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hterm : ∀ v : Ω₂,
        w₁ u * w₂ (g u) v * U11Q.ind (g u = x) = (w₁ u * U11Q.ind (g u = x)) * w₂ (g u) v :=
      fun v => by ring
    simp_rw [hterm, ← Finset.mul_sum, hw₂ (g u), mul_one]
  rw [hLHS, hRHS_prob, mul_comm]

/-- Under a stage product factorization, the conditional pushforward law on the fibre
`{y | g (e y).1 = x}` of a stage-only observable `F` equals the pushforward law `finLaw (w₂ x) f`.
-/
lemma finLaw_fiber_of_prod {Ω Ω₁ Ω₂ X β : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]
    [MeasurableSpace β] (e : Ω ≃ Ω₁ × Ω₂) (w : Ω → ℝ) (w₁ : Ω₁ → ℝ) (w₂ : X → Ω₂ → ℝ)
    (g : Ω₁ → X) (hw_nn : ∀ y, 0 ≤ w y) (hw₂_nn : ∀ x v, 0 ≤ w₂ x v)
    (hw : ∀ y, w y = w₁ (e y).1 * w₂ (g (e y).1) (e y).2)
    (hw₂ : ∀ x, ∑ v : Ω₂, w₂ x v = 1) (x : X)
    (hx : 0 < U11Q.prob w (fun y => g (e y).1 = x))
    (F : Ω → β) (f : Ω₂ → β) (hF : ∀ y, g (e y).1 = x → F y = f (e y).2) :
    finLaw (fiberWeight w (fun y => g (e y).1 = x)) F = finLaw (w₂ x) f := by
  ext A hA
  rw [finLaw_apply (fiberWeight_nonneg hw_nn _) F hA, finLaw_apply (hw₂_nn x) f hA]
  congr 1
  have h1 :
      U11Q.prob (fiberWeight w (fun y => g (e y).1 = x)) (fun y => F y ∈ A) *
          U11Q.prob w (fun y => g (e y).1 = x) =
        U11Q.prob (w₂ x) (fun v => f v ∈ A) * U11Q.prob w (fun y => g (e y).1 = x) := by
    rw [← prob_and_eq_mul_fiberWeight w hx (fun y => F y ∈ A)]
    have hcongr :
        U11Q.prob w (fun y => g (e y).1 = x ∧ F y ∈ A) =
          U11Q.prob w (fun y => g (e y).1 = x ∧ f (e y).2 ∈ A) := by
      unfold U11Q.prob
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : g (e y).1 = x
      · simp [hy, hF y hy]
      · simp [hy, U11Q.ind]
    rw [hcongr]
    exact fiber_prob_prod e w w₁ w₂ g hw hw₂ x (fun v => f v ∈ A)
  exact mul_right_cancel₀ hx.ne' h1

/-- Product of `m` independent finite coordinates pushes forward to `Measure.pi`. -/
lemma finLaw_pi_of_prod {Ω Ω₀ β : Type*} {m : ℕ} [Fintype Ω] [Fintype Ω₀] [MeasurableSpace β]
    (e : Ω ≃ (Fin m → Ω₀)) (w : Ω → ℝ) (wk : Fin m → Ω₀ → ℝ)
    (hwk_nn : ∀ k u, 0 ≤ wk k u) (hwk_sum : ∀ k, ∑ u : Ω₀, wk k u = 1)
    (hw : ∀ y, w y = ∏ k : Fin m, wk k (e y k))
    (F : Ω → Fin m → β) (fk : Fin m → Ω₀ → β) (hF : ∀ y k, F y k = fk k (e y k)) :
    finLaw w F = Measure.pi (fun k : Fin m => finLaw (wk k) (fk k)) := by
  have hw_nn : ∀ y, 0 ≤ w y := fun y => by
    rw [hw y]
    exact Finset.prod_nonneg fun k _ => hwk_nn k (e y k)
  have : ∀ k : Fin m, IsProbabilityMeasure (finLaw (wk k) (fk k)) :=
    fun k => finLaw_isProbabilityMeasure (hwk_nn k) (hwk_sum k) (fk k)
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hrect : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [finLaw_apply hw_nn F hrect]
  have hprod :
      ∏ k : Fin m, finLaw (wk k) (fk k) (s k) =
        ENNReal.ofReal (∏ k : Fin m, U11Q.prob (wk k) (fun u => fk k u ∈ s k)) := by
    simp_rw [fun k => finLaw_apply (hwk_nn k) (fk k) (hs k)]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => U11Q.prob_nonneg (hwk_nn k) _)]
  rw [hprod]
  congr 1
  unfold U11Q.prob
  have hpi :
      ∏ k : Fin m, ∑ u : Ω₀, wk k u * U11Q.ind (fk k u ∈ s k) =
        ∑ z : Fin m → Ω₀, ∏ k : Fin m, wk k (z k) * U11Q.ind (fk k (z k) ∈ s k) := by
    have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Ω₀))
      (fun k u => wk k u * U11Q.ind (fk k u ∈ s k))
    rw [Fintype.piFinset_univ] at h
    exact h
  rw [hpi]
  calc ∑ y : Ω, w y * U11Q.ind (F y ∈ Set.univ.pi s)
      = ∑ y : Ω, ∏ k : Fin m, wk k (e y k) * U11Q.ind (fk k (e y k) ∈ s k) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hw y, Finset.prod_mul_distrib]
        congr 1
        have hmem : (F y ∈ Set.univ.pi s) ↔ ∀ k : Fin m, fk k (e y k) ∈ s k := by
          simp [hF y]
        rw [show U11Q.ind (F y ∈ Set.univ.pi s) = U11Q.ind (∀ k : Fin m, fk k (e y k) ∈ s k) from
          by unfold U11Q.ind; simp [hmem]]
        exact U11Q.ind_forall (fun k => fk k (e y k) ∈ s k)
    _ = ∑ z : Fin m → Ω₀, ∏ k : Fin m, wk k (z k) * U11Q.ind (fk k (z k) ∈ s k) :=
        Equiv.sum_comp e (fun z : Fin m → Ω₀ => ∏ k : Fin m, wk k (z k) * U11Q.ind (fk k (z k) ∈ s k))

/-- Product of Dirac measures is the Dirac measure of the tuple. -/
lemma pi_dirac {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (c : ∀ i, α i) :
    Measure.pi (fun i => Measure.dirac (c i)) = Measure.dirac c := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' c (MeasurableSet.univ_pi hs)]
  simp_rw [fun i => Measure.dirac_apply' (c i) (hs i)]
  by_cases hc : c ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hc, Pi.one_apply]
    have hmem : ∀ i, c i ∈ s i := fun i => hc i (Set.mem_univ i)
    have h1 : ∀ i, (s i).indicator (1 : α i → ℝ≥0∞) (c i) = 1 :=
      fun i => Set.indicator_of_mem (hmem i) 1
    simp_rw [h1, Finset.prod_const_one]
  · rw [Set.indicator_of_notMem hc]
    have hex : ∃ i, c i ∉ s i := by
      by_contra hall
      exact hc (fun i _ => by_contra fun hi => hall ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

/-! ### Deterministic identities for constant median-of-means batches -/

lemma momBatchSize_pos {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) :
    0 < U11M8.momBatchSize v ε := by
  unfold U11M8.momBatchSize
  exact Nat.ceil_pos.mpr (by positivity)

lemma momNumBatches_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < U11M8.momNumBatches p := by
  unfold U11M8.momNumBatches
  have h1 : (1 : ℝ) < 1 / p := by
    rw [lt_div_iff₀ hp0]
    linarith
  exact Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos h1))

lemma batchMean_const {d b : ℕ} (hb : 0 < b) (z : U11M8.Euc d) :
    U11M8.batchMean (fun _ : Fin b => z) = z := by
  unfold U11M8.batchMean
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hb0, one_smul]

lemma medOfMeans_const {d m : ℕ} {ε : ℝ} (hm : 0 < m) (hε : 0 ≤ ε) (z : U11M8.Euc d) :
    U11M8.medOfMeans ε (fun _ : Fin m => z) = z := by
  unfold U11M8.medOfMeans
  have hex : ∃ k : Fin m, U11M8.isMoMCandidate ε (fun _ : Fin m => z) k := by
    refine ⟨⟨0, hm⟩, ?_⟩
    unfold U11M8.isMoMCandidate
    have hfilt :
        Finset.univ.filter (fun _ : Fin m => ‖z - z‖ ≤ 2 * ε) = (Finset.univ : Finset (Fin m)) := by
      ext j
      simp [sub_self, norm_zero, mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    omega
  rw [dite_eq_left hex]

end U11N3
