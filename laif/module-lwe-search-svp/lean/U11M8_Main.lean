import Mathlib
import U11M8_Det
import U11M8_Prob

/-!
# Error bound for the median of means ([1, Lemma 21.5])

This module combines the deterministic bound (`U11M8.mom_deterministic`), the per-batch
second-moment bound (`U11M8.batch_mean_good`), and the cross-batch concentration bound
(`U11M8.mom_error`) to prove [1, Lemma 21.5] for the product measure of `⌈32 ln(1 / p)⌉`
independent batches of `⌈5 v / ε^2⌉` vectors in `Euc d`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Classical

namespace U11M8

/-- Error bound for the median of means [1, Lemma 21.5]: let `v, ε > 0`, `p ∈ (0, 1)`,
`b = ⌈5 v / ε^2⌉`, and `m = ⌈32 ln(1 / p)⌉`. Let `Z` be an `Euc d`-valued random vector with
`E ‖Z‖^2 ≤ v`, and let `ν k` (`k : Fin m`) be batch probability measures on `Fin b → Euc d` each
within statistical distance `1 / 8` of `(P.map Z)^{⊗ b}`. Then under the product measure
`Measure.pi ν` of the `m` independent batches, the probability that the median of means is at
distance greater than `3 * ε` from `E Z` is at most `p`. -/
theorem lemma215 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {v ε p : ℝ} (hv : 0 < v) (hε : 0 < ε) (hp0 : 0 < p) (_hp1 : p < 1)
    {Z : Ω → Euc d} (hZ : MemLp Z 2 P) (hZsq : ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ v)
    (ν : Fin (momNumBatches p) → Measure (Fin (momBatchSize v ε) → Euc d))
    [∀ k, IsProbabilityMeasure (ν k)]
    (hν : ∀ k, ∀ A : Set (Fin (momBatchSize v ε) → Euc d), MeasurableSet A →
      |(ν k).real A - (Measure.pi fun _ : Fin (momBatchSize v ε) => P.map Z).real A| ≤ 1 / 8) :
    (Measure.pi ν).real
      {x : Fin (momNumBatches p) → Fin (momBatchSize v ε) → Euc d |
        3 * ε < ‖medOfMeans ε (fun k => batchMean (x k)) - ∫ ω, Z ω ∂P‖} ≤ p := by
  let a : Fin (momNumBatches p) →
      (Fin (momNumBatches p) → Fin (momBatchSize v ε) → Euc d) → Euc d :=
    fun k x => batchMean (x k)
  have hmeas : ∀ k : Fin (momNumBatches p), Measurable (a k) :=
    fun k => measurable_batchMean.comp (measurable_pi_apply k)
  have hindep : iIndepFun a (Measure.pi ν) :=
    iIndepFun_pi (μ := ν) (X := fun _ => @batchMean d (momBatchSize v ε))
      (fun _ => (@measurable_batchMean d (momBatchSize v ε)).aemeasurable)
  have hb_le : 5 * v / ε ^ 2 ≤ (momBatchSize v ε : ℝ) := by
    unfold momBatchSize
    exact Nat.le_ceil _
  have hgood : ∀ k : Fin (momNumBatches p),
      (5 / 8 : ℝ) ≤ (Measure.pi ν).real {x | ‖a k x - ∫ ω, Z ω ∂P‖ ≤ (9 / 10 : ℝ) * ε} := by
    intro k
    let S : Set (Fin (momBatchSize v ε) → Euc d) :=
      {y | ‖batchMean y - ∫ ω, Z ω ∂P‖ ≤ (9 / 10 : ℝ) * ε}
    have hS : MeasurableSet S := by
      have hcont : Continuous (fun y : Fin (momBatchSize v ε) → Euc d =>
          ‖batchMean y - ∫ ω, Z ω ∂P‖) :=
        (continuous_batchMean.sub continuous_const).norm
      exact measurableSet_Iic.preimage hcont.measurable
    have hpre :
        (Measure.pi ν).real {x : Fin (momNumBatches p) → Fin (momBatchSize v ε) → Euc d |
          ‖a k x - ∫ ω, Z ω ∂P‖ ≤ (9 / 10 : ℝ) * ε} = (ν k).real S := by
      have hmap :
          (Measure.pi ν).map
            (fun x : Fin (momNumBatches p) → Fin (momBatchSize v ε) → Euc d => x k) = ν k :=
        (measurePreserving_eval ν k).map_eq
      change (Measure.pi ν).real
        ((fun x : Fin (momNumBatches p) → Fin (momBatchSize v ε) → Euc d => x k) ⁻¹' S) =
        (ν k).real S
      rw [← map_measureReal_apply (measurable_pi_apply k) hS, hmap]
    rw [hpre]
    exact batch_mean_good_compl hv hε hb_le hZ hZsq (hν k)
  exact mom_error_le_p hε.le hp0 hmeas hindep hgood

/-- Identically distributed batches specialization of `lemma215` [1, Lemma 21.5]: when all `m`
independent batches share the same joint law `ν₀` within statistical distance `1 / 8` of
`(P.map Z)^{⊗ b}`, the median of means deviates from `E Z` by more than `3 * ε` with probability
at most `p`. -/
theorem lemma215_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {v ε p : ℝ} (hv : 0 < v) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1)
    {Z : Ω → Euc d} (hZ : MemLp Z 2 P) (hZsq : ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ v)
    (ν₀ : Measure (Fin (momBatchSize v ε) → Euc d)) [IsProbabilityMeasure ν₀]
    (hν₀ : ∀ A : Set (Fin (momBatchSize v ε) → Euc d), MeasurableSet A →
      |ν₀.real A - (Measure.pi fun _ : Fin (momBatchSize v ε) => P.map Z).real A| ≤ 1 / 8) :
    (Measure.pi fun _ : Fin (momNumBatches p) => ν₀).real
      {x : Fin (momNumBatches p) → Fin (momBatchSize v ε) → Euc d |
        3 * ε < ‖medOfMeans ε (fun k => batchMean (x k)) - ∫ ω, Z ω ∂P‖} ≤ p :=
  lemma215 hv hε hp0 hp1 hZ hZsq (fun _ => ν₀) (fun _ => hν₀)

end U11M8
