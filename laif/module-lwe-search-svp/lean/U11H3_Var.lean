import Mathlib

/-!
# Second moment of a centered sum of independent variables

For independent square integrable `X_i`, the mean square of `∑ (X_i - E X_i)` is at most
`∑ E X_i²` (it equals `∑ Var X_i`).
-/

open MeasureTheory ProbabilityTheory

namespace U11H3

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem sum_centered_sq_le {m : ℕ} (X : Fin m → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hind : iIndepFun X μ) :
    ∫ ω, (∑ i, X i ω - ∑ i, ∫ ω', X i ω' ∂μ) ^ 2 ∂μ ≤ ∑ i, ∫ ω, (X i ω) ^ 2 ∂μ := by
  have hv := IndepFun.variance_sum (μ := μ) (X := X) (s := Finset.univ)
    (fun i _ => hX i) (fun i _ j _ hij => hind.indepFun hij)
  have hmeas : AEMeasurable (∑ i, X i) μ :=
    Finset.aemeasurable_sum _ fun i _ => (hX i).aestronglyMeasurable.aemeasurable
  have e1 := variance_eq_integral (μ := μ) hmeas
  have hint : ∀ i, Integrable (X i) μ := fun i => (hX i).integrable (by norm_num)
  have e2 : μ[∑ i, X i] = ∑ i, ∫ ω', X i ω' ∂μ := by
    have := integral_finsetSum (μ := μ) Finset.univ (fun i _ => hint i)
    simpa [Finset.sum_apply] using this
  rw [e2] at e1
  have e3 : ∫ ω, ((∑ i, X i) ω - ∑ i, ∫ ω', X i ω' ∂μ) ^ 2 ∂μ =
      ∫ ω, (∑ i, X i ω - ∑ i, ∫ ω', X i ω' ∂μ) ^ 2 ∂μ := by
    simp [Finset.sum_apply]
  rw [← e3, ← e1, hv]
  refine Finset.sum_le_sum fun i _ => ?_
  have := variance_le_expectation_sq (μ := μ) (hX i).aestronglyMeasurable
  simpa [Pi.pow_apply] using this

end U11H3
