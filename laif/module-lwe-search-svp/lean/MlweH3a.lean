import Mathlib
/-! Finite laws as measures (helper for `MlweH`). -/
open MeasureTheory

namespace MlweH

section Law
variable {Q : Type} [Fintype Q] [MeasurableSpace Q] [DiscreteMeasurableSpace Q]

/-- The probability law with the finite weights `w` (nonnegative, summing to `1`). -/
noncomputable def lawPMF (w : Q → ℝ) (h0 : ∀ q, 0 ≤ w q) (h1 : ∑ q, w q = 1) : PMF Q :=
  PMF.ofFintype (fun q => ENNReal.ofReal (w q)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => h0 q), h1]; simp)

/-- The measure with the finite weights `w`. -/
noncomputable def lawMeasure (w : Q → ℝ) (h0 : ∀ q, 0 ≤ w q) (h1 : ∑ q, w q = 1) : Measure Q :=
  (lawPMF w h0 h1).toMeasure

instance lawMeasure_prob (w : Q → ℝ) (h0 : ∀ q, 0 ≤ w q) (h1 : ∑ q, w q = 1) :
    IsProbabilityMeasure (lawMeasure w h0 h1) := by
  unfold lawMeasure; infer_instance

lemma lawMeasure_real_singleton (w : Q → ℝ) (h0 : ∀ q, 0 ≤ w q) (h1 : ∑ q, w q = 1) (q : Q) :
    (lawMeasure w h0 h1).real {q} = w q := by
  unfold lawMeasure lawPMF
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete)]
  simp [h0 q]

lemma integral_lawMeasure (w : Q → ℝ) (h0 : ∀ q, 0 ≤ w q) (h1 : ∑ q, w q = 1) (f : Q → ℝ) :
    ∫ x, f x ∂(lawMeasure w h0 h1) = ∑ q, w q * f q := by
  rw [integral_fintype]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [lawMeasure_real_singleton, smul_eq_mul]
  · exact Integrable.of_finite

end Law
end MlweH
