import U12A7_Norm
import U12A7_Sumsq

/-!
# Main statements

The norm bound `form_le_tau`, `norm_vec_le` and the tail bound `sumsq_tail` (see the imported
modules), together with the instances of the one-sided tail inequality and of the coefficient
bound, and the half window version.
-/

open MeasureTheory ProbabilityTheory Finset

namespace U12A7

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}

/-- The one-sided tail inequality for the truncated squares of independent integer variables, with
range `B0^2 σ^2` and `|I|` summands. -/
theorem oneSidedTail_trunc (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Finset ι)
    (y : ι → Ω → ℤ) (hmeas : ∀ i, Measurable (y i)) (hind : iIndepFun y μ) (σe B0 : ℝ)
    (hσ : 0 < σe) (hB : 0 < B0) (t : ℝ) (ht : 0 ≤ t) :
    U12XT10.OneSidedTail μ (fun ω => ∑ i ∈ I, trunc (B0 * σe) (y i ω))
      (∑ i ∈ I, ∫ ω', trunc (B0 * σe) (y i ω') ∂μ) t (B0 ^ 2 * σe ^ 2) I.card := by
  unfold U12XT10.OneSidedTail
  have h := trunc_tail μ I y hmeas hind (B0 * σe) (by positivity) t ht
  have e : (B0 * σe) ^ 2 = B0 ^ 2 * σe ^ 2 := mul_pow _ _ _
  rwa [e] at h

/-- The coefficient bound with `p0` the probability that some variable exceeds `B0 σ`. -/
theorem coefficientBound_big (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Finset ι)
    (y : ι → Ω → ℤ) (σe B0 : ℝ) :
    U12XT10.CoefficientBound μ (bigEvent I y σe B0) (μ.real (bigEvent I y σe B0)) := by
  unfold U12XT10.CoefficientBound
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Half window version: if `|I| = k n / 2`, the exponent is `η^2 k n / (2 B0^4)`. -/
theorem sumsq_tail_half (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Finset ι)
    (y : ι → Ω → ℤ) (hmeas : ∀ i, Measurable (y i)) (hind : iIndepFun y μ) (σe B0 η : ℝ)
    (hσ : 0 < σe) (hB : 0 < B0) (hη : 0 < η) (hE : SecondMoment μ I y σe) (k n : ℕ)
    (hcard : 2 * I.card = k * n) :
    μ (sumEvent I y σe η) ≤
      μ (bigEvent I y σe B0) +
        ENNReal.ofReal (Real.exp (-(η ^ 2 * ((k * n : ℕ) : ℝ) / (2 * B0 ^ 4)))) := by
  refine (sumsq_tail μ I y hmeas hind σe B0 η hσ hB hη hE).trans (le_of_eq ?_)
  congr 4
  have : ((k * n : ℕ) : ℝ) = 2 * (I.card : ℝ) := by rw [← hcard]; push_cast; ring
  rw [this]
  field_simp

end
end U12A7
