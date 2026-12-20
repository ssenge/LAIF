import Mathlib
import U06Z_Main
import U06T1_Limit

open scoped Real NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology NtruThreshold

namespace NtruThreshold

/-- Threshold, below side, with the Gamma log moments proved. -/
theorem ntru_threshold_below_of_proved (c q : ℝ) (hc : 0 < c) (hq : 0 < q) (hcs : c < cStar)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    (F G : ∀ k, Fin (2 ^ (k + 1)) → Ω k → ℝ) (hF : ∀ k i, Measurable (F k i)) (hG : ∀ k i, Measurable (G k i))
    (hind : ∀ k, iIndepFun (Sum.elim (F k) (G k)) (P k))
    (hlaw : ∀ k a, (P k).map (Sum.elim (F k) (G k) a)
      = gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * ((2 ^ (k + 1) : ℕ) : ℝ))))) :
    Tendsto (fun k => ((P k) {ω | GM (2 ^ (k + 1)) (fun i => F k i ω) (fun i => G k i ω) < q}).toReal)
      atTop (𝓝 1) :=
  ntru_threshold_below U06Z.GammaLogMoments_proved c q hc hq hcs P F G hF hG hind hlaw

end NtruThreshold

namespace NtruThreshold

/-- Threshold, above side, with the Gamma log moments proved. -/
theorem ntru_threshold_above_of_proved (c q : ℝ) (hc : 0 < c) (hq : 0 < q) (hcs : cStar < c)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    (F G : ∀ k, Fin (2 ^ (k + 1)) → Ω k → ℝ) (hF : ∀ k i, Measurable (F k i)) (hG : ∀ k i, Measurable (G k i))
    (hind : ∀ k, iIndepFun (Sum.elim (F k) (G k)) (P k))
    (hlaw : ∀ k a, (P k).map (Sum.elim (F k) (G k) a)
      = gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * ((2 ^ (k + 1) : ℕ) : ℝ))))) :
    Tendsto (fun k => ((P k) {ω | GM (2 ^ (k + 1)) (fun i => F k i ω) (fun i => G k i ω) < q}).toReal)
      atTop (𝓝 0) :=
  ntru_threshold_above U06Z.GammaLogMoments_proved c q hc hq hcs P F G hF hG hind hlaw

end NtruThreshold

namespace NtruThreshold

/-- Non-vacuity of the below-threshold limit at `c = 1`, with no moment hypothesis. -/
theorem ntru_threshold_below_nonvacuous_of_proved (q : ℝ) (hq : 0 < q) :
    Tendsto (fun k => ((Measure.pi (fun _ : Fin (2 ^ (k + 1)) ⊕ Fin (2 ^ (k + 1)) =>
        gaussianReal 0 (Real.toNNReal (1 ^ 2 * q / (2 * ((2 ^ (k + 1) : ℕ) : ℝ))))))
      {ω | GM (2 ^ (k + 1)) (fun i => ω (Sum.inl i)) (fun i => ω (Sum.inr i)) < q}).toReal)
      atTop (𝓝 1) :=
  ntru_threshold_below_nonvacuous U06Z.GammaLogMoments_proved q hq

end NtruThreshold
