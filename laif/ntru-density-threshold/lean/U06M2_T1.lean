import Mathlib
import U06T1_Limit
import U06Z_Main

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal

namespace NtruThreshold

/-- Fixed `n`, `c < c*`: `P(GM ≥ q) ≤ (π²/3 - 2)/(n μ²)`, unconditional. -/
theorem ntru_fail_prob_below_of_proved
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 2 ≤ n) (hpow : ∃ k : ℕ, n = 2 ^ k) (c q : ℝ) (hc : 0 < c) (hq : 0 < q)
    (hcs : c < cStar)
    (F G : Fin n → Ω → ℝ) (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k))
    (hind : iIndepFun (Sum.elim F G) P)
    (hlaw : ∀ a, P.map (Sum.elim F G a) = gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * n)))) :
    (P {ω | q ≤ GM n (fun k => F k ω) (fun k => G k ω)}).toReal
      ≤ (Real.pi ^ 2 / 3 - 2) / (n * (centre c) ^ 2) :=
  ntru_fail_prob_below U06Z.GammaLogMoments_proved P n hn hpow c q hc hq hcs F G hF hG hind hlaw

/-- Fixed `n`, `c > c*`: `P(GM < q) ≤ (π²/3 - 2)/(n μ²)`, unconditional. -/
theorem ntru_success_prob_above_of_proved
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 2 ≤ n) (hpow : ∃ k : ℕ, n = 2 ^ k) (c q : ℝ) (hc : 0 < c) (hq : 0 < q)
    (hcs : cStar < c)
    (F G : Fin n → Ω → ℝ) (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k))
    (hind : iIndepFun (Sum.elim F G) P)
    (hlaw : ∀ a, P.map (Sum.elim F G a) = gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * n)))) :
    (P {ω | GM n (fun k => F k ω) (fun k => G k ω) < q}).toReal
      ≤ (Real.pi ^ 2 / 3 - 2) / (n * (centre c) ^ 2) :=
  ntru_success_prob_above U06Z.GammaLogMoments_proved P n hn hpow c q hc hq hcs F G hF hG hind hlaw

end NtruThreshold
