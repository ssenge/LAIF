import Mathlib
import U06Z_Main
import U06X_Main

open scoped Real NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology NtruThreshold

namespace NtruThreshold.U06Z

/-- Density threshold, with the Gamma log moments proved. -/
theorem ntru_density_threshold_of_proved
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 2 ≤ n) (hpow : ∃ k : ℕ, n = 2 ^ k) (c q : ℝ) (hc : 0 < c) (hq : 0 < q)
    (F G : Fin n → Ω → ℝ) (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k))
    (hind : iIndepFun (Sum.elim F G) P)
    (hlaw : ∀ a, P.map (Sum.elim F G a) = gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * n))))
    (ε : ℝ) (hε : 0 < ε) :
    (P {ω | ε ≤ |Real.log (GM n (fun k => F k ω) (fun k => G k ω) / q)
        - Real.log (c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2)|}).toReal
      ≤ (Real.pi ^ 2 / 3 - 2) / (n * ε ^ 2) :=
  ntru_density_threshold GammaLogMoments_proved P n hn hpow c q hc hq F G hF hG hind hlaw ε hε

/-- Instance of the density threshold on the product space, with no extra hypothesis. -/
theorem ntru_nonvacuous_of_proved (k : ℕ) (hk : 1 ≤ k) (c q : ℝ) (hc : 0 < c) (hq : 0 < q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (P : Measure (Fin (2 ^ k) ⊕ Fin (2 ^ k) → ℝ)), IsProbabilityMeasure P ∧
      (P {ω | ε ≤ |Real.log (GM (2 ^ k) (fun i => ω (Sum.inl i)) (fun i => ω (Sum.inr i)) / q)
        - Real.log (c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2)|}).toReal
      ≤ (Real.pi ^ 2 / 3 - 2) / ((2 ^ k : ℕ) * ε ^ 2) :=
  ntru_nonvacuous GammaLogMoments_proved k hk c q hc hq ε hε

/-- Failing case for the first moment: the value `1 - γ` differs from `γ`. -/
theorem first_moment_ne_euler :
    (∫ x in Set.Ioi (0:ℝ), Real.log x * (x * Real.exp (-x))) ≠ Real.eulerMascheroniConstant := by
  rw [GammaLogMoments_proved.1]
  intro h
  have := Real.one_half_lt_eulerMascheroniConstant
  linarith

/-- The variance value is positive. -/
theorem second_moment_pos :
    0 < ∫ x in Set.Ioi (0:ℝ), (Real.log x - (1 - Real.eulerMascheroniConstant)) ^ 2 * (x * Real.exp (-x)) := by
  rw [GammaLogMoments_proved.2]
  nlinarith [Real.pi_gt_three]

end NtruThreshold.U06Z

namespace U06X
open NtruThreshold

section Finite
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (n : ℕ) (hn : 2 ≤ n) (hpow : ∃ k : ℕ, n = 2 ^ k) (c q : ℝ) (hc : 0 < c) (hq : 0 < q)
  (F G : Fin n → Ω → ℝ) (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k))
  (hind : iIndepFun (Sum.elim F G) P)
  (hlaw : ∀ a, P.map (Sum.elim F G a) = gaussianReal 0 (Real.toNNReal (c ^ 2 * q / (2 * n))))

include hn hpow hc hq hF hG hind hlaw

/-- Part (a) of the main theorem, with the Gamma log moments proved. -/
theorem theorem_one_a_of_proved (ε : ℝ) (hε : 0 < ε) :
    (P {ω | ε ≤ |Real.log (GM n (fun k => F k ω) (fun k => G k ω) / q) -
      Real.log (c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2)|}).toReal
      ≤ (Real.pi ^ 2 / 3 - 2) / (n * ε ^ 2) ∧
    (∀ᵐ ω ∂P, GM n (fun k => F k ω) (fun k => G k ω) < q ↔
      Real.log (GM n (fun k => F k ω) (fun k => G k ω) / q) < 0) :=
  theorem_one_a P n hn hpow c q hc hq F G hF hG hind hlaw NtruThreshold.U06Z.GammaLogMoments_proved ε hε

end Finite

section Sequences
variable {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i))
  [∀ i, IsProbabilityMeasure (P i)] {n : ℕ → ℕ} {c : ℝ} {q : ℕ → ℝ}
  {F G : ∀ i, Fin (n i) → Ω i → ℝ}

/-- Part (b) of the main theorem, with the Gamma log moments proved. -/
theorem theorem_one_b_of_proved (H : KeySeqHyp P n c q F G)
    (hn : Tendsto n atTop atTop) :
    (c < cStar → Tendsto (fun i => (P i (goodSet n q F G i)).toReal) atTop (𝓝 1)) ∧
    (cStar < c → Tendsto (fun i => (P i (goodSet n q F G i)).toReal) atTop (𝓝 0)) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i => (P i (badSet n c q F G ε i)).toReal) atTop (𝓝 0) ∧
      Tendsto (fun i => (P i {ω | ε ≤
        |GM (n i) (fun k => F i k ω) (fun k => G i k ω) / q i -
          c ^ 2 * Real.exp (1 - Real.eulerMascheroniConstant) / 2|}).toReal) atTop (𝓝 0) ∧
      Tendsto (fun i => (P i {ω | ε ≤
        |pairSq (fun k => F i k ω) (fun k => G i k ω) / q i - c ^ 2|}).toReal) atTop (𝓝 0) ∧
      Tendsto (fun i => (P i {ω | ε ≤
        |Real.sqrt (pairSq (fun k => F i k ω) (fun k => G i k ω)) / Real.sqrt (q i) - c|}).toReal)
        atTop (𝓝 0) :=
  theorem_one_b P NtruThreshold.U06Z.GammaLogMoments_proved H hn

end Sequences
end U06X
