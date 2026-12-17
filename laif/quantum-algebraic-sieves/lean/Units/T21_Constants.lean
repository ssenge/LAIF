import Targets.Common

/-!
# T21: the numerical claims of the README

(C8) The gain over the classical bases of Hamiltonicity and k-path:
`4 (√2 - 1) / √(8/3) ∈ (1.0146, 1.0147)`, so `(4 (√2 - 1)) ^ n ≥ 1.0146 ^ n (8/3)^(n/2)`.
(C9) The TSP bound: if `w < 1.0578 ^ n` then `w (8/3)^(n/2) < 1.728 ^ n`.
-/

namespace Targets

lemma sqrt2_bounds : (1.41421356 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41421357 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma sqrt83_bounds : (1.63299316 : ℝ) < Real.sqrt (8 / 3) ∧ Real.sqrt (8 / 3) < 1.63299317 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem gain_factor :
    1.0146 < 4 * (Real.sqrt 2 - 1) / Real.sqrt (8 / 3) ∧
      4 * (Real.sqrt 2 - 1) / Real.sqrt (8 / 3) < 1.0147 := by
  obtain ⟨a1, a2⟩ := sqrt2_bounds
  obtain ⟨b1, b2⟩ := sqrt83_bounds
  have hb : 0 < Real.sqrt (8 / 3) := by linarith
  constructor
  · rw [lt_div_iff₀ hb]; nlinarith
  · rw [div_lt_iff₀ hb]; nlinarith

theorem gain_pow (n : ℕ) :
    (1.0146 : ℝ) ^ n * Real.sqrt (8 / 3) ^ n ≤ (4 * (Real.sqrt 2 - 1)) ^ n := by
  obtain ⟨h1, -⟩ := gain_factor
  obtain ⟨b1, b2⟩ := sqrt83_bounds
  have hb : 0 < Real.sqrt (8 / 3) := by linarith
  rw [lt_div_iff₀ hb] at h1
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h1.le n

theorem tsp_below_quantum_dp (n : ℕ) (w : ℝ) (hn : 1 ≤ n) (hw : w < (1.0578 : ℝ) ^ n) :
    w * Real.sqrt (8 / 3) ^ n < (1.728 : ℝ) ^ n := by
  obtain ⟨b1, b2⟩ := sqrt83_bounds
  have hb : 0 < Real.sqrt (8 / 3) := by linarith
  calc w * Real.sqrt (8 / 3) ^ n < (1.0578 : ℝ) ^ n * Real.sqrt (8 / 3) ^ n :=
        mul_lt_mul_of_pos_right hw (by positivity)
    _ = (1.0578 * Real.sqrt (8 / 3)) ^ n := by rw [mul_pow]
    _ ≤ (1.728 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by nlinarith) n

/-- Non-vacuity: `w = 1`, `n = 1` satisfies the hypothesis; and for `w = 1.0583 ^ n` with
`n = 1000` the conclusion fails, so the threshold `1.0578` cannot be raised to `1.0583`. -/
theorem tsp_below_quantum_dp_content :
    (1 : ℝ) < (1.0578 : ℝ) ^ 1 ∧
      ¬ ((1.0583 : ℝ) ^ 1000 * Real.sqrt (8 / 3) ^ 1000 < (1.728 : ℝ) ^ 1000) := by
  obtain ⟨b1, b2⟩ := sqrt83_bounds
  refine ⟨by norm_num, ?_⟩
  rw [← mul_pow, not_lt]
  exact pow_le_pow_left₀ (by norm_num) (by nlinarith) 1000

end Targets
