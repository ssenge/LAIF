import Mathlib

/-!
# Tangent bounds for the entropy exponent

For a natural number `n` and a real `y > 0` we have
`exp (n - y) * y ^ n ≤ n ^ n ≤ y ^ n * exp (n * (n / y - 1))`.
-/

open Real

namespace T18

lemma pow_le_exp_mul (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : t ^ n ≤ exp (n * (t - 1)) := by
  have h : t ≤ exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
  calc t ^ n ≤ (exp (t - 1)) ^ n := pow_le_pow_left₀ ht h n
    _ = exp (n * (t - 1)) := by rw [← Real.exp_nat_mul]

/-- Upper tangent bound: `n^n ≤ y^n exp (n (n/y - 1))`. -/
lemma nat_pow_le (n : ℕ) (y : ℝ) (hy : 0 < y) :
    (n : ℝ) ^ n ≤ y ^ n * exp (n * (n / y - 1)) := by
  have h := pow_le_exp_mul ((n : ℝ) / y) (by positivity) n
  have e : (n : ℝ) ^ n = y ^ n * ((n : ℝ) / y) ^ n := by
    rw [div_pow]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Lower tangent bound: `exp (n - y) y^n ≤ n^n`. -/
lemma le_nat_pow (n : ℕ) (y : ℝ) (hy : 0 < y) :
    exp (n - y) * y ^ n ≤ (n : ℝ) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.exp_le_one_iff]; linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := n / y with ht
  have htpos : 0 < t := by positivity
  have h1 : exp (1 - t⁻¹) ≤ t := by
    rw [← Real.le_log_iff_exp_le htpos]
    exact Real.one_sub_inv_le_log_of_pos htpos
  have h2 : exp (1 - t⁻¹) ^ n ≤ t ^ n := pow_le_pow_left₀ (exp_pos _).le h1 n
  have h3 : exp (1 - t⁻¹) ^ n = exp (n - y) := by
    rw [← Real.exp_nat_mul]; congr 1
    rw [ht]; field_simp
  have e : (n : ℝ) ^ n = y ^ n * t ^ n := by
    rw [ht, div_pow]; field_simp
  rw [e, ← h3, mul_comm]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

end T18
