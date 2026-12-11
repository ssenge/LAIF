import Mathlib

/-!
# Scalar steps for classical chain states

* `one_sub_exp_ge`: `z / (1 + z) ≤ 1 - exp (-z)` for `z ≥ 0` (the concavity step).
* `zbar_le`: `(2r + 1)(Q log 3 + 1)/(2r) + 1 ≤ 2Q` for `r ≥ 2` and `Q ≥ 6`.
* `factorial_le_pow`: `(r + 1)! ≤ (r + 1)^r`.
* `root_const`: `2.27 (r + 1)! ≤ (2(r + 1))^r` for `r ≥ 2`.
* `final_const`: `1/8 + 2 exp(-2.27) < 1/3`.
* `rejection_sum`: if `X ≥ 2(r + 1) m^(1 - 1/r)` then `X^r / m^(r-1) ≥ 2.27 (r + 1)!`.
* `power_mean`: `(∑ z)^r / (#s)^(r-1) ≤ ∑ z^r` for `z ≥ 0` and `r ≥ 1`.
-/

namespace TTNSTest

open Real Finset

theorem one_sub_exp_ge {z : ℝ} (hz : 0 ≤ z) : z / (1 + z) ≤ 1 - exp (-z) := by
  have h1 : 1 + z ≤ exp z := by linarith [add_one_le_exp z]
  have hpos : 0 < 1 + z := by linarith
  have he : exp (-z) = 1 / exp z := by rw [exp_neg, one_div]
  rw [he, div_le_iff₀ hpos]
  have hez : 0 < exp z := exp_pos z
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  have : (1 + z) / exp z ≤ 1 := by rw [div_le_one hez]; exact h1
  linarith

/-- Content: the bound is strict at `z = 1`. -/
theorem one_sub_exp_ge_content : (1 : ℝ) / (1 + 1) < 1 - exp (-1) := by
  have h := exp_one_gt_d9
  have : exp (-1) = 1 / exp 1 := by rw [exp_neg, one_div]
  rw [this, div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 + 1)]
  have hpos : 0 < exp 1 := exp_pos 1
  rw [sub_mul, one_mul]
  have : 1 / exp 1 * (1 + 1) < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hpos]; linarith
  linarith

theorem log_three_lt : log 3 < 1.2 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have h1 := exp_one_gt_d9
  have h2 : (0.2 : ℝ) + 1 ≤ exp 0.2 := add_one_le_exp _
  have : exp (1.2 : ℝ) = exp 1 * exp 0.2 := by rw [← exp_add]; norm_num
  rw [this]
  nlinarith [exp_pos (0.2 : ℝ)]

theorem zbar_le {r Q : ℝ} (hr : 2 ≤ r) (hQ : 6 ≤ Q) :
    (2 * r + 1) * (Q * log 3 + 1) / (2 * r) + 1 ≤ 2 * Q := by
  have hl := log_three_lt
  have hl0 : 0 < log 3 := log_pos (by norm_num)
  have hr0 : 0 < 2 * r := by linarith
  rw [div_add_one hr0.ne', div_le_iff₀ hr0]
  nlinarith [mul_le_mul_of_nonneg_left hl.le (by linarith : (0 : ℝ) ≤ Q)]

/-- Content: the bound is not trivial, it fails for small `Q`. -/
theorem zbar_content : ¬ ((2 * 2 + 1) * ((1 : ℝ) * log 3 + 1) / (2 * 2) + 1 ≤ 2 * 1) := by
  have : (0 : ℝ) < log 3 := log_pos (by norm_num)
  intro h
  have : (2 * 2 + 1) * ((1 : ℝ) * log 3 + 1) / (2 * 2) ≥ 5 / 4 := by
    rw [ge_iff_le, le_div_iff₀ (by norm_num)]; nlinarith
  linarith

theorem factorial_le_pow (r : ℕ) : (r + 1).factorial ≤ (r + 1) ^ r := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ, mul_comm]
    calc (n + 1).factorial * (n + 1 + 1) ≤ (n + 1) ^ n * (n + 1 + 1) :=
          Nat.mul_le_mul_right _ ih
      _ ≤ (n + 1 + 1) ^ n * (n + 1 + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

theorem root_const {r : ℕ} (hr : 2 ≤ r) :
    (2.27 : ℝ) * (r + 1).factorial ≤ (2 * ((r : ℝ) + 1)) ^ r := by
  have h1 : ((r + 1).factorial : ℝ) ≤ ((r : ℝ) + 1) ^ r := by
    exact_mod_cast factorial_le_pow r
  have h2 : (4 : ℝ) ≤ 2 ^ r := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr
  rw [mul_pow]
  have hf : (0 : ℝ) ≤ (r + 1).factorial := by positivity
  nlinarith [mul_le_mul h2 h1 hf (by positivity : (0 : ℝ) ≤ 2 ^ r)]

theorem final_const : (1 : ℝ) / 8 + 2 * exp (-2.27) < 1 / 3 := by
  have h1 := exp_one_gt_d9
  have h2 : 1 + 0.27 + (0.27 : ℝ) ^ 2 / 2 ≤ exp 0.27 := quadratic_le_exp_of_nonneg (by norm_num)
  have he : exp (2.27 : ℝ) = exp 1 * exp 1 * exp 0.27 := by
    rw [← exp_add, ← exp_add]; norm_num
  have hpos : 0 < exp (2.27 : ℝ) := exp_pos _
  have hbig : (9.6 : ℝ) < exp 2.27 := by
    rw [he]; nlinarith [exp_pos (1 : ℝ), exp_pos (0.27 : ℝ)]
  rw [exp_neg]
  have : (exp 2.27)⁻¹ < 1 / 9.6 := by
    rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) hbig
  linarith

/-- Content: the constant 2.27 cannot be lowered to 2. -/
theorem final_const_content : ¬ ((1 : ℝ) / 8 + 2 * exp (-2) < 1 / 3) := by
  intro h
  have : exp (-2 : ℝ) = (exp 1 * exp 1)⁻¹ := by rw [← exp_add, ← exp_neg]; norm_num
  have h3 : exp (1 : ℝ) < 2.7182818286 := exp_one_lt_d9
  have hpos := exp_pos (1 : ℝ)
  rw [this] at h
  have : (1 / 7.39 : ℝ) < (exp 1 * exp 1)⁻¹ := by
    rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  linarith

theorem rejection_sum {r : ℕ} (hr : 2 ≤ r) {m X : ℝ} (hm : 1 ≤ m)
    (hX : 2 * ((r : ℝ) + 1) * m ^ (1 - 1 / (r : ℝ)) ≤ X) :
    (2.27 : ℝ) * (r + 1).factorial ≤ X ^ r / m ^ (r - 1) := by
  have hm0 : 0 < m := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hM : 0 ≤ m ^ (1 - 1 / (r : ℝ)) := rpow_nonneg hm0.le _
  have hpow : (m ^ (1 - 1 / (r : ℝ))) ^ r = m ^ (r - 1) := by
    rw [← rpow_natCast, ← rpow_mul hm0.le]
    have : (1 - 1 / (r : ℝ)) * (r : ℝ) = ((r - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; field_simp; ring
    rw [this, rpow_natCast]
  have hXr : (2 * ((r : ℝ) + 1)) ^ r * m ^ (r - 1) ≤ X ^ r := by
    rw [← hpow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hX r
  have hmr : 0 < m ^ (r - 1) := by positivity
  rw [le_div_iff₀ hmr]
  calc (2.27 : ℝ) * (r + 1).factorial * m ^ (r - 1)
      ≤ (2 * ((r : ℝ) + 1)) ^ r * m ^ (r - 1) :=
        mul_le_mul_of_nonneg_right (root_const hr) hmr.le
    _ ≤ X ^ r := hXr

/-- Content: the hypotheses of `rejection_sum` hold for `r = 2`, `m = 1`, `X = 6`. -/
theorem rejection_sum_sat : 2 * ((2 : ℕ) + 1 : ℝ) * (1 : ℝ) ^ (1 - 1 / ((2 : ℕ) : ℝ)) ≤ 6 := by
  rw [one_rpow]; norm_num

theorem power_mean {ι : Type*} (s : Finset ι) (z : ι → ℝ) (hz : ∀ i ∈ s, 0 ≤ z i) (r : ℕ)
    (hr : 1 ≤ r) : (∑ i ∈ s, z i) ^ r / (s.card : ℝ) ^ (r - 1) ≤ ∑ i ∈ s, z i ^ r := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  simpa using pow_sum_div_card_le_sum_pow hz n

end TTNSTest
