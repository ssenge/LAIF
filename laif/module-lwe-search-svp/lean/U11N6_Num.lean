import U11N6_Main

/-!
# Numerical facts on the tail function

`B(1) < 0.18`, hence `B(1)^n ≤ 0.18^n`, and the budget forms of the tail bucket.
-/

open MeasureTheory Real

namespace U11N6

lemma Bf_one : Bf 1 = √(2 * π * Real.exp 1) * Real.exp (-π) := by
  simp [Bf]

lemma exp_pi_gt : (23 : ℝ) < Real.exp π := by
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he3 : (20.08 : ℝ) < Real.exp 3 := by
    rw [h3]
    have : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr
    linarith [show (20.08 : ℝ) < 2.7182818283 ^ 3 by norm_num]
  have hπ : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ π - 3 by linarith)
  have hexp : Real.exp π = Real.exp 3 * Real.exp (π - 3) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]
  have h1 : (1.1516 : ℝ) < 1 + (π - 3) + (π - 3) ^ 2 / 2 := by nlinarith
  have : (1.1516 : ℝ) < Real.exp (π - 3) := lt_of_lt_of_le h1 hq
  nlinarith

lemma sqrt_two_pi_e_le : √(2 * π * Real.exp 1) ≤ 4.14 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have h1 : π < 3.1416 := Real.pi_lt_d4
  have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h3 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith [Real.pi_pos]

/-- `B(1) < 0.18`. -/
theorem Bf_one_lt : Bf 1 < 0.18 := by
  rw [Bf_one]
  have hs := sqrt_two_pi_e_le
  have hexp : Real.exp (-π) < 1 / 23 := by
    rw [Real.exp_neg]
    have := exp_pi_gt
    rw [inv_eq_one_div]
    apply one_div_lt_one_div_of_lt (by norm_num) this
  have h0 : 0 ≤ √(2 * π * Real.exp 1) := Real.sqrt_nonneg _
  have h4 : 0 < Real.exp (-π) := Real.exp_pos _
  nlinarith

/-- For `n ≥ 16` and `t = 1`: `B(1)^n ≤ 0.18^n`. -/
theorem bucket_numeric (n : ℕ) (_hn : 16 ≤ n) : Bf 1 ^ n ≤ (0.18 : ℝ) ^ n :=
  pow_le_pow_left₀ (Bf_nonneg zero_le_one) Bf_one_lt.le n

/-- The budget form needed downstream: if `B(t) ≤ 2^{-3}` and there are at most `2^n`
draws, the total tail budget is at most `2^{-2n}`. -/
theorem bucket_budget {t : ℝ} (ht : 0 ≤ t) (hB : Bf t ≤ 1 / 8) (n : ℕ) (draws : ℕ)
    (hd : draws ≤ 2 ^ n) : (draws : ℝ) * Bf t ^ n ≤ ((2 : ℝ) ^ (2 * n))⁻¹ := by
  have h1 : Bf t ^ n ≤ (1 / 8 : ℝ) ^ n := pow_le_pow_left₀ (Bf_nonneg ht) hB n
  have h2 : (draws : ℝ) ≤ 2 ^ n := by exact_mod_cast hd
  calc (draws : ℝ) * Bf t ^ n ≤ 2 ^ n * (1 / 8 : ℝ) ^ n :=
        mul_le_mul h2 h1 (pow_nonneg (Bf_nonneg ht) n) (by positivity)
    _ = ((2 : ℝ) ^ (2 * n))⁻¹ := by
        rw [← mul_pow, pow_mul]; norm_num
        simp [one_div]

/-- The budget form with an exponential threshold: if `B(t) ≤ e^{-3}`, there are at most `b`
draws and `n ≥ ln (10 b / ε) / 3`, then the total tail budget is at most `ε / 10`. -/
theorem bucket_budget_exp {t : ℝ} (ht : 0 ≤ t) (hB : Bf t ≤ Real.exp (-3)) {b ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (n : ℕ) (hn : Real.log (10 * b / ε) ≤ 3 * n)
    (draws : ℕ) (hd : (draws : ℝ) ≤ b) : (draws : ℝ) * Bf t ^ n ≤ ε / 10 := by
  have h1 : Bf t ^ n ≤ Real.exp (-3) ^ n := pow_le_pow_left₀ (Bf_nonneg ht) hB n
  have h2 : Real.exp (-3) ^ n = Real.exp (-(3 * n)) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h3 : 10 * b / ε ≤ Real.exp (3 * n) := by
    have := Real.exp_le_exp.mpr hn
    rwa [Real.exp_log (by positivity)] at this
  have h4 : b * Real.exp (-(3 * n)) ≤ ε / 10 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hε] at h3
    linarith
  calc (draws : ℝ) * Bf t ^ n ≤ b * Real.exp (-(3 * n)) := by
        rw [← h2]
        exact mul_le_mul hd h1 (pow_nonneg (Bf_nonneg ht) n) hb.le
    _ ≤ ε / 10 := h4

/-- `B(2) ≤ 2^{-3}`, so `t = 2` meets the threshold of the budget form. -/
theorem Bf_two_le : Bf 2 ≤ 1 / 8 := by
  unfold Bf
  have h1 : √(2 * π * Real.exp 1) ≤ 4.14 := sqrt_two_pi_e_le
  have h2 : Real.exp (-π * 2 ^ 2) ≤ 1 / 100 := by
    have : (100 : ℝ) ≤ Real.exp (π * 2 ^ 2) := by
      have := exp_pi_gt
      have h5 : Real.exp (π * 2 ^ 2) = Real.exp π ^ 4 := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [h5]
      have h7 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 23) this.le 4
      norm_num at h7
      linarith
    have h6 : -π * 2 ^ 2 = -(π * 2 ^ 2) := by ring
    rw [h6, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by simpa using this)
  have h0 : 0 ≤ √(2 * π * Real.exp 1) := Real.sqrt_nonneg _
  have h3 : 0 < Real.exp (-π * 2 ^ 2) := Real.exp_pos _
  nlinarith

end U11N6
