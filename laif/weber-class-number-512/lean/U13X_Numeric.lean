import U13X_Formula

open Real NumberField

noncomputable section
namespace Weber512

def primes512 : Finset ℕ :=
  {3583, 5119, 6143, 7681, 8191, 10753, 11777, 12289, 12799, 13313}

set_option maxHeartbeats 800000 in
lemma primes512_prime : ∀ p ∈ primes512, Nat.Prime p := by
  intro p hp
  simp only [primes512, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h <;> subst p <;> norm_num

set_option maxHeartbeats 800000 in
lemma constant_lower : 5.3721 < archConstant := by
  have h := harmonic_lower 48 (by decide)
  norm_num at h
  have h48 : log 48 = 4 * log 2 + log 3 := by
    rw [show (48 : ℝ) = 2^4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  have hl : 3.22417 < log (8 * π) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    apply lt_trans (b := 8 * 3.141592)
    · apply exp_upper_test <;> norm_num [expPoly]
    · linarith [Real.pi_gt_d6]
  unfold archConstant
  linarith only [h, h48, hl, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.pi_gt_d6]

lemma log_discr_upper {r : ℝ} (hr : r = (2 : ℝ) ^ (8 - 1 / 128 : ℝ)) :
    log r < 5.5398 := by
  rw [hr, Real.log_rpow (by norm_num)]
  linarith only [Real.log_two_lt_d9]

lemma exp512_upper : exp (8.7 ^ 2 / 16) < 113.4 := by
  apply exp_upper_test <;> norm_num [expPoly]

lemma numerator_upper : 2 * 8.7 * √π * exp (8.7 ^ 2 / 16) < 3497.4 := by
  have hs : √π < 1.77246 := (Real.sqrt_lt' (by norm_num)).mpr
    (Real.pi_lt_d6.trans (by norm_num))
  refine lt_of_le_of_lt (b := (2 : ℝ) * 8.7 * 1.77246 * 113.4) ?_ (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs.le (by norm_num)) exp512_upper.le
    (Real.exp_pos _).le (by norm_num)

lemma weight_interval (p : ℕ) (l u s v w : ℝ)
    (hp : 1 < p) (hl : 0 ≤ l) (hu : 0 ≤ u) (hs : 0 < s) (hv : 0 < v)
    (hlp : exp l < p) (hup : (p : ℝ) < exp u)
    (hsp : (p : ℝ) < s^2) (hev : exp ((u / 8.7)^2) < v)
    (hw : w < l / (s * v)) : w < powerTerm 8.7 p 0 := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hlo := (Real.lt_log_iff_exp_lt hp0).mpr hlp
  have hhi := (Real.log_lt_iff_lt_exp hp0).mpr hup
  have hsq := (Real.sqrt_lt' hs).mpr hsp
  have he : exp ((log p / 8.7)^2) ≤ v := by
    apply le_trans _ hev.le
    apply Real.exp_le_exp.mpr
    exact pow_le_pow_left₀ (div_nonneg (Real.log_pos hp').le (by norm_num))
      (div_le_div_of_nonneg_right hhi.le (by norm_num)) 2
  simp only [powerTerm, gaussian, Nat.cast_zero, zero_add, one_mul, pow_one, Real.exp_neg,
    ← div_eq_mul_inv, div_div]
  exact hw.trans_le (div_le_div₀ (Real.log_pos hp').le hlo.le (by positivity)
    (mul_le_mul hsq.le he (Real.exp_pos _).le hs.le))

set_option maxHeartbeats 1200000 in
lemma weight_3583 : 0.0564336 < powerTerm 8.7 3583 0 := by
  refine weight_interval 3583 8.183954 8.183957 59.85817 2.422713 _ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ (by norm_num)
  · apply exp_upper_test <;> norm_num [expPoly]
  · apply exp_lower_test <;> norm_num [expPoly]
  · apply exp_upper_test <;> norm_num [expPoly]

set_option maxHeartbeats 1200000 in
lemma weight_5119 : 0.0455369 < powerTerm 8.7 5119 0 := by
  refine weight_interval 5119 8.540713 8.540716 71.54719 2.621426 _ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ (by norm_num)
  · apply exp_upper_test <;> norm_num [expPoly]
  · apply exp_lower_test <;> norm_num [expPoly]
  · apply exp_upper_test <;> norm_num [expPoly]

set_option maxHeartbeats 1200000 in
lemma weight_6143 : 0.0407265 < powerTerm 8.7 6143 0 := by
  refine weight_interval 6143 8.723067 8.723070 78.37730 2.732756 _ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ (by norm_num)
  · apply exp_upper_test <;> norm_num [expPoly]
  · apply exp_lower_test <;> norm_num [expPoly]
  · apply exp_upper_test <;> norm_num [expPoly]

set_option maxHeartbeats 1200000 in
lemma weight_7681 : 0.0354560 < powerTerm 8.7 7681 0 := by
  refine weight_interval 7681 8.946504 8.946507 87.64132 2.879081 _ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ (by norm_num)
  · apply exp_upper_test <;> norm_num [expPoly]
  · apply exp_lower_test <;> norm_num [expPoly]
  · apply exp_upper_test <;> norm_num [expPoly]

set_option maxHeartbeats 1200000 in
lemma weight_8191 : 0.0340578 < powerTerm 8.7 8191 0 := by
  refine weight_interval 8191 9.010790 9.010793 90.50415 2.923329 _ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ (by norm_num)
  · apply exp_upper_test <;> norm_num [expPoly]
  · apply exp_lower_test <;> norm_num [expPoly]
  · apply exp_upper_test <;> norm_num [expPoly]

set_option maxHeartbeats 1200000 in
lemma weight_10753 : 0.0286732 < powerTerm 8.7 10753 0 := by
  refine weight_interval 10753 9.282939 9.282942 103.69668 3.122080 _ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ (by norm_num)
  · apply exp_upper_test <;> norm_num [expPoly]
  · apply exp_lower_test <;> norm_num [expPoly]
  · apply exp_upper_test <;> norm_num [expPoly]

set_option maxHeartbeats 1200000 in
lemma weight_11777 : 0.0270533 < powerTerm 8.7 11777 0 := by
  refine weight_interval 11777 9.373902 9.373905 108.52189 3.192872 _ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ (by norm_num)
  · apply exp_upper_test <;> norm_num [expPoly]
  · apply exp_lower_test <;> norm_num [expPoly]
  · apply exp_upper_test <;> norm_num [expPoly]

set_option maxHeartbeats 1200000 in
lemma weight_12289 : 0.0263244 < powerTerm 8.7 12289 0 := by
  refine weight_interval 12289 9.416458 9.416461 110.85577 3.226783 _ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ (by norm_num)
  · apply exp_upper_test <;> norm_num [expPoly]
  · apply exp_lower_test <;> norm_num [expPoly]
  · apply exp_upper_test <;> norm_num [expPoly]

set_option maxHeartbeats 1200000 in
lemma weight_12799 : 0.0256447 < powerTerm 8.7 12799 0 := by
  refine weight_interval 12799 9.457121 9.457124 113.13267 3.259667 _ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ (by norm_num)
  · apply exp_upper_test <;> norm_num [expPoly]
  · apply exp_lower_test <;> norm_num [expPoly]
  · apply exp_upper_test <;> norm_num [expPoly]

set_option maxHeartbeats 1200000 in
lemma weight_13313 : 0.0250017 < powerTerm 8.7 13313 0 := by
  refine weight_interval 13313 9.496495 9.496498 115.38198 3.291966 _ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) ?_ (by norm_num)
  · apply exp_upper_test <;> norm_num [expPoly]
  · apply exp_lower_test <;> norm_num [expPoly]
  · apply exp_upper_test <;> norm_num [expPoly]

lemma first_powers_lower : 0.6898 < 2 * ∑ p ∈ primes512, powerTerm 8.7 p 0 := by
  simp (disch := decide) only [primes512, Finset.sum_insert, Finset.sum_singleton]
  linarith only [weight_3583, weight_5119, weight_6143, weight_7681, weight_8191,
    weight_10753, weight_11777, weight_12289, weight_12799, weight_13313]

lemma primes_lower : 0.6898 < 2 * ∑ p ∈ primes512, primeWeight 8.7 p := by
  exact first_powers_lower.trans_le (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun p hp => first_power_le 8.7 (primes512_prime p hp).one_lt)
    (by norm_num))

end Weber512
