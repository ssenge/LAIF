import Mathlib

/-!
# Constants of the second single-edge bound in step (iv) of Theorem 4

Let `L ≥ (r + 1)(1 + log(12(r + 1)))` and `β = 4L`.

* `block_const`: a letter with at least `L` copies misses a block with probability at most
  `exp(1 − L/(r + 1))`, and `(r + 1) exp(1 − L/(r + 1)) ≤ 1/12`.
* `poisson_const`: `(r + 1) e^(−β) (eβ/L)^L ≤ 1/12`, the Poisson lower tail bound for `r + 1` letters.
* `distinct_const`: for `r ≥ 2` and `D ≥ e²r²`, `exp(−e²r²/4) + exp(−D) ≤ 1/6`.
* `perm_tail`: for `D ≥ e²r²`, `r^(2D)/D! ≤ exp(−D)`.

Each has a content lemma: `block_const_content` and `poisson_const_content` show that the bounds fail
for smaller `L`, `perm_tail_sat` and `distinct_const_sat` show that the hypotheses hold, and
`perm_tail_content` shows that the conclusion of `perm_tail` fails for small `D`.
-/

namespace TTNSTest

open Real

theorem block_const {r : ℕ} {L : ℝ} (hL : ((r : ℝ) + 1) * (1 + log (12 * ((r : ℝ) + 1))) ≤ L) :
    ((r : ℝ) + 1) * exp (1 - L / ((r : ℝ) + 1)) ≤ 1 / 12 := by
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have h1 : 1 + log (12 * ((r : ℝ) + 1)) ≤ L / ((r : ℝ) + 1) := by
    rw [le_div_iff₀ hr]; linarith [mul_comm ((r : ℝ) + 1) (1 + log (12 * ((r : ℝ) + 1)))]
  have h2 : exp (1 - L / ((r : ℝ) + 1)) ≤ exp (-log (12 * ((r : ℝ) + 1))) :=
    exp_le_exp.mpr (by linarith)
  rw [exp_neg, exp_log (by positivity)] at h2
  calc ((r : ℝ) + 1) * exp (1 - L / ((r : ℝ) + 1)) ≤ ((r : ℝ) + 1) * (12 * ((r : ℝ) + 1))⁻¹ := by
        gcongr
    _ = 1 / 12 := by field_simp

theorem block_const_content : ¬ (((1 : ℕ) : ℝ) + 1) * exp (1 - 2 / (((1 : ℕ) : ℝ) + 1)) ≤ 1 / 12 := by
  norm_num

theorem log_four_lt : log 4 < 2 := by
  have h : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  rw [h]; have := log_two_lt_d9; linarith

theorem poisson_const {r L : ℕ} (hL : ((r : ℝ) + 1) * (1 + log (12 * ((r : ℝ) + 1))) ≤ L) :
    ((r : ℝ) + 1) * (exp (-(4 * (L : ℝ))) * (exp 1 * (4 * (L : ℝ)) / L) ^ L) ≤ 1 / 12 := by
  have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := by have := r.cast_nonneg (α := ℝ); linarith
  have hlog0 : 0 ≤ log (12 * ((r : ℝ) + 1)) := log_nonneg (by linarith)
  have hL0 : (0 : ℝ) ≤ L := L.cast_nonneg
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hq : exp 1 * (4 * (L : ℝ)) / L = 4 * exp 1 := by field_simp
  have hpow : (4 * exp 1) ^ L = exp ((L : ℝ) * (log 4 + 1)) := by
    rw [exp_nat_mul, exp_add, exp_log (by norm_num : (0 : ℝ) < 4)]
  rw [hq, hpow, ← exp_add]
  have hl4 := log_four_lt
  have key : -(4 * (L : ℝ)) + L * (log 4 + 1) ≤ -log (12 * ((r : ℝ) + 1)) := by
    nlinarith [mul_nonneg hL0 (by linarith : (0 : ℝ) ≤ 2 - log 4),
      mul_nonneg (r.cast_nonneg (α := ℝ)) hlog0]
  have h2 := exp_le_exp.mpr key
  rw [exp_neg, exp_log (by positivity)] at h2
  have hr0 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  calc ((r : ℝ) + 1) * exp (-(4 * (L : ℝ)) + L * (log 4 + 1))
      ≤ ((r : ℝ) + 1) * (12 * ((r : ℝ) + 1))⁻¹ := by gcongr
    _ = 1 / 12 := by field_simp

theorem poisson_const_content :
    ¬ (((0 : ℕ) : ℝ) + 1) * (exp (-(4 * ((0 : ℕ) : ℝ))) *
      (exp 1 * (4 * ((0 : ℕ) : ℝ)) / ((0 : ℕ) : ℝ)) ^ (0 : ℕ)) ≤ 1 / 12 := by
  norm_num

theorem exp_neg_three_lt : exp (-3) < 1 / 12 := by
  have h := exp_one_gt_d9
  have h3 : exp (3 : ℝ) = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
  rw [exp_neg, h3, inv_lt_comm₀ (by positivity) (by norm_num)]
  have : (2.7182818283 : ℝ) ^ 3 < exp 1 ^ 3 := by gcongr
  norm_num at this ⊢; linarith

theorem distinct_const {r : ℕ} (hr : 2 ≤ r) {D : ℝ} (hD : exp 1 ^ 2 * (r : ℝ) ^ 2 ≤ D) :
    exp (-(exp 1 ^ 2 * (r : ℝ) ^ 2 / 4)) + exp (-D) ≤ 1 / 6 := by
  have he := exp_one_gt_d9
  have hr2 : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  have he2 : (7 : ℝ) ≤ exp 1 ^ 2 := by nlinarith
  have h1 : exp (-(exp 1 ^ 2 * (r : ℝ) ^ 2 / 4)) ≤ exp (-3) := exp_le_exp.mpr (by nlinarith)
  have h2 : exp (-D) ≤ exp (-3) := exp_le_exp.mpr (by nlinarith)
  have h3 := exp_neg_three_lt
  linarith

theorem distinct_const_sat : exp 1 ^ 2 * ((2 : ℕ) : ℝ) ^ 2 ≤ 30 := by
  have h := exp_one_lt_d9
  have h0 := exp_pos 1
  have h2 : exp 1 ^ 2 < 7.4 := by nlinarith
  push_cast
  linarith

theorem perm_tail {r D : ℕ} (hr : 0 < r) (hD : exp 1 ^ 2 * (r : ℝ) ^ 2 ≤ D) :
    (r : ℝ) ^ (2 * D) / D.factorial ≤ exp (-(D : ℝ)) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD
  have hf : (D : ℝ) ^ D / D.factorial ≤ exp D := pow_div_factorial_le_exp (D : ℝ) hDpos.le D
  have hsplit : (r : ℝ) ^ (2 * D) / D.factorial = ((r : ℝ) ^ 2 / D) ^ D * ((D : ℝ) ^ D / D.factorial) := by
    rw [div_pow, pow_mul]; field_simp
  have he2 : exp 1 ^ 2 = exp 2 := by rw [← exp_nat_mul]; norm_num
  have hq : (r : ℝ) ^ 2 / D ≤ exp (-2) := by
    rw [div_le_iff₀ hDpos, exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos 2), ← he2]
    linarith [mul_comm ((r : ℝ) ^ 2) (exp 1 ^ 2)]
  rw [hsplit]
  calc ((r : ℝ) ^ 2 / D) ^ D * ((D : ℝ) ^ D / D.factorial) ≤ exp (-2) ^ D * exp D := by
        gcongr
    _ = exp (-(D : ℝ)) := by rw [← exp_nat_mul, ← exp_add]; ring_nf

theorem perm_tail_sat : exp 1 ^ 2 * ((1 : ℕ) : ℝ) ^ 2 ≤ ((8 : ℕ) : ℝ) := by
  have h := exp_one_lt_d9
  have h0 := exp_pos 1
  have h2 : exp 1 ^ 2 < 7.4 := by nlinarith
  push_cast
  linarith

theorem perm_tail_content : ¬ ((2 : ℕ) : ℝ) ^ (2 * 1) / (Nat.factorial 1) ≤ exp (-((1 : ℕ) : ℝ)) := by
  have h : exp (-1 : ℝ) ≤ 1 := by rw [exp_le_one_iff]; norm_num
  norm_num
  linarith

end TTNSTest
