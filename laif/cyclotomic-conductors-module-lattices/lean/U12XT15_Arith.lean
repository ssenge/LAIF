import Mathlib
import CycD
/-! # Numerical inequalities of the prime-conductor changes

Real-number facts used when the bound `c_F ≤ √2` is replaced by `c_F² ≤ p/N_F`: the additive constant of the
tensor-power bound, the threshold of the rank-one branch, the lower bound of the descended form, the choice
of `η_U`, the slope bound of Lemma 4(d), the determinant of `O_F^r` and the constant of Lemma 8. -/
open CycD Real

namespace U12XT15

/-- Change 5: with `J = ⌈log₂ N_F⌉`, `2^J ≥ N_F` and `(N_F + 3)/2^J ≤ 4`. -/
lemma two_pow_clog_ge (N : ℕ) (hN : 1 ≤ N) : (N : ℝ) ≤ 2 ^ (Nat.clog 2 N) := by
  exact_mod_cast Nat.le_pow_clog (by norm_num) N

lemma add_three_div_le_four (N : ℕ) (hN : 1 ≤ N) : ((N : ℝ) + 3) / 2 ^ (Nat.clog 2 N) ≤ 4 := by
  have h2 := two_pow_clog_ge N hN
  have hpos : (0 : ℝ) < 2 ^ (Nat.clog 2 N) := by positivity
  rw [div_le_iff₀ hpos]
  rcases Nat.eq_or_lt_of_le hN with h | h
  · subst h
    have : Nat.clog 2 1 = 0 := by simp
    rw [this]; norm_num
  · have : (2 : ℝ) ≤ N := by exact_mod_cast h
    nlinarith

/-- Change 5: `2^{-J}((N_F + 3) log 2 + log p) ≤ 2.8 + log p` for `p ≥ 1`. -/
theorem change5_constant (N p : ℕ) (hN : 1 ≤ N) (hp : 1 ≤ p) :
    ((N : ℝ) + 3) * Real.log 2 / 2 ^ (Nat.clog 2 N) + Real.log p / 2 ^ (Nat.clog 2 N)
      ≤ 2.8 + Real.log p := by
  have hpos : (1 : ℝ) ≤ 2 ^ (Nat.clog 2 N) := one_le_pow₀ (by norm_num)
  have h1 := add_three_div_le_four N hN
  have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  have e1 : ((N : ℝ) + 3) * Real.log 2 / 2 ^ (Nat.clog 2 N) = (((N : ℝ) + 3) / 2 ^ (Nat.clog 2 N)) * Real.log 2 := by
    ring
  have e2 : Real.log p / 2 ^ (Nat.clog 2 N) ≤ Real.log p := div_le_self hlp hpos
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_right h1 hl2'.le]

/-- Change 3: the threshold exceeds the hypothesis of Lemma 6(c). If `e^{2κ''} ≥ 8 p r'^2 e^{2κ}` with
`p, r' ≥ 1`, then `κ'' > κ + ½ log p + log r' + 1`. -/
theorem change3_threshold (κ κ'' : ℝ) (p r : ℕ) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (h : 8 * (p : ℝ) * (r : ℝ) ^ 2 * Real.exp (2 * κ) ≤ Real.exp (2 * κ'')) :
    κ + Real.log p / 2 + Real.log r + 1 < κ'' := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hl
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  push_cast at hl
  rw [h8] at hl
  linarith

/-- Change 3: the least power of two `≥ x` is `< 2x`, so `e^{2κ''} < 16 p r'^2 e^{2κ}`. -/
lemma least_pow_two_lt (x : ℝ) (hx : 1 ≤ x) (m : ℕ) (hm : x ≤ 2 ^ m) (hmin : ∀ j < m, (2 : ℝ) ^ j < x) :
    (2 : ℝ) ^ m < 2 * x := by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simp at hm ⊢; linarith
  · have := hmin (m - 1) (by omega)
    have e : (2 : ℝ) ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]; linarith

/-- Change 9, lower bound: `p² · 3a/(20 r'²) > 3p/10 ≥ 1/3` when `a > 2 r'^2/p`, `p ≥ 5`, `r' ≥ 1`. -/
theorem change9_lower (p r : ℕ) (a : ℝ) (hp : 5 ≤ p) (hr : 1 ≤ r) (ha : 2 * (r : ℝ) ^ 2 / p < a) :
    (1 : ℝ) / 3 < (p : ℝ) ^ 2 * (3 * a / (20 * (r : ℝ) ^ 2)) := by
  have hp0 : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have h1 : 2 * (r : ℝ) ^ 2 < a * p := by
    rw [div_lt_iff₀ (by linarith)] at ha; exact ha
  have h2 : (p : ℝ) ^ 2 * (3 * a / (20 * (r : ℝ) ^ 2)) = 3 * p * (a * p) / (20 * (r : ℝ) ^ 2) := by
    field_simp
  rw [h2, lt_div_iff₀ (by positivity)]
  nlinarith

/-- Change 10: `η_U = 1/(3N) < ½ log p / N` for `p ≥ 5`, `N ≥ 1`. -/
theorem change10_eta (p N : ℕ) (hp : 5 ≤ p) (hN : 1 ≤ N) :
    1 / (3 * (N : ℝ)) < (Real.log p / 2) / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h5 : Real.log 4 ≤ Real.log p := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ p))
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  rw [div_lt_div_iff₀ (by positivity) hN0]
  nlinarith

/-- Lemma 4(d), second inequality: `-log c_F² + ½ log c_{F'}² ≥ -log p` for `N' ≤ N`, `p ≥ 1`
(`c_F² = cF2 p N`). -/
theorem lemma4d_slope (p N N' : ℕ) (hp : 1 ≤ p) (hN' : 1 ≤ N') (hle : N' ≤ N) :
    -Real.log p ≤ -Real.log (cF2 p N) + Real.log (cF2 p N') / 2 := by
  have hN : 1 ≤ N := hN'.trans hle
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN'0 : (0 : ℝ) < N' := by exact_mod_cast hN'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : cF2 p N ≤ p / N := cF2_le p N hp hN
  have h1' : 0 < cF2 p N := by unfold cF2; positivity
  have h2 : (1 : ℝ) / N' ≤ cF2 p N' := by
    unfold cF2
    apply div_le_div_of_nonneg_right _ hN'0.le
    apply Real.one_le_rpow (by exact_mod_cast hp)
    have : (1 : ℝ) ≤ N' := by exact_mod_cast hN'
    have : 1 / (N' : ℝ) ≤ 1 := by rw [div_le_one hN'0]; exact this
    linarith
  have l1 := Real.log_le_log h1' h1
  rw [Real.log_div hp0.ne' hN0.ne'] at l1
  have l2 := Real.log_le_log (by positivity) h2
  rw [one_div, Real.log_inv] at l2
  have l3 : Real.log N' ≤ Real.log N := Real.log_le_log hN'0 (by exact_mod_cast hle)
  have l4 : 0 ≤ Real.log N' := Real.log_nonneg (by exact_mod_cast hN')
  linarith

/-- Change 4: the Gram determinant of the periods for `(1/N) Tr` is `p^{N-1}/N^N`; its `N`-th root is `c_F²`. -/
theorem change4_nd (p N : ℕ) (hp : 1 ≤ p) (hN : 1 ≤ N) :
    ((p : ℝ) ^ (N - 1) / (N : ℝ) ^ N) ^ (1 / (N : ℝ)) = cF2 p N := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold cF2
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast (N : ℝ) N,
    ← Real.rpow_mul hp0.le, ← Real.rpow_mul hN0.le]
  congr 1
  · congr 1
    push_cast [Nat.cast_sub hN]
    field_simp
  · rw [mul_one_div_cancel hN0.ne', Real.rpow_one]

/-- Lemma 8, constant: `8/π < 1.6²`, i.e. `2√2/√π < 1.6`. -/
theorem lemma8_const : (8 : ℝ) / Real.pi < 1.6 ^ 2 := by
  have := Real.pi_gt_d2
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- Lemma 8: `0.64 (N/2 + 1) ≤ N` for `N ≥ 1`. -/
theorem lemma8_ineq (N : ℕ) (hN : 1 ≤ N) : (0.64 : ℝ) * ((N : ℝ) / 2 + 1) ≤ N := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

end U12XT15
