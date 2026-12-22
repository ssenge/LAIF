import DictMatch.Spec

/-!
# The bound of [2, Theorem 2] on the windows is `O(√(N (1 + log d)))`

`identBound_le`: for `d` patterns and `w ≤ N/3` shifts (when `d < w`), the bound of the oracle identification on the
`d w` windows of `N` bits is at most `3 √(N (1 + log₂ d))`.
-/

namespace DictMatch

open Real

private theorem exp_bound (t : ℝ) (ht : 0 ≤ t) : t ≤ 6 * (2 : ℝ) ^ (3 * t / 8) := by
  have h2 : (2 : ℝ) ^ (3 * t / 8) = Real.exp (3 * t / 8 * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  have h3 := Real.add_one_le_exp (3 * t / 8 * Real.log 2)
  have hl : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  rw [h2]
  nlinarith [mul_nonneg ht (sub_nonneg.2 hl.le)]

/-- The bound of [2] on `d w` windows of `N` bits is `O(√(N (1 + log d)))`. -/
theorem identBound_le (N d w : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) (hw : 1 ≤ w) (h3 : d < w → 3 * w ≤ N) :
    identBound N (min (d * w) (2 ^ N)) ≤ 3 * Real.sqrt (N * (1 + Real.logb 2 d)) := by
  have hℓ : (1 : ℝ) ≤ 1 + Real.logb 2 d :=
    by have : 0 ≤ Real.logb 2 (d : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hd)
       linarith
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : Real.sqrt N ≤ Real.sqrt (N * (1 + Real.logb 2 d)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hpos : 0 ≤ Real.sqrt (N * (1 + Real.logb 2 d)) := Real.sqrt_nonneg _
  unfold identBound
  split_ifs with h
  · calc Real.sqrt (min (d * w) (2 ^ N) : ℕ) ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast h)
      _ ≤ _ := by linarith
  · push_neg at h
    set dd : ℕ := min (d * w) (2 ^ N) with hdd
    have hdd1 : (N : ℝ) < dd := by exact_mod_cast h
    have hdd2 : (dd : ℝ) ≤ 2 ^ N := by
      have : dd ≤ 2 ^ N := min_le_right _ _
      exact_mod_cast this
    have hdd3 : (dd : ℝ) ≤ d * w := by
      have : dd ≤ d * w := min_le_left _ _
      exact_mod_cast this
    have hddpos : (0 : ℝ) < dd := by linarith
    set t := Real.logb 2 (dd : ℝ) with ht
    have htpos : 0 < t := Real.logb_pos (by norm_num) (by linarith)
    have htN : t ≤ N := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hddpos hdd2
      rw [Real.logb_pow] at this
      simpa using this
    have hNt : 1 ≤ (N : ℝ) / t := by rw [le_div_iff₀ htpos]; linarith
    have hden : 1 ≤ Real.logb 2 ((N : ℝ) / t) + 1 := by
      have := Real.logb_nonneg (b := 2) (by norm_num) hNt
      linarith
    have hdw : (0 : ℝ) < d * w := by positivity
    have htle : t ≤ Real.logb 2 d + Real.logb 2 w := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hddpos hdd3
      rwa [Real.logb_mul (by positivity) (by positivity)] at this
    by_cases hwd : w ≤ d
    · have hlw : Real.logb 2 (w : ℝ) ≤ Real.logb 2 d :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hw) (by exact_mod_cast hwd)
      have hld : 0 ≤ Real.logb 2 (d : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hd)
      have h1 : N * t / (Real.logb 2 ((N : ℝ) / t) + 1) ≤ N * (2 * (1 + Real.logb 2 d)) := by
        calc N * t / (Real.logb 2 ((N : ℝ) / t) + 1) ≤ N * t := div_le_self (by positivity) hden
          _ ≤ _ := by nlinarith
      calc Real.sqrt (N * t / (Real.logb 2 ((N : ℝ) / t) + 1))
          ≤ Real.sqrt (N * (2 * (1 + Real.logb 2 d))) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 2 * Real.sqrt (N * (1 + Real.logb 2 d)) := by
            rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
        _ ≤ 3 * Real.sqrt (N * (1 + Real.logb 2 d)) := by
            have : Real.sqrt 2 ≤ 3 := by
              rw [Real.sqrt_le_left (by norm_num)]; norm_num
            nlinarith
    · push_neg at hwd
      have hN3 : 3 * (w : ℝ) ≤ N := by exact_mod_cast h3 hwd
      have hdlt : (d : ℝ) < w := by exact_mod_cast hwd
      have hlw : Real.logb 2 (d : ℝ) ≤ Real.logb 2 w :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hd) hdlt.le
      have hw2 : (2 : ℝ) ^ (t / 2) ≤ w := by
        have htw : t / 2 ≤ Real.logb 2 w := by linarith
        calc (2 : ℝ) ^ (t / 2) ≤ (2 : ℝ) ^ (Real.logb 2 w) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) htw
          _ = w := Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hw)
      -- N / t ≥ 2^(t/8 - 1)
      have hkey : (2 : ℝ) ^ (t / 8 - 1) ≤ N / t := by
        rw [le_div_iff₀ htpos]
        have e1 : (2 : ℝ) ^ (t / 8 - 1) * 2 ^ (3 * t / 8) = 2 ^ (t / 2 - 1) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        have e2 : (2 : ℝ) ^ (t / 2 - 1) = 2 ^ (t / 2) / 2 := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_one]
        have hb := exp_bound t htpos.le
        have h8 : (0 : ℝ) < 2 ^ (3 * t / 8) := by positivity
        have : (2 : ℝ) ^ (t / 8 - 1) * t ≤ (2 : ℝ) ^ (t / 8 - 1) * (6 * 2 ^ (3 * t / 8)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        have h9 : (2 : ℝ) ^ (t / 8 - 1) * (6 * 2 ^ (3 * t / 8)) = 6 * (2 ^ (t / 2) / 2) := by
          rw [← e2, ← e1]; ring
        have : (2 : ℝ) ^ (t / 2) / 2 * 6 ≤ N := by
          have := hw2; linarith
        nlinarith
      have hlog : t / 8 - 1 ≤ Real.logb 2 ((N : ℝ) / t) := by
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hkey
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
      have h1 : N * t / (Real.logb 2 ((N : ℝ) / t) + 1) ≤ N * 8 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      calc Real.sqrt (N * t / (Real.logb 2 ((N : ℝ) / t) + 1)) ≤ Real.sqrt (N * 8) := Real.sqrt_le_sqrt h1
        _ ≤ Real.sqrt (9 * (N * (1 + Real.logb 2 d))) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 3 * Real.sqrt (N * (1 + Real.logb 2 d)) := by
            rw [Real.sqrt_mul (by norm_num)]
            congr 1
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end DictMatch
