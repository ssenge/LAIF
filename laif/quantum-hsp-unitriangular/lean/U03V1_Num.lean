import Mathlib
import U03W2_Num

/-!
# The window for `N = 6` with one iterate

With `a = sin θ ^ 2`, the mass after one iterate is `sin (3 θ) ^ 2 = a (3 - 4 a) ^ 2`. This is increasing
for `a < 1/4`, so on `[9/60, 1/6]` it is at least its value `108/125` at `a = 9/60`.
-/

namespace U03V1
open U03W2

/-- On the window for `N = 6`, one iterate gives mass at least `43/50`. -/
theorem window_six : ∀ a : ℝ, 9 / (10 * 6) ≤ a → a ≤ 1 / 6 →
    43 / 50 ≤ Real.sin ((2 * 1 + 1) * Real.arcsin (Real.sqrt a)) ^ 2 := by
  intro a h1 h2
  have h := (sin_sq_forms a (by linarith) (by linarith)).2.1
  have e : (2 * (1 : ℝ) + 1) = 3 := by norm_num
  rw [e, h]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) (sub_nonneg.2 h2), sq_nonneg (a - 3 / 20), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (a - 3 / 20))]

/-- The value at `a = 3/20` is `108/125`. -/
theorem value_six : (3 / 20 : ℝ) * (3 - 4 * (3 / 20)) ^ 2 = 108 / 125 := by norm_num

/-- `9/10` fails for `N = 6`, `m = 1` at `a = 3/20`. -/
theorem not_nine_tenths_six :
    ¬ (9 / 10 : ℝ) ≤ Real.sin ((2 * 1 + 1) * Real.arcsin (Real.sqrt (3 / 20))) ^ 2 := by
  have h := (sin_sq_forms (3 / 20) (by norm_num) (by norm_num)).2.1
  have e : (2 * (1 : ℝ) + 1) = 3 := by norm_num
  rw [e, h]; norm_num

/-- Below the window (`a = 1/12`) the bound `43/50` fails for one iterate. -/
theorem outside_window_six :
    Real.sin ((2 * 1 + 1) * Real.arcsin (Real.sqrt (1 / 12))) ^ 2 < 43 / 50 := by
  have h := (sin_sq_forms (1 / 12) (by norm_num) (by norm_num)).2.1
  have e : (2 * (1 : ℝ) + 1) = 3 := by norm_num
  rw [e, h]; norm_num

/-- Chain of the three stage probabilities at `p = 7`. -/
theorem chain_two_thirds : (9 / 10 : ℝ) * (43 / 50) * (9 / 10) ≥ 2 / 3 := by norm_num

/-- Chain of the three stage probabilities for the other primes. -/
theorem chain_two_thirds_nine : (9 / 10 : ℝ) * (9 / 10) * (9 / 10) ≥ 2 / 3 := by norm_num

/-- For `N = 7` the value at `a = 9/70` is below `43/50`, so `N = 7` is not covered by one iterate. -/
theorem seven_fails_one :
    Real.sin ((2 * 1 + 1) * Real.arcsin (Real.sqrt (9 / 70))) ^ 2 < 43 / 50 := by
  have h := (sin_sq_forms (9 / 70) (by norm_num) (by norm_num)).2.1
  have e : (2 * (1 : ℝ) + 1) = 3 := by norm_num
  rw [e, h]; norm_num

end U03V1
