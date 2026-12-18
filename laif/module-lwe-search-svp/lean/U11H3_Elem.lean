import Mathlib

/-!
# Elementary inequalities for the density ratio

For `0 ≤ x ≤ 1/3` one has `ln((1+x)/(1-x)) ≤ 3x`. The factor `1/3` cannot be
dropped: `x = 99/100` gives `ln 199 > 3`, while `3x = 2.97`.
-/

open Real

namespace U11H3

/-- `ln (1 + x) ≤ x`. -/
lemma log_one_add_le {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
  linarith

/-- `-ln (1 - x) ≤ x / (1 - x)` for `x < 1`. -/
lemma neg_log_one_sub_le {x : ℝ} (hx : x < 1) : -Real.log (1 - x) ≤ x / (1 - x) := by
  have h1 : 0 < 1 - x := by linarith
  have := Real.log_le_sub_one_of_pos (show 0 < (1 - x)⁻¹ by positivity)
  rw [Real.log_inv] at this
  have e : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp; ring
  linarith

/-- For `0 ≤ x ≤ 1/3`, `ln ((1+x)/(1-x)) ≤ 3 x`. -/
theorem log_ratio_le_three {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) :
    Real.log ((1 + x) / (1 - x)) ≤ 3 * x := by
  have hp : 0 < 1 - x := by linarith
  rw [Real.log_div (by linarith) hp.ne']
  have a := log_one_add_le (x := x) (by linarith)
  have b := neg_log_one_sub_le (x := x) (by linarith)
  have c : x / (1 - x) ≤ 3 / 2 * x := by
    rw [div_le_iff₀ hp]; nlinarith
  linarith

/-- The `3 m ε'` bound for `m` samples. -/
theorem m_log_ratio_le {m : ℕ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) :
    (m : ℝ) * Real.log ((1 + x) / (1 - x)) ≤ 3 * m * x := by
  have := log_ratio_le_three h0 h1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- Failure beyond `1/3`: for `x = 99/100`, `ln((1+x)/(1-x)) = ln 199 > 3 > 3x = 2.97`. -/
theorem log_ratio_fails : 3 * (99 / 100 : ℝ) < Real.log ((1 + 99 / 100) / (1 - 99 / 100)) := by
  have e : ((1 + 99 / 100) / (1 - 99 / 100) : ℝ) = 199 := by norm_num
  rw [e]
  have h : Real.exp 3 < 199 := by
    have := Real.exp_one_lt_d9
    have e3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e3]
    have h0 := Real.exp_pos 1
    calc Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ < 199 := by norm_num
  have := (Real.lt_log_iff_exp_lt (by norm_num)).2 h
  linarith

end U11H3
