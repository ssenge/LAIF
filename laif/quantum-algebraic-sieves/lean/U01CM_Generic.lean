import Mathlib

/-!
Independent tests at a common error budget.
-/

namespace U01CM

/-- Two trials per repetition at each stage. The number of trials is
quadratic in the number of stages or smaller. -/
theorem stage_trials (m : ℕ) :
    (∑ _i ∈ Finset.range m, 2 * Nat.clog 2 (3 * m)) ≤ 6 * m ^ 2 := by
  have h : Nat.clog 2 (3 * m) ≤ 3 * m :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := 3 * m)).le
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  calc
    _ ≤ m * (2 * (3 * m)) := Nat.mul_le_mul_left m (Nat.mul_le_mul_left 2 h)
    _ = _ := by ring

/-- Summing m error bounds of 1/(3m) charges at most 1/3. -/
theorem aggregate_failure (m : ℕ) (hm : 0 < m) (x : ℝ)
    (hx : x ≤ 1 / (3 * m)) : (∑ _i ∈ Finset.range m, x) ≤ 1 / 3 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    _ ≤ (m : ℝ) * (1 / (3 * m)) := mul_le_mul_of_nonneg_left hx hm'.le
    _ = _ := by field_simp

end U01CM
