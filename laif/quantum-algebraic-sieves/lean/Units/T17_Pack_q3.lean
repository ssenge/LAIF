import Targets.Common
import Units.T17Large
import Units.T17Lower
import Units.T17Content

/-!
# T17: set packing of 3-sets, exponent of the amplified search

For every `p ≥ 1` there are `p0 + p1 + p2 = p` with `L = 3 p0 + 2 p1 + 1 p2` labels and
`packP 3 p p0 p1 p2 > 0` such that `4 ^ L / packP ≤ (p + 1)^4 (2.804^2)^p`.
The proof bounds the multinomial from below by `(p+1)^(-2)` times the exponential of the entropy
(type classes), the binomial from above by a single term of the binomial theorem, rounds the
optimal shares to integers, and compares with the relative entropy of the rounded shares.
-/

namespace Targets

theorem pack_exponent_q3 (p : ℕ) (hp : 1 ≤ p) :
    ∃ p0 p1 p2 : ℕ, p0 + p1 + p2 = p ∧ 0 < packP 3 p p0 p1 p2 ∧
      (4 : ℝ) ^ (3 * p0 + 2 * p1 + 1 * p2) / packP 3 p p0 p1 p2
        ≤ ((p : ℝ) + 1) ^ 4 * ((2.804 : ℝ) ^ 2) ^ p := by
  by_cases h : 10 ≤ p
  · obtain ⟨p0, p1, p2, hs, hpos, hle⟩ := T17q3.large p h
    exact ⟨p0, p1, p2, hs, hpos, by simpa using hle⟩
  · have hp9 : p ≤ 9 := by omega
    interval_cases p
    · refine ⟨0, 0, 1, by norm_num, ?_, ?_⟩ <;>
        norm_num [packP, Nat.choose_eq_factorial_div_factorial, Nat.factorial]
    · refine ⟨0, 0, 2, by norm_num, ?_, ?_⟩ <;>
        norm_num [packP, Nat.choose_eq_factorial_div_factorial, Nat.factorial]
    · refine ⟨0, 0, 3, by norm_num, ?_, ?_⟩ <;>
        norm_num [packP, Nat.choose_eq_factorial_div_factorial, Nat.factorial]
    · refine ⟨0, 0, 4, by norm_num, ?_, ?_⟩ <;>
        norm_num [packP, Nat.choose_eq_factorial_div_factorial, Nat.factorial]
    · refine ⟨0, 0, 5, by norm_num, ?_, ?_⟩ <;>
        norm_num [packP, Nat.choose_eq_factorial_div_factorial, Nat.factorial]
    · refine ⟨0, 0, 6, by norm_num, ?_, ?_⟩ <;>
        norm_num [packP, Nat.choose_eq_factorial_div_factorial, Nat.factorial]
    · refine ⟨0, 0, 7, by norm_num, ?_, ?_⟩ <;>
        norm_num [packP, Nat.choose_eq_factorial_div_factorial, Nat.factorial]
    · refine ⟨0, 1, 7, by norm_num, ?_, ?_⟩ <;>
        norm_num [packP, Nat.choose_eq_factorial_div_factorial, Nat.factorial]
    · refine ⟨0, 1, 8, by norm_num, ?_, ?_⟩ <;>
        norm_num [packP, Nat.choose_eq_factorial_div_factorial, Nat.factorial]

/-- Non-vacuity: `p = 200` is covered by the statement, and with the base `2.5` instead of `2.804`
no split of `p = 200` works (the base `2.804` cannot be lowered by more than a few percent). -/
theorem pack_exponent_q3_content :
    ¬ ∃ p0 p1 p2 : ℕ, p0 + p1 + p2 = 200 ∧
      (4 : ℝ) ^ (3 * p0 + 2 * p1 + 1 * p2) / packP 3 200 p0 p1 p2
        ≤ (((200 : ℕ) : ℝ) + 1) ^ 4 * ((2.5 : ℝ) ^ 2) ^ 200 := by
  rintro ⟨p0, p1, p2, hs, h⟩
  by_cases hk : 0 < p1 + 2 * p2
  · have h1 := T17q3.lower_200 p0 p1 p2 hs hk
    rw [one_mul] at h
    have h2 := h1.trans h
    norm_num at h2
  · have hp1 : p1 = 0 := by omega
    have hp2 : p2 = 0 := by omega
    have hp0 : p0 = 200 := by omega
    subst hp1 hp2 hp0
    norm_num [packP] at h
    have h4 : (4 : ℝ) ^ 600 = ((4 : ℝ) ^ 100) ^ 6 := by rw [← pow_mul]
    rw [h4] at h
    exact absurd h (by norm_num)

end Targets
