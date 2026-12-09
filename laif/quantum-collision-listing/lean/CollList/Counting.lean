import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Qify
import Mathlib.Tactic.LinearCombination

/-!
# Counting steps of listing all collisions with chained walks

* `choose_two_sq`: `C(k,2)² = C(k,2) + 6 C(k,3) + 6 C(k,4)`, the second moment of the number of pairs of one class.
* `second_moment_class`: if `μ ≥ λ²/8` and `0 ≤ λ ≤ 1`, then `μ + λ³ + λ⁴/4 ≤ 11 μ`.
* `sum_le_of_exp`: if `1 - 2η ≤ exp(-S)` and `0 ≤ η ≤ 1/4`, then `S ≤ 4η`, the step from negative association.
* `eta_constants`: the numerical constants of the bounded marked fraction lemma for `η = 1/1500`.
* `second_moment`, `pair_prob`, `reuse_sum`: the success probability of one search and the sum of the chained searches.
-/

namespace CollList

open Finset Real

theorem choose_two_sq : ∀ k : ℕ, (k.choose 2) ^ 2 = k.choose 2 + 6 * k.choose 3 + 6 * k.choose 4
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | n + 4 => by
    have h2 := Nat.choose_succ_right_eq (n + 4) 1
    have h3 := Nat.choose_succ_right_eq (n + 4) 2
    have h4 := Nat.choose_succ_right_eq (n + 4) 3
    rw [Nat.choose_one_right, show n + 4 - 1 = n + 3 by omega] at h2
    rw [show n + 4 - 2 = n + 2 by omega] at h3
    rw [show n + 4 - 3 = n + 1 by omega] at h4
    qify at h2 h3 h4 ⊢
    linear_combination (-3 / 2 : ℚ) * h4 + (-((n : ℚ) + 5) / 2) * h3 + (((n + 4).choose 2 : ℚ) / 2) * h2

theorem second_moment_class {μ l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hμ : l ^ 2 / 8 ≤ μ) :
    μ + l ^ 3 + l ^ 4 / 4 ≤ 11 * μ := by
  have h3 : l ^ 3 ≤ l ^ 2 := by nlinarith [sq_nonneg l]
  have h4 : l ^ 4 ≤ l ^ 2 := by nlinarith [sq_nonneg l, sq_nonneg (l ^ 2)]
  nlinarith

/-- Content: the hypotheses hold with `λ = 1`, `μ = 1/8`, and the bound is then an equality up to `λ³ = λ²`. -/
theorem second_moment_class_content : (1 : ℝ) / 8 + 1 ^ 3 + 1 ^ 4 / 4 ≤ 11 * (1 / 8) ∧
    ¬ ((1 : ℝ) / 8 + 1 ^ 3 + 1 ^ 4 / 4 ≤ 10 * (1 / 8)) := by norm_num

theorem sum_le_of_exp {S η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4) (h : 1 - 2 * η ≤ exp (-S)) : S ≤ 4 * η := by
  have hx : 0 < 1 - 2 * η := by linarith
  have hlog : log (1 - 2 * η) ≤ -S := by
    rw [← log_exp (-S)]; exact log_le_log hx h
  have hl : 1 - 1 / (1 - 2 * η) ≤ log (1 - 2 * η) := by rw [one_div]; exact one_sub_inv_le_log_of_pos hx
  have : 1 - 1 / (1 - 2 * η) ≥ -(4 * η) := by
    rw [ge_iff_le, show 1 - 1 / (1 - 2 * η) = -(2 * η) / (1 - 2 * η) by field_simp; ring, le_div_iff₀ hx]
    nlinarith
  linarith

theorem eta_constants : 4 * ((1 : ℝ) / 1500) < 1 / 352 ∧ 44 * ((1 : ℝ) / 1500) ≤ 1 / 32 ∧
    12 * ((1 : ℝ) / 32) ≤ 3 / 8 ∧ (3 : ℝ) / 8 ≤ 1 / 2 := by norm_num

theorem second_moment {x : ℝ} (hx : 0 ≤ x) : min 1 x / 2 ≤ x / (1 + x) := by
  rw [le_div_iff₀ (by linarith)]
  rcases le_total x 1 with h | h
  · rw [min_eq_right h]; nlinarith
  · rw [min_eq_left h]; nlinarith

theorem pair_prob {r P : ℝ} (hr : 2 ≤ r) (hP : r ≤ P) :
    r ^ 2 / (4 * P ^ 2) ≤ r * (r - 1) / (P * (P - 1)) := by
  have hP1 : 0 < P - 1 := by linarith
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  have h0 : 0 ≤ P * (3 * r - 4) + r := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ r) (by linarith : (0:ℝ) ≤ P)) h0]

theorem inv_sqrt_step {a : ℝ} (ha : 1 ≤ a) : 1 / √a ≤ 2 * (√a - √(a - 1)) := by
  have hu : 0 < √a := Real.sqrt_pos.2 (by linarith)
  have hv : 0 ≤ √(a - 1) := Real.sqrt_nonneg _
  have hu2 : √a ^ 2 = a := Real.sq_sqrt (by linarith)
  have hv2 : √(a - 1) ^ 2 = a - 1 := Real.sq_sqrt (by linarith)
  have hvu : √(a - 1) ≤ √a := Real.sqrt_le_sqrt (by linarith)
  rw [div_le_iff₀ hu]
  nlinarith [mul_nonneg (sub_nonneg.2 hvu) hv]

theorem reuse_sum : ∀ L : ℕ, ∑ l ∈ range L, 1 / √((l : ℝ) + 1) ≤ 2 * √(L : ℝ)
  | 0 => by simp
  | L + 1 => by
    rw [sum_range_succ]
    have ih := reuse_sum L
    have h := inv_sqrt_step (a := (L : ℝ) + 1) (by have := Nat.cast_nonneg (α := ℝ) L; linarith)
    rw [show (L : ℝ) + 1 - 1 = L by ring] at h
    push_cast
    linarith

end CollList
