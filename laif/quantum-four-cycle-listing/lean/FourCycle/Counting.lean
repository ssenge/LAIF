import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Counting steps of quantum 4-cycle listing

The 2-paths of a graph are grouped by their endpoint pair; a class with `c` members holds `c.choose 2` pairs of
2-paths, and every 4-cycle comes from exactly two such pairs, so `Σ c.choose 2 = 2 t`.

* `twoPaths_le`: `Σ c ≤ #pairs + 2 Σ c.choose 2`, which gives `P ≤ C(n, 2) + 4 t`.
* `classes_le`: the number of classes with `c ≥ 2` is at most `Σ c.choose 2 = 2 t`.
* `walk_sum`: `Σ_{l = 1}^{L} l^{-1/3} ≤ (3/2) L^{2/3}`, the sum of the costs of the successive walks.
* `second_moment`, `pair_prob`: the arithmetic of the success probability of one walk.
* `reuse_sum`: `Σ_{l = 1}^{L} l^{-1/2} ≤ 2 L^{1/2}`, the sum of the costs of the chained walks.
-/

namespace FourCycle

open Finset Real

theorem le_one_add_choose : ∀ c : ℕ, c ≤ 1 + 2 * c.choose 2
  | 0 => by simp
  | c + 1 => by
    have ih := le_one_add_choose c
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega

theorem twoPaths_le {ι : Type*} (s : Finset ι) (c : ι → ℕ) :
    ∑ i ∈ s, c i ≤ s.card + 2 * ∑ i ∈ s, (c i).choose 2 := by
  calc ∑ i ∈ s, c i ≤ ∑ i ∈ s, (1 + 2 * (c i).choose 2) := sum_le_sum fun i _ => le_one_add_choose _
    _ = s.card + 2 * ∑ i ∈ s, (c i).choose 2 := by rw [sum_add_distrib, ← mul_sum]; simp

/-- Equality is possible: one class with one member. -/
theorem twoPaths_content : ∑ i ∈ ({0} : Finset ℕ), (fun _ => 1) i
    = ({0} : Finset ℕ).card + 2 * ∑ i ∈ ({0} : Finset ℕ), ((fun _ => 1) i).choose 2 := by decide

theorem classes_le {ι : Type*} (s : Finset ι) (c : ι → ℕ) :
    (s.filter fun i => 2 ≤ c i).card ≤ ∑ i ∈ s, (c i).choose 2 := by
  rw [card_filter]
  exact sum_le_sum fun i _ => by
    split_ifs with h
    · exact Nat.choose_pos h
    · exact Nat.zero_le _

theorem cube_step {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (ha : 0 < a) (h : a ^ 3 = b ^ 3 + 1) :
    1 / a ≤ 3 / 2 * (a ^ 2 - b ^ 2) := by
  rw [div_le_iff₀ ha]
  nlinarith [mul_nonneg (sq_nonneg (a - b)) (by linarith : 0 ≤ a + 2 * b)]

/-- The cube root on `[0, ∞)`. -/
noncomputable def cbrt (x : ℝ) : ℝ := x ^ ((1 : ℝ) / 3)

theorem cbrt_cube {x : ℝ} (hx : 0 ≤ x) : cbrt x ^ 3 = x := by
  unfold cbrt
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem walk_sum : ∀ L : ℕ, ∑ l ∈ range L, 1 / cbrt ((l : ℝ) + 1) ≤ 3 / 2 * cbrt L ^ 2
  | 0 => by simp [cbrt]
  | L + 1 => by
    rw [sum_range_succ]
    have ih := walk_sum L
    have hb : 0 ≤ cbrt (L : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have ha : 0 < cbrt ((L : ℝ) + 1) := Real.rpow_pos_of_pos (by positivity) _
    have hab : cbrt (L : ℝ) ≤ cbrt ((L : ℝ) + 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by norm_num)
    have h3 : cbrt ((L : ℝ) + 1) ^ 3 = cbrt (L : ℝ) ^ 3 + 1 := by
      rw [cbrt_cube (by positivity), cbrt_cube (Nat.cast_nonneg _)]
    have := cube_step hb hab ha h3
    push_cast
    linarith

/-- For `x = L q ≥ 0`, the second-moment bound `x²/(x + x²) = x/(1 + x)` is at least `min(1, x)/2`. -/
theorem second_moment {x : ℝ} (hx : 0 ≤ x) : min 1 x / 2 ≤ x / (1 + x) := by
  rw [le_div_iff₀ (by linarith)]
  rcases le_total x 1 with h | h
  · rw [min_eq_right h]; nlinarith
  · rw [min_eq_left h]; nlinarith

/-- A fixed pair lies in a random `r`-subset of `P` items with probability `r(r-1)/(P(P-1)) ≥ r²/(4P²)`. -/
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

/-- The bound is attained for one walk: `1/√1 ≤ 2√1`, and fails for the constant `1/2` in place of `2`. -/
theorem reuse_content : ¬ (∑ l ∈ range 1, 1 / √((l : ℝ) + 1) ≤ 1 / 2 * √((1 : ℕ) : ℝ)) := by
  simp; norm_num

end FourCycle
