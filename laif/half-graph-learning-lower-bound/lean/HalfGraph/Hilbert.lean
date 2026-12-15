import HalfGraph.Adversary

/-!
# The one-sided block bound from Hilbert's inequality

For `a ≤ i < b` the weights `1 / (b - a)` form a submatrix of `(1 / (s + t + 1))`.
-/

namespace HalfGraph

open Finset

/-- The kernel of an exchange across the threshold `i`, one orientation. -/
noncomputable def kern (i a b : ℕ) : ℝ := if a ≤ i ∧ i < b then 1 / ((b : ℝ) - a) else 0

theorem sum_range_eq_Ico_of_zero (g : ℕ → ℝ) {n i : ℕ} (hi : i < n) (hg : ∀ b, b ≤ i → g b = 0) :
    ∑ b ∈ range n, g b = ∑ b ∈ Ico (i + 1) n, g b := by
  rw [range_eq_Ico, ← Finset.sum_Ico_consecutive g (Nat.zero_le (i + 1)) (by omega : i + 1 ≤ n)]
  rw [Finset.sum_eq_zero (s := Ico 0 (i + 1)) (fun b hb => hg b (by simp at hb; omega)), zero_add]

theorem sum_range_eq_range_of_zero (g : ℕ → ℝ) {n i : ℕ} (hi : i < n) (hg : ∀ b, i < b → g b = 0) :
    ∑ b ∈ range n, g b = ∑ b ∈ range (i + 1), g b := by
  rw [range_eq_Ico, ← Finset.sum_Ico_consecutive g (Nat.zero_le (i + 1)) (by omega : i + 1 ≤ n)]
  rw [Finset.sum_eq_zero (s := Ico (i + 1) n) (fun b hb => hg b (by simp at hb; omega)), add_zero,
    ← range_eq_Ico]

/-- One orientation of the block bound. -/
theorem block_one (hH : HilbertIneq) {n i : ℕ} (hi : i < n) (U V : ℕ → ℝ)
    (hU : ∀ a, 0 ≤ U a) (hV : ∀ b, 0 ≤ V b) :
    ∑ a ∈ range n, ∑ b ∈ range n, kern i a b * U a * V b ≤
      Real.pi * Real.sqrt (∑ a ∈ range (i + 1), U a ^ 2) * Real.sqrt (∑ b ∈ Ico (i + 1) n, V b ^ 2) := by
  have hrow : ∀ a ∈ range n, ∑ b ∈ range n, kern i a b * U a * V b =
      ∑ b ∈ Ico (i + 1) n, kern i a b * U a * V b := by
    intro a _
    refine sum_range_eq_Ico_of_zero _ hi (fun b hb => ?_)
    have : ¬ (i < b) := by omega
    simp [kern, this]
  have h1 : ∑ a ∈ range n, ∑ b ∈ range n, kern i a b * U a * V b =
      ∑ a ∈ range (i + 1), ∑ b ∈ Ico (i + 1) n, kern i a b * U a * V b := by
    rw [sum_congr rfl hrow]
    refine sum_range_eq_range_of_zero (fun a => ∑ b ∈ Ico (i + 1) n, kern i a b * U a * V b)
      hi (fun a ha => ?_)
    refine sum_eq_zero fun b _ => ?_
    have : ¬ (a ≤ i) := by omega
    simp [kern, this]
  have h2 : ∑ a ∈ range (i + 1), ∑ b ∈ Ico (i + 1) n, kern i a b * U a * V b =
      ∑ s ∈ range (i + 1), ∑ t ∈ range (n - (i + 1)),
        U (i - s) * V (i + 1 + t) / ((s : ℝ) + t + 1) := by
    rw [← Finset.sum_range_reflect (fun a => ∑ b ∈ Ico (i + 1) n, kern i a b * U a * V b) (i + 1)]
    refine sum_congr rfl fun s hs => ?_
    have hs' : s < i + 1 := Finset.mem_range.mp hs
    rw [Finset.sum_Ico_eq_sum_range]
    refine sum_congr rfl fun t ht => ?_
    have e1 : i + 1 - 1 - s = i - s := by omega
    rw [e1]
    have hk : kern i (i - s) (i + 1 + t) = 1 / ((s : ℝ) + t + 1) := by
      unfold kern
      rw [if_pos ⟨by omega, by omega⟩]
      congr 1
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hk]
    ring
  have h3 := hH (range (i + 1)) (range (n - (i + 1))) (fun s => U (i - s)) (fun t => V (i + 1 + t))
    (fun s _ => hU _) (fun t _ => hV _)
  have h4 : ∑ s ∈ range (i + 1), U (i - s) ^ 2 = ∑ a ∈ range (i + 1), U a ^ 2 := by
    rw [← Finset.sum_range_reflect (fun a => U a ^ 2) (i + 1)]
    refine sum_congr rfl fun s hs => ?_
    have e1 : i + 1 - 1 - s = i - s := by omega
    rw [e1]
  have h5 : ∑ t ∈ range (n - (i + 1)), V (i + 1 + t) ^ 2 = ∑ b ∈ Ico (i + 1) n, V b ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
  rw [h1, h2]
  rw [h4, h5] at h3
  exact h3

theorem cs_two (p q r s : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    p * s + q * r ≤ Real.sqrt (p ^ 2 + r ^ 2) * Real.sqrt (q ^ 2 + s ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (p * q - r * s)]

/-- The symmetric block bound: the weights `1/|a - b|` across the threshold `i` have norm at most `π`. -/
theorem block_sym (hH : HilbertIneq) {n i : ℕ} (hi : i < n) (X Y : ℕ → ℝ)
    (hX : ∀ a, 0 ≤ X a) (hY : ∀ b, 0 ≤ Y b) :
    ∑ a ∈ range n, ∑ b ∈ range n, (kern i a b + kern i b a) * X a * Y b ≤
      Real.pi * Real.sqrt (∑ a ∈ range n, X a ^ 2) * Real.sqrt (∑ b ∈ range n, Y b ^ 2) := by
  have e1 : ∑ a ∈ range n, ∑ b ∈ range n, (kern i a b + kern i b a) * X a * Y b =
      ∑ a ∈ range n, ∑ b ∈ range n, kern i a b * X a * Y b +
      ∑ a ∈ range n, ∑ b ∈ range n, kern i a b * Y a * X b := by
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  have hsplit : ∀ Z : ℕ → ℝ, ∑ a ∈ range n, Z a ^ 2 =
      ∑ a ∈ range (i + 1), Z a ^ 2 + ∑ a ∈ Ico (i + 1) n, Z a ^ 2 := by
    intro Z
    rw [range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (i + 1)) (by omega : i + 1 ≤ n),
      ← range_eq_Ico]
  have h1 := block_one hH hi X Y hX hY
  have h2 := block_one hH hi Y X hY hX
  rw [e1, hsplit X, hsplit Y]
  have hc := cs_two (Real.sqrt (∑ a ∈ range (i + 1), X a ^ 2)) (Real.sqrt (∑ a ∈ range (i + 1), Y a ^ 2))
    (Real.sqrt (∑ a ∈ Ico (i + 1) n, X a ^ 2)) (Real.sqrt (∑ a ∈ Ico (i + 1) n, Y a ^ 2))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hc
  have hpi := Real.pi_pos.le
  nlinarith [mul_le_mul_of_nonneg_left hc hpi]

end HalfGraph
