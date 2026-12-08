import Mathlib

/-!
# Counting behind the round bounds of the elimination

* `card_entries_le` (Lemma 3 of the general matching note): children `Y` with boundary sizes
  `b Y` summing to at most `3k` send matrices of at most `4 (b Y)^2` entries each, in total at
  most `4 (3k)^2`.
* `treewidth_depth_cost`: with bags of size `t ≤ c τ² L`, the cost
  `t (τD + tτ) + (τD + t²τ)` of one depth is at most `c L τ³ D + τ D + 2 c² L² τ⁵`, which is
  `Õ(τ³D + τ⁵)` for `L` polylogarithmic.
-/

namespace PlanarMatching.Rounds

open Finset

/-- A sum of squares is at most the square of the sum. -/
theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (b : ι → ℕ) :
    ∑ i ∈ s, b i ^ 2 ≤ (∑ i ∈ s, b i) ^ 2 := by
  rw [sq (∑ i ∈ s, b i), sum_mul]
  exact sum_le_sum fun i hi => by
    rw [sq]; exact Nat.mul_le_mul_left _ (single_le_sum (fun j _ => Nat.zero_le _) hi)

/-- **Lemma 3, entries.** -/
theorem card_entries_le {ι : Type*} (s : Finset ι) (b : ι → ℕ) (k : ℕ)
    (hsum : ∑ i ∈ s, b i ≤ 3 * k) : ∑ i ∈ s, 4 * b i ^ 2 ≤ 4 * (3 * k) ^ 2 := by
  rw [← mul_sum]
  exact Nat.mul_le_mul_left 4 ((sum_sq_le_sq_sum s b).trans (Nat.pow_le_pow_left hsum 2))

/-- **Treewidth, one depth.** -/
theorem treewidth_depth_cost (t τ D c L : ℝ) (hτ : 0 ≤ τ) (hD : 0 ≤ D) (ht0 : 0 ≤ t)
    (ht : t ≤ c * τ ^ 2 * L) :
    t * (τ * D + t * τ) + (τ * D + t ^ 2 * τ) ≤
      c * L * τ ^ 3 * D + τ * D + 2 * (c * L) ^ 2 * τ ^ 5 := by
  have hcL : 0 ≤ c * τ ^ 2 * L := ht0.trans ht
  have h1 : t * (τ * D) ≤ c * L * τ ^ 3 * D := by
    have := mul_le_mul_of_nonneg_right ht (mul_nonneg hτ hD)
    nlinarith
  have ht2 : t ^ 2 ≤ (c * τ ^ 2 * L) ^ 2 := pow_le_pow_left₀ ht0 ht 2
  have h2 : t ^ 2 * τ ≤ (c * L) ^ 2 * τ ^ 5 := by
    have := mul_le_mul_of_nonneg_right ht2 hτ
    nlinarith
  nlinarith

/-- The hypotheses of `card_entries_le` hold with equality for one child with boundary `3k`,
and of `treewidth_depth_cost` for `t = c τ² L` with `c = L = τ = D = 1`, where both sides
equal `4`. -/
theorem rounds_nonvacuous :
    (∑ i ∈ ({0} : Finset ℕ), 4 * (fun _ => 6) i ^ 2 = 4 * (3 * 2) ^ 2) ∧
    ((1 : ℝ) * (1 * 1 + 1 * 1) + (1 * 1 + 1 ^ 2 * 1) = 4 ∧
      (1 : ℝ) * 1 * 1 ^ 3 * 1 + 1 * 1 + 2 * (1 * 1) ^ 2 * 1 ^ 5 = 4) := by
  norm_num

end PlanarMatching.Rounds
