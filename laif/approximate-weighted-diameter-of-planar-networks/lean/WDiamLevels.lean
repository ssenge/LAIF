import Mathlib

/-!
# Levels of the decomposition in Lemma G

The arithmetic behind the levels of Lemma G, in abstract form.

* `proper_of_card`: if more than twelve vertices have weight `1` and all others weight `0`,
  every vertex carries at most `1/12` of the total weight, so the separator theorem applies.
* `weight_le_pow`, `depth_bound`: along a chain of bags from the root, if every child carries at
  most `3/4` of the weight of its parent and the root carries at most `n`, then a bag at depth
  `k` with more than twelve vertices of weight `1` has `(4/3)^k * 12 < n`, so the height is
  `O(log n)`.
-/

namespace WDiamLevels

open Finset

/-- **Properness.** Weights in `[0, 1]` with total above `12` are each at most a twelfth of
the total. -/
theorem proper_of_card {V : Type*} (X : Finset V) (w : V → ℝ) (hw : ∀ v ∈ X, w v ≤ 1)
    (htot : 12 < ∑ v ∈ X, w v) : ∀ v ∈ X, w v ≤ (∑ u ∈ X, w u) / 12 := by
  intro v hv
  have := hw v hv
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 12)]
  linarith

/-- Along a chain of bags, weights shrink geometrically. -/
theorem weight_le_pow (w : ℕ → ℝ) (n : ℝ) (h0 : w 0 ≤ n)
    (hstep : ∀ k, w (k + 1) ≤ 3 / 4 * w k) : ∀ k, w k ≤ (3 / 4) ^ k * n := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    calc w (k + 1) ≤ 3 / 4 * w k := hstep k
      _ ≤ 3 / 4 * ((3 / 4) ^ k * n) := by linarith
      _ = (3 / 4) ^ (k + 1) * n := by ring

/-- **Height.** A bag at depth `k` that is not a leaf, i.e. carries more than `12`, satisfies
`(4/3)^k * 12 < n`; so `k < log_{4/3} (n / 12)`. -/
theorem depth_bound (w : ℕ → ℝ) (n : ℝ) (h0 : w 0 ≤ n)
    (hstep : ∀ k, w (k + 1) ≤ 3 / 4 * w k) (k : ℕ) (hk : 12 < w k) :
    (4 / 3) ^ k * 12 < n := by
  have h := (weight_le_pow w n h0 hstep k)
  have hp : (0 : ℝ) < (4 / 3) ^ k := by positivity
  have hprod : (4 / 3 : ℝ) ^ k * (3 / 4) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  calc (4 / 3 : ℝ) ^ k * 12 < (4 / 3) ^ k * w k := by gcongr
    _ ≤ (4 / 3) ^ k * ((3 / 4) ^ k * n) := by gcongr
    _ = n := by rw [← mul_assoc, hprod, one_mul]

/-- The hypotheses of `depth_bound` hold for the exact decay `w k = (3/4)^k * 1000` at depth
`3`, and without the decay the bound fails: a constant weight `13` with `n = 13` passes depth
`1` with `(4/3) * 12 = 16 > 13`. -/
theorem depth_bound_nonvacuous :
    ((3 / 4 : ℝ) ^ 0 * 1000 ≤ 1000 ∧
      (∀ k : ℕ, (3 / 4 : ℝ) ^ (k + 1) * 1000 ≤ 3 / 4 * ((3 / 4) ^ k * 1000)) ∧
      12 < (3 / 4 : ℝ) ^ 3 * 1000) ∧
    ((13 : ℝ) ≤ 13 ∧ (12 : ℝ) < 13 ∧ ¬ ((4 / 3 : ℝ) ^ 1 * 12 < 13)) := by
  refine ⟨⟨by norm_num, fun k => le_of_eq (by ring), by norm_num⟩, by norm_num, by norm_num,
    by norm_num⟩

end WDiamLevels
