import Mathlib

/-!
# The level sums of Theorem 10 (hierarchical routing with local delayed tables)

In the complete `b`-ary hierarchy of depth `h` with `m = b ^ h` leaves, level `l` has `b ^ l` nodes whose outgoing
edges have capacity `b ^ (h - l - 1) ν`. Per node, the total queue lies between `b (b - 1) ν' Δ / 2` and
`b ^ 2 ν' Δ` (time unit `Δ = 1`, capacity unit `ν = 1` below).

* `level_lower`, `level_upper`: summed over a level, the bounds are `b ^ h (b - 1) / 2` and `b ^ (h + 1)`, the same
  for every level, so after dividing by the inflow `b ^ h` each level contributes between `(b - 1) / 2` and `b`.
* `tree_lower`, `tree_upper`: summed over the `h` levels, `h b ^ h (b - 1) / 2` and `h b ^ (h + 1)`.
* `tree_below_flat`: for `b = 2` and `h ≥ 5` the upper bound `2 h` of the hierarchy is below the lower bound
  `(2 ^ h - 1) / 2` of the flat split (Theorem 5 with `m = 2 ^ h`).
* `split_share`: for a split with `k` outgoing edges of capacity `c / k` each (Theorem 12), the per-node bounds
  `k (k - 1) (c / k) / 2` and `k ^ 2 (c / k)` equal `(k - 1) c / 2` and `k c`.
* `deficit_step`: the arithmetic step of the deficit bound (the conservation identity itself is not formalized).
-/

namespace StaleRouting

theorem level_lower (b h l : ℕ) (hl : l < h) :
    (b : ℝ) ^ l * ((b : ℝ) * (b - 1) * (b : ℝ) ^ (h - l - 1) / 2) = (b : ℝ) ^ h * (b - 1) / 2 := by
  have e : h = l + (h - l - 1) + 1 := by omega
  conv_rhs => rw [e]
  rw [pow_succ, pow_add]; ring

theorem level_upper (b h l : ℕ) (hl : l < h) :
    (b : ℝ) ^ l * ((b : ℝ) ^ 2 * (b : ℝ) ^ (h - l - 1)) = (b : ℝ) ^ (h + 1) := by
  have e : h + 1 = l + (h - l - 1) + 2 := by omega
  rw [e, pow_add, pow_add]; ring

theorem tree_lower (b h : ℕ) :
    ∑ l ∈ Finset.range h, (b : ℝ) ^ l * ((b : ℝ) * (b - 1) * (b : ℝ) ^ (h - l - 1) / 2) =
      h * ((b : ℝ) ^ h * (b - 1) / 2) := by
  rw [Finset.sum_congr rfl (fun l hl => level_lower b h l (Finset.mem_range.mp hl))]
  simp

theorem tree_upper (b h : ℕ) :
    ∑ l ∈ Finset.range h, (b : ℝ) ^ l * ((b : ℝ) ^ 2 * (b : ℝ) ^ (h - l - 1)) = h * (b : ℝ) ^ (h + 1) := by
  rw [Finset.sum_congr rfl (fun l hl => level_upper b h l (Finset.mem_range.mp hl))]
  simp

theorem tree_below_flat (h : ℕ) (hh : 5 ≤ h) : (2 : ℝ) * h < ((2 : ℝ) ^ h - 1) / 2 := by
  have key : ∀ k : ℕ, (4 : ℝ) * (k + 5) + 1 < 2 ^ (k + 5) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih => push_cast at ih ⊢; rw [pow_succ]; nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 5 := ⟨h - 5, by omega⟩
  have := key k
  push_cast; linarith

/-- Arithmetic step of the deficit bound at a node: if the outflow deficit equals the inflow deficit plus the growth
`Qt - Q0` of the total queue, and `Qt ≤ Qmax`, `Q0 ≥ 0`, then it is at most the inflow deficit plus `Qmax`. -/
theorem deficit_step (inDef Qt Q0 Qmax : ℝ) (hQ : Qt ≤ Qmax) (h0 : 0 ≤ Q0) :
    inDef + (Qt - Q0) ≤ inDef + Qmax := by linarith

theorem split_share (k c : ℝ) (hk : 0 < k) :
    k * (k - 1) * (c / k) / 2 = (k - 1) * c / 2 ∧ k ^ 2 * (c / k) = k * c := by
  constructor <;> field_simp <;> ring

/-- The bounds are not vacuous: for `b = 2`, `h = 3` the lower total is `12` and the upper total is `48`. -/
theorem tree_nonvacuous :
    (3 : ℝ) * ((2 : ℝ) ^ 3 * (2 - 1) / 2) = 12 ∧ (3 : ℝ) * (2 : ℝ) ^ (3 + 1) = 48 := by norm_num

end StaleRouting
