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
* `weighted_deadline`: the weighted deadline count of Theorem 12 for a split with unequal capacities: if the other
  edges, sorted by non-increasing capacity `ν 0 ≥ ν 1 ≥ ...`, are first fed at times `d i` that dominate distinct
  ranks `(σ i + 1) Δ`, then `∑ ν i d i ≥ Δ ∑ (i + 1) ν i` (rearrangement inequality); `weighted_deadline_nonvacuous`
  gives an instance with equality.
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

theorem weighted_deadline (k : ℕ) (ν d : ℕ → ℝ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (hν : Antitone ν)
    (hν0 : ∀ i, 0 ≤ ν i) (σ : Equiv.Perm ℕ) (hσ : {x | σ x ≠ x} ⊆ (Finset.range k : Set ℕ))
    (hd : ∀ i ∈ Finset.range k, ((σ i : ℝ) + 1) * Δ ≤ d i) :
    Δ * ∑ i ∈ Finset.range k, ((i : ℝ) + 1) * ν i ≤ ∑ i ∈ Finset.range k, ν i * d i := by
  have hanti : AntivaryOn (fun i : ℕ => (i : ℝ) + 1) ν (Finset.range k : Set ℕ) := by
    intro i _ j _ hij
    have hji : j < i := by
      by_contra h
      exact absurd (hν (not_lt.mp h)) (not_le.mpr hij)
    have : (j : ℝ) < i := by exact_mod_cast hji
    show (j : ℝ) + 1 ≤ (i : ℝ) + 1
    linarith
  have hr := hanti.sum_mul_le_sum_comp_perm_mul hσ
  calc Δ * ∑ i ∈ Finset.range k, ((i : ℝ) + 1) * ν i
      ≤ Δ * ∑ i ∈ Finset.range k, ((σ i : ℝ) + 1) * ν i := mul_le_mul_of_nonneg_left hr hΔ
    _ = ∑ i ∈ Finset.range k, ν i * (((σ i : ℝ) + 1) * Δ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ Finset.range k, ν i * d i :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hd i hi) (hν0 i)

/-- The hypotheses of `weighted_deadline` hold for capacities `2, 1` (then `1, 1, ...`), the identity ranking and
`d i = (i + 1) Δ` with `Δ = 1`, where both sides equal `4`. -/
theorem weighted_deadline_nonvacuous :
    ∃ (ν d : ℕ → ℝ), Antitone ν ∧ (∀ i, 0 ≤ ν i) ∧
      (∀ i ∈ Finset.range 2, (((Equiv.refl ℕ) i : ℝ) + 1) * 1 ≤ d i) ∧
      1 * ∑ i ∈ Finset.range 2, ((i : ℝ) + 1) * ν i = 4 ∧ ∑ i ∈ Finset.range 2, ν i * d i = 4 := by
  refine ⟨fun i => if i = 0 then 2 else 1, fun i => (i : ℝ) + 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hj : j = 0
    · subst hj; have : i = 0 := by omega
      subst this; simp
    · by_cases hi : i = 0 <;> simp [hi, hj]
  · intro i; by_cases hi : i = 0 <;> simp [hi]
  · intro i _; simp
  · simp [Finset.sum_range_succ]; norm_num
  · simp [Finset.sum_range_succ]; norm_num

/-- The bounds are not vacuous: for `b = 2`, `h = 3` the lower total is `12` and the upper total is `48`. -/
theorem tree_nonvacuous :
    (3 : ℝ) * ((2 : ℝ) ^ 3 * (2 - 1) / 2) = 12 ∧ (3 : ℝ) * (2 : ℝ) ^ (3 + 1) = 48 := by norm_num

end StaleRouting
