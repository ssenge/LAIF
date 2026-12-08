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

/-- **Decay.** A bag `X` with marked vertices `M` (weight `0`) has a separator path `P`; the
vertices of `X` off `P` split into the strict interior `I` and exterior `O`, each with at most
`3/4` of the weight. A child `Y` lies in `I ∪ P` or in `O ∪ P`, and its marks are `M ∪ P`.
Then the child carries at most `3/4` of the weight of `X`. -/
theorem child_weight_le {V : Type*} [DecidableEq V] (X M P I O Y : Finset V)
    (hI : 4 * (I \ M).card ≤ 3 * (X \ M).card) (hO : 4 * (O \ M).card ≤ 3 * (X \ M).card)
    (hY : Y ⊆ I ∪ P ∨ Y ⊆ O ∪ P) :
    4 * (Y \ (M ∪ P)).card ≤ 3 * (X \ M).card := by
  rcases hY with hY | hY
  · have : Y \ (M ∪ P) ⊆ I \ M := by
      intro v hv
      simp only [mem_sdiff, mem_union, not_or] at hv ⊢
      rcases mem_union.1 (hY hv.1) with h | h
      · exact ⟨h, hv.2.1⟩
      · exact absurd h hv.2.2
    have := card_le_card this; omega
  · have : Y \ (M ∪ P) ⊆ O \ M := by
      intro v hv
      simp only [mem_sdiff, mem_union, not_or] at hv ⊢
      rcases mem_union.1 (hY hv.1) with h | h
      · exact ⟨h, hv.2.1⟩
      · exact absurd h hv.2.2
    have := card_le_card this; omega

/-- **Height from the construction.** Along a chain of bags `X 0 = V, X 1, …` with marks
`M 0 = ∅` and `M (k+1) = M k ∪ P k`, where at every level the separator sides carry at most
`3/4` of the weight and the next bag lies in a closed side, a bag at depth `k` with more than
twelve unmarked vertices has `(4/3)^k * 12 < |V|`. -/
theorem chain_depth_bound {V : Type*} [DecidableEq V] (U : Finset V)
    (X M P I O : ℕ → Finset V) (hX0 : X 0 = U) (hM0 : M 0 = ∅)
    (hM : ∀ k, M (k + 1) = M k ∪ P k)
    (hI : ∀ k, 4 * (I k \ M k).card ≤ 3 * (X k \ M k).card)
    (hO : ∀ k, 4 * (O k \ M k).card ≤ 3 * (X k \ M k).card)
    (hY : ∀ k, X (k + 1) ⊆ I k ∪ P k ∨ X (k + 1) ⊆ O k ∪ P k)
    (k : ℕ) (hk : 12 < (X k \ M k).card) :
    (4 / 3 : ℝ) ^ k * 12 < U.card := by
  refine depth_bound (fun j => ((X j \ M j).card : ℝ)) U.card ?_ ?_ k (by exact_mod_cast hk)
  · simp [hX0, hM0]
  · intro j
    have h := child_weight_le (X j) (M j) (P j) (I j) (O j) (X (j + 1)) (hI j) (hO j) (hY j)
    rw [← hM j] at h
    have h' : (4 : ℝ) * ((X (j + 1) \ M (j + 1)).card : ℝ) ≤ 3 * ((X j \ M j).card : ℝ) := by
      exact_mod_cast h
    linarith

/-- The hypotheses of `child_weight_le` hold on `16` vertices with separator `{0}`, interior
`{1, …, 8}`, exterior `{9, …, 15}` and the closed interior as child, which keeps unmarked
vertices; and a child that is not in a closed side, here the whole bag with the separator
marked, breaks the bound. -/
theorem child_weight_le_nonvacuous :
    ∃ (X M P I O Y : Finset (Fin 16)),
      4 * (I \ M).card ≤ 3 * (X \ M).card ∧ 4 * (O \ M).card ≤ 3 * (X \ M).card ∧
      (Y ⊆ I ∪ P ∨ Y ⊆ O ∪ P) ∧ 0 < (Y \ (M ∪ P)).card ∧
      ¬ (4 * (X \ (M ∪ P)).card ≤ 3 * (X \ M).card) := by
  refine ⟨univ, ∅, {0}, univ.filter (fun i => 1 ≤ i.val ∧ i.val ≤ 8),
    univ.filter (fun i => 9 ≤ i.val), (univ.filter (fun i => i.val ≤ 8)), ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide

/-- The hypotheses of `chain_depth_bound` hold on a chain over `20` vertices: the root is split
by the separator `{0}` into an interior of `13` and an exterior of `6` vertices, the bag at
depth `1` is the closed interior with `13 > 12` unmarked vertices, and deeper bags are empty. -/
theorem chain_depth_bound_nonvacuous :
    ∃ (X M P I O : ℕ → Finset (Fin 20)), X 0 = univ ∧ M 0 = ∅ ∧
      (∀ k, M (k + 1) = M k ∪ P k) ∧
      (∀ k, 4 * (I k \ M k).card ≤ 3 * (X k \ M k).card) ∧
      (∀ k, 4 * (O k \ M k).card ≤ 3 * (X k \ M k).card) ∧
      (∀ k, X (k + 1) ⊆ I k ∪ P k ∨ X (k + 1) ⊆ O k ∪ P k) ∧
      12 < (X 1 \ M 1).card := by
  refine ⟨fun k => if k = 0 then univ else if k = 1 then univ.filter (fun i => i.val ≤ 13) else ∅,
    fun k => if k = 0 then ∅ else {0}, fun k => if k = 0 then {0} else ∅,
    fun k => if k = 0 then univ.filter (fun i => 1 ≤ i.val ∧ i.val ≤ 13) else ∅,
    fun k => if k = 0 then univ.filter (fun i => 14 ≤ i.val) else ∅, by simp, by simp, ?_, ?_, ?_, ?_,
    by decide⟩
  all_goals intro k; rcases k with _ | _ | k <;> first | decide | simp

end WDiamLevels
