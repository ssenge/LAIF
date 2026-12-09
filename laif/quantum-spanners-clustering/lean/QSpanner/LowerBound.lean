import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# Steps of the lower bound for weighted spanners

* `light_of_sum_le`: a list of weights in `{1, 2k}` with sum at most `2k - 1` has only weights `1`.
* `forced_edge`: if `P` has girth above `2k` and `uv` is an edge of `P`, there is no other path from `v` to `u` in `P`
  of length at most `2k - 1`; with `light_of_sum_le` this shows that every `(2k-1)`-spanner keeps every light edge.
* `adv_prod`: `K² ≤ 4 t (K - t + 1)` for `t = ⌈K/2⌉`, the product of the partner counts of the adversary relation.
* `slots_ge`: `m ≤ 4 K ⌊m/(2K)⌋` for `m ≥ 2K ≥ 2`, the bound `s ≥ m/(4K)`.
* Non-vacuity: `forced_edge_hyp` shows that the hypotheses of `forced_edge` hold for an edge of the complete graph on
  two vertices and `k = 1`.
-/

namespace QSpanner

open SimpleGraph

theorem light_of_sum_le (k : ℕ) (l : List ℕ) (hw : ∀ x ∈ l, x = 1 ∨ x = 2 * k) (hk : 1 ≤ k)
    (hs : l.sum ≤ 2 * k - 1) : ∀ x ∈ l, x = 1 := by
  intro x hx
  rcases hw x hx with h | h
  · exact h
  · have := List.le_sum_of_mem hx
    omega

theorem forced_edge {V : Type*} (P : SimpleGraph V) {u v : V} (h : P.Adj u v) (k : ℕ)
    (hg : ((2 * k : ℕ) : ℕ∞) < P.egirth) (p : P.Path v u) (hp : (p : P.Walk v u).length ≤ 2 * k - 1)
    (he : s(u, v) ∉ (p : P.Walk v u).edges) : False := by
  have hc := Path.cons_isCycle p h he
  have hle := hc.egirth_le_length
  rw [Walk.length_cons] at hle
  have h1 : (p : P.Walk v u).length + 1 ≤ 2 * k := by
    have : 1 ≤ (p : P.Walk v u).length + 1 := by omega
    have hpos : 0 < (p : P.Walk v u).length := by
      rcases hl : (p : P.Walk v u).length with _ | n
      · exact absurd (Walk.eq_of_length_eq_zero hl) (h.ne.symm)
      · omega
    omega
  have : P.egirth ≤ ((2 * k : ℕ) : ℕ∞) := le_trans hle (by exact_mod_cast h1)
  exact absurd hg (not_lt.2 this)

/-- Content: the hypotheses of `forced_edge` can hold. -/
theorem forced_edge_hyp : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 ∧
    ((2 * 1 : ℕ) : ℕ∞) < (⊤ : SimpleGraph (Fin 2)).egirth := by
  refine ⟨by decide, ?_⟩
  exact lt_of_lt_of_le (by norm_num) (three_le_egirth)

theorem adv_prod (K : ℕ) : K ^ 2 ≤ 4 * ((K + 1) / 2) * (K - (K + 1) / 2 + 1) := by
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' K
  · have h1 : (2 * a + 1) / 2 = a := by omega
    rw [h1, show 2 * a - a + 1 = a + 1 by omega]; nlinarith
  · have h1 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
    rw [h1, show 2 * a + 1 - (a + 1) + 1 = a + 1 by omega]; nlinarith

theorem slots_ge (K m : ℕ) (hK : 1 ≤ K) (hm : 2 * K ≤ m) : m ≤ 4 * K * (m / (2 * K)) := by
  have hd := Nat.div_add_mod m (2 * K)
  have hr := Nat.mod_lt m (show 0 < 2 * K by omega)
  have hq : 1 ≤ m / (2 * K) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  nlinarith

end QSpanner
