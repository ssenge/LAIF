import Mathlib

/-!
# Counting behind the quadratic lower bound for the planar diameter

Lattice coordinates `y : Fin 3 → ℕ` with `∑ y = s`. For a vertex `p` of Alice's triangle and `q`
of Bob's, the distance across is `L + min_k (2s - y_k(p) - y_k(q))`.

* `exists_large_sum`: some coordinate sum is at least `2s/3`; with the distance formula above
  (not formalized), every distance across is at most `L + 4s/3`.
* `all_eq_of_all_le`: if no coordinate sum exceeds `2s/3`, all three equal `2s/3`.
* `partner_unique`: two vertices with `y + z = (h, h, h)` for the same `z` are equal.
-/

namespace DiamLB

open Finset

/-- Some coordinate sum is at least a third of `2s`. -/
theorem exists_large_sum (s : ℕ) (y z : Fin 3 → ℕ) (hy : ∑ k, y k = s) (hz : ∑ k, z k = s) :
    ∃ k, 2 * s ≤ 3 * (y k + z k) := by
  by_contra h
  push Not at h
  simp only [Fin.sum_univ_three] at hy hz
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  omega

/-- If no coordinate sum exceeds `2s/3`, all of them equal it. -/
theorem all_eq_of_all_le (s : ℕ) (y z : Fin 3 → ℕ) (hy : ∑ k, y k = s) (hz : ∑ k, z k = s)
    (h : ∀ k, 3 * (y k + z k) ≤ 2 * s) : ∀ k, 3 * (y k + z k) = 2 * s := by
  simp only [Fin.sum_univ_three] at hy hz
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  intro k; fin_cases k <;> simp <;> omega

/-- Two vertices of Alice's triangle with the same partner are equal. -/
theorem partner_unique (h : ℕ) (y y' z : Fin 3 → ℕ) (hz : ∀ k, y k + z k = h)
    (hz' : ∀ k, y' k + z k = h) : y = y' := by
  funext k; have := hz k; have := hz' k; omega

/-- The hypotheses of `all_eq_of_all_le` hold for `s = 3`, `y = (1, 1, 1)`, `z = (1, 1, 1)`, where
all sums equal `2s/3 = 2`; its conclusion fails without its hypothesis, for `y = (3, 0, 0)` and
`z = (0, 3, 0)`; and the hypotheses of `partner_unique` hold for `y = y' = z = (1, 1, 1)` and
`h = 2`. -/
theorem diamLB_nonvacuous :
    (∑ k : Fin 3, (fun _ => 1) k = 3 ∧ ∀ k : Fin 3, 3 * ((fun _ => 1) k + (fun _ => 1) k) = 2 * 3) ∧
    ¬ (∀ k : Fin 3, 3 * (![3, 0, 0] k + ![0, 3, 0] k) = 2 * 3) ∧
    (∀ k : Fin 3, (fun _ => 1) k + (fun _ => 1) k = 2) := by
  refine ⟨⟨by decide, by decide⟩, ?_, fun _ => rfl⟩
  intro h; have := h 0; simp at this

end DiamLB
