import Mathlib

/-!
# List update with uniform swap cost: the model

A list of the items `α` is an order `o : α ≃ Fin (card α)`; `o x` is the number of items in front
of `x`. A request to `x` costs `o x`, and then the list may be rearranged, where every swap of two
neighbouring items costs 1, also for the requested item. `swaps o o'` counts the pairs of items
in different relative order; `ListUpdate.swaps_isLeast` in `Fidelity.lean` shows that this is the
least number of neighbour swaps that lead from `o` to `o'`.
-/

namespace ListUpdate

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- An order of the items: the position of every item, counted from 0. -/
abbrev Order (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)

/-- The number of pairs in different relative order. -/
def swaps (o o' : Order α) : ℕ :=
  (univ.filter fun q : α × α => o q.1 < o q.2 ∧ o' q.2 < o' q.1).card

/-- Cost of an online algorithm. `A h` is the list after the requests `h`, so the algorithm knows
only the past. A request is served in the list `A h`, then the list is rearranged. -/
def algCost (A : List α → Order α) : List α → ℕ
  | [] => 0
  | x :: σ => (A [] x : ℕ) + swaps (A []) (A [x]) + algCost (fun h => A (x :: h)) σ

/-- Cost of an offline plan that serves request number `i` in the list `B i`, without the cost of
the way from the start list to `B 0`. -/
def servCost (B : ℕ → Order α) : List α → ℕ
  | [] => 0
  | x :: σ => (B 0 x : ℕ) + swaps (B 0) (B 1) + servCost (fun i => B (i + 1)) σ

/-- Cost of an offline plan from the start list `o₀`. The plan may rearrange the list before the
first request. -/
def planCost (o₀ : Order α) (B : ℕ → Order α) (σ : List α) : ℕ :=
  swaps o₀ (B 0) + servCost B σ

/-- The position of an item is the number of items in front of it. -/
theorem pos_eq_sum (o : Order α) (x : α) : ((o x : ℕ) : ℝ) = ∑ y, if o y < o x then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]
  congr 1
  rw [← Fin.card_Iio (o x)]
  symm
  refine Finset.card_bij (fun y _ => o y) ?_ ?_ ?_
  · intro y hy; simpa using hy
  · intro a _ b _ h; exact o.injective h
  · intro b hb; exact ⟨o.symm b, by simpa using hb, by simp⟩

theorem swaps_eq_sum (o o' : Order α) :
    ((swaps o o' : ℕ) : ℝ) = ∑ x, ∑ y, if o x < o y ∧ o' y < o' x then (1 : ℝ) else 0 := by
  rw [swaps, ← Finset.sum_product', Finset.sum_boole]
  rfl

theorem swaps_comm (o o' : Order α) : swaps o o' = swaps o' o :=
  Finset.card_equiv (Equiv.prodComm α α) fun ⟨_, _⟩ => by simp [and_comm]

@[simp] theorem swaps_self (o : Order α) : swaps o o = 0 := by
  rw [swaps, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x, y⟩ _ ⟨h, h'⟩
  exact absurd h (lt_asymm h')

/-- The order of the items given by distinct integer keys. -/
noncomputable def ofKeys (f : α → ℤ) (hf : Function.Injective f) : Order α :=
  Equiv.ofBijective
    (fun x => (⟨(univ.filter fun y => f y < f x).card,
      Finset.card_lt_univ_of_notMem (x := x) (by simp)⟩ : Fin (Fintype.card α)))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
      intro x x' h
      simp only [Fin.mk.injEq] at h
      by_contra hne
      have key : ∀ a b : α, f a < f b →
          (univ.filter fun y => f y < f a).card < (univ.filter fun y => f y < f b).card := by
        intro a b hab
        refine Finset.card_lt_card ⟨fun y hy => ?_, fun hs => ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy.trans hab
        · have := hs (show a ∈ _ by simpa using hab)
          simp at this
      rcases lt_trichotomy (f x) (f x') with h1 | h1 | h1
      · exact absurd h (key _ _ h1).ne
      · exact hne (hf h1)
      · exact absurd h (key _ _ h1).ne', by simp⟩)

theorem ofKeys_lt (f : α → ℤ) (hf : Function.Injective f) (x y : α) :
    ofKeys f hf x < ofKeys f hf y ↔ f x < f y := by
  have key : ∀ a b : α, f a < f b → ofKeys f hf a < ofKeys f hf b := by
    intro a b hab
    refine Finset.card_lt_card ⟨fun y hy => ?_, fun hs => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy.trans hab
    · have := hs (show a ∈ _ by simpa using hab)
      simp at this
  refine ⟨fun h => ?_, key x y⟩
  rcases lt_trichotomy (f x) (f y) with h1 | h1 | h1
  · exact h1
  · rw [hf h1] at h; exact absurd h (lt_irrefl _)
  · exact absurd h (lt_asymm (key _ _ h1))

/-- An order with the same comparisons is the same order. -/
theorem order_ext {o o' : Order α} (h : ∀ x y, o x < o y ↔ o' x < o' y) : o = o' := by
  ext x
  have h1 := pos_eq_sum o x
  have h2 := pos_eq_sum o' x
  simp only [h] at h1
  exact_mod_cast h1.trans h2.symm

/-- A double sum of terms that vanish away from the row and the column of `z`. -/
theorem sum_cross (D : α → α → ℝ) (z : α) (h0 : ∀ x y, x ≠ z → y ≠ z → D x y = 0)
    (hz : D z z = 0) : ∑ x, ∑ y, D x y = ∑ y, (D z y + D y z) := by
  have h : ∀ x y, D x y = (if x = z then D z y else 0) + (if y = z then D x z else 0) := by
    intro x y
    by_cases hx : x = z <;> by_cases hy : y = z
    · subst hx; subst hy; simp [hz]
    · subst hx; simp [hy]
    · subst hy; simp [hx]
    · simp [hx, hy, h0 x y hx hy]
  calc ∑ x, ∑ y, D x y
      = ∑ x, ∑ y, ((if x = z then D z y else 0) + (if y = z then D x z else 0)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h x y
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true]
        congr 1
        rw [Finset.sum_comm]
        simp

end ListUpdate
