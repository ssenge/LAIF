import Mathlib
import U01ZB_KPath

/-!
# Labelled walks with `6 t` vertices

A labelled walk has `6 t` vertices, labels in `Fin (3 t)` on the vertices of colour 1 and labels in
`Fin t` on the edges with both ends of colour 2.  For every admissible colouring of a path the
labels exist: the colour 1 positions, respectively the inside-colour-2 edge positions, are labelled
in increasing order.
-/

namespace U01M5

open Finset
open scoped Classical

/-- A walk with `6 t` vertices, a label in `Fin (3 t)` for each position and a label in `Fin t`
for the edge leaving each position. -/
structure LWalk (V : Type*) (t : ℕ) where
  w : Fin (6 * t) → V
  κ : Fin (6 * t) → Option (Fin (3 * t))
  lam : Fin (6 * t) → Option (Fin t)

variable {V : Type*} {t : ℕ}

/-- Positions of colour 1 (`true`). -/
def V1pos (π : V → Bool) (x : LWalk V t) : Finset (Fin (6 * t)) :=
  Finset.univ.filter (fun i => π (x.w i) = true)

/-- Positions whose edge to the next position has both ends of colour 2. -/
def E2pos (π : V → Bool) (x : LWalk V t) : Finset (Fin (6 * t)) :=
  Finset.univ.filter (fun i => ∃ h : i.1 + 1 < 6 * t,
    π (x.w i) = false ∧ π (x.w ⟨i.1 + 1, h⟩) = false)

/-- Admissible labelling for the colouring `π`. -/
def Adm (t : ℕ) (π : V → Bool) (x : LWalk V t) : Prop :=
  (V1pos π x).card = 3 * t ∧ (E2pos π x).card = t ∧
  (∀ i, (x.κ i).isSome = true ↔ i ∈ V1pos π x) ∧
  (∀ i, (x.lam i).isSome = true ↔ i ∈ E2pos π x) ∧
  Set.InjOn x.κ (V1pos π x : Set (Fin (6 * t))) ∧
  Set.InjOn x.lam (E2pos π x : Set (Fin (6 * t)))

/-- A walk from `s` in `G` without repeated vertices. -/
def SolW [NeZero t] (G : SimpleGraph V) (s : V) (x : LWalk V t) : Prop :=
  Function.Injective x.w ∧ x.w 0 = s ∧
  ∀ i (h : i + 1 < 6 * t), G.Adj (x.w ⟨i, by omega⟩) (x.w ⟨i + 1, h⟩)

/-! ### Labelling a finite set of positions in increasing order -/

/-- The rank of `i` in `S`, as a label in `Fin m`, when `S` has `m` elements. -/
def rankLab {n m : ℕ} (S : Finset (Fin n)) (hm : S.card = m) (i : Fin n) : Option (Fin m) :=
  if h : i ∈ S then
    some ⟨(S.filter (· < i)).card, by
      rw [← hm]
      exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hs => by
        have := hs h
        simp at this⟩⟩
  else none

theorem rankLab_isSome {n m : ℕ} (S : Finset (Fin n)) (hm : S.card = m) (i : Fin n) :
    (rankLab S hm i).isSome = true ↔ i ∈ S := by
  unfold rankLab
  split_ifs with h <;> simp [h]

theorem rankLab_injOn {n m : ℕ} (S : Finset (Fin n)) (hm : S.card = m) :
    Set.InjOn (rankLab S hm) (S : Set (Fin n)) := by
  have key : ∀ i ∈ S, ∀ j ∈ S, i < j → rankLab S hm i ≠ rankLab S hm j := by
    intro i hi j hj hij he
    unfold rankLab at he
    rw [dif_pos hi, dif_pos hj] at he
    simp only [Option.some.injEq, Fin.mk.injEq] at he
    have hss : S.filter (· < i) ⊂ S.filter (· < j) := by
      refine ⟨fun a ha => ?_, fun hs => ?_⟩
      · simp only [Finset.mem_filter] at ha ⊢
        exact ⟨ha.1, lt_trans ha.2 hij⟩
      · have := hs (Finset.mem_filter.2 ⟨hi, hij⟩)
        simp at this
    exact absurd he (Finset.card_lt_card hss).ne
  intro i hi j hj he
  rcases lt_trichotomy i j with h | h | h
  · exact absurd he (key i hi j hj h)
  · exact h
  · exact absurd he.symm (key j hj i hi h)

/-! ### Counting -/

theorem count_true_ofFn : ∀ {n : ℕ} (σ : Fin n → Bool),
    (List.ofFn σ).count true = (Finset.univ.filter (fun i => σ i = true)).card
  | 0, σ => by simp
  | n + 1, σ => by
    have ih := count_true_ofFn (fun i : Fin n => σ i.succ)
    rw [List.ofFn_succ, List.count_cons, ih, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ]
    cases h : σ 0 <;> simp [h, add_comm]

/-- Pair count of a list, with the sum over positions. -/
theorem ffC_eq : ∀ (l : List Bool) (c : Bool),
    U01ZB.ffC c l = (if c = false ∧ l.getD 0 true = false then 1 else 0) +
      ∑ j ∈ Finset.range l.length,
        (if l.getD j true = false ∧ l.getD (j + 1) true = false then 1 else 0)
  | [], c => by simp [U01ZB.ffC]
  | y :: r, c => by
    rw [U01ZB.ffC, ffC_eq r y, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring

end U01M5
