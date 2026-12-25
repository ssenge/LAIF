import ReplayStochastic.Counting
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset

/-!
# The closure learner in the replay setting

Nature shows in round `t` a point `x t` and a label `y t`, which is the true label or the label of
an earlier hypothesis. The points of the mistakes form a free sequence inside the target.
-/

namespace ReplayStochastic

variable {α : Type*}

open Classical in
/-- Hypotheses of the closure learner on the points `x` and the labels `y`. -/
noncomputable def hyp (H : Set (Set α)) (x : ℕ → α) (y : ℕ → Prop) : ℕ → Set α
  | 0 => clos H ∅
  | t + 1 => if y t ∧ x t ∉ hyp H x y t then clos H (insert (x t) (hyp H x y t)) else hyp H x y t

/-- Every label of the first `T` rounds is the truth or the label of an earlier hypothesis. -/
def Legal (H : Set (Set α)) (f : Set α) (x : ℕ → α) (y : ℕ → Prop) (T : ℕ) : Prop :=
  ∀ t < T, (y t ↔ x t ∈ f) ∨ ∃ i < t, (y t ↔ x t ∈ hyp H x y i)

/-- Round `t` is a mistake: the true label is shown and differs from the prediction. -/
def Mistake (H : Set (Set α)) (f : Set α) (x : ℕ → α) (y : ℕ → Prop) (t : ℕ) : Prop :=
  (y t ↔ x t ∈ f) ∧ ¬ (y t ↔ x t ∈ hyp H x y t)

open Classical in
/-- Number of mistakes of the closure learner in the first `T` rounds. -/
noncomputable def mistakes (H : Set (Set α)) (f : Set α) (x : ℕ → α) (y : ℕ → Prop) (T : ℕ) : ℕ :=
  ((Finset.range T).filter (Mistake H f x y)).card

lemma clos_subset {H : Set (Set α)} {S h : Set α} (hh : h ∈ H) (hS : S ⊆ h) : clos H S ⊆ h :=
  fun _ hx => hx h ⟨hh, hS⟩

section
variable {H : Set (Set α)} (hH : InterClosed H) {f : Set α} (hf : f ∈ H) {x : ℕ → α}
  {y : ℕ → Prop} {T : ℕ}

lemma hyp_step (t : ℕ) : hyp H x y t ⊆ hyp H x y (t + 1) := by
  rw [hyp]
  split_ifs
  · exact (Set.subset_insert _ _).trans (subset_clos H _)
  · exact subset_rfl

lemma hyp_mono : Monotone (hyp H x y) := monotone_nat_of_le_succ hyp_step

include hH hf in
/-- The hypotheses stay in the class and below the target. -/
lemma hyp_inv (hl : Legal H f x y T) : ∀ t ≤ T, hyp H x y t ∈ H ∧ hyp H x y t ⊆ f
  | 0, _ => ⟨clos_mem hH hf (Set.empty_subset _), clos_subset hf (Set.empty_subset _)⟩
  | t + 1, ht => by
      have ih := hyp_inv hl t (by omega)
      rw [hyp]
      split_ifs with hc
      · have hxf : x t ∈ f := by
          rcases hl t (by omega) with h | ⟨i, hi, h⟩
          · exact h.1 hc.1
          · exact absurd (hyp_mono hi.le (h.1 hc.1)) hc.2
        have hs := Set.insert_subset hxf ih.2
        exact ⟨clos_mem hH hf hs, clos_subset hf hs⟩
      · exact ih

include hH hf in
/-- A mistake is a true positive label on a point outside the current hypothesis. -/
lemma mistake_pos (hl : Legal H f x y T) {t : ℕ} (ht : t < T) (hm : Mistake H f x y t) :
    y t ∧ x t ∈ f ∧ x t ∉ hyp H x y t := by
  have hsub := (hyp_inv hH hf hl t ht.le).2
  by_cases hy : y t
  · exact ⟨hy, hm.1.1 hy, fun h => hm.2 ⟨fun _ => h, fun _ => hy⟩⟩
  · exact absurd ⟨fun h => absurd h hy, fun h => hm.1.2 (hsub h)⟩ hm.2

include hH hf in
/-- Any mistakes, listed from the newest to the oldest, form a free sequence inside the target. -/
theorem free_of_mistakes (hl : Legal H f x y T) {k : ℕ} {i : Fin k → ℕ} (hi : StrictAnti i)
    (hT : ∀ j, i j < T) (hm : ∀ j, Mistake H f x y (i j)) :
    Free H (x ∘ i) ∧ ∀ j, (x ∘ i) j ∈ f := by
  refine ⟨fun j hc => ?_, fun j => (mistake_pos hH hf hl (hT j) (hm j)).2.1⟩
  refine (mistake_pos hH hf hl (hT j) (hm j)).2.2
    (clos_subset (hyp_inv hH hf hl _ (hT j).le).1 ?_ hc)
  rintro _ ⟨l, hl', rfl⟩
  have hml := mistake_pos hH hf hl (hT l) (hm l)
  refine hyp_mono (Nat.succ_le_of_lt (hi hl')) ?_
  rw [Nat.succ_eq_add_one, hyp, ite_eq_left ⟨hml.1, hml.2.2⟩]
  exact subset_clos H _ (Set.mem_insert _ _)

end

/-- `x` has a free subsequence of length `k` among its first `T` points, inside a member of `H`. -/
def HasFree (H : Set (Set α)) (T k : ℕ) (x : ℕ → α) : Prop :=
  ∃ s ∈ (Finset.range T).powersetCard k, ∃ hs : s.card = k,
    Free H (fun j => x (s.orderEmbOfFin hs j.rev)) ∧
      ∃ h ∈ H, ∀ j : Fin k, x (s.orderEmbOfFin hs j.rev) ∈ h

open Classical in
/-- Number of lengths `1 ≤ k ≤ T` for which `x` has a free subsequence. It depends only on the
points, not on the labels. -/
noncomputable def freeLen (H : Set (Set α)) (T : ℕ) (x : ℕ → α) : ℕ :=
  ((Finset.Icc 1 T).filter fun k => HasFree H T k x).card

/-- Whatever labels nature shows, the closure learner makes at most `freeLen` mistakes. -/
theorem mistakes_le_freeLen {H : Set (Set α)} (hH : InterClosed H) {f : Set α} (hf : f ∈ H)
    {x : ℕ → α} {y : ℕ → Prop} {T : ℕ} (hl : Legal H f x y T) :
    mistakes H f x y T ≤ freeLen H T x := by
  classical
  set M := (Finset.range T).filter (Mistake H f x y) with hM
  have hsub : Finset.Icc 1 M.card ⊆ (Finset.Icc 1 T).filter fun k => HasFree H T k x := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨s, hsM, hs⟩ := Finset.exists_subset_card_eq hk.2
    have hMT : M.card ≤ T := by simpa using Finset.card_filter_le (Finset.range T) (Mistake H f x y)
    have hsT : s ⊆ Finset.range T := hsM.trans (Finset.filter_subset _ _)
    have hmem : ∀ j : Fin k, s.orderEmbOfFin hs j.rev ∈ s := fun j => s.orderEmbOfFin_mem hs _
    have := free_of_mistakes hH hf hl (i := fun j : Fin k => s.orderEmbOfFin hs j.rev)
      (fun a b hab => (s.orderEmbOfFin hs).strictMono (Fin.rev_lt_rev.2 hab))
      (fun j => Finset.mem_range.1 (hsT (hmem j)))
      (fun j => (Finset.mem_filter.1 (hsM (hmem j))).2)
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hk.1, hk.2.trans hMT⟩, s,
      Finset.mem_powersetCard.2 ⟨hsT, hs⟩, hs, this.1, f, hf, this.2⟩
  simpa [mistakes, freeLen] using Finset.card_le_card hsub

end ReplayStochastic
