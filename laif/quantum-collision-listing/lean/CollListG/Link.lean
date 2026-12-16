import CollList
import CollListMain

/-!
# The number of colliding pairs and the class sizes

For a finite domain `D` and a function `f`, the number `K` of colliding pairs (two-element subsets of `D` whose
elements have the same value) equals `∑_u C(c_u, 2)` over the classes `u`, where `c_u` is the number of
preimages of `u` in `D`.
-/

namespace CollListG

open CollList CollListMain
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]

open Classical in
/-- The two-element subsets of `D` that are marked, as a finite set. -/
noncomputable def collPairs (D : Finset α) (f : α → β) : Finset (Finset α) :=
  (D.powersetCard 2).filter (Marked f)

theorem collPairs_eq (D : Finset α) (f : α → β) :
    collPairs D f = (D.image f).biUnion (fun u => (cls D f u).powersetCard 2) := by
  classical
  ext S
  simp only [collPairs, mem_filter, mem_powersetCard, mem_biUnion, mem_image, cls, Marked]
  constructor
  · rintro ⟨⟨hS, hc⟩, x, hx, y, hy, hxy, hf⟩
    refine ⟨f x, ⟨x, hS hx, rfl⟩, ⟨fun z hz => ?_, hc⟩⟩
    have hz' : z = x ∨ z = y := by
      have hxS : ({x, y} : Finset α) ⊆ S := by
        intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
      have hcard : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy
      have := Finset.eq_of_subset_of_card_le hxS (by rw [hcard, hc])
      rw [← this] at hz; simpa using hz
    rcases hz' with rfl | rfl
    · exact mem_filter.2 ⟨hS hz, rfl⟩
    · exact mem_filter.2 ⟨hS hz, hf.symm⟩
  · rintro ⟨u, ⟨a, ha, rfl⟩, hsub, hc⟩
    refine ⟨⟨fun z hz => (mem_filter.1 (hsub hz)).1, hc⟩, ?_⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hc
    refine ⟨x, by simp, y, by simp, hxy, ?_⟩
    have hx := (mem_filter.1 (hsub (by simp : x ∈ ({x, y} : Finset α)))).2
    have hy := (mem_filter.1 (hsub (by simp : y ∈ ({x, y} : Finset α)))).2
    rw [hx, hy]

/-- **Link between `K` and the class sizes.** The number of colliding pairs is `∑_u C(c_u, 2)`. -/
theorem collPairs_card (D : Finset α) (f : α → β) :
    (collPairs D f).card = ∑ u ∈ D.image f, (cls D f u).card.choose 2 := by
  classical
  rw [collPairs_eq, card_biUnion]
  · simp [card_powersetCard]
  · intro u _ v _ huv
    rw [Function.onFun, Finset.disjoint_left]
    intro S hS hS'
    rw [mem_powersetCard] at hS hS'
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨x, hx⟩ := hne
    exact huv ((mem_filter.1 (hS.1 hx)).2.symm.trans (mem_filter.1 (hS'.1 hx)).2)

theorem pairCount_eq_card (D : Finset α) (f : α → β) :
    pairCount D f = ((collPairs D f).card : ℝ) := by
  rw [collPairs_card, pairCount]; push_cast; rfl

theorem collPairs_card_eq_markedCount (D : Finset α) (f : α → β) :
    (collPairs D f).card = markedCount D f 2 := by
  unfold collPairs markedCount
  congr

/-- Only the classes contribute. -/
theorem collPairs_card_classes (D : Finset α) (f : α → β) :
    (collPairs D f).card = ∑ u ∈ classes D f, (cls D f u).card.choose 2 := by
  classical
  rw [collPairs_card]
  symm
  apply Finset.sum_subset
  · intro u hu; simp only [classes, mem_filter] at hu; exact hu.1
  · intro u hu hnu
    have : ¬ 2 ≤ (cls D f u).card := fun h => hnu (by simp only [classes, mem_filter]; exact ⟨hu, h⟩)
    exact Nat.choose_eq_zero_of_lt (by unfold cls at this ⊢; omega)

/-- Each class has at least one colliding pair, so the number of classes is at most `K`. -/
theorem classes_card_le_collPairs (D : Finset α) (f : α → β) :
    (classes D f).card ≤ (collPairs D f).card := by
  rw [collPairs_card_classes]
  calc (classes D f).card = ∑ _u ∈ classes D f, 1 := by simp
    _ ≤ _ := by
      refine sum_le_sum fun u hu => ?_
      have : 2 ≤ (cls D f u).card := by simp only [classes, mem_filter, cls] at hu ⊢; exact hu.2
      exact Nat.choose_pos this

/-- Each class has at most twice as many elements as pairs, so the elements in classes number at most `2K`. -/
theorem classElems_le (D : Finset α) (f : α → β) :
    ∑ u ∈ classes D f, (cls D f u).card ≤ 2 * (collPairs D f).card := by
  rw [collPairs_card_classes, mul_sum]
  refine sum_le_sum fun u hu => ?_
  have h2 : 2 ≤ (cls D f u).card := by simp only [classes, mem_filter, cls] at hu ⊢; exact hu.2
  have := removed_pairs (c := (cls D f u).card) h2
  exact_mod_cast this

end CollListG
