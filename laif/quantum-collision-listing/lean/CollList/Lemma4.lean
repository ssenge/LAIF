import CollList.Lemma2

/-!
# Lemma 4: removing the repeated part of a marked subset

For a marked `S` let `X(S)` be the elements of `S` whose value occurs at least twice in `S`, `U(S)` their values and
`D'` the set `D` without every element whose value lies in `U(S)`. For a fixed admissible `X` the map
`S ↦ S \ X` is a bijection from the marked `r`-subsets `S` of `D` with `X(S) = X` onto the unmarked
`(r - |X|)`-subsets of `D'`.
-/

namespace CollList

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The elements of `S` whose value occurs at least twice in `S`. -/
def xset (f : α → β) (S : Finset α) : Finset α := S.filter (fun x => ∃ y ∈ S, y ≠ x ∧ f y = f x)

/-- `D` without all elements whose value is a value of an element of `X`. -/
def restrictDom (D : Finset α) (f : α → β) (X : Finset α) : Finset α :=
  D.filter (fun x => f x ∉ X.image f)

/-- An admissible extraction: nonempty, and every element shares its value with another element of `X`. -/
def Admissible (f : α → β) (X : Finset α) : Prop := X.Nonempty ∧ ∀ x ∈ X, ∃ y ∈ X, y ≠ x ∧ f y = f x

theorem marked_xset_nonempty {f : α → β} {S : Finset α} (h : Marked f S) : (xset f S).Nonempty := by
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := h
  exact ⟨x, by simp only [xset, mem_filter]; exact ⟨hx, y, hy, hxy.symm, hf.symm⟩⟩

theorem xset_admissible {f : α → β} {S : Finset α} (h : Marked f S) : Admissible f (xset f S) := by
  refine ⟨marked_xset_nonempty h, fun x hx => ?_⟩
  simp only [xset, mem_filter] at hx
  obtain ⟨hxS, y, hyS, hyx, hf⟩ := hx
  exact ⟨y, by simp only [xset, mem_filter]; exact ⟨hyS, x, hxS, hyx.symm, hf.symm⟩, hyx, hf⟩

open Classical in
/-- **Lemma 4.** For an admissible `X ⊆ D`, the map `S ↦ S \ X` is a bijection from the marked `r`-subsets
`S` of `D` with `X(S) = X` onto the unmarked `(r - |X|)`-subsets of `D'`. -/
theorem lemma4 {D X : Finset α} {f : α → β} (hX : Admissible f X) (hXD : X ⊆ D) {r : ℕ}
    (hr : X.card ≤ r) :
    ((D.powersetCard r).filter (fun S => Marked f S ∧ xset f S = X)).card =
      (((restrictDom D f X).powersetCard (r - X.card)).filter (fun T => ¬ Marked f T)).card := by
  refine Finset.card_nbij' (fun S => S \ X) (fun T => T ∪ X) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_coe, mem_filter, mem_powersetCard] at hS ⊢
    obtain ⟨⟨hSD, hSc⟩, hM, hSX⟩ := hS
    have hXS : X ⊆ S := by rw [← hSX]; exact filter_subset _ _
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro z hz
      rw [mem_sdiff] at hz
      simp only [restrictDom, mem_filter, Finset.mem_image]
      refine ⟨hSD hz.1, ?_⟩
      rintro ⟨x, hx, hfx⟩
      apply hz.2
      rw [← hSX]
      simp only [xset, mem_filter]
      exact ⟨hz.1, x, hXS hx, fun h => hz.2 (h ▸ hx), hfx⟩
    · rw [Finset.card_sdiff_of_subset hXS]; omega
    · rintro ⟨x, hx, y, hy, hxy, hf⟩
      rw [mem_sdiff] at hx hy
      apply hx.2
      rw [← hSX]
      simp only [xset, mem_filter]
      exact ⟨hx.1, y, hy.1, fun h => hxy h.symm, hf.symm⟩
  · intro T hT
    simp only [Finset.mem_coe, mem_filter, mem_powersetCard] at hT ⊢
    obtain ⟨⟨hTD, hTc⟩, hTM⟩ := hT
    have hdisj : Disjoint T X := by
      rw [Finset.disjoint_left]
      intro z hzT hzX
      have := hTD hzT
      simp only [restrictDom, mem_filter, Finset.mem_image] at this
      exact this.2 ⟨z, hzX, rfl⟩
    have hTD' : T ⊆ D := fun z hz => (mem_filter.1 (hTD hz)).1
    refine ⟨⟨Finset.union_subset hTD' hXD, ?_⟩, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj]; omega
    · obtain ⟨x, hx⟩ := hX.1
      obtain ⟨y, hy, hyx, hf⟩ := hX.2 x hx
      exact ⟨x, mem_union_right _ hx, y, mem_union_right _ hy, hyx.symm, hf.symm⟩
    · ext z
      simp only [xset, mem_filter, mem_union]
      constructor
      · rintro ⟨hz, y, hy, hyz, hf⟩
        rcases hz with hz | hz
        · exfalso
          rcases hy with hy | hy
          · exact hTM ⟨z, hz, y, hy, fun h => hyz h.symm, hf.symm⟩
          · have := hTD hz
            simp only [restrictDom, mem_filter, Finset.mem_image] at this
            exact this.2 ⟨y, hy, hf⟩
        · exact hz
      · intro hz
        obtain ⟨y, hy, hyz, hf⟩ := hX.2 z hz
        exact ⟨Or.inr hz, y, Or.inr hy, hyz, hf⟩
  · intro S hS
    simp only [Finset.mem_coe, mem_filter, mem_powersetCard] at hS
    have hXS : X ⊆ S := by rw [← hS.2.2]; exact filter_subset _ _
    exact Finset.sdiff_union_of_subset hXS
  · intro T hT
    simp only [Finset.mem_coe, mem_filter, mem_powersetCard] at hT
    have hdisj : Disjoint T X := by
      rw [Finset.disjoint_left]
      intro z hzT hzX
      have := hT.1.1 hzT
      simp only [restrictDom, mem_filter, Finset.mem_image] at this
      exact this.2 ⟨z, hzX, rfl⟩
    exact Finset.union_sdiff_cancel_right hdisj

end CollList
