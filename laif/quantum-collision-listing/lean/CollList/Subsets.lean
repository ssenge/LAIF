import Mathlib

/-!
# Counting r-subsets that contain a fixed set

For a finite set `D` and `A ⊆ D` with `|A| ≤ r`, the number of `r`-subsets of `D` that contain `A` is
`C(|D| - |A|, r - |A|)`. The ratio to `C(|D|, r)` is the probability that `A` lies in a uniformly random
`r`-subset.
-/

namespace CollList

open Finset

variable {α : Type*} [DecidableEq α]

/-- The `r`-subsets of `D` containing `A` are in bijection with the `(r-|A|)`-subsets of `D \ A`. -/
theorem card_superset_subsets {D A : Finset α} (hA : A ⊆ D) {r : ℕ} (hr : A.card ≤ r) :
    ((D.powersetCard r).filter (fun S => A ⊆ S)).card = (D.card - A.card).choose (r - A.card) := by
  rw [← Finset.card_sdiff_of_subset hA, ← Finset.card_powersetCard (r - A.card) (D \ A)]
  symm
  refine Finset.card_nbij' (fun T => T ∪ A) (fun S => S \ A) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.mem_filter] at hT ⊢
    obtain ⟨hT1, hT2⟩ := hT
    have hdisj : Disjoint T A := by
      rw [Finset.disjoint_left]
      intro x hx hxA
      have := hT1 hx
      simp at this
      exact this.2 hxA
    refine ⟨⟨Finset.union_subset (hT1.trans Finset.sdiff_subset) hA, ?_⟩, Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hdisj]; omega
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.mem_filter] at hS ⊢
    obtain ⟨⟨hS1, hS2⟩, hS3⟩ := hS
    refine ⟨Finset.sdiff_subset_sdiff hS1 le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hS3]; omega
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
    have hdisj : Disjoint T A := by
      rw [Finset.disjoint_left]
      intro x hx hxA
      have := hT.1 hx
      simp at this
      exact this.2 hxA
    simp only
    rw [Finset.union_sdiff_right]
    exact (Finset.sdiff_eq_self_iff_disjoint.2 hdisj)
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.mem_filter] at hS
    simp only
    exact Finset.sdiff_union_of_subset hS.2

end CollList
