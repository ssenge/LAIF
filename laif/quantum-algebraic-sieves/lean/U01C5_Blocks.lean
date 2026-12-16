import Mathlib

/-!
Sums over subsets of a union of pairwise disjoint blocks factor over the blocks.
-/

namespace U01C5

open Finset

variable {U : Type*} [DecidableEq U]

/-- Splitting a subset of a disjoint union. -/
lemma sum_powerset_union_disjoint {M : Type*} [AddCommMonoid M] (A X : Finset U)
    (h : Disjoint A X) (F : Finset U → Finset U → M) :
    ∑ Y ∈ (A ∪ X).powerset, F (Y ∩ A) (Y ∩ X) =
      ∑ Y1 ∈ A.powerset, ∑ Y2 ∈ X.powerset, F Y1 Y2 := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun Y => (Y ∩ A, Y ∩ X)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro Y hY
    simp only [Finset.mem_powerset, Finset.mem_product] at hY ⊢
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    simp only [Finset.mem_powerset]
    exact Finset.union_subset_union hp.1 hp.2
  · intro Y hY
    simp only [Finset.mem_powerset] at hY
    ext u; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    · intro hu; have := hY hu; rw [Finset.mem_union] at this
      rcases this with h1 | h1
      · exact Or.inl ⟨hu, h1⟩
      · exact Or.inr ⟨hu, h1⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have h1 : (p.1 ∪ p.2) ∩ A = p.1 := by
      ext u; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hu | hu, hA⟩
        · exact hu
        · exact absurd (hp.2 hu) (Finset.disjoint_left.1 h hA)
      · intro hu; exact ⟨Or.inl hu, hp.1 hu⟩
    have h2 : (p.1 ∪ p.2) ∩ X = p.2 := by
      ext u; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hu | hu, hX⟩
        · exact absurd hX (Finset.disjoint_left.1 h (hp.1 hu))
        · exact hu
      · intro hu; exact ⟨Or.inr hu, hp.2 hu⟩
    exact Prod.ext h1 h2
  · intro Y hY
    rfl

/-- Factorisation of sums over subsets of a union of pairwise disjoint blocks. -/
theorem sum_powerset_blocks {M : Type*} [CommSemiring M] (𝒞 : Finset (Finset U))
    (hd : ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, A ≠ B → Disjoint A B) (Φ : Finset U → Finset U → M) :
    ∑ S ∈ (𝒞.biUnion id).powerset, ∏ B ∈ 𝒞, Φ B (S ∩ B) =
      ∏ B ∈ 𝒞, ∑ Y ∈ B.powerset, Φ B Y := by
  induction 𝒞 using Finset.induction_on with
  | empty => simp
  | insert A 𝒞 hA ih =>
    have hd' : ∀ A' ∈ 𝒞, ∀ B ∈ 𝒞, A' ≠ B → Disjoint A' B := fun A' h1 B h2 => hd A' (Finset.mem_insert_of_mem h1) B (Finset.mem_insert_of_mem h2)
    have hAX : Disjoint A (𝒞.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro B hB
      exact hd A (Finset.mem_insert_self _ _) B (Finset.mem_insert_of_mem hB)
        (fun e => hA (e ▸ hB))
    simp only [Finset.prod_insert hA, Finset.biUnion_insert, id]
    have key : ∀ S : Finset U, (S ∩ A) = S ∩ A := fun _ => rfl
    have hinner : ∀ S ∈ (A ∪ 𝒞.biUnion id).powerset,
        Φ A (S ∩ A) * ∏ B ∈ 𝒞, Φ B (S ∩ B) =
          (fun Y1 Y2 => Φ A Y1 * ∏ B ∈ 𝒞, Φ B (Y2 ∩ B)) (S ∩ A) (S ∩ 𝒞.biUnion id) := by
      intro S _
      simp only
      congr 1
      refine Finset.prod_congr rfl fun B hB => ?_
      congr 1
      ext u
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, Finset.mem_biUnion.2 ⟨B, hB, h2⟩⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    rw [Finset.sum_congr rfl hinner,
      sum_powerset_union_disjoint A (𝒞.biUnion id) hAX
        (fun Y1 Y2 => Φ A Y1 * ∏ B ∈ 𝒞, Φ B (Y2 ∩ B))]
    have := ih hd'
    rw [← this, Finset.sum_mul_sum]

end U01C5
