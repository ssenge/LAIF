import Mathlib

/-!
Inclusion-exclusion in characteristic two: the sum over subsets `J` of the label set of the
product of the sums over labels outside `J` is the sum over bijective labelings.
-/

namespace U01C5

open Finset

variable {R : Type*} [CommRing R] [CharP R 2]
variable {δ L : Type*} [Fintype δ] [DecidableEq δ] [Fintype L] [DecidableEq L]

lemma two_pow_eq_zero (k : ℕ) (hk : k ≠ 0) : (2 : R) ^ k = 0 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  rw [h2, zero_pow hk]

/-- Sum over subsets of the label set of the product of sums of rows outside the subset. -/
theorem ie_char_two (M : δ → L → R) (hcard : Fintype.card δ = Fintype.card L) :
    ∑ J : Finset L, ∏ d, ∑ l ∈ Jᶜ, M d l =
      ∑ f ∈ (Finset.univ.filter fun f : δ → L => Function.Bijective f), ∏ d, M d (f d) := by
  have step1 : ∀ J : Finset L, ∏ d, ∑ l ∈ Jᶜ, M d l =
      ∑ f : δ → L, if (∀ d, f d ∉ J) then ∏ d, M d (f d) else 0 := by
    intro J
    rw [Finset.prod_univ_sum]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext f
    simp [Fintype.mem_piFinset]
  simp_rw [step1]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  have : ∑ J : Finset L, (if (∀ d, f d ∉ J) then ∏ d, M d (f d) else 0)
      = ((Finset.univ.filter fun J : Finset L => ∀ d, f d ∉ J).card : R) * ∏ d, M d (f d) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [this]
  have hset : (Finset.univ.filter fun J : Finset L => ∀ d, f d ∉ J) =
      (Finset.univ.image f)ᶜ.powerset := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_iff, Finset.mem_compl, Finset.mem_image]
    constructor
    · intro h l hl ⟨d, hd⟩; exact h d (hd ▸ hl)
    · intro h d hd; exact h hd ⟨d, rfl⟩
  rw [hset, Finset.card_powerset, Finset.card_compl, Nat.cast_pow]
  by_cases hb : Function.Bijective f
  · have himg : Finset.univ.image f = Finset.univ := by
      ext l; simp [hb.2 l]
    rw [himg, Finset.card_univ, Nat.sub_self]
    rw [if_pos hb]; simp
  · have hns : ¬ Function.Surjective f := fun hs =>
      hb ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hs, hcard⟩)
    have hlt : (Finset.univ.image f).card < Fintype.card L := by
      rw [← Finset.card_univ]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun h => hns fun l => ?_⟩
      have : l ∈ Finset.univ.image f := h ▸ Finset.mem_univ l
      simpa using this
    have hk : Fintype.card L - (Finset.univ.image f).card ≠ 0 := by omega
    rw [Nat.cast_ofNat, two_pow_eq_zero _ hk, zero_mul]
    rw [if_neg hb]

/-- Two equal rows make the bijective-labeling sum vanish in characteristic two. -/
theorem sum_bij_eq_zero_of_row_eq (M : δ → L → R) (d1 d2 : δ) (hne : d1 ≠ d2) (hrow : M d1 = M d2) :
    ∑ f ∈ (Finset.univ.filter fun f : δ → L => Function.Bijective f), ∏ d, M d (f d) = 0 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  refine Finset.sum_involution (fun f _ => f ∘ Equiv.swap d1 d2) ?_ ?_ ?_ ?_
  · intro f hf
    have hprod : ∏ d, M d ((f ∘ Equiv.swap d1 d2) d) = ∏ d, M d (f d) := by
      rw [← Equiv.prod_comp (Equiv.swap d1 d2) (fun d => M d ((f ∘ Equiv.swap d1 d2) d))]
      refine Finset.prod_congr rfl fun d _ => ?_
      simp only [Function.comp_apply, Equiv.swap_apply_self]
      have hrw : M (Equiv.swap d1 d2 d) = M d := by
        by_cases h1 : d = d1
        · subst h1; simp [hrow]
        · by_cases h3 : d = d2
          · subst h3; simp [hrow]
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h3]
      rw [hrw]
    rw [hprod]
    linear_combination (∏ d, M d (f d)) * h2
  · intro f hf _ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have := congrFun h d1
    simp only [Function.comp_apply, Equiv.swap_apply_left] at this
    exact hne (hf.1 this).symm
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact hf.comp (Equiv.swap d1 d2).bijective
  · intro f _
    ext d; simp

end U01C5
