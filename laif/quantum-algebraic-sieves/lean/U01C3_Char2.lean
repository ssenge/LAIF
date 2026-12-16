import Mathlib

/-!
# Subset sums in characteristic two

For a finite index set `X` and a finite set `J` of the same cardinality and weights
`y x j` in a commutative ring of characteristic 2,
`∑_{I ⊆ J} ∏_x ∑_{j ∉ I} y x j` equals the sum over bijections `f : X → J` of `∏_x y x (f x)`.
-/

open Finset

namespace U01C3

variable {R : Type*} [CommRing R] [CharP R 2] {X J : Type*} [Fintype X] [Fintype J]
  [DecidableEq J] [DecidableEq X]

/-- Number of subsets `I` of `J` missing the range of `f`: `2^(|J| - |range f|)`. -/
theorem card_subsets_avoiding (f : X → J) :
    ((univ : Finset (Finset J)).filter (fun I => ∀ x, f x ∉ I)).card
      = 2 ^ (Fintype.card J - (univ.image f).card) := by
  have : ((univ : Finset (Finset J)).filter (fun I => ∀ x, f x ∉ I))
      = (univ.image f)ᶜ.powerset := by
    ext I; simp [Finset.subset_compl_iff_disjoint_left, Finset.disjoint_left]
  rw [this, Finset.card_powerset, Finset.card_compl]

theorem two_pow_eq_zero (m : ℕ) (hm : m ≠ 0) : ((2 : R) ^ m) = 0 := by
  have h2 : (2 : R) = 0 := by
    have := CharP.cast_eq_zero R 2
    simpa using this
  rw [h2, zero_pow hm]

theorem bij_iff_card (hcard : Fintype.card X = Fintype.card J) (f : X → J) :
    Function.Bijective f ↔ Fintype.card J - (univ.image f).card = 0 := by
  rw [Fintype.bijective_iff_surjective_and_card]
  have hle : (univ.image f).card ≤ Fintype.card J := Finset.card_le_univ _
  constructor
  · rintro ⟨hs, -⟩
    have : univ.image f = univ := by
      ext j; simp; exact hs j
    rw [this]; simp
  · intro h
    refine ⟨fun j => ?_, hcard⟩
    have : univ.image f = univ := by
      apply Finset.eq_univ_of_card
      omega
    have hj : j ∈ univ.image f := by rw [this]; exact mem_univ j
    simpa using hj

theorem sum_compl_prod (hcard : Fintype.card X = Fintype.card J) (y : X → J → R) :
    ∑ I : Finset J, ∏ x, ∑ j ∈ Iᶜ, y x j
      = ∑ f : X → J with Function.Bijective f, ∏ x, y x (f x) := by
  classical
  have step : ∀ I : Finset J, ∏ x, ∑ j ∈ Iᶜ, y x j
      = ∑ f : X → J, if (∀ x, f x ∉ I) then ∏ x, y x (f x) else 0 := by
    intro I
    rw [Finset.prod_univ_sum (fun _ : X => Iᶜ) (fun x j => y x j)]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext f; simp [Fintype.mem_piFinset]
  rw [Finset.sum_congr rfl fun I _ => step I, Finset.sum_comm]
  have inner : ∀ f : X → J, ∑ I : Finset J, (if (∀ x, f x ∉ I) then ∏ x, y x (f x) else 0)
      = (2 : R) ^ (Fintype.card J - (univ.image f).card) * ∏ x, y x (f x) := by
    intro f
    rw [← Finset.sum_filter, Finset.sum_const, card_subsets_avoiding f]
    simp [nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun f _ => inner f]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hb : Function.Bijective f
  · have := (bij_iff_card hcard f).1 hb
    rw [if_pos hb, this]; simp
  · have := mt (bij_iff_card hcard f).2 hb
    rw [if_neg hb, two_pow_eq_zero _ this]; simp

end U01C3
