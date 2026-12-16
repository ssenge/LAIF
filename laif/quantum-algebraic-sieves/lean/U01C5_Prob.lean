import Mathlib
import U01C5_Blocks

/-!
Counting the random partitions for which a fixed packing has a prescribed pattern.
Each point is placed in `U1` when its random label is below `ρ`, among `T` labels.
-/

namespace U01C5

open Finset MvPolynomial

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The random part `U1` determined by labels `r`. -/
def part (T ρ : ℕ) (r : U → Fin T) : Finset U := Finset.univ.filter fun u => (r u : ℕ) < ρ

/-- Number of label assignments producing a given part. -/
theorem card_part_eq (T ρ : ℕ) (hρ : ρ ≤ T) (S : Finset U) :
    (Finset.univ.filter fun r : U → Fin T => part T ρ r = S).card =
      ρ ^ S.card * (T - ρ) ^ (Fintype.card U - S.card) := by
  have hset : (Finset.univ.filter fun r : U → Fin T => part T ρ r = S) =
      Fintype.piFinset (fun u : U => if u ∈ S then Finset.univ.filter (fun i : Fin T => (i : ℕ) < ρ)
        else Finset.univ.filter (fun i : Fin T => ρ ≤ (i : ℕ))) := by
    ext r
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h u
      by_cases hu : u ∈ S
      · rw [if_pos hu]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h' : part T ρ r = S := h
        have : u ∈ part T ρ r := h' ▸ hu
        simpa [part] using this
      · rw [if_neg hu]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hlt
        apply hu
        have h' : part T ρ r = S := h
        rw [← h']; simp [part]; omega
    · intro h
      show part T ρ r = S
      ext u
      have := h u
      by_cases hu : u ∈ S
      · rw [if_pos hu] at this; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp [part, hu, this]
      · rw [if_neg hu] at this; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp [part, hu]; omega
  rw [hset, Fintype.card_piFinset]
  have hc1 : (Finset.univ.filter fun i : Fin T => (i : ℕ) < ρ).card = ρ := by
    rw [Fin.card_filter_val_lt] <;> omega
  have hc2 : (Finset.univ.filter fun i : Fin T => ρ ≤ (i : ℕ)).card = T - ρ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
      (fun i : Fin T => (i : ℕ) < ρ)
    simp only [Finset.card_univ, Fintype.card_fin, not_lt] at this
    omega
  have hprod : ∏ u : U, (if u ∈ S then (Finset.univ.filter fun i : Fin T => (i : ℕ) < ρ)
        else Finset.univ.filter fun i : Fin T => ρ ≤ (i : ℕ)).card
      = ∏ u : U, (if u ∈ S then ρ else T - ρ) := by
    refine Finset.prod_congr rfl fun u _ => ?_
    split_ifs
    · exact hc1
    · exact hc2
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · simp
  · rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    simp [Finset.filter_mem_eq_inter]


/-- The pattern of a family of blocks against a subset `S`: every block meets `S` in at most two
points, and exactly `p0, p1, p2` blocks meet it in `0, 1, 2` points. -/
def EP (ℬ : Finset (Finset U)) (p0 p1 p2 : ℕ) (S : Finset U) : Prop :=
  (∀ A ∈ ℬ, (A ∩ S).card ≤ 2) ∧
  (ℬ.filter fun A => (A ∩ S).card = 0).card = p0 ∧
  (ℬ.filter fun A => (A ∩ S).card = 1).card = p1 ∧
  (ℬ.filter fun A => (A ∩ S).card = 2).card = p2

open scoped Classical in
/-- Counting the label assignments with a prescribed pattern. -/
theorem card_event (ℬ : Finset (Finset U)) (p0 p1 p2 T ρ : ℕ) (hρ : ρ ≤ T) :
    (Finset.univ.filter fun r : U → Fin T => EP ℬ p0 p1 p2 (part T ρ r)).card =
      ∑ S : Finset U, if EP ℬ p0 p1 p2 S then ρ ^ S.card * (T - ρ) ^ (Fintype.card U - S.card) else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := part T ρ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : EP ℬ p0 p1 p2 S
  · rw [if_pos hS, ← card_part_eq T ρ hρ S]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨h ▸ hS, h⟩
  · rw [if_neg hS]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    intro h
    exact hS (h ▸ hr)


lemma EP_inter (ℬ : Finset (Finset U)) (p0 p1 p2 : ℕ) (S : Finset U) :
    EP ℬ p0 p1 p2 S ↔ EP ℬ p0 p1 p2 (S ∩ ℬ.biUnion id) := by
  have h : ∀ A ∈ ℬ, A ∩ (S ∩ ℬ.biUnion id) = A ∩ S := by
    intro A hA
    ext u
    simp only [Finset.mem_inter, Finset.mem_biUnion, id]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, A, hA, h1⟩
  unfold EP
  have e0 : (ℬ.filter fun A => (A ∩ (S ∩ ℬ.biUnion id)).card = 0) = ℬ.filter fun A => (A ∩ S).card = 0 :=
    Finset.filter_congr fun A hA => by rw [h A hA]
  have e1 : (ℬ.filter fun A => (A ∩ (S ∩ ℬ.biUnion id)).card = 1) = ℬ.filter fun A => (A ∩ S).card = 1 :=
    Finset.filter_congr fun A hA => by rw [h A hA]
  have e2 : (ℬ.filter fun A => (A ∩ (S ∩ ℬ.biUnion id)).card = 2) = ℬ.filter fun A => (A ∩ S).card = 2 :=
    Finset.filter_congr fun A hA => by rw [h A hA]
  have e3 : (∀ A ∈ ℬ, (A ∩ (S ∩ ℬ.biUnion id)).card ≤ 2) ↔ ∀ A ∈ ℬ, (A ∩ S).card ≤ 2 :=
    forall₂_congr fun A hA => by rw [h A hA]
  rw [e0, e1, e2, e3]

open scoped Classical in
/-- Marginalisation over the points outside the blocks. -/
theorem sum_marginal (ℬ : Finset (Finset U)) (p0 p1 p2 T ρ : ℕ) (hρ : ρ ≤ T) :
    (∑ S : Finset U, if EP ℬ p0 p1 p2 S then ρ ^ S.card * (T - ρ) ^ (Fintype.card U - S.card) else 0) =
      T ^ (Fintype.card U - (ℬ.biUnion id).card) *
        ∑ Y ∈ (ℬ.biUnion id).powerset,
          (if EP ℬ p0 p1 p2 Y then ρ ^ Y.card * (T - ρ) ^ ((ℬ.biUnion id).card - Y.card) else 0) := by
  set X := ℬ.biUnion id with hX
  have hdis : Disjoint X Xᶜ := disjoint_compl_right
  have hunion : X ∪ Xᶜ = Finset.univ := Finset.union_compl X
  have hcc : Xᶜ.card = Fintype.card U - X.card := by rw [Finset.card_compl]
  have hrew : (∑ S : Finset U, if EP ℬ p0 p1 p2 S then ρ ^ S.card * (T - ρ) ^ (Fintype.card U - S.card) else 0)
      = ∑ S ∈ (X ∪ Xᶜ).powerset, (fun Y1 Y2 : Finset U =>
          if EP ℬ p0 p1 p2 Y1 then (ρ ^ Y1.card * (T - ρ) ^ (X.card - Y1.card)) *
            (ρ ^ Y2.card * (T - ρ) ^ (Xᶜ.card - Y2.card)) else 0) (S ∩ X) (S ∩ Xᶜ) := by
    rw [hunion, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hS1 : (S ∩ X).card + (S ∩ Xᶜ).card = S.card := by
      rw [← Finset.card_union_of_disjoint]
      · rw [← Finset.inter_union_distrib_left, hunion]; simp
      · exact Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right hdis)
    have hle1 : (S ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right
    have hle2 : (S ∩ Xᶜ).card ≤ Xᶜ.card := Finset.card_le_card Finset.inter_subset_right
    have hXc : X.card + Xᶜ.card = Fintype.card U := by rw [hcc]; have := Finset.card_le_univ X; omega
    simp only
    have e1 : S.card = (S ∩ X).card + (S ∩ Xᶜ).card := hS1.symm
    have e2 : Fintype.card U - S.card =
        (X.card - (S ∩ X).card) + (Xᶜ.card - (S ∩ Xᶜ).card) := by omega
    by_cases h : EP ℬ p0 p1 p2 S
    · rw [if_pos h, if_pos ((EP_inter ℬ p0 p1 p2 S).1 h), e2, e1, pow_add, pow_add]; ring
    · rw [if_neg h, if_neg (fun h' => h ((EP_inter ℬ p0 p1 p2 S).2 h'))]
  rw [hrew, sum_powerset_union_disjoint X Xᶜ hdis (fun Y1 Y2 : Finset U =>
          if EP ℬ p0 p1 p2 Y1 then (ρ ^ Y1.card * (T - ρ) ^ (X.card - Y1.card)) *
            (ρ ^ Y2.card * (T - ρ) ^ (Xᶜ.card - Y2.card)) else 0)]
  have hbin : ∑ Y2 ∈ Xᶜ.powerset, ρ ^ Y2.card * (T - ρ) ^ (Xᶜ.card - Y2.card) = T ^ Xᶜ.card := by
    rw [Finset.sum_pow_mul_eq_add_pow]; congr 1; omega
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y1 _ => ?_
  by_cases h : EP ℬ p0 p1 p2 Y1
  · simp only [if_pos h]
    rw [← Finset.mul_sum, hbin, hcc]; ring
  · simp [h]

end U01C5
