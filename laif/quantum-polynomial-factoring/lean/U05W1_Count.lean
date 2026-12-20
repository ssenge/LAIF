import U05W1_Defs

/-!
# Counting monic polynomials by shape
-/

open Polynomial

namespace U05W1

open scoped Classical in
theorem shape_sum {F : Type*} [Field F] (f : F[X]) (hf : f ≠ 0) (hm : f.Monic) :
    (shapeMultiset f).sum = f.natDegree := by
  unfold shapeMultiset
  have h0 : (0 : F[X]) ∉ UniqueFactorizationMonoid.normalizedFactors f := fun h =>
    (UniqueFactorizationMonoid.irreducible_of_normalized_factor 0 h).ne_zero rfl
  have hmon : ∀ g ∈ UniqueFactorizationMonoid.normalizedFactors f, g.Monic := fun g hg => by
    have h1 := UniqueFactorizationMonoid.normalize_normalized_factor g hg
    have h2 := (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg).ne_zero
    rw [← h1]
    exact monic_normalize h2
  have hprod : ∀ t : Multiset F[X], (∀ g ∈ t, g.Monic) → t.prod.Monic := by
    intro t
    induction t using Multiset.induction_on with
    | empty => intro _; simp
    | cons a t ih =>
      intro h
      rw [Multiset.prod_cons]
      exact (h a (Multiset.mem_cons_self a t)).mul (ih fun g hg => h g (Multiset.mem_cons_of_mem hg))
  have heq : (UniqueFactorizationMonoid.normalizedFactors f).prod = f :=
    eq_of_monic_of_associated (hprod _ hmon) hm
      (UniqueFactorizationMonoid.prod_normalizedFactors hf)
  rw [← natDegree_multiset_prod _ h0, heq]

open scoped Classical in
theorem shape_pos {F : Type*} [Field F] (f : F[X]) {a : ℕ} (ha : a ∈ shapeMultiset f) : 0 < a := by
  unfold shapeMultiset at ha
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp ha
  exact natDegree_pos_iff_degree_pos.mpr
    (degree_pos_of_irreducible (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg))

/-- The shape of the monic polynomial with coefficient vector `c`, as a partition of `n`. -/
noncomputable def partOf {F : Type*} [Field F] (n : ℕ) (c : Fin n → F) : Nat.Partition n where
  parts := shapeMultiset (polyOf n c)
  parts_pos := fun {_} h => shape_pos _ h
  parts_sum := by
    rw [shape_sum _ (polyOf_monic n c).ne_zero (polyOf_monic n c), polyOf_natDegree]

theorem count_by_shape (F : Type) [Field F] [Fintype F] (n : ℕ) (τ : ℝ) :
    ((Finset.univ.filter fun c : Fin n → F =>
        Real.log n ^ 2 / 2 + (τ / Real.sqrt 3) * Real.log n * Real.sqrt (Real.log n) <
          Real.log (lcmParts (shapeMultiset (polyOf n c)))).card : ℝ) =
      (Fintype.card F : ℝ) ^ n * ∑ l ∈ Phi n τ, w n F l := by
  classical
  set S := Finset.univ.filter fun c : Fin n → F =>
        Real.log n ^ 2 / 2 + (τ / Real.sqrt 3) * Real.log n * Real.sqrt (Real.log n) <
          Real.log (lcmParts (shapeMultiset (polyOf n c))) with hS
  have hmem : ∀ c : Fin n → F, partOf n c ∈ Phi n τ ↔ c ∈ S := by
    intro c
    simp only [Phi, hS, Finset.mem_filter, Finset.mem_univ, true_and]
    show _ < Real.log (lcmParts (shapeMultiset (polyOf n c))) - _ ↔ _
    constructor <;> intro h <;> (have : τ * Real.log n * Real.sqrt (Real.log n) / Real.sqrt 3 =
        (τ / Real.sqrt 3) * Real.log n * Real.sqrt (Real.log n) := by ring) <;> linarith
  rw [Finset.card_eq_sum_card_fiberwise (f := partOf n) (t := Phi n τ) (fun c hc => (hmem c).mpr hc)]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := by positivity
  unfold w
  rw [mul_div_cancel₀ _ hq.ne']
  rw [← card_poly n (fun f => shapeMultiset f = l.parts)]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, h⟩
    rw [← h]
    rfl
  · intro h
    have hp : partOf n c = l := Nat.Partition.ext h
    exact ⟨(hmem c).mp (hp ▸ hl), hp⟩

end U05W1
