import U05W1_Main

/-!
# Concrete shapes, non-vacuity and a failing case
-/

open Polynomial Filter

namespace U05W1

open scoped Classical in
theorem shape_X_pow_two (F : Type*) [Field F] : shapeMultiset (X ^ 2 : F[X]) = {1, 1} := by
  unfold shapeMultiset
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible (irreducible_X),
    monic_X.normalize_eq_self]
  rw [two_nsmul]
  simp

theorem irr_quad (F : Type*) [Field F] [Fintype F] (h : Fintype.card F = 2) :
    Irreducible (X ^ 2 + X + 1 : F[X]) := by
  have hm : (X ^ 2 + X + 1 : F[X]).Monic := by monicity!
  have hd : (X ^ 2 + X + 1 : F[X]).natDegree = 2 := by compute_degree!
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun a ha => ?_
  have hroot : a ^ 2 + a + 1 = 0 := by
    have := (mem_roots hm.ne_zero).mp ha
    simpa using this
  have h3 : (a + 1) ^ 2 = a + 1 := by
    have := FiniteField.pow_card (a + 1)
    rwa [h] at this
  have : (1 : F) = 0 := by linear_combination hroot - h3
  exact one_ne_zero this

open scoped Classical in
theorem shape_quad (F : Type*) [Field F] [Fintype F] (h : Fintype.card F = 2) :
    shapeMultiset (X ^ 2 + X + 1 : F[X]) = {2} := by
  have hm : (X ^ 2 + X + 1 : F[X]).Monic := by monicity!
  have hd : (X ^ 2 + X + 1 : F[X]).natDegree = 2 := by compute_degree!
  unfold shapeMultiset
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible (irr_quad F h), hm.normalize_eq_self]
  simp [hd]

open scoped Classical in
/-- Over the field with two elements, `X^2 + X + 1` has shape `{2}`. -/
theorem shape_zmod_irr : shapeMultiset (X ^ 2 + X + 1 : (ZMod 2)[X]) = {2} :=
  shape_quad (ZMod 2) (by simp)

open scoped Classical in
theorem shape_sq_char_two (F : Type*) [Field F] [CharP F 2] :
    shapeMultiset (X ^ 2 + 1 : F[X]) = {1, 1} := by
  have hsq : (X ^ 2 + 1 : F[X]) = (X + C 1) ^ 2 := by
    rw [CharTwo.add_sq]
    simp
  have hirr : Irreducible (X + C (1 : F)) := irreducible_of_degree_eq_one (degree_X_add_C 1)
  unfold shapeMultiset
  rw [hsq, UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hirr,
    (monic_X_add_C (1 : F)).normalize_eq_self, two_nsmul]
  simp [natDegree_X_add_C]

open scoped Classical in
/-- Over the field with two elements, `X^2 + 1 = (X + 1)^2` has shape `{1, 1}`. -/
theorem shape_zmod_sq : shapeMultiset (X ^ 2 + 1 : (ZMod 2)[X]) = {1, 1} :=
  shape_sq_char_two (ZMod 2)

theorem lcmParts_two : lcmParts {2} = 2 := by
  unfold lcmParts; decide

theorem lcmParts_one_one : lcmParts {1, 1} = 1 := by
  unfold lcmParts; decide

theorem polyOf_const_zero (F : Type*) [Field F] :
    polyOf 2 (fun _ => (0 : F)) = X ^ 2 := by
  simp [polyOf, Fin.sum_univ_two]

theorem polyOf_const_one (F : Type*) [Field F] :
    polyOf 2 (fun _ => (1 : F)) = X ^ 2 + X + 1 := by
  simp [polyOf, Fin.sum_univ_two]
  ring

/-- At `n = 2`, `q = 2` the shape statistic takes the values `1` and `2`. -/
theorem shapeOrders_two_values :
    ∃ x y : Fin 2 → Fin 2, shapeOrders 2 2 x = 1 ∧ shapeOrders 2 2 y = 2 := by
  have hq : IsPrimePow 2 := Nat.prime_two.isPrimePow
  letI := (fieldOf 2 hq).fld
  letI := (fieldOf 2 hq).fin
  refine ⟨fun _ => (idx (fieldOf 2 hq)).symm 0, fun _ => (idx (fieldOf 2 hq)).symm 1, ?_, ?_⟩
  · rw [shapeOrders_of_pow hq]
    simp only [Equiv.apply_symm_apply]
    rw [polyOf_const_zero, shape_X_pow_two]
    exact lcmParts_one_one
  · rw [shapeOrders_of_pow hq]
    simp only [Equiv.apply_symm_apply]
    rw [polyOf_const_one, shape_quad _ (fieldOf 2 hq).card]
    exact lcmParts_two

/-- Some partition has positive proportion, so [1, Theorem 4] is not a statement about
identically vanishing proportions. -/
theorem w_pos_instance : ∃ (n : ℕ) (l : Nat.Partition n), 0 < w n (ZMod 2) l := by
  refine ⟨2, ⟨{2}, by simp, by simp⟩, ?_⟩
  unfold w
  have hpos : 0 < Nat.card {f : (ZMod 2)[X] // f.Monic ∧ f.natDegree = 2 ∧
      shapeMultiset f = ({2} : Multiset ℕ)} := by
    rw [← card_poly 2 (fun f => shapeMultiset f = ({2} : Multiset ℕ))]
    have : Nonempty {c : Fin 2 → ZMod 2 // shapeMultiset (polyOf 2 c) = ({2} : Multiset ℕ)} :=
      ⟨⟨fun _ => 1, by rw [polyOf_const_one]; exact shape_zmod_irr⟩⟩
    exact Nat.card_pos
  have : (0 : ℝ) < Nat.card {f : (ZMod 2)[X] // f.Monic ∧ f.natDegree = 2 ∧
      shapeMultiset f = ({2} : Multiset ℕ)} := by exact_mod_cast hpos
  positivity

theorem dp_positive_proportion : ¬ ∀ (n : ℕ) (F : Type) [Field F] [Fintype F] (l : Nat.Partition n),
    w n F l ≤ 0 := by
  intro h
  obtain ⟨n, l, hl⟩ := w_pos_instance
  exact absurd (h n (ZMod 2) l) (not_le.mpr hl)

/-- An abstract statistic can violate the tail bound. -/
theorem not_shapeTail_huge : ¬ U05CM.ShapeTail (fun n _ _ => 2 ^ (n ^ 2)) := by
  rintro ⟨c, hc, H⟩
  set τ : ℝ := max 1 (4 * Real.log (2 * c)) with hτ
  have hτ1 : 1 ≤ τ := le_max_left _ _
  have hexp : c * Real.exp (-(τ / 4)) ≤ 1 / 2 := by
    have h1 : Real.log (2 * c) ≤ τ / 4 := by
      have := le_max_right 1 (4 * Real.log (2 * c)); linarith
    have h2 : Real.exp (-(τ / 4)) ≤ 1 / (2 * c) := by
      have h3 : Real.exp (-(τ / 4)) ≤ Real.exp (-Real.log (2 * c)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h4 : Real.exp (-Real.log (2 * c)) = 1 / (2 * c) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      rwa [h4] at h3
    have : c * Real.exp (-(τ / 4)) ≤ c * (1 / (2 * c)) := mul_le_mul_of_nonneg_left h2 hc.le
    calc _ ≤ c * (1 / (2 * c)) := this
      _ = 1 / 2 := by field_simp
  have hev := (H τ hτ1).and ((U05CM.cutoff_eventually τ).and (eventually_ge_atTop 1))
  obtain ⟨n, hn1, hn2, hn3⟩ := hev.exists
  have hq := hn1 2 Nat.prime_two.isPrimePow
  have hlog : Real.log n ^ 2 < Real.log ((2 ^ (n ^ 2) : ℕ) : ℝ) := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn3
    have hl0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn3)
    have hl1 : Real.log n < n / 2 := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ) / 2)
      rw [Real.log_div hn0.ne' (by norm_num)] at this
      have := Real.log_two_lt_d9
      linarith
    have hl2 : Real.log ((2 ^ (n ^ 2) : ℕ) : ℝ) = (n : ℝ) ^ 2 * Real.log 2 := by
      push_cast
      rw [Real.log_pow]
      push_cast; ring
    rw [hl2]
    have := Real.log_two_gt_d9
    nlinarith
  have hall : (Finset.univ.filter fun x : Fin n → Fin 2 =>
      U05CM.cutoff n τ < Real.log (((2 ^ (n ^ 2) : ℕ) : ℝ))) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro x _
    exact lt_of_le_of_lt hn2 hlog
  have hq' := hq
  simp only [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hq'
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  push_cast at hq'
  have : (2 : ℝ) ^ n ≤ 1 / 2 * (2 : ℝ) ^ n := hq'.trans (mul_le_mul_of_nonneg_right hexp hpos.le)
  linarith

end U05W1
