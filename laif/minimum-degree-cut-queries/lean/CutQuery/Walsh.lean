import Mathlib

/-!
# Walsh expansion on the Boolean cube and truncation
-/

open Finset

namespace CutQuery

variable {L : ℕ}

/-- The sign `(-1)^b` as a real number. -/
def sgnR (b : Bool) : ℝ := if b then -1 else 1

/-- The Walsh character of `S`. -/
def chi (S : Finset (Fin L)) (h : Fin L → Bool) : ℝ := ∏ ℓ ∈ S, sgnR (h ℓ)

/-- The Walsh coefficient of `f` at `S`. -/
noncomputable def walsh (f : (Fin L → Bool) → ℝ) (S : Finset (Fin L)) : ℝ :=
  ((2 : ℝ) ^ L)⁻¹ * ∑ h, chi S h * f h

theorem sum_chi_mul_chi (x h : Fin L → Bool) :
    ∑ S : Finset (Fin L), chi S x * chi S h = if x = h then (2 : ℝ) ^ L else 0 := by
  classical
  have h1 : ∑ S : Finset (Fin L), chi S x * chi S h = ∏ ℓ, (1 + sgnR (x ℓ) * sgnR (h ℓ)) := by
    rw [prod_one_add, powerset_univ]
    exact sum_congr rfl fun S _ => by simp only [chi, prod_mul_distrib]
  rw [h1]
  split_ifs with hxh
  · subst hxh
    have : ∀ ℓ : Fin L, 1 + sgnR (x ℓ) * sgnR (x ℓ) = 2 := by
      intro ℓ
      cases x ℓ <;> norm_num [sgnR]
    simp [this]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hxh
    refine prod_eq_zero (mem_univ j) ?_
    cases hx : x j <;> cases hh : h j <;> simp_all [sgnR]

theorem walsh_expansion (f : (Fin L → Bool) → ℝ) (h : Fin L → Bool) :
    ∑ S, walsh f S * chi S h = f h := by
  classical
  unfold walsh
  have h1 : ∀ S : Finset (Fin L), ((2 : ℝ) ^ L)⁻¹ * (∑ x, chi S x * f x) * chi S h
      = ((2 : ℝ) ^ L)⁻¹ * ∑ x, f x * (chi S x * chi S h) := by
    intro S
    rw [mul_assoc, sum_mul]
    congr 1
    exact sum_congr rfl fun x _ => by ring
  simp_rw [h1]
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum, sum_chi_mul_chi, mul_ite, mul_zero]
  rw [sum_ite_eq' univ h]
  simp only [mem_univ, if_true]
  field_simp

/-- The multilinear polynomial of the character `S`. -/
noncomputable def chiPoly (S : Finset (Fin L)) : MvPolynomial (Fin L) ℝ :=
  ∏ ℓ ∈ S, (1 - MvPolynomial.C 2 * MvPolynomial.X ℓ)

theorem eval_chiPoly (S : Finset (Fin L)) (h : Fin L → Bool) :
    MvPolynomial.eval (fun i => if h i then (1 : ℝ) else 0) (chiPoly S) = chi S h := by
  unfold chiPoly chi
  rw [map_prod]
  refine prod_congr rfl fun ℓ _ => ?_
  simp only [map_sub, map_one, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, sgnR]
  cases h ℓ <;> norm_num

theorem totalDegree_chiPoly (S : Finset (Fin L)) : (chiPoly S).totalDegree ≤ S.card := by
  unfold chiPoly
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  rw [card_eq_sum_ones]
  refine sum_le_sum fun ℓ _ => ?_
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp

/-- If all Walsh coefficients of level at least `D` decay like `(200 L)^{-|S|}`, then `f` is within `1/100` of a
polynomial of degree at most `D`. -/
theorem exists_poly_truncate (f : (Fin L → Bool) → ℝ) (D : ℕ) (hD : 1 ≤ D) (hL : 1 ≤ L)
    (hw : ∀ S : Finset (Fin L), D ≤ S.card → |walsh f S| ≤ (1 / (200 * L) : ℝ) ^ S.card) :
    ∃ Q : MvPolynomial (Fin L) ℝ, Q.totalDegree ≤ D ∧ ∀ h : Fin L → Bool,
      |MvPolynomial.eval (fun i => if h i then (1 : ℝ) else 0) Q - f h| ≤ 1 / 100 := by
  classical
  refine ⟨∑ S ∈ univ.filter (fun S : Finset (Fin L) => S.card < D), MvPolynomial.C (walsh f S) * chiPoly S,
    ?_, fun h => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun S hS => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (totalDegree_chiPoly S).trans (mem_filter.mp hS).2.le
  · rw [map_sum]
    simp_rw [map_mul, MvPolynomial.eval_C, eval_chiPoly]
    have hsplit := sum_filter_add_sum_filter_not univ (fun S : Finset (Fin L) => S.card < D)
      (fun S => walsh f S * chi S h)
    rw [walsh_expansion] at hsplit
    rw [← hsplit, sub_add_cancel_left, abs_neg]
    set r : ℝ := 1 / (200 * L) with hr
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have hr0 : 0 ≤ r := by positivity
    have h1 : |∑ S ∈ univ.filter (fun S : Finset (Fin L) => ¬ S.card < D), walsh f S * chi S h|
        ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin L) => S ≠ ∅), r ^ S.card := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (g := fun S : Finset (Fin L) => r ^ S.card) fun S hS => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun _ _ _ => pow_nonneg hr0 _)
      · have hc : |chi S h| = 1 := by
          unfold chi
          rw [abs_prod]
          refine prod_eq_one fun ℓ _ => ?_
          cases h ℓ <;> simp [sgnR]
        rw [abs_mul, hc, mul_one]
        exact hw S (by have := (mem_filter.mp hS).2; omega)
      · have h2 := (mem_filter.mp hS).2
        refine mem_filter.mpr ⟨mem_univ _, fun he => h2 ?_⟩
        rw [he, card_empty]
        omega
    have h2 : ∑ S ∈ univ.filter (fun S : Finset (Fin L) => S ≠ ∅), r ^ S.card = (1 + r) ^ L - 1 := by
      have hall : ∑ S : Finset (Fin L), r ^ S.card = (1 + r) ^ L := by
        have := prod_one_add (f := fun _ : Fin L => r) univ
        simp only [prod_const, card_univ, Fintype.card_fin, powerset_univ] at this
        exact this.symm
      rw [filter_ne', sum_erase_eq_sub (mem_univ _), hall, card_empty, pow_zero]
    have h3 : (1 + r) ^ L ≤ Real.exp (1 / 200) := by
      have : (1 / 200 : ℝ) = L * r := by
        rw [hr]
        field_simp
      rw [this, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp r]) L
    have h4 := Real.abs_exp_sub_one_le (x := 1 / 200) (by rw [abs_of_nonneg] <;> norm_num)
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 200)] at h4
    have h5 := (le_abs_self _).trans h4
    linarith

/-- Keep the coordinates of `ξ` selected by `P`, take the others from `V`. -/
def mergeB {ι : Type*} (P : ι → Prop) [DecidablePred P] (ξ V : ι → Bool) : ι → Bool :=
  fun i => if P i then ξ i else V i

/-- Averaging over a uniform point is averaging over its two parts separately. -/
theorem sum_mergeB {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Prop) [DecidablePred P]
    (f : (ι → Bool) → ℝ) :
    ∑ V : ι → Bool, ∑ ξ : ι → Bool, f (mergeB P ξ V) = (2 : ℝ) ^ Fintype.card ι * ∑ U, f U := by
  classical
  let e : (ι → Bool) × (ι → Bool) → (ι → Bool) × (ι → Bool) := fun p => (mergeB P p.2 p.1, mergeB P p.1 p.2)
  have he : Function.Involutive e := by
    intro p
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      by_cases h : P i <;> simp [e, mergeB, h]
  have h1 := Equiv.sum_comp he.toPerm (fun p => f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  change (∑ V, ∑ ξ, f (mergeB P ξ V)) = ∑ U : ι → Bool, ∑ _W : ι → Bool, f U at h1
  rw [h1]
  simp [mul_sum]

end CutQuery
