import Mathlib

/-!
Determinant of a symmetric matrix in characteristic two: only the involutions contribute.
-/

namespace U01C5

open Matrix Equiv Finset

/-- In characteristic two the determinant of a symmetric matrix is the sum over
involutions of the products along the permutation. -/
theorem det_symm_char_two {R : Type*} [CommRing R] [CharP R 2] {I : Type*} [Fintype I]
    [DecidableEq I] (T : Matrix I I R) (hT : T.IsSymm) :
    T.det = ∑ σ ∈ (Finset.univ.filter fun σ : Perm I => σ * σ = 1), ∏ i, T i (σ i) := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hsign : ∀ σ : Perm I, ((Perm.sign σ : ℤˣ) : R) = 1 := by
    intro σ
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> rw [h]
    · simp
    · simp only [Units.val_neg, Units.val_one]
      linear_combination (-1 : R) * h2
  have hdet : T.det = ∑ σ : Perm I, ∏ i, T i (σ i) := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, hsign σ, one_mul]
    exact Finset.prod_congr rfl fun i _ => hT.apply i (σ i)
  rw [hdet]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Perm I => σ * σ = 1)
    (fun σ => ∏ i, T i (σ i))
  rw [← hsplit]
  have hz : ∑ σ ∈ Finset.univ.filter (fun σ : Perm I => ¬ σ * σ = 1), ∏ i, T i (σ i) = 0 := by
    refine Finset.sum_involution (fun σ _ => σ⁻¹) ?_ ?_ ?_ ?_
    · intro σ hσ
      have hprod : ∏ i, T i (σ⁻¹ i) = ∏ i, T i (σ i) := by
        rw [← Equiv.prod_comp σ (fun i => T i (σ⁻¹ i))]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [show σ⁻¹ (σ i) = i from by simp]
        exact (hT.apply (σ i) i).symm
      rw [hprod]
      have : (2 : R) * ∏ i, T i (σ i) = 0 := by rw [h2, zero_mul]
      linear_combination this
    · intro σ hσ _ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      apply hσ
      have : σ⁻¹ = σ := h
      calc σ * σ = σ⁻¹ * σ := by rw [this]
        _ = 1 := inv_mul_cancel σ
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro h
      apply hσ
      have h' : σ⁻¹ * σ⁻¹ = 1 := h
      have := congrArg (fun τ => τ⁻¹) h'
      simpa using this
    · intro σ _; simp
  rw [hz, add_zero]

end U01C5
