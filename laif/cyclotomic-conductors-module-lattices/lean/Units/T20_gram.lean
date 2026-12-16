import Mathlib

/-!
# Gram determinants: AM-GM bound and independence of the basis
-/

open Matrix

namespace Targets

/-- The determinant of a positive semidefinite real matrix is at most `(trace / r)^r`. -/
theorem det_le_trace_pow {r : ℕ} (hr : 0 < r) (G : Matrix (Fin r) (Fin r) ℝ) (hG : G.PosSemidef) :
    G.det ≤ (G.trace / r) ^ r := by
  have hdet : G.det = ∏ i, hG.1.eigenvalues i := by
    have := hG.1.det_eq_prod_eigenvalues
    exact_mod_cast this
  have htr : G.trace = ∑ i, hG.1.eigenvalues i := by
    have := hG.1.trace_eq_sum_eigenvalues
    exact_mod_cast this
  have hnn : ∀ i, 0 ≤ hG.1.eigenvalues i := hG.eigenvalues_nonneg
  have amgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin r)) (fun _ => (1 : ℝ))
    hG.1.eigenvalues (fun _ _ => zero_le_one) (by simp; exact_mod_cast hr) (fun i _ => hnn i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul] at amgm
  rw [hdet, htr]
  have h0 : 0 ≤ ∏ i, hG.1.eigenvalues i := Finset.prod_nonneg fun i _ => hnn i
  have := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) amgm r
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0] at this
  simpa [inv_mul_cancel₀ (show (r : ℝ) ≠ 0 by exact_mod_cast hr.ne')] using this


/-- The Gram determinant of the images of a `Z`-basis does not depend on the basis. -/
theorem gram_det_basis_eq {V M : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup M] [Module ℤ M] (F : M →ₗ[ℤ] V) {r : ℕ} (b b' : Module.Basis (Fin r) ℤ M) :
    (Matrix.of fun i j => (inner ℝ (F (b' i)) (F (b' j)) : ℝ)).det =
      (Matrix.of fun i j => (inner ℝ (F (b i)) (F (b j)) : ℝ)).det := by
  classical
  set G : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => (inner ℝ (F (b i)) (F (b j)) : ℝ)
  set P : Matrix (Fin r) (Fin r) ℤ := b.toMatrix b' with hP
  have hexp : ∀ j, F (b' j) = ∑ i, (P i j) • F (b i) := by
    intro j
    have h1 := congrArg F (b.sum_repr (b' j))
    rw [map_sum] at h1
    rw [← h1]
    simp [hP, Module.Basis.toMatrix_apply]
  have hG' : (Matrix.of fun i j => (inner ℝ (F (b' i)) (F (b' j)) : ℝ)) =
      (P.map (Int.cast : ℤ → ℝ))ᵀ * G * (P.map (Int.cast : ℤ → ℝ)) := by
    ext i j
    simp only [Matrix.of_apply, hexp, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, G,
      sum_inner, inner_sum, zsmul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have hunit : IsUnit P.det := by
    have : P * (b'.toMatrix b) = 1 := by rw [hP, Module.Basis.toMatrix_mul_toMatrix_flip]
    have h2 := congrArg Matrix.det this
    rw [Matrix.det_mul, Matrix.det_one] at h2
    exact IsUnit.of_mul_eq_one _ h2
  have hsq : ((P.det : ℝ)) * (P.det : ℝ) = 1 := by
    rcases Int.isUnit_iff.1 hunit with h | h <;> simp [h]
  rw [hG', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have : (P.map (Int.cast : ℤ → ℝ)).det = (P.det : ℝ) := by
    exact (RingHom.map_det (Int.castRingHom ℝ) P).symm
  rw [this]
  calc (P.det : ℝ) * G.det * (P.det : ℝ) = ((P.det : ℝ) * (P.det : ℝ)) * G.det := by ring
    _ = G.det := by rw [hsq, one_mul]

end Targets
