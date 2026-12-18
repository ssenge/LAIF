import Mathlib
import U12L23_Lattice
/-! Determinant of a Gram matrix under a linear map of norm at most `√c` on the span. -/

namespace U12Q1
open Matrix Finset

/-- A positive semidefinite matrix whose quadratic form is at most `c` times the standard one has
determinant at most `c ^ k`. -/
lemma det_le_pow_of_quad {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (hS : S.PosSemidef) (c : ℝ)
    (h : ∀ x : Fin k → ℝ, x ⬝ᵥ (S *ᵥ x) ≤ c * (x ⬝ᵥ x)) : det S ≤ c ^ k := by
  have hH := hS.1
  have hd : det S = ∏ i, hH.eigenvalues i := by
    have := hH.det_eq_prod_eigenvalues
    simpa using this
  rw [hd]
  calc ∏ i, hH.eigenvalues i ≤ ∏ _i : Fin k, c := by
        refine Finset.prod_le_prod₀ (fun i _ => hS.eigenvalues_nonneg i) (fun i _ => ?_)
        rw [hH.eigenvalues_eq i]
        have hv : (⇑(hH.eigenvectorBasis i)) ⬝ᵥ (⇑(hH.eigenvectorBasis i)) = 1 := by
          have h1 := (hH.eigenvectorBasis).orthonormal.1 i
          have h2 := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis i)
          rw [h1] at h2
          simpa [dotProduct, sq, Real.norm_eq_abs, abs_mul_abs_self] using h2.symm
        simpa [hv] using h (⇑(hH.eigenvectorBasis i))
    _ = c ^ k := by simp

/-- Gram determinant bound: if `‖A B x‖² ≤ c ‖B x‖²` for all `x`, then
`det ((A B)ᵀ (A B)) ≤ c^k det (Bᵀ B)`. With `c = 1.44` this is `det Λ₀ ≤ 1.2^{r₀} det L(s)`. -/
theorem gram_det_le {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin k) ℝ)
    (hB : (Bᵀ * B).PosDef) (c : ℝ)
    (h : ∀ x : Fin k → ℝ, (A *ᵥ (B *ᵥ x)) ⬝ᵥ (A *ᵥ (B *ᵥ x)) ≤ c * ((B *ᵥ x) ⬝ᵥ (B *ᵥ x))) :
    det ((A * B)ᵀ * (A * B)) ≤ c ^ k * det (Bᵀ * B) := by
  obtain ⟨Q, R, hQ, hBR, hRs, hdet, -⟩ := U12L23.exists_frame B hB
  set S := Qᵀ * (Aᵀ * A) * Q with hSdef
  have hS : S.PosSemidef := by
    have := (Matrix.posSemidef_conjTranspose_mul_self A).conjTranspose_mul_mul_same Q
    simpa [hSdef, conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using this
  have hq : ∀ x : Fin k → ℝ, x ⬝ᵥ (S *ᵥ x) = (A *ᵥ (Q *ᵥ x)) ⬝ᵥ (A *ᵥ (Q *ᵥ x)) := by
    intro x
    have e : S *ᵥ x = Qᵀ *ᵥ (Aᵀ *ᵥ (A *ᵥ (Q *ᵥ x))) := by
      simp [hSdef, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e, Matrix.dotProduct_mulVec, vecMul_transpose, Matrix.dotProduct_mulVec, vecMul_transpose]
  have hdetR : det (Bᵀ * B) ≠ 0 := hB.det_pos.ne'
  have hR : IsUnit R := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0; apply hdetR; rw [← hdet, h0]; norm_num
  have hSq : ∀ x : Fin k → ℝ, x ⬝ᵥ (S *ᵥ x) ≤ c * (x ⬝ᵥ x) := by
    intro x
    have hRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hR)
    have hBx : B *ᵥ (R⁻¹ *ᵥ x) = Q *ᵥ x := by
      rw [hBR, ← Matrix.mulVec_mulVec]
      have : R *ᵥ (R⁻¹ *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hRinv, Matrix.one_mulVec]
      rw [this]
    have h1 := h (R⁻¹ *ᵥ x)
    rw [hBx] at h1
    have h2 : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
      have e : Qᵀ *ᵥ (Q *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
      calc (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ x)) := by
            symm; rw [Matrix.dotProduct_mulVec, vecMul_transpose]
        _ = x ⬝ᵥ x := by rw [e]
    rw [hq, ← h2]; exact h1
  have hSdet := det_le_pow_of_quad S hS c hSq
  have hG : (A * B)ᵀ * (A * B) = Rᵀ * S * R := by
    rw [hBR]; simp [hSdef, Matrix.mul_assoc, transpose_mul]
  rw [hG, det_mul, det_mul, hRs, ← hdet]
  have : 0 ≤ det R * det R := mul_self_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hSdet this]

end U12Q1
