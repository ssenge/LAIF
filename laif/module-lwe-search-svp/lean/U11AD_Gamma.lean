import Mathlib
import U11H2_Model
import U11J_Main

/-!
# The second-moment difference in two forms

`U11H2.Model.Γ` is a linear map of `R^N` defined by its bilinear form
`⟨y, Γ w⟩ = 2π (E[Φ Σ_i ⟨g_i,w⟩⟨g_i,y⟩] / F - E[Σ_i ⟨g_i,w⟩⟨g_i,y⟩])`.
`U11J.Gam Ex Φ` is the matrix with entries `2π (Ex(Φ S_ab) / Ex Φ - Ex(S_ab))`, where
`S = Σ_k g_k g_kᵀ`.  Both carry the factor `2π`, and for the standard orthonormal basis the matrix of
the first is the second, when `Ex` is the expectation of the sample law.
-/

open MeasureTheory

namespace U11AD

/-- The Euclidean space `R^N`. -/
abbrev EN (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The acceptance function of the model, read on coordinate samples. -/
noncomputable def phiCoord {N : ℕ} (D : U11H2.Model (EN N)) : U11J.Samp D.m N → ℝ :=
  fun g => D.Φ (fun k => WithLp.toLp 2 (g k))

/-- The matrix of a linear map of `R^N` in the standard orthonormal basis. -/
noncomputable def matOf {N : ℕ} (f : EN N →ₗ[ℝ] EN N) : Matrix (Fin N) (Fin N) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin N) ℝ).toBasis f

theorem matOf_apply {N : ℕ} (f : EN N →ₗ[ℝ] EN N) (a b : Fin N) :
    matOf f a b = inner ℝ (EuclideanSpace.single a (1 : ℝ)) (f (EuclideanSpace.single b 1)) := by
  unfold matOf
  rw [LinearMap.toMatrix_apply]
  simp [EuclideanSpace.inner_single_left]

/-- `[D4]` The matrix of `U11H2.Model.Γ` in the standard orthonormal basis is `U11J.Gam`, when the
functional `Ex` computes the expectations of the sample law on the three families of integrands
`Φ`, `Φ S_ab` and `S_ab`. -/
theorem gam_eq_Gamma {N : ℕ} (D : U11H2.Model (EN N))
    (Ex : (U11J.Samp D.m N → ℝ) →ₗ[ℝ] ℝ)
    (hF : Ex (phiCoord D) = D.F)
    (hΦS : ∀ a b, Ex (fun g => phiCoord D g * U11J.Smat g a b) =
      ∫ g, D.Φ g * ∑ i, g i a * g i b ∂(Measure.pi fun _ : Fin D.m => D.μ))
    (hS : ∀ a b, Ex (fun g => U11J.Smat g a b) =
      ∫ g, ∑ i, g i a * g i b ∂(Measure.pi fun _ : Fin D.m => D.μ)) :
    matOf D.Γ = U11J.Gam Ex (phiCoord D) := by
  ext a b
  rw [matOf_apply, D.hΓ]
  simp only [U11J.Gam, Matrix.of_apply, hF, hΦS, hS, U11H2.Model.F]
  simp [EuclideanSpace.inner_single_right, mul_comm]

/-- The factor `2π` is needed: if the bracket is nonzero, the same expression without it differs. -/
theorem gam_factor_needed {x : ℝ} (hx : x ≠ 0) : x ≠ 2 * Real.pi * x := by
  intro h
  have : (1 - 2 * Real.pi) * x = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith [Real.pi_gt_three]
  · exact hx h1

end U11AD
