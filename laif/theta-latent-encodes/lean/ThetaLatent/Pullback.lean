import Mathlib

/-!
# Gradient steps in the latent space of a decoder

For a decoder `D` with Jacobian `J` at `z` and a loss `L` with gradient `g` at `D z`, the gradient of `L ∘ D` at `z`
is `Jᵀ g`. A gradient step `z ↦ z - η Jᵀ g` changes the decoded point to first order by `-η J Jᵀ g`, the gradient
preconditioned by the positive semidefinite operator `J Jᵀ`, and changes the loss to first order by `-η ‖Jᵀ g‖²`.
-/

open InnerProductSpace

namespace ThetaLatent

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The gradient of the loss in latent space is the adjoint of the Jacobian applied to the weight-space gradient. -/
theorem hasGradientAt_comp {D : E → F} {L : F → ℝ} {J : E →L[ℝ] F} {z : E} {g : F}
    (hD : HasFDerivAt D J z) (hL : HasGradientAt L g (D z)) :
    HasGradientAt (L ∘ D) (ContinuousLinearMap.adjoint J g) z := by
  have h := HasFDerivAt.comp z hL hD
  have e : toDual ℝ E (ContinuousLinearMap.adjoint J g) = (toDual ℝ F g).comp J := by
    ext v
    simp [ContinuousLinearMap.adjoint_inner_left]
  have h2 : HasFDerivAt (L ∘ D) (toDual ℝ E (ContinuousLinearMap.adjoint J g)) z := by
    rw [e]; exact h
  exact h2

/-- First-order change of the loss along a latent gradient step: `⟨g, J (-η Jᵀ g)⟩ = -η ‖Jᵀ g‖²`. -/
theorem loss_change_latent_step (J : E →L[ℝ] F) (g : F) (η : ℝ) :
    inner ℝ g (J ((-η) • ContinuousLinearMap.adjoint J g)) = -η * ‖ContinuousLinearMap.adjoint J g‖ ^ 2 := by
  rw [← ContinuousLinearMap.adjoint_inner_left, inner_smul_right, real_inner_self_eq_norm_sq]

/-- The weight-space step induced by a latent gradient step is the gradient preconditioned by `J Jᵀ`. -/
theorem weight_step (J : E →L[ℝ] F) (g : F) (η : ℝ) :
    J ((-η) • ContinuousLinearMap.adjoint J g) = (-η) • (J.comp (ContinuousLinearMap.adjoint J)) g := by
  simp

/-- The preconditioner `J Jᵀ` is positive semidefinite. -/
theorem precond_nonneg (J : E →L[ℝ] F) (g : F) :
    0 ≤ inner ℝ g ((J.comp (ContinuousLinearMap.adjoint J)) g) := by
  have : inner ℝ g ((J.comp (ContinuousLinearMap.adjoint J)) g) = ‖ContinuousLinearMap.adjoint J g‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  rw [this]; positivity

/-- Strict decrease when the latent gradient does not vanish. -/
theorem loss_change_neg (J : E →L[ℝ] F) (g : F) {η : ℝ} (hη : 0 < η) (hg : ContinuousLinearMap.adjoint J g ≠ 0) :
    inner ℝ g (J ((-η) • ContinuousLinearMap.adjoint J g)) < 0 := by
  rw [loss_change_latent_step]
  have : 0 < ‖ContinuousLinearMap.adjoint J g‖ ^ 2 := by positivity
  nlinarith

/-- Non-vacuity: the hypotheses of `hasGradientAt_comp` hold for the identity decoder on the reals and `L y = y²`. -/
example (z : ℝ) : HasGradientAt ((fun y : ℝ => y ^ 2) ∘ (id : ℝ → ℝ))
    (ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ ℝ) (2 * z)) z := by
  have hD : HasFDerivAt (id : ℝ → ℝ) (ContinuousLinearMap.id ℝ ℝ) z := hasFDerivAt_id z
  have hL : HasGradientAt (fun y : ℝ => y ^ 2) (2 * z) (id z) := by
    simpa using (hasDerivAt_pow 2 z).hasGradientAt
  exact hasGradientAt_comp hD hL

end ThetaLatent
