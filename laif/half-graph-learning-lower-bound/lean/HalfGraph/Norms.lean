import HalfGraph.Adversary

namespace HalfGraph

open Matrix Finset
open scoped RealInnerProductSpace

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A matrix with a positive constant row sum has spectral norm at least that row sum. -/
theorem specNorm_ge_of_rowsum [Nonempty X] (A : Matrix X X ℝ) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ x, ∑ y, A x y = R) : R ≤ specNorm A := by
  let v : EuclideanSpace ℝ X := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hv : 0 < ‖v‖ := by
    rw [norm_pos_iff]
    intro h0
    have := congrArg (fun w : EuclideanSpace ℝ X => w (Classical.arbitrary X)) h0
    simp [v] at this
  have key : toEuclideanCLM (n := X) (𝕜 := ℝ) A v = R • v := by
    ext x
    simp [v, Matrix.mulVec, dotProduct, h x]
  have := (toEuclideanCLM (n := X) (𝕜 := ℝ) A).le_opNorm v
  rw [key, norm_smul, Real.norm_of_nonneg hR] at this
  exact le_of_mul_le_mul_right this hv

/-- A bilinear bound gives a spectral norm bound. -/
theorem specNorm_le_of_bilinear (A : Matrix X X ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x y : X → ℝ, x ⬝ᵥ A *ᵥ y ≤ C * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2)) :
    specNorm A ≤ C := by
  unfold specNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun z => ?_
  set w := toEuclideanCLM (n := X) (𝕜 := ℝ) A z with hw
  have hn : ∀ u : EuclideanSpace ℝ X, ‖u‖ = Real.sqrt (∑ i, (u i) ^ 2) := by
    intro u; rw [EuclideanSpace.norm_eq]; simp
  have h1 : ‖w‖ ^ 2 = (w : X → ℝ) ⬝ᵥ A *ᵥ (z : X → ℝ) := by
    have : (⟪w, w⟫ : ℝ) = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    rw [← this]
    conv_lhs => rw [hw]
    rw [inner_toEuclideanCLM]
  have h2 := h (w : X → ℝ) (z : X → ℝ)
  rw [← hn w, ← hn z, ← h1] at h2
  by_cases h0 : ‖w‖ = 0
  · rw [h0]; positivity
  · have hp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith [norm_nonneg z]

end HalfGraph
