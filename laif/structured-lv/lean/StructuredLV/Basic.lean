import Mathlib

/-!
# Communities of many species with classes: definitions

Volterra-Lyapunov stability of an interaction matrix and the linear complementarity problem of the long-run means.
-/

namespace StructuredLV

variable {n : Type*} [Fintype n]

/-- `A` is Volterra-Lyapunov stable with the positive weights `θ`. -/
structure IsVL (A : Matrix n n ℝ) (θ : n → ℝ) : Prop where
  pos : ∀ i, 0 < θ i
  neg : ∀ z : n → ℝ, z ≠ 0 → ∑ i, θ i * z i * (A.mulVec z) i < 0

/-- `x` solves the complementarity problem `x ≥ 0`, `γ + A x ≤ 0`, `x_i (γ + A x)_i = 0`. -/
structure IsLCP (A : Matrix n n ℝ) (γ x : n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  rate : ∀ i, γ i + (A.mulVec x) i ≤ 0
  compl : ∀ i, x i * (γ i + (A.mulVec x) i) = 0

end StructuredLV
