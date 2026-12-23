import Mathlib

/-!
# Uninvadable equilibria of Lotka-Volterra communities: definitions

`x = (1 + K G x)_+`, the homogeneous problem, the determinant on the support, and the exponent of the first moment.
-/

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory Set

variable {n : ℕ}

/-- `x` solves `x = (1 + K G x)_+`: an uninvadable equilibrium of `x_i' = x_i (1 - x_i + K (G x)_i)`. -/
def IsSol (K : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i, x i = max 0 (1 + K * (G *ᵥ x) i)

/-- `x = (s K G x)_+` has a nonzero solution for some `s` in `[0,1]`. -/
def Homog (K : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ s ∈ Icc (0 : ℝ) 1, ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, x i = max 0 (s * K * (G *ᵥ x) i)

/-- The determinant of `1 - K G` restricted to the support of `x`. -/
noncomputable def detSupp (K : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ((1 : Matrix {i // 0 < x i} {i // 0 < x i} ℝ) - K • G.submatrix Subtype.val Subtype.val).det

/-- Homotopy invariance of the Brouwer degree, for maps that are differentiable with invertible derivative at each
zero at both ends of the homotopy: the sum of the signs of the Jacobians is the same at both ends. -/
def DegreeInvariance (n : ℕ) : Prop :=
  ∀ H : ℝ → (Fin n → ℝ) → (Fin n → ℝ), Continuous (Function.uncurry H) →
    (∃ R : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, H s x = 0 → ‖x‖ ≤ R) →
    (∀ x, H 0 x = 0 → DifferentiableAt ℝ (H 0) x ∧ (fderiv ℝ (H 0) x).det ≠ 0) →
    (∀ x, H 1 x = 0 → DifferentiableAt ℝ (H 1) x ∧ (fderiv ℝ (H 1) x).det ≠ 0) →
    ∑ᶠ x ∈ {x | H 0 x = 0}, ((SignType.sign (fderiv ℝ (H 0) x).det : SignType) : ℤ) =
      ∑ᶠ x ∈ {x | H 1 x = 0}, ((SignType.sign (fderiv ℝ (H 1) x).det : SignType) : ℤ)

/-- The standard normal distribution function. -/
noncomputable def Phi (u : ℝ) : ℝ := (gaussianReal 0 1).real (Iic u)

/-- `E[1{g+u>0} exp(θ (g+u)²)]` for a standard normal `g`. -/
noncomputable def L (θ u : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), (√(2 * Real.pi))⁻¹ * Real.exp (-(y - u) ^ 2 / 2) * Real.exp (θ * y ^ 2)

/-- `E (g+u)_+²` for a standard normal `g`. -/
noncomputable def F (u : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), (√(2 * Real.pi))⁻¹ * Real.exp (-(y - u) ^ 2 / 2) * y ^ 2

/-- The growth exponent of the determinant, `β = K² α`. -/
noncomputable def D (K β : ℝ) : ℝ := if 1 < β then (β * Real.log β - β + 1) / (2 * K ^ 2) else 0

/-- The exponent of the first moment with tilt `θ`. -/
noncomputable def T (K θ u α : ℝ) : ℝ :=
  Real.binEntropy α + (1 - α) * Real.log (Phi (-u)) + α * Real.log (L θ u) - θ / K ^ 2 + D K (K ^ 2 * α)

end LVUnique
