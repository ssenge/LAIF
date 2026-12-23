import Mathlib

/-!
# Communities whose species have life stages: the transfer map and the critical complexity

`D i` is the linearized life cycle of species `i`, with stages indexed by `n`. The interaction blocks have equal
correlation `ρ` between all entries and complexity 1.
-/

namespace StageStability

open Matrix

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- The covariance map `P ↦ (1-ρ) tr(P) I + ρ (1ᵀ P 1) 1 1ᵀ`. -/
noncomputable def cov (ρ : ℝ) : Module.End ℂ (Matrix n n ℂ) where
  toFun P := ((1 - ρ : ℝ) : ℂ) • (P.trace • (1 : Matrix n n ℂ))
    + (ρ : ℂ) • ((∑ a, ∑ b, P a b) • (Matrix.of fun _ _ => (1 : ℂ)))
  map_add' P Q := by
    ext a b
    simp [Finset.sum_add_distrib, Matrix.trace_add]
    ring
  map_smul' t P := by
    ext a b
    simp [← Finset.mul_sum, Matrix.trace_smul]
    ring

/-- The resolvent `(z - D)⁻¹` of a real matrix. -/
noncomputable def res (D : Matrix n n ℝ) (z : ℂ) : Matrix n n ℂ :=
  (z • (1 : Matrix n n ℂ) - D.map Complex.ofReal)⁻¹

/-- The transfer map `P ↦ mean_i G_i(z) Σ₁(P) G_i(z)ᴴ`. -/
noncomputable def transfer (D : ι → Matrix n n ℝ) (ρ : ℝ) (z : ℂ) : Module.End ℂ (Matrix n n ℂ) :=
  ((Fintype.card ι : ℂ)⁻¹) •
    ∑ i, (LinearMap.mulRight ℂ (res (D i) z)ᴴ ∘ₗ LinearMap.mulLeft ℂ (res (D i) z)) ∘ₗ cov ρ

/-- `K_c⁻²`: the largest spectral radius of the transfer map over the closed right half-plane. -/
noncomputable def critInvSq (D : ι → Matrix n n ℝ) (ρ : ℝ) : ENNReal :=
  ⨆ z : {z : ℂ // 0 ≤ z.re}, spectralRadius ℂ (transfer D ρ z)

/-- All eigenvalues have negative real part. -/
def IsStable (D : Matrix n n ℝ) : Prop :=
  ∀ z ∈ spectrum ℂ (D.map Complex.ofReal), z.re < 0

/-- The largest eigenvalue of the nonnegative matrix `!![a, b; c, d]`. -/
noncomputable def topEig (a b c d : ℝ) : ℝ := ((a + d) + √((a - d) ^ 2 + 4 * b * c)) / 2

/-- The two-stage life cycle with reproduction rate `φ`, maturation rate `γ`, competition `c` between the stages. -/
def twoStage (c φ γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-1 - φ, φ - c; γ - c, -1 - γ]

/-- The cycle through `L` stages in order at equal rates `k`, competition `c` between the stages. -/
def cycle (L : ℕ) [NeZero L] (c k : ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun a b => -(if a = b then 1 - c else 0) - c + k * ((if b = a + 1 then 1 else 0) - (if a = b then 1 else 0))

end StageStability
