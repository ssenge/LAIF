import Mathlib

/-!
# Which rotation of an embedding shows the individual latents?

`z : Ω` has the law `μ` (for anchor points the uniform law `anchors m` on `Fin m`), `D z` is the Jacobian of the
observed variables, indexed by `R`, with respect to the latents, indexed by `K`. A candidate rotation gives the matrix
`D z * U` with `U` orthogonal. Three criteria for `U`: the mean absolute entry, the root mean square and the standard
deviation of each entry over `z`, summed over the entries.
-/

open MeasureTheory ProbabilityTheory Matrix Finset

namespace LatentRotation

variable {Ω R K : Type*} [MeasurableSpace Ω] [Fintype R] [Fintype K]

/-- The matrix `G_r = E[D_r' D_r]`, with `D_r` the row `r` of `D`. -/
noncomputable def energy (μ : Measure Ω) (D : Ω → Matrix R K ℝ) (r : R) : Matrix K K ℝ :=
  Matrix.of fun k l => ∫ z, D z r k * D z r l ∂μ

/-- The root mean square criterion `F(U) = Σ_r Σ_i (E (D U)_ri²)^(1/2)`. -/
noncomputable def rms (μ : Measure Ω) (D : Ω → Matrix R K ℝ) (U : Matrix K K ℝ) : ℝ :=
  ∑ r, ∑ i, √(∫ z, ((D z * U) r i) ^ 2 ∂μ)

/-- The criterion `L(U) = E Σ_ri |(D U)_ri|`. -/
noncomputable def l1 (μ : Measure Ω) (D : Ω → Matrix R K ℝ) (U : Matrix K K ℝ) : ℝ :=
  ∫ z, ∑ r, ∑ i, |(D z * U) r i| ∂μ

/-- The standard deviation criterion `Σ_r Σ_i sd (D U)_ri`. -/
noncomputable def sd (μ : Measure Ω) (D : Ω → Matrix R K ℝ) (U : Matrix K K ℝ) : ℝ :=
  ∑ r, ∑ i, √(Var[fun z => (D z * U) r i; μ])

/-- The entries of the Jacobian are square integrable, `E |D|² < ∞`. -/
def SqInt (μ : Measure Ω) (D : Ω → Matrix R K ℝ) : Prop := ∀ r k, MemLp (fun z => D z r k) 2 μ

/-- Latent `k` is active in row `r`. -/
def Active (μ : Measure Ω) (D : Ω → Matrix R K ℝ) (r : R) (k : K) : Prop := 0 < energy μ D r k k

/-- (A1): no two latents are active in exactly the same rows. -/
def A1 (μ : Measure Ω) (D : Ω → Matrix R K ℝ) : Prop :=
  ∀ k l, (∀ r, Active μ D r k ↔ Active μ D r l) → k = l

/-- (A2): in no row do the active derivatives satisfy a linear relation with constant coefficients. -/
def A2 (μ : Measure Ω) (D : Ω → Matrix R K ℝ) : Prop :=
  ∀ r (c : K → ℝ), (∀ k, ¬ Active μ D r k → c k = 0) → (∀ᵐ z ∂μ, ∑ k, D z r k * c k = 0) → c = 0

/-- The uniform law on `m` anchors: the mean over the anchors. -/
noncomputable def anchors (m : ℕ) : Measure (Fin m) := (m : ENNReal)⁻¹ • Measure.count

instance (m : ℕ) [NeZero m] : IsProbabilityMeasure (anchors m) :=
  ⟨by
    have h : Measure.count (Set.univ : Set (Fin m)) = (m : ENNReal) := by simp [Measure.count_univ]
    rw [anchors, Measure.smul_apply, h, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne m)) (ENNReal.natCast_ne_top m)⟩

theorem integral_anchors (m : ℕ) [NeZero m] (f : Fin m → ℝ) : ∫ a, f a ∂(anchors m) = (∑ a, f a) / m := by
  rw [anchors, integral_smul_measure, integral_countable Integrable.of_finite, tsum_fintype]
  simp [count_real_singleton, div_eq_inv_mul]

section Square

variable [DecidableEq K]

/-- `U` minimizes the criterion `F` over the orthogonal matrices. -/
def IsMinimizer (F : Matrix K K ℝ → ℝ) (U : Matrix K K ℝ) : Prop :=
  U ∈ orthogonalGroup K ℝ ∧ ∀ V ∈ orthogonalGroup K ℝ, F U ≤ F V

/-- Column `i` of `U` is `± e_(σ i)` for a permutation `σ`. -/
def IsSignedPerm (U : Matrix K K ℝ) : Prop :=
  ∃ (σ : Equiv.Perm K) (s : K → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧ ∀ k i, U k i = if k = σ i then s i else 0

/-- All minimizers of the criterion are signed permutations. -/
def AllMinimizersSigned (F : Matrix K K ℝ → ℝ) : Prop := ∀ U, IsMinimizer F U → IsSignedPerm U

/-- The minimizers of the criterion are exactly the signed permutations. -/
def Correct (F : Matrix K K ℝ → ℝ) : Prop := ∀ U, IsMinimizer F U ↔ IsSignedPerm U

/-- The Jacobian matrix of `x` at `z`. -/
noncomputable def jac (x : (K → ℝ) → R → ℝ) (z : K → ℝ) : Matrix R K ℝ :=
  Matrix.of fun r k => fderiv ℝ x z (Pi.single k 1) r

/-- Observed variables that are sums of functions of one latent each: `x_r = Σ_i φ_ri(z_i)`. -/
def additive (φ : R → K → ℝ → ℝ) (z : K → ℝ) : R → ℝ := fun r => ∑ i, φ r i (z i)

end Square

end LatentRotation
