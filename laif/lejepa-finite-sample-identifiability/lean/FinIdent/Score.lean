import Mathlib

/-!
# Score identity for LeJEPA under measure-preserving deformations

Views `x, x'` in a real inner product space, correlation `ρ`, field values `v = v(x)`, `v' = v(x')`.

* `lossDeriv` is the derivative at `t = 0` of the normalized alignment loss
  `‖h - h'‖² - (1 - ρ)(‖h‖² + ‖h'‖²)` along `h = x + t v`, `h' = x' + t v'` (`hasDerivAt_loss`).
* `score` is the derivative at `θ = 0` of the log pair density of the deformed model, to first order:
  the Gaussian pair log density at `(x - θ v, x' - θ v')` plus the Jacobian term `-θ (div v(x) + div v(x'))`, with
  `div v(x) = ⟪x, v(x)⟫` for fields that preserve the standard normal law (`hasDerivAt_logDensity`).
* `lossDeriv_eq_score`: `lossDeriv = (2 (1 - ρ²) / ρ) · score`, pointwise.
* `fisher_of_score`: if the identity holds pointwise, `∫ g s = c ∫ s²`, so the Fisher information is the curvature
  divided by `c`; `fisher_closed_form` gives `2 ρ² (1 - ρ^(k-1)) n / (1 - ρ²)` from the curvature `4 (ρ - ρ^k) n`.
* `score_nonvacuous`: the score and the loss derivative are nonzero at an explicit point.
-/

namespace FinIdent

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" a ", " b "⟫" => @inner ℝ E _ a b

/-- Normalized alignment loss of a pair of embeddings. -/
noncomputable def ltilde (ρ : ℝ) (h h' : E) : ℝ := ⟪h - h', h - h'⟫ - (1 - ρ) * (⟪h, h⟫ + ⟪h', h'⟫)

/-- Its derivative along the field at the identity encoder. -/
noncomputable def lossDeriv (ρ : ℝ) (x x' v v' : E) : ℝ :=
  2 * ⟪x - x', v - v'⟫ - 2 * (1 - ρ) * (⟪x, v⟫ + ⟪x', v'⟫)

/-- Log density of the standard Gaussian pair with correlation `ρ`, up to a constant. -/
noncomputable def logPair (ρ : ℝ) (y y' : E) : ℝ := -(⟪y, y⟫ - 2 * ρ * ⟪y, y'⟫ + ⟪y', y'⟫) / (2 * (1 - ρ ^ 2))

/-- Score of the pair at `θ = 0`. -/
noncomputable def score (ρ : ℝ) (x x' v v' : E) : ℝ :=
  -ρ * (⟪x', v⟫ + ⟪x, v'⟫ - ρ * (⟪x, v⟫ + ⟪x', v'⟫)) / (1 - ρ ^ 2)

lemma hasDerivAt_affine (x v : E) (s : ℝ) : HasDerivAt (fun t : ℝ => x + (s * t) • v) (s • v) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul s).smul_const v
  simpa using h.const_add x

/-- The loss derivative is the derivative of the normalized loss along the field. -/
theorem hasDerivAt_loss (ρ : ℝ) (x x' v v' : E) :
    HasDerivAt (fun t : ℝ => ltilde ρ (x + (1 * t) • v) (x' + (1 * t) • v')) (lossDeriv ρ x x' v v') 0 := by
  have hx := hasDerivAt_affine x v 1
  have hx' := hasDerivAt_affine x' v' 1
  have hd := hx.sub hx'
  have h1 := hd.inner ℝ hd
  have h2 := hx.inner ℝ hx
  have h3 := hx'.inner ℝ hx'
  have h := h1.sub ((h2.add h3).const_mul (1 - ρ))
  convert h using 1
  · funext t; simp [ltilde]
  · simp only [lossDeriv, Pi.sub_apply, zero_smul, add_zero, mul_zero, one_smul, one_mul, inner_sub_left,
      inner_sub_right, real_inner_comm x v, real_inner_comm x' v', real_inner_comm x v', real_inner_comm x' v]
    ring

/-- The score is the derivative of the first-order log density of the deformed pair. -/
theorem hasDerivAt_logDensity (ρ : ℝ) (hρ : 1 - ρ ^ 2 ≠ 0) (x x' v v' : E) :
    HasDerivAt (fun θ : ℝ => logPair ρ (x + (-1 * θ) • v) (x' + (-1 * θ) • v') - θ * (⟪x, v⟫ + ⟪x', v'⟫))
      (score ρ x x' v v') 0 := by
  have hx := hasDerivAt_affine x v (-1)
  have hx' := hasDerivAt_affine x' v' (-1)
  have q := (((hx.inner ℝ hx).sub (((hx.inner ℝ hx').const_mul (2 * ρ)))).add (hx'.inner ℝ hx')).neg.div_const
    (2 * (1 - ρ ^ 2))
  have h := q.sub ((hasDerivAt_id (0 : ℝ)).mul_const (⟪x, v⟫ + ⟪x', v'⟫))
  convert h using 1
  · funext θ; simp [logPair]
  · simp only [score, zero_smul, add_zero, mul_zero, neg_smul, one_smul, inner_neg_left, inner_neg_right,
      real_inner_comm x v, real_inner_comm x' v', real_inner_comm x' v, one_mul]
    field_simp
    ring

/-- Theorem 1: the loss derivative is `2 (1 - ρ²)/ρ` times the score. -/
theorem lossDeriv_eq_score (ρ : ℝ) (h0 : ρ ≠ 0) (h1 : 1 - ρ ^ 2 ≠ 0) (x x' v v' : E) :
    lossDeriv ρ x x' v v' = (2 * (1 - ρ ^ 2) / ρ) * score ρ x x' v v' := by
  simp only [lossDeriv, score, inner_sub_left, inner_sub_right]
  field_simp
  ring

/-- Theorem 2, first step: a pointwise identity `g = c s` gives `∫ g s = c ∫ s²`. -/
theorem fisher_of_score {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g s : Ω → ℝ) (c : ℝ)
    (hgs : ∀ ω, g ω = c * s ω) : ∫ ω, g ω * s ω ∂μ = c * ∫ ω, s ω ^ 2 ∂μ := by
  rw [← integral_const_mul]
  congr 1; funext ω; rw [hgs]; ring

/-- Theorem 2, closed form: curvature `4 (ρ - ρ^k) n` divided by `c = 2 (1 - ρ²)/ρ`. -/
theorem fisher_closed_form (ρ n : ℝ) (k : ℕ) (h0 : ρ ≠ 0) (h1 : 1 - ρ ^ 2 ≠ 0) :
    4 * (ρ - ρ ^ (k + 1)) * n / (2 * (1 - ρ ^ 2) / ρ) = 2 * ρ ^ 2 * (1 - ρ ^ k) * n / (1 - ρ ^ 2) := by
  field_simp
  ring

/-- The two examples: degree 3 with `‖u‖² = 16`, and degree 2 with `‖v₂‖² = 3`. -/
theorem fisher_examples (ρ : ℝ) (hp : 0 < ρ) (h1 : ρ < 1) :
    2 * ρ ^ 2 * (1 - ρ ^ 2) * 16 / (1 - ρ ^ 2) = 32 * ρ ^ 2 ∧
    2 * ρ ^ 2 * (1 - ρ ^ 1) * 3 / (1 - ρ ^ 2) = 6 * ρ ^ 2 / (1 + ρ) := by
  have a : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have b : 1 + ρ ≠ 0 := by linarith
  constructor
  · field_simp; norm_num
  · rw [div_eq_div_iff a b]; ring

/-- Content: at `ρ = 1/2`, `x = 0`, `x' = 1`, `v = 1`, `v' = 0` in `ℝ`, the score is `-2/3` and the loss derivative
is `-2`, both nonzero, so the identity relates nonzero quantities. -/
theorem score_nonvacuous :
    score (E := ℝ) (1 / 2) 0 1 1 0 = -2 / 3 ∧ lossDeriv (E := ℝ) (1 / 2) 0 1 1 0 = -2 := by
  constructor
  · simp [score]; norm_num
  · simp [lossDeriv]

end FinIdent
