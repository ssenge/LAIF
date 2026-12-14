import Mathlib

/-!
# LeJEPA with a fixed SIGReg weight: the variance identity

On a probability space, `s` is the score of the pair model, `R` the residual of the penalized estimating function
(a function of each view, summed), `c` the factor of the score identity, `a` the fitted scale and
`I = ∫ s²` the Fisher information.

* `cov_zero_of_law_preserved`: if `θ ↦ E_θ R` is constant (both views keep their law along the deformation) and the
  score identity `d/dθ E_θ R = ∫ s R` holds (a classical fact, stated as the hypothesis `ScoreIdentity`), then
  `∫ s R = 0`.
* `penalized_avar`: if the estimator is asymptotically linear with influence `-(a² c s + R)/(a² c I)` (the classical
  M-estimation expansion, stated as the hypothesis `AsymptoticVariance`), its asymptotic variance is
  `1/I + ∫ R² / (a⁴ c² I²)`.
* `penalized_avar_ge` and `penalized_avar_eq_iff`: it is at least `1/I`, with equality iff `R = 0` almost everywhere.
* `v2_ratio`: for the field `v₂ = (z₁ z₂, 1 - z₁²)` without the penalty term, the ratio is `4/3` for every `ρ`.
-/

namespace FinIdent

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The score identity `d/dθ E_θ[f] = ∫ s f` at `θ = 0` for a smooth parametric family (differentiation under the
integral sign; Asymptotic Statistics, Section 7.2, reference [2] of the README). -/
def ScoreIdentity (s f : Ω → ℝ) (E : ℝ → ℝ) : Prop := HasDerivAt E (∫ ω, s ω * f ω ∂μ) 0

omit [IsProbabilityMeasure μ] in
theorem cov_zero_of_law_preserved (s f : Ω → ℝ) (E : ℝ → ℝ) (hE : ∀ θ, E θ = E 0)
    (hS : ScoreIdentity μ s f E) : ∫ ω, s ω * f ω ∂μ = 0 := by
  have hc : HasDerivAt E 0 0 := by
    have : E = fun _ => E 0 := funext hE
    rw [this]; exact hasDerivAt_const _ _
  exact hS.unique hc

/-- The classical M-estimation expansion (Asymptotic Statistics, Theorem 5.21, reference [2] of
the README): an estimator that is
asymptotically linear with influence function `ψ` has asymptotic variance `∫ ψ²`. -/
def AsymptoticVariance (V : ℝ) (ψ : Ω → ℝ) : Prop := V = ∫ ω, ψ ω ^ 2 ∂μ

theorem penalized_avar (s R : Ω → ℝ) (hs : MemLp s 2 μ) (hR : MemLp R 2 μ)
    (horth : ∫ ω, s ω * R ω ∂μ = 0) (a c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hI : 0 < ∫ ω, s ω ^ 2 ∂μ) (V : ℝ)
    (hV : AsymptoticVariance μ V
      (fun ω => -(a ^ 2 * c * s ω + R ω) / (a ^ 2 * c * ∫ ω, s ω ^ 2 ∂μ))) :
    V = 1 / (∫ ω, s ω ^ 2 ∂μ) + (∫ ω, R ω ^ 2 ∂μ) / (a ^ 4 * c ^ 2 * (∫ ω, s ω ^ 2 ∂μ) ^ 2) := by
  set I := ∫ ω, s ω ^ 2 ∂μ with hIdef
  have hss : Integrable (fun ω => s ω ^ 2) μ := hs.integrable_sq
  have hRR : Integrable (fun ω => R ω ^ 2) μ := hR.integrable_sq
  have hsR : Integrable (fun ω => s ω * R ω) μ := hs.integrable_mul hR
  have hexp : ∫ ω, (a ^ 2 * c * s ω + R ω) ^ 2 ∂μ
      = (a ^ 2 * c) ^ 2 * I + 2 * (a ^ 2 * c) * (∫ ω, s ω * R ω ∂μ) + ∫ ω, R ω ^ 2 ∂μ := by
    have : (fun ω => (a ^ 2 * c * s ω + R ω) ^ 2)
        = fun ω => (a ^ 2 * c) ^ 2 * s ω ^ 2 + (2 * (a ^ 2 * c) * (s ω * R ω) + R ω ^ 2) := by
      funext ω; ring
    have h2 : Integrable (fun ω => 2 * (a ^ 2 * c) * (s ω * R ω) + R ω ^ 2) μ := (hsR.const_mul _).add hRR
    rw [this, integral_add (hss.const_mul _) h2, integral_const_mul,
      integral_add (hsR.const_mul _) hRR, integral_const_mul]
    ring
  rw [hV]
  have : (fun ω => (-(a ^ 2 * c * s ω + R ω) / (a ^ 2 * c * I)) ^ 2)
      = fun ω => (a ^ 2 * c * I) ⁻¹ ^ 2 * (a ^ 2 * c * s ω + R ω) ^ 2 := by
    funext ω; rw [div_eq_inv_mul, mul_pow, neg_sq]
  rw [this, integral_const_mul, hexp, horth]
  have hI0 : I ≠ 0 := hI.ne'
  field_simp
  ring

theorem penalized_avar_ge (s R : Ω → ℝ) (hs : MemLp s 2 μ) (hR : MemLp R 2 μ)
    (horth : ∫ ω, s ω * R ω ∂μ = 0) (a c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hI : 0 < ∫ ω, s ω ^ 2 ∂μ) (V : ℝ)
    (hV : AsymptoticVariance μ V
      (fun ω => -(a ^ 2 * c * s ω + R ω) / (a ^ 2 * c * ∫ ω, s ω ^ 2 ∂μ))) :
    1 / (∫ ω, s ω ^ 2 ∂μ) ≤ V := by
  rw [penalized_avar μ s R hs hR horth a c ha hc hI V hV]
  have : 0 ≤ (∫ ω, R ω ^ 2 ∂μ) / (a ^ 4 * c ^ 2 * (∫ ω, s ω ^ 2 ∂μ) ^ 2) :=
    div_nonneg (integral_nonneg fun ω => sq_nonneg _) (by positivity)
  linarith

theorem penalized_avar_eq_iff (s R : Ω → ℝ) (hs : MemLp s 2 μ) (hR : MemLp R 2 μ)
    (horth : ∫ ω, s ω * R ω ∂μ = 0) (a c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hI : 0 < ∫ ω, s ω ^ 2 ∂μ) (V : ℝ)
    (hV : AsymptoticVariance μ V
      (fun ω => -(a ^ 2 * c * s ω + R ω) / (a ^ 2 * c * ∫ ω, s ω ^ 2 ∂μ))) :
    V = 1 / (∫ ω, s ω ^ 2 ∂μ) ↔ R =ᵐ[μ] 0 := by
  rw [penalized_avar μ s R hs hR horth a c ha hc hI V hV]
  have hden : 0 < a ^ 4 * c ^ 2 * (∫ ω, s ω ^ 2 ∂μ) ^ 2 := by positivity
  have hRR : Integrable (fun ω => R ω ^ 2) μ := hR.integrable_sq
  constructor
  · intro h
    have h0 : ∫ ω, R ω ^ 2 ∂μ = 0 := by
      have : (∫ ω, R ω ^ 2 ∂μ) / (a ^ 4 * c ^ 2 * (∫ ω, s ω ^ 2 ∂μ) ^ 2) = 0 := by linarith
      rcases div_eq_zero_iff.mp this with h1 | h1
      · exact h1
      · exact absurd h1 hden.ne'
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (R ω)) hRR).mp h0
    filter_upwards [hae] with ω hω
    simpa using hω
  · intro h
    have : ∫ ω, R ω ^ 2 ∂μ = 0 := by
      rw [integral_congr_ae (h.mono fun ω hω => by simp [hω] : (fun ω => R ω ^ 2) =ᵐ[μ] fun _ => (0 : ℝ))]
      simp
    rw [this]; simp

/-- For `v₂` the score part has variance `24 (1 - ρ)² (1 + ρ)` and the term `2 (1 - ρ)(x₂ + x₂')` has variance
`8 (1 - ρ)² (1 + ρ)`, so without the penalty term the variance ratio is `4/3` for every `ρ ∈ (0, 1)`. -/
theorem v2_ratio (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    (24 * (1 - ρ) ^ 2 * (1 + ρ) + 4 * (1 - ρ) ^ 2 * (2 + 2 * ρ)) / (24 * (1 - ρ) ^ 2 * (1 + ρ)) = 4 / 3 := by
  have : (1 - ρ) ^ 2 * (1 + ρ) ≠ 0 := by
    have : 0 < 1 - ρ := by linarith
    positivity
  field_simp
  ring

/-- Non-vacuity: on a one-point probability space, `s = 1` and `R = 0` satisfy the hypotheses (`∫ s² = 1 > 0`,
`∫ s R = 0`), while `R = s` violates the orthogonality hypothesis, so it is not automatic. -/
theorem penalized_nonvacuous :
    (∫ _u, ((1 : ℝ)) ^ 2 ∂(Measure.dirac ()) = 1) ∧ (∫ _u, (1 : ℝ) * 0 ∂(Measure.dirac ()) = 0) ∧
      (∫ _u, (1 : ℝ) * 1 ∂(Measure.dirac ()) ≠ 0) := by
  simp

end FinIdent
