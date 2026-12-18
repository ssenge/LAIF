import Mathlib

/-!
# A Gaussian integral and the chi-square moment bound

For a standard normal `g` on the real line, `E exp(g^2/4) = sqrt 2`.  A family of real variables
`X_i` is called `s`-subgaussian with respect to the law `p` when
`E exp((2 pi / s) * sum y_i X_i) <= exp(pi * sum y_i^2)` for every real vector `y`.  Averaging the
exponential over an independent standard normal vector gives
`E exp(pi * sum X_i^2 / (2 s^2)) <= 2^(r/2)` for `r` variables.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory
open scoped NNReal

namespace U11E

/-- The standard normal law on the real line. -/
abbrev gam : Measure ℝ := gaussianReal 0 1

lemma pdf_mul_exp (x : ℝ) :
    gaussianPDFReal 0 1 x * exp (x ^ 2 / 4) = (√(2 * π))⁻¹ * exp (-(1 / 4) * x ^ 2) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma integrable_gam_exp_sq : Integrable (fun g : ℝ => exp (g ^ 2 / 4)) gam := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  show Integrable _ (gaussianReal 0 1)
  rw [gaussianReal_of_var_ne_zero _ hv,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have : (fun x : ℝ => (gaussianPDF 0 1 x).toReal • exp (x ^ 2 / 4)) =
      fun x => (√(2 * π))⁻¹ * exp (-(1 / 4) * x ^ 2) := by
    ext x
    rw [← pdf_mul_exp x, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    rfl
  rw [this]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _

lemma integral_gam_exp_sq : ∫ g : ℝ, exp (g ^ 2 / 4) ∂gam = √2 := by
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero)]
  have : (fun x : ℝ => gaussianPDFReal 0 1 x • exp (x ^ 2 / 4)) =
      fun x => (√(2 * π))⁻¹ * exp (-(1 / 4) * x ^ 2) := by
    ext x
    rw [← pdf_mul_exp x]
    rfl
  rw [this, integral_const_mul, integral_gaussian]
  have h1 : π / (1 / 4 : ℝ) = 2 * π * 2 := by ring
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have : √(2 * π) ≠ 0 := by positivity
  field_simp
  rw [Real.sqrt_mul (by norm_num)]


variable {Ω : Type} [Fintype Ω]

/-- The variables `X_i` (`i < r`) are `s`-subgaussian under the weights `p`: the moment generating
function of every linear form is bounded by that of a Gaussian of width `s`. -/
def SubG (p : Ω → ℝ) {r : ℕ} (X : Ω → Fin r → ℝ) (s : ℝ) : Prop :=
  ∀ y : Fin r → ℝ, ∑ ω, p ω * exp (2 * π / s * ∑ i, y i * X ω i) ≤ exp (π * ∑ i, y i ^ 2)

lemma exp_sq_eq_integral (c x : ℝ) :
    exp (c ^ 2 * x ^ 2 / 2) = ∫ g : ℝ, exp (c * x * g) ∂gam := by
  have := mgf_fun_id_gaussianReal (μ := 0) (v := 1) 
  have h2 := congrFun this (c * x)
  simp only [mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] at h2
  rw [h2]; congr 1; ring

lemma pi_exp_integrable (r : ℕ) (a : Fin r → ℝ) :
    Integrable (fun g : Fin r → ℝ => ∏ i, exp (a i * g i)) (Measure.pi fun _ : Fin r => gam) :=
  Integrable.fintype_prod (f := fun i (t : ℝ) => exp (a i * t)) (fun i => integrable_exp_mul_gaussianReal _)

lemma pi_exp_sq_integrable (r : ℕ) :
    Integrable (fun g : Fin r → ℝ => ∏ i, exp (g i ^ 2 / 4)) (Measure.pi fun _ : Fin r => gam) :=
  Integrable.fintype_prod (f := fun _ (t : ℝ) => exp (t ^ 2 / 4)) (fun _ => integrable_gam_exp_sq)

/-- The chi-square moment bound for subgaussian variables. -/
theorem chisq_mgf (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) {r : ℕ} (X : Ω → Fin r → ℝ) {s : ℝ}
    (hs : 0 < s) (h : SubG p X s) :
    ∑ ω, p ω * exp (π / (2 * s ^ 2) * ∑ i, X ω i ^ 2) ≤ (√2) ^ r := by
  set c : ℝ := √π / s with hc
  have hc2 : c ^ 2 = π / s ^ 2 := by
    rw [hc, div_pow, Real.sq_sqrt Real.pi_pos.le]
  let μ : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r => gam
  have step1 : ∀ ω, exp (π / (2 * s ^ 2) * ∑ i, X ω i ^ 2) =
      ∫ g : Fin r → ℝ, exp (c * ∑ i, g i * X ω i) ∂μ := by
    intro ω
    have e1 : exp (π / (2 * s ^ 2) * ∑ i, X ω i ^ 2) = ∏ i, exp (c ^ 2 * X ω i ^ 2 / 2) := by
      rw [← Real.exp_sum, hc2, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [e1]
    simp_rw [exp_sq_eq_integral c]
    rw [← integral_fintype_prod_eq_prod (μ := fun _ : Fin r => gam)
      (f := fun i (t : ℝ) => exp (c * X ω i * t))]
    congr 1
    ext g
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hint : ∀ ω, Integrable (fun g : Fin r → ℝ => exp (c * ∑ i, g i * X ω i)) μ := by
    intro ω
    have := pi_exp_integrable r (fun i => c * X ω i)
    refine this.congr (ae_of_all _ fun g => ?_)
    simp only
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [step1, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun ω _ => (hint ω).const_mul _)]
  have hr : ∫ g : Fin r → ℝ, ∏ i, exp (g i ^ 2 / 4) ∂μ = (√2) ^ r := by
    rw [integral_fintype_prod_eq_pow (f := fun t : ℝ => exp (t ^ 2 / 4)), integral_gam_exp_sq]
    simp
  rw [← hr]
  refine integral_mono (integrable_finsetSum _ fun ω _ => (hint ω).const_mul _)
    (pi_exp_sq_integrable r) fun g => ?_
  simp only
  have hy := h (fun i => s * c / (2 * π) * g i)
  have e2 : ∀ ω, 2 * π / s * ∑ i, s * c / (2 * π) * g i * X ω i = c * ∑ i, g i * X ω i := by
    intro ω
    simp_rw [mul_assoc, ← Finset.mul_sum]
    field_simp
  have e3 : π * ∑ i, (s * c / (2 * π) * g i) ^ 2 = ∑ i, g i ^ 2 / 4 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (s * c / (2 * π) * g i) ^ 2 = s ^ 2 * c ^ 2 / (2 * π) ^ 2 * g i ^ 2 := by ring
    rw [this, hc2]
    field_simp
    ring
  simp_rw [e2, e3] at hy
  rw [Real.exp_sum] at hy
  simpa using hy

end U11E
