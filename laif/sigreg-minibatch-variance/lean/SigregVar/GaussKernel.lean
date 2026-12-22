import Mathlib
import SigregVar.DoubleSum

/-!
# Gaussian integrals of the kernel of the characteristic-function statistic

The statistic `N ∫ e^{-t²/2} |φ_N(t) - e^{-t²/2}|² dt` of a batch `x_1, …, x_N` equals `(1/N) Σ_{j,k} H(x_j, x_k)`
with `H(x,y) = √(2π) e^{-(x-y)²/2} - √π (e^{-x²/4} + e^{-y²/4}) + √(2π/3)`. Under the standard normal law the kernel
is degenerate. For a pair of standard normals with correlation `r` the two constants of the covariance of the
statistics are computed in closed form and expanded at `r = 0`.
-/

open MeasureTheory ProbabilityTheory Real

namespace SigregVar

/-- The kernel `H`. -/
noncomputable def gker (x y : ℝ) : ℝ :=
  √(2 * π) * exp (-(x - y) ^ 2 / 2) - √π * (exp (-x ^ 2 / 4) + exp (-y ^ 2 / 4)) + √(2 * π / 3)

/-- The statistic `N ∫ e^{-t²/2} |φ_N(t) - e^{-t²/2}|² dt` with `φ_N(t) = (1/N) Σ_j e^{i t x_j}`. -/
noncomputable def cfStat {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (N : ℝ) * ∫ t : ℝ, exp (-t ^ 2 / 2) *
    ‖(1 / (N : ℂ)) * ∑ j, Complex.exp (Complex.I * t * x j) - (exp (-t ^ 2 / 2) : ℂ)‖ ^ 2

/-- The standard normal law. -/
noncomputable abbrev stdN : Measure ℝ := gaussianReal 0 1

/-- The law of `(X, r X + √(1-r²) G)` with `X`, `G` independent standard normal. -/
noncomputable def corrLaw (r : ℝ) : Measure (ℝ × ℝ) :=
  (stdN.prod stdN).map fun p => (p.1, r * p.1 + √(1 - r ^ 2) * p.2)

lemma measurable_corrMap (r : ℝ) :
    Measurable fun p : ℝ × ℝ => (p.1, r * p.1 + √(1 - r ^ 2) * p.2) := by fun_prop

instance (r : ℝ) : IsProbabilityMeasure (corrLaw r) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_corrMap r).aemeasurable).2 inferInstance

/-! ### Kernel form -/

lemma integral_gauss_cos {b : ℝ} (hb : 0 < b) (u : ℝ) :
    Integrable (fun t : ℝ => exp (-b * t ^ 2) * cos (t * u)) ∧
      ∫ t : ℝ, exp (-b * t ^ 2) * cos (t * u) = √(π / b) * exp (-u ^ 2 / (4 * b)) := by
  have hi : Integrable (fun t : ℝ => exp (-b * t ^ 2) * cos (t * u)) := by
    refine (integrable_exp_neg_mul_sq hb).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_exp]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  refine ⟨hi, ?_⟩
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have hF := fourierIntegral_gaussian hb' (u : ℂ)
  have hint : Integrable fun x : ℝ => Complex.exp (Complex.I * u * x) * Complex.exp (-b * x ^ 2) := by
    refine (integrable_exp_neg_mul_sq hb).mono' (by fun_prop) (ae_of_all _ fun t => le_of_eq ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    have h1 : (Complex.I * u * t).re = 0 := by simp [Complex.mul_re]
    have h2 : (-(b : ℂ) * (t : ℂ) ^ 2).re = -b * t ^ 2 := by
      rw [show -(b : ℂ) * (t : ℂ) ^ 2 = ((-b * t ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [h1, h2, exp_zero, one_mul]
  have hre := congrArg Complex.re hF
  have h3 : (∫ x : ℝ, Complex.exp (Complex.I * u * x) * Complex.exp (-b * x ^ 2)).re
      = ∫ x : ℝ, (Complex.exp (Complex.I * u * x) * Complex.exp (-b * x ^ 2)).re :=
    (integral_re hint).symm
  rw [h3] at hre
  have h4 : ∀ t : ℝ, (Complex.exp (Complex.I * u * t) * Complex.exp (-b * t ^ 2)).re
      = exp (-b * t ^ 2) * cos (t * u) := by
    intro t
    rw [show -(b : ℂ) * (t : ℂ) ^ 2 = ((-b * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show Complex.I * (u : ℂ) * (t : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      ← Complex.ofReal_exp, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, mul_comm]
  simp_rw [h4] at hre
  rw [hre]
  have h5 : ((π : ℂ) / b) ^ (1 / 2 : ℂ) = ((√(π / b) : ℝ) : ℂ) := by
    rw [sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  rw [h5, show -(u : ℂ) ^ 2 / (4 * (b : ℂ)) = ((-u ^ 2 / (4 * b) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The summand of the pair `(x, y)` before integration in `t`. -/
lemma integral_pairTerm (x y : ℝ) :
    let f : ℝ → ℝ := fun t => exp (-(1 / 2) * t ^ 2) * cos (t * (x - y))
      - exp (-1 * t ^ 2) * cos (t * x) - exp (-1 * t ^ 2) * cos (t * y)
      + exp (-(3 / 2) * t ^ 2) * cos (t * 0)
    Integrable f ∧ ∫ t, f t = gker x y := by
  intro f
  have h1 := integral_gauss_cos (b := 1 / 2) (by norm_num) (x - y)
  have h2 := integral_gauss_cos (b := 1) one_pos x
  have h3 := integral_gauss_cos (b := 1) one_pos y
  have h4 := integral_gauss_cos (b := 3 / 2) (by norm_num) 0
  have i12 := h1.1.sub h2.1
  have i123 := i12.sub h3.1
  refine ⟨i123.add h4.1, ?_⟩
  have e1 : ∫ t, f t = (∫ t : ℝ, exp (-(1 / 2) * t ^ 2) * cos (t * (x - y)))
      - (∫ t : ℝ, exp (-1 * t ^ 2) * cos (t * x)) - (∫ t : ℝ, exp (-1 * t ^ 2) * cos (t * y))
      + ∫ t : ℝ, exp (-(3 / 2) * t ^ 2) * cos (t * 0) := by
    rw [← integral_sub h1.1 h2.1]
    erw [← integral_sub i12 h3.1, ← integral_add i123 h4.1]
    rfl
  rw [e1, h1.2, h2.2, h3.2, h4.2]
  unfold gker
  have a1 : π / (1 / 2) = 2 * π := by ring
  have a2 : π / (3 / 2) = 2 * π / 3 := by ring
  have b1 : -(x - y) ^ 2 / (4 * (1 / 2)) = -(x - y) ^ 2 / 2 := by ring
  have b2 : -(0 : ℝ) ^ 2 / (4 * (3 / 2)) = 0 := by ring
  rw [a1, a2, b1, b2, div_one, mul_one, exp_zero]
  ring

/-- Kernel form of the statistic. -/
theorem kernel_form {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) :
    (N : ℝ) * ∫ t : ℝ, exp (-t ^ 2 / 2) *
        ‖(1 / (N : ℂ)) * ∑ j, Complex.exp (Complex.I * t * x j) - (exp (-t ^ 2 / 2) : ℂ)‖ ^ 2
      = (1 / (N : ℝ)) * ∑ j, ∑ k, gker (x j) (x k) := by
  have hN' : (N : ℝ) ≠ 0 := by
    have : 0 < N := hN
    positivity
  set f : Fin N → Fin N → ℝ → ℝ := fun j k t =>
    exp (-(1 / 2) * t ^ 2) * cos (t * (x j - x k)) - exp (-1 * t ^ 2) * cos (t * x j)
      - exp (-1 * t ^ 2) * cos (t * x k) + exp (-(3 / 2) * t ^ 2) * cos (t * 0) with hf
  have hpt : ∀ t : ℝ, exp (-t ^ 2 / 2) *
      ‖(1 / (N : ℂ)) * ∑ j, Complex.exp (Complex.I * t * x j) - (exp (-t ^ 2 / 2) : ℂ)‖ ^ 2
      = (1 / (N : ℝ)) ^ 2 * ∑ j, ∑ k, f j k t := by
    intro t
    set g := exp (-t ^ 2 / 2) with hg
    have hz : (1 / (N : ℂ)) * ∑ j, Complex.exp (Complex.I * t * x j) - (g : ℂ)
        = ((1 / (N : ℝ) * ∑ j, cos (t * x j) - g : ℝ) : ℂ)
          + ((1 / (N : ℝ) * ∑ j, sin (t * x j) : ℝ) : ℂ) * Complex.I := by
      have he : ∀ j, Complex.exp (Complex.I * t * x j)
          = ((cos (t * x j) : ℝ) : ℂ) + ((sin (t * x j) : ℝ) : ℂ) * Complex.I := by
        intro j
        rw [show Complex.I * (t : ℂ) * (x j : ℂ) = ((t * x j : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp_rw [he]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      push_cast
      ring
    have e1 : exp (-(1 / 2) * t ^ 2) = g := by rw [hg]; ring_nf
    have e2 : exp (-1 * t ^ 2) = g * g := by rw [hg, ← exp_add]; ring_nf
    have e3 : exp (-(3 / 2) * t ^ 2) = g * g * g := by rw [hg, ← exp_add, ← exp_add]; ring_nf
    have hsum : ∑ j, ∑ k, f j k t
        = g * ((∑ j, cos (t * x j)) ^ 2 + (∑ j, sin (t * x j)) ^ 2
          - 2 * g * (N : ℝ) * (∑ j, cos (t * x j)) + g ^ 2 * (N : ℝ) ^ 2) := by
      have hterm : ∀ j k, f j k t = g * (cos (t * x j) * cos (t * x k)) + g * (sin (t * x j) * sin (t * x k))
          - g * g * cos (t * x j) - g * g * cos (t * x k) + g * g * g := by
        intro j k
        simp only [hf]
        rw [e1, e2, e3, mul_zero, cos_zero, mul_sub, cos_sub]
        ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hz, Complex.sq_norm, Complex.normSq_add_mul_I, hsum]
    field_simp
    ring
  have hfi : ∀ j k, Integrable (f j k) ∧ ∫ t, f j k t = gker (x j) (x k) := fun j k =>
    integral_pairTerm (x j) (x k)
  rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul,
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hfi j k).1]
  simp_rw [integral_finsetSum _ fun k _ => (hfi _ k).1, (hfi _ _).2]
  field_simp

lemma cfStat_eq_doubleSum {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) : cfStat x = doubleSum gker x :=
  kernel_form hN x

/-! ### Gaussian integrals -/

lemma integral_exp_quad (a b : ℝ) (h : 0 < 1 + 2 * a) :
    ∫ x, exp (-a * x ^ 2 + b * x) ∂stdN = (√(1 + 2 * a))⁻¹ * exp (b ^ 2 / (2 * (1 + 2 * a))) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : ∀ x, gaussianPDFReal 0 1 x • exp (-a * x ^ 2 + b * x)
      = ((√(2 * π))⁻¹ * exp (b ^ 2 / (2 * (1 + 2 * a))))
        * exp (-((1 + 2 * a) / 2) * (x - b / (1 + 2 * a)) ^ 2) := by
    intro x
    rw [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
    congr 2
    have := h.ne'
    field_simp
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => exp (-((1 + 2 * a) / 2) * x ^ 2)),
    integral_gaussian]
  have : π / ((1 + 2 * a) / 2) = 2 * π / (1 + 2 * a) := by
    have := h.ne'
    field_simp
  rw [this, sqrt_div (by positivity)]
  have h2 : √(2 * π) ≠ 0 := by positivity
  have h3 : √(1 + 2 * a) ≠ 0 := (sqrt_pos.2 h).ne'
  field_simp

lemma integral_exp_sq (a : ℝ) (h : 0 < 1 + 2 * a) :
    ∫ x, exp (-a * x ^ 2) ∂stdN = (√(1 + 2 * a))⁻¹ := by
  have := integral_exp_quad a 0 h
  simpa using this

lemma integrable_of_le_one {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ] {f : α → ℝ}
    (hf : Measurable f) (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) : Integrable f ρ :=
  integrable_of_abs_le hf 1 fun a => by rw [abs_of_nonneg (h0 a)]; exact h1 a

/-- `E exp(-b X² - a X'²)` for a pair with correlation `r`. -/
lemma integral_corr_exp {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : |r| ≤ 1) :
    ∫ z, exp (-b * z.1 ^ 2 - a * z.2 ^ 2) ∂(corrLaw r)
      = (√((1 + 2 * b) * (1 + 2 * a) - 4 * a * b * r ^ 2))⁻¹ := by
  have hr2 : r ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one r).2 hr
  set s := √(1 - r ^ 2) with hs
  have hs2 : s ^ 2 = 1 - r ^ 2 := sq_sqrt (by linarith)
  have hF : Measurable fun z : ℝ × ℝ => exp (-b * z.1 ^ 2 - a * z.2 ^ 2) := by fun_prop
  rw [corrLaw, integral_map (measurable_corrMap r).aemeasurable hF.aestronglyMeasurable]
  have hi : Integrable (fun p : ℝ × ℝ => exp (-b * p.1 ^ 2 - a * (r * p.1 + s * p.2) ^ 2)) (stdN.prod stdN) := by
    refine integrable_of_le_one (by fun_prop) (fun _ => (exp_pos _).le) fun p => exp_le_one_iff.2 ?_
    have h1 := mul_nonneg hb (sq_nonneg p.1)
    have h2 := mul_nonneg ha (sq_nonneg (r * p.1 + s * p.2))
    linarith
  rw [integral_prod _ hi]
  have hD : 0 < 1 + 2 * (a * s ^ 2) := by
    have := mul_nonneg ha (sq_nonneg s); linarith
  have hE : 0 ≤ b + a * r ^ 2 / (1 + 2 * (a * s ^ 2)) := by
    have h1 := mul_nonneg ha (sq_nonneg r)
    have h2 := div_nonneg h1 hD.le
    linarith
  have hin : ∀ x : ℝ, ∫ y, exp (-b * x ^ 2 - a * (r * x + s * y) ^ 2) ∂stdN
      = (√(1 + 2 * (a * s ^ 2)))⁻¹ * exp (-(b + a * r ^ 2 / (1 + 2 * (a * s ^ 2))) * x ^ 2) := by
    intro x
    have e : ∀ y, exp (-b * x ^ 2 - a * (r * x + s * y) ^ 2)
        = exp (-b * x ^ 2 - a * r ^ 2 * x ^ 2) * exp (-(a * s ^ 2) * y ^ 2 + (-(2 * a * r * s * x)) * y) := by
      intro y; rw [← exp_add]; ring_nf
    simp_rw [e]
    rw [integral_const_mul, integral_exp_quad _ _ hD, mul_left_comm, ← exp_add]
    congr 2
    have := hD.ne'
    field_simp
    ring
  simp_rw [hin]
  rw [integral_const_mul, integral_exp_sq _ (by linarith), ← mul_inv, ← sqrt_mul hD.le]
  congr 2
  have := hD.ne'
  field_simp
  rw [hs2]
  ring

/-! ### Properties of the kernel -/

lemma measurable_gker : Measurable (Function.uncurry gker) := by
  unfold Function.uncurry gker; fun_prop

lemma gker_symm (x y : ℝ) : gker x y = gker y x := by
  unfold gker
  rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring]
  ring

lemma exp_neg_sq_div_le (x : ℝ) {c : ℝ} (hc : 0 < c) : exp (-x ^ 2 / c) ≤ 1 :=
  exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg x)) hc.le)

lemma abs_gker_le (x y : ℝ) : |gker x y| ≤ √(2 * π) + √π * 2 + √(2 * π / 3) := by
  unfold gker
  have h1 := exp_neg_sq_div_le (x - y) (c := 2) two_pos
  have h2 := exp_neg_sq_div_le x (c := 4) (by norm_num)
  have h3 := exp_neg_sq_div_le y (c := 4) (by norm_num)
  have a1 := mul_le_mul_of_nonneg_left h1 (sqrt_nonneg (2 * π))
  have a2 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (sqrt_nonneg π)
  have b1 := mul_nonneg (sqrt_nonneg (2 * π)) (exp_pos (-(x - y) ^ 2 / 2)).le
  have b2 := mul_nonneg (sqrt_nonneg π) (add_pos (exp_pos (-x ^ 2 / 4)) (exp_pos (-y ^ 2 / 4))).le
  have c1 := sqrt_nonneg (2 * π / 3)
  rw [abs_le]
  constructor <;> linarith [one_add_one_eq_two (R := ℝ)]

lemma inv_sqrt_two_mul : √(2 * π) * (√2)⁻¹ = √π := by
  rw [sqrt_mul zero_le_two]
  have : √2 ≠ 0 := by positivity
  field_simp

/-- `E e^{-(x-Y)²/2} = 2^{-1/2} e^{-x²/4}`. -/
lemma integral_exp_shift (x : ℝ) : ∫ y, exp (-(x - y) ^ 2 / 2) ∂stdN = (√2)⁻¹ * exp (-x ^ 2 / 4) := by
  have e : ∀ y, exp (-(x - y) ^ 2 / 2) = exp (-x ^ 2 / 2) * exp (-(1 / 2) * y ^ 2 + x * y) := by
    intro y; rw [← exp_add]; ring_nf
  simp_rw [e]
  rw [integral_const_mul, integral_exp_quad _ _ (by norm_num), mul_left_comm, ← exp_add]
  norm_num
  ring_nf

lemma integral_exp_quarter : ∫ y, exp (-y ^ 2 / 4) ∂stdN = (√(3 / 2))⁻¹ := by
  have e : ∀ y : ℝ, exp (-y ^ 2 / 4) = exp (-(1 / 4) * y ^ 2) := fun y => by ring_nf
  simp_rw [e]
  rw [integral_exp_sq _ (by norm_num)]
  norm_num

lemma sqrt_pi_div : √π * (√(3 / 2))⁻¹ = √(2 * π / 3) := by
  rw [← sqrt_inv, ← sqrt_mul pi_pos.le]
  congr 1
  ring

lemma integrable_exp_quarter {ρ : Measure ℝ} [IsFiniteMeasure ρ] :
    Integrable (fun y : ℝ => exp (-y ^ 2 / 4)) ρ :=
  integrable_of_le_one (by fun_prop) (fun _ => (exp_pos _).le) fun y => exp_neg_sq_div_le y (by norm_num)

/-- The kernel is degenerate under the standard normal law. -/
theorem integral_gker (x : ℝ) : ∫ y, gker x y ∂stdN = 0 := by
  have h1 : Integrable (fun y => √(2 * π) * exp (-(x - y) ^ 2 / 2)) stdN :=
    (integrable_of_le_one (by fun_prop) (fun _ => (exp_pos _).le)
      fun y => exp_neg_sq_div_le (x - y) two_pos).const_mul _
  have h2 : Integrable (fun y => √π * (exp (-x ^ 2 / 4) + exp (-y ^ 2 / 4))) stdN :=
    ((integrable_const _).add integrable_exp_quarter).const_mul _
  unfold gker
  rw [integral_add (h1.sub h2 : Integrable (fun y => _ - _) stdN) (integrable_const _), integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_add (integrable_const _) integrable_exp_quarter,
    integral_exp_shift, integral_exp_quarter, ← mul_assoc, inv_sqrt_two_mul, mul_add √π, sqrt_pi_div]
  simp

attribute [local irreducible] gker

/-! ### Marginals and the pair of differences -/

lemma map_fst_corrLaw (r : ℝ) : (corrLaw r).map Prod.fst = stdN := by
  rw [corrLaw, Measure.map_map measurable_fst (measurable_corrMap r)]
  exact (measurePreserving_fst (μ := stdN) (ν := stdN)).map_eq

lemma map_snd_corrLaw {r : ℝ} (hr : |r| ≤ 1) : (corrLaw r).map Prod.snd = stdN := by
  have hr2 : r ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one r).2 hr
  have hf : Measurable fun x : ℝ => r * x := by fun_prop
  have hg : Measurable fun x : ℝ => √(1 - r ^ 2) * x := by fun_prop
  rw [corrLaw, Measure.map_map measurable_snd (measurable_corrMap r)]
  have e : (Prod.snd ∘ fun p : ℝ × ℝ => (p.1, r * p.1 + √(1 - r ^ 2) * p.2))
      = (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map (fun x => r * x) (fun x => √(1 - r ^ 2) * x) := rfl
  rw [e, ← Measure.map_map (by fun_prop) (hf.prodMap hg), ← Measure.map_prod_map _ _ hf hg]
  change (stdN.map (fun x => r * x)) ∗ (stdN.map (fun x => √(1 - r ^ 2) * x)) = stdN
  rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
  congr 1
  · simp
  · ext
    push_cast
    rw [sq_sqrt (by linarith)]
    ring

lemma integral_corr_fst (r : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ z, f z.1 ∂(corrLaw r) = ∫ x, f x ∂stdN := by
  conv_rhs => rw [← map_fst_corrLaw r]
  rw [integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

lemma integral_corr_snd {r : ℝ} (hr : |r| ≤ 1) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ z, f z.2 ∂(corrLaw r) = ∫ x, f x ∂stdN := by
  conv_rhs => rw [← map_snd_corrLaw hr]
  rw [integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]

instance (r : ℝ) : IsGaussian (corrLaw r) := by
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (r • ContinuousLinearMap.fst ℝ ℝ ℝ + √(1 - r ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have : corrLaw r = (stdN.prod stdN).map L := rfl
  rw [this]
  infer_instance

lemma integral_id_corrLaw {r : ℝ} (hr : |r| ≤ 1) : ∫ z, z ∂(corrLaw r) = 0 := by
  have hi : Integrable (fun z => z) (corrLaw r) := IsGaussian.integrable_id
  have h1 : (∫ z, z ∂(corrLaw r)).1 = 0 := by
    rw [fst_integral hi]
    refine (integral_corr_fst r (f := fun x => x) measurable_id).trans ?_
    exact integral_id_gaussianReal
  have h2 : (∫ z, z ∂(corrLaw r)).2 = 0 := by
    rw [snd_integral hi]
    refine (integral_corr_snd hr (f := fun x => x) measurable_id).trans ?_
    exact integral_id_gaussianReal
  exact Prod.ext h1 h2

/-- For two independent pairs with correlation `r`, the normalised differences form a pair with the same law,
here in the form of an integral. -/
lemma integral_diff {r : ℝ} (hr : |r| ≤ 1) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    ∫ p, f ((√2)⁻¹ • (p.1 - p.2)) ∂((corrLaw r).prod (corrLaw r)) = ∫ z, f z ∂(corrLaw r) := by
  have h := IsGaussian.map_rotation_eq_self (μ := corrLaw r) (integral_id_corrLaw hr) (-(π / 4))
  set R := ContinuousLinearMap.rotation (E := ℝ × ℝ) (-(π / 4)) with hR
  have hfst : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), (R p).1 = (√2)⁻¹ • (p.1 - p.2) := by
    intro p
    have hc : (√2)⁻¹ = √2 / 2 := by
      have h2 : √2 ≠ 0 := by positivity
      field_simp
      rw [sq_sqrt zero_le_two]
    rw [hR, ContinuousLinearMap.rotation_apply]
    simp only [cos_neg, sin_neg, cos_pi_div_four, sin_pi_div_four, hc, smul_sub, neg_smul]
    abel
  have hm : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => (R p).1 := measurable_fst.comp R.continuous.measurable
  have h2 : ((corrLaw r).prod (corrLaw r)).map (fun p => (R p).1) = corrLaw r := by
    have e : (fun p => (R p).1) = Prod.fst ∘ R := rfl
    rw [e, ← Measure.map_map measurable_fst R.continuous.measurable, h]
    exact (measurePreserving_fst (μ := corrLaw r) (ν := corrLaw r)).map_eq
  simp_rw [← hfst]
  conv_rhs => rw [← h2]
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]

/-! ### The closed forms -/

/-- `C(r)` in closed form. -/
noncomputable def Cform (r : ℝ) : ℝ :=
  2 * π * ((√(9 - 4 * r ^ 2))⁻¹ - √2 * (√(9 / 2 - r ^ 2 / 2))⁻¹ + 1 / 3)

/-- `V(r)` in closed form. -/
noncomputable def Vform (r : ℝ) : ℝ := 4 * π * ((√(9 / 4 - r ^ 2 / 4))⁻¹ - 2 / 3)

/-- The first constant of the covariance: `E[H(X,Y) H(X',Y')]`. -/
theorem integral_gker_mul_gker {r : ℝ} (hr : |r| ≤ 1) :
    ∫ z, ∫ w, gker z.1 w.1 * gker z.2 w.2 ∂(corrLaw r) ∂(corrLaw r) = Cform r := by
  set P := corrLaw r with hP
  set k : ℝ → ℝ → ℝ := fun x y => √(2 * π) * exp (-(x - y) ^ 2 / 2) with hk
  set m : ℝ → ℝ := fun x => √π * exp (-x ^ 2 / 4) with hm
  set c := √(2 * π / 3) with hc
  have hg : ∀ x y, gker x y = k x y - m x - m y + c := by
    intro x y; simp only [gker, hk, hm, hc]; ring
  have bk : ∀ x y, |k x y| ≤ √(2 * π) := fun x y => by
    simp only [hk]
    rw [abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (exp_pos _).le)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (exp_neg_sq_div_le _ two_pos)
  have bm : ∀ x, |m x| ≤ √π := fun x => by
    simp only [hm]
    rw [abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (exp_pos _).le)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (exp_neg_sq_div_le _ (by norm_num))
  set B := √(2 * π) + √π * 2 + √(2 * π / 3) with hB
  have bg : ∀ x y, |gker x y| ≤ B := abs_gker_le
  have mg : ∀ {α : Type} [MeasurableSpace α] (f g : α → ℝ), Measurable f → Measurable g →
      Measurable fun a => gker (f a) (g a) := fun f g hf hg => measurable_gker.comp (hf.prodMk hg)
  have mk : ∀ {α : Type} [MeasurableSpace α] (f g : α → ℝ), Measurable f → Measurable g →
      Measurable fun a => k (f a) (g a) := fun f g hf hg => by simp only [hk]; fun_prop
  have mm : ∀ {α : Type} [MeasurableSpace α] (f : α → ℝ), Measurable f → Measurable fun a => m (f a) :=
    fun f hf => by simp only [hm]; fun_prop
  have m11 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 := measurable_fst.comp measurable_fst
  have m12 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2 := measurable_snd.comp measurable_fst
  have m21 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1 := measurable_fst.comp measurable_snd
  have m22 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2 := measurable_snd.comp measurable_snd
  have integ : ∀ (F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (C : ℝ), Measurable F → (∀ p, |F p| ≤ C) →
      Integrable F (P.prod P) := fun F C hF h => integrable_of_abs_le hF C h
  have bmul : ∀ {a b A A' : ℝ}, |a| ≤ A → |b| ≤ A' → |a * b| ≤ A * A' := fun ha hb => by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  -- integrability
  have igg : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => gker p.1.1 p.2.1 * gker p.1.2 p.2.2) (P.prod P) :=
    integ _ (B * B) ((mg _ _ m11 m21).mul (mg _ _ m12 m22)) fun p => bmul (bg _ _) (bg _ _)
  have ikg : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => k p.1.1 p.2.1 * gker p.1.2 p.2.2) (P.prod P) :=
    integ _ (√(2 * π) * B) ((mk _ _ m11 m21).mul (mg _ _ m12 m22)) fun p => bmul (bk _ _) (bg _ _)
  have i1g : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => m p.1.1 * gker p.1.2 p.2.2) (P.prod P) :=
    integ _ (√π * B) ((mm _ m11).mul (mg _ _ m12 m22)) fun p => bmul (bm _) (bg _ _)
  have i2g : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => m p.2.1 * gker p.1.2 p.2.2) (P.prod P) :=
    integ _ (√π * B) ((mm _ m21).mul (mg _ _ m12 m22)) fun p => bmul (bm _) (bg _ _)
  have icg : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => c * gker p.1.2 p.2.2) (P.prod P) :=
    (integ _ B (mg _ _ m12 m22) fun p => bg _ _).const_mul c
  have ikk : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => k p.1.1 p.2.1 * k p.1.2 p.2.2) (P.prod P) :=
    integ _ (√(2 * π) * √(2 * π)) ((mk _ _ m11 m21).mul (mk _ _ m12 m22)) fun p => bmul (bk _ _) (bk _ _)
  have ik1 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => k p.1.1 p.2.1 * m p.1.2) (P.prod P) :=
    integ _ (√(2 * π) * √π) ((mk _ _ m11 m21).mul (mm _ m12)) fun p => bmul (bk _ _) (bm _)
  have ik2 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => k p.1.1 p.2.1 * m p.2.2) (P.prod P) :=
    integ _ (√(2 * π) * √π) ((mk _ _ m11 m21).mul (mm _ m22)) fun p => bmul (bk _ _) (bm _)
  have ikc : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => k p.1.1 p.2.1 * c) (P.prod P) :=
    (integ _ (√(2 * π)) (mk _ _ m11 m21) fun p => bk _ _).mul_const c
  -- degeneracy of the second factor
  have deg1 : ∀ y : ℝ, ∫ w, gker y w.2 ∂P = 0 := fun y => by
    rw [hP, integral_corr_snd hr (f := gker y) (mg _ _ measurable_const measurable_id)]
    exact integral_gker y
  have z1 : ∫ p, m p.1.1 * gker p.1.2 p.2.2 ∂(P.prod P) = 0 := by
    rw [integral_prod _ i1g]
    simp only [integral_const_mul, deg1, mul_zero, integral_zero]
  have z2 : ∫ p, m p.2.1 * gker p.1.2 p.2.2 ∂(P.prod P) = 0 := by
    rw [integral_prod_symm _ i2g]
    have : ∀ w : ℝ × ℝ, ∫ z : ℝ × ℝ, gker z.2 w.2 ∂P = 0 := fun w => by
      simp_rw [gker_symm _ w.2]
      exact deg1 w.2
    simp only [integral_const_mul, this, mul_zero, integral_zero]
  have z3 : ∫ p, c * gker p.1.2 p.2.2 ∂(P.prod P) = 0 := by
    rw [integral_const_mul, integral_prod _ (integ _ B (mg _ _ m12 m22) fun p => bg _ _)]
    simp [deg1]
  have step1 : ∫ p, gker p.1.1 p.2.1 * gker p.1.2 p.2.2 ∂(P.prod P)
      = ∫ p, k p.1.1 p.2.1 * gker p.1.2 p.2.2 ∂(P.prod P) := by
    have e : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), gker p.1.1 p.2.1 * gker p.1.2 p.2.2
        = k p.1.1 p.2.1 * gker p.1.2 p.2.2 - m p.1.1 * gker p.1.2 p.2.2 - m p.2.1 * gker p.1.2 p.2.2
          + c * gker p.1.2 p.2.2 := fun p => by rw [hg p.1.1]; ring
    have j1 := ikg.sub i1g
    have j2 := j1.sub i2g
    simp_rw [e]
    erw [integral_add j2 icg, integral_sub j1 i2g, integral_sub ikg i1g]
    rw [z1, z2, z3]
    ring
  -- the four remaining expectations
  have Ek : ∫ p, k p.1.1 p.2.1 ∂(P.prod P) = c := by
    rw [integral_prod _ (integ _ (√(2 * π)) (mk _ _ m11 m21) fun p => bk _ _)]
    have h1 : ∀ z : ℝ × ℝ, ∫ w : ℝ × ℝ, k z.1 w.1 ∂P = m z.1 := fun z => by
      rw [hP, integral_corr_fst r (f := k z.1) (mk _ _ measurable_const measurable_id)]
      simp only [hk, hm]
      rw [integral_const_mul, integral_exp_shift, ← mul_assoc, inv_sqrt_two_mul]
    simp_rw [h1]
    rw [hP, integral_corr_fst r (f := m) (mm _ measurable_id)]
    simp only [hm, hc]
    rw [integral_const_mul, integral_exp_quarter, sqrt_pi_div]
  have Ekm : ∫ p, k p.1.1 p.2.1 * m p.1.2 ∂(P.prod P) = π * (√(9 / 4 - r ^ 2 / 4))⁻¹ := by
    rw [integral_prod _ ik1]
    have h1 : ∀ z : ℝ × ℝ, ∫ w : ℝ × ℝ, k z.1 w.1 * m z.2 ∂P
        = π * exp (-(1 / 4) * z.1 ^ 2 - 1 / 4 * z.2 ^ 2) := fun z => by
      rw [integral_mul_const, hP, integral_corr_fst r (f := k z.1) (mk _ _ measurable_const measurable_id)]
      simp only [hk, hm]
      rw [integral_const_mul, integral_exp_shift, ← mul_assoc (√(2 * π)), inv_sqrt_two_mul]
      rw [mul_mul_mul_comm, mul_self_sqrt pi_pos.le, ← exp_add]
      ring_nf
    simp_rw [h1]
    rw [integral_const_mul, hP, integral_corr_exp (by norm_num) (by norm_num) hr]
    congr 3
    ring
  have Ekm' : ∫ p, k p.1.1 p.2.1 * m p.2.2 ∂(P.prod P) = π * (√(9 / 4 - r ^ 2 / 4))⁻¹ := by
    rw [← Ekm, ← integral_prod_swap (fun p : (ℝ × ℝ) × (ℝ × ℝ) => k p.1.1 p.2.1 * m p.1.2)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have : k p.2.1 p.1.1 = k p.1.1 p.2.1 := by
      simp only [hk]; congr 2; ring
    simp only [Prod.fst_swap, Prod.snd_swap, this]
  have Ekk : ∫ p, k p.1.1 p.2.1 * k p.1.2 p.2.2 ∂(P.prod P) = 2 * π * (√(9 - 4 * r ^ 2))⁻¹ := by
    set f : ℝ × ℝ → ℝ := fun u => 2 * π * exp (-1 * u.1 ^ 2 - 1 * u.2 ^ 2) with hf
    have e : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), k p.1.1 p.2.1 * k p.1.2 p.2.2 = f ((√2)⁻¹ • (p.1 - p.2)) := by
      intro p
      simp only [hk, hf, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      rw [mul_mul_mul_comm, mul_self_sqrt (by positivity), ← exp_add, mul_pow, mul_pow, inv_pow,
        sq_sqrt zero_le_two]
      ring_nf
    simp_rw [e]
    rw [hP, integral_diff hr (by simp only [hf]; fun_prop)]
    simp only [hf]
    rw [integral_const_mul, integral_corr_exp zero_le_one zero_le_one hr]
    congr 3
    ring
  have step2 : ∫ p, k p.1.1 p.2.1 * gker p.1.2 p.2.2 ∂(P.prod P)
      = 2 * π * (√(9 - 4 * r ^ 2))⁻¹ - π * (√(9 / 4 - r ^ 2 / 4))⁻¹ - π * (√(9 / 4 - r ^ 2 / 4))⁻¹
        + c * c := by
    have e : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), k p.1.1 p.2.1 * gker p.1.2 p.2.2
        = k p.1.1 p.2.1 * k p.1.2 p.2.2 - k p.1.1 p.2.1 * m p.1.2 - k p.1.1 p.2.1 * m p.2.2
          + k p.1.1 p.2.1 * c := fun p => by rw [hg p.1.2]; ring
    have j1 := ikk.sub ik1
    have j2 := j1.sub ik2
    simp_rw [e]
    erw [integral_add j2 ikc, integral_sub j1 ik2, integral_sub ikk ik1]
    rw [integral_mul_const, Ekk, Ekm, Ekm', Ek]
  rw [← integral_prod (fun p : (ℝ × ℝ) × (ℝ × ℝ) => gker p.1.1 p.2.1 * gker p.1.2 p.2.2) igg,
    step1, step2]
  have hcc : c * c = 2 * π / 3 := mul_self_sqrt (by positivity)
  have hr2 : r ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one r).2 hr
  have h92 : √(9 / 2 - r ^ 2 / 2) = √2 * √(9 / 4 - r ^ 2 / 4) := by
    rw [← sqrt_mul zero_le_two]; congr 1; ring
  have h2 : √2 ≠ 0 := by positivity
  rw [hcc, Cform, h92, mul_inv, ← mul_assoc (√2), mul_inv_cancel₀ h2]
  ring

lemma memLp_diag {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ] {f : α → ℝ}
    (hf : Measurable f) : MemLp (fun a => gker (f a) (f a)) 2 ρ :=
  MemLp.of_bound (measurable_gker.comp (hf.prodMk hf)).aestronglyMeasurable
    (√(2 * π) + √π * 2 + √(2 * π / 3))
    (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact abs_gker_le _ _)

lemma gker_diag (x : ℝ) : gker x x = (√(2 * π) + √(2 * π / 3)) + (-(2 * √π)) * exp (-x ^ 2 / 4) := by
  unfold gker
  rw [sub_self, zero_pow two_ne_zero, neg_zero, zero_div, exp_zero]
  ring

/-- The second constant of the covariance: `Cov(H(X,X), H(X',X'))`. -/
theorem cov_gker_diag {r : ℝ} (hr : |r| ≤ 1) :
    cov[fun z => gker z.1 z.1, fun z => gker z.2 z.2; corrLaw r] = Vform r := by
  set u : ℝ × ℝ → ℝ := fun z => exp (-z.1 ^ 2 / 4) with hu
  set v : ℝ × ℝ → ℝ := fun z => exp (-z.2 ^ 2 / 4) with hv
  have lu : MemLp u 2 (corrLaw r) := MemLp.of_bound (by fun_prop) 1 (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_exp]; exact exp_neg_sq_div_le _ (by norm_num))
  have lv : MemLp v 2 (corrLaw r) := MemLp.of_bound (by fun_prop) 1 (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_exp]; exact exp_neg_sq_div_le _ (by norm_num))
  have e1 : (fun z : ℝ × ℝ => gker z.1 z.1) = fun z => (√(2 * π) + √(2 * π / 3)) + (-(2 * √π)) * u z := by
    funext z; exact gker_diag _
  have e2 : (fun z : ℝ × ℝ => gker z.2 z.2) = fun z => (√(2 * π) + √(2 * π / 3)) + (-(2 * √π)) * v z := by
    funext z; exact gker_diag _
  rw [e1, e2, covariance_const_add_left ((lu.integrable one_le_two).const_mul _),
    covariance_const_add_right ((lv.integrable one_le_two).const_mul _), covariance_const_mul_left,
    covariance_const_mul_right, covariance_eq_sub lu lv]
  have Eu : ∫ z, u z ∂(corrLaw r) = (√(3 / 2))⁻¹ := by
    rw [hu, integral_corr_fst r (f := fun x => exp (-x ^ 2 / 4)) (by fun_prop), integral_exp_quarter]
  have Ev : ∫ z, v z ∂(corrLaw r) = (√(3 / 2))⁻¹ := by
    rw [hv, integral_corr_snd hr (f := fun x => exp (-x ^ 2 / 4)) (by fun_prop), integral_exp_quarter]
  have Euv : ∫ z, (u * v) z ∂(corrLaw r) = (√(9 / 4 - r ^ 2 / 4))⁻¹ := by
    have e : ∀ z, (u * v) z = exp (-(1 / 4) * z.1 ^ 2 - 1 / 4 * z.2 ^ 2) := fun z => by
      simp only [Pi.mul_apply, hu, hv]; rw [← exp_add]; ring_nf
    simp_rw [e]
    rw [integral_corr_exp (by norm_num) (by norm_num) hr]
    congr 2
    ring
  rw [Eu, Ev, Euv, Vform, ← mul_inv, mul_self_sqrt (by norm_num)]
  have : -(2 * √π) * -(2 * √π) = 4 * π := by
    rw [neg_mul_neg, mul_mul_mul_comm, mul_self_sqrt pi_pos.le]; ring
  rw [← mul_assoc, this]
  norm_num

/-! ### Moments of one slice -/

/-- `E H(X,X)`. -/
theorem integral_gker_diag : ∫ x, gker x x ∂stdN = √(2 * π) * (1 - (√3)⁻¹) := by
  simp_rw [gker_diag]
  rw [integral_add (integrable_const _) (integrable_exp_quarter.const_mul _), integral_const_mul,
    integral_exp_quarter]
  have h1 : √π * (√(3 / 2))⁻¹ = √(2 * π) * (√3)⁻¹ := by
    rw [sqrt_pi_div, sqrt_div (by positivity), div_eq_mul_inv]
  have h2 : √(2 * π / 3) = √(2 * π) * (√3)⁻¹ := by
    rw [sqrt_div (by positivity), div_eq_mul_inv]
  simp only [integral_const, probReal_univ, one_smul]
  rw [neg_mul, mul_assoc, h1, h2]
  ring

lemma corrLaw_one : corrLaw 1 = stdN.map fun x => (x, x) := by
  have hd : Measurable fun x : ℝ => (x, x) := measurable_id.prodMk measurable_id
  have e : (fun p : ℝ × ℝ => (p.1, 1 * p.1 + √(1 - 1 ^ 2) * p.2)) = (fun x => (x, x)) ∘ Prod.fst := by
    funext p; simp
  rw [corrLaw, e, ← Measure.map_map hd measurable_fst,
    (measurePreserving_fst (μ := stdN) (ν := stdN)).map_eq]

/-- `E H(X,Y)² = C₁` for independent standard normals. -/
theorem integral_gker_sq :
    ∫ x, ∫ y, gker x y ^ 2 ∂stdN ∂stdN = 2 * π * ((√5)⁻¹ - (√2)⁻¹ + 1 / 3) := by
  have hd : Measurable fun x : ℝ => (x, x) := measurable_id.prodMk measurable_id
  have h := integral_gker_mul_gker (r := 1) (by norm_num)
  have hF : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => gker p.1.1 p.2.1 * gker p.1.2 p.2.2 :=
    (measurable_gker.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).mul
      (measurable_gker.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  have hin : StronglyMeasurable fun z : ℝ × ℝ =>
      ∫ w, gker z.1 w.1 * gker z.2 w.2 ∂(stdN.map fun x => (x, x)) :=
    hF.stronglyMeasurable.integral_prod_right'
  rw [corrLaw_one, integral_map hd.aemeasurable hin.aestronglyMeasurable] at h
  have e : ∀ x : ℝ, ∫ w, gker x w.1 * gker x w.2 ∂(stdN.map fun x => (x, x)) = ∫ y, gker x y ^ 2 ∂stdN := by
    intro x
    have hm : Measurable fun w : ℝ × ℝ => gker x w.1 * gker x w.2 :=
      (measurable_gker.comp (measurable_const.prodMk measurable_fst)).mul
        (measurable_gker.comp (measurable_const.prodMk measurable_snd))
    rw [integral_map hd.aemeasurable hm.aestronglyMeasurable]
    simp_rw [sq]
  simp only [e] at h
  rw [h, Cform]
  have h4 : √(9 / 2 - 1 ^ 2 / 2) = 2 := by
    rw [show (9 / 2 - 1 ^ 2 / 2 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  have h5 : (9 : ℝ) - 4 * 1 ^ 2 = 5 := by norm_num
  have h2 : √2 * (2 : ℝ)⁻¹ = (√2)⁻¹ := by
    have : √2 ≠ 0 := by positivity
    field_simp
    rw [sq_sqrt zero_le_two]
  rw [h4, h5, h2]

/-- `Var H(X,X) = V₁`. -/
theorem variance_gker_diag : Var[fun x => gker x x; stdN] = 4 * π * ((√2)⁻¹ - 2 / 3) := by
  have hm : Measurable fun x : ℝ => gker x x := measurable_gker.comp (measurable_id.prodMk measurable_id)
  have h := cov_gker_diag (r := 1) (by norm_num)
  have hd : Measurable fun x : ℝ => (x, x) := measurable_id.prodMk measurable_id
  rw [corrLaw_one, covariance_map_fun (X := fun z : ℝ × ℝ => gker z.1 z.1) (Y := fun z : ℝ × ℝ => gker z.2 z.2)
    (hm.comp measurable_fst).aestronglyMeasurable
    (hm.comp measurable_snd).aestronglyMeasurable hd.aemeasurable] at h
  rw [← covariance_self hm.aemeasurable, h, Vform]
  rw [show (9 / 4 - 1 ^ 2 / 4 : ℝ) = 2 by norm_num]

/-! ### Expansion at `r = 0` -/

lemma inv_sqrt_expand {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    |(√(9 - w))⁻¹ - 1 / 3 - w / 54| ≤ w ^ 2 / 300 := by
  set s := √(9 - w) with hs
  have hs2 : s ^ 2 = 9 - w := sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hsl : 2 ≤ s := by nlinarith
  have hsu : s ≤ 3 := by nlinarith
  have hw : w = 9 - s ^ 2 := by linarith
  have key : s⁻¹ - 1 / 3 - w / 54 = w ^ 2 * ((s + 6) / (54 * s * (s + 3) ^ 2)) := by
    have : s ≠ 0 := by linarith
    have : s + 3 ≠ 0 := by linarith
    rw [hw]
    field_simp
    ring
  have hden : 0 < 54 * s * (s + 3) ^ 2 := by
    have : 0 < s := by linarith
    positivity
  have hq : (s + 6) / (54 * s * (s + 3) ^ 2) ≤ 1 / 300 := by
    rw [div_le_iff₀ hden]
    have h25 : 25 ≤ (s + 3) ^ 2 := by nlinarith
    have h50 : 50 ≤ s * (s + 3) ^ 2 := by nlinarith
    nlinarith
  have hq0 : 0 ≤ (s + 6) / (54 * s * (s + 3) ^ 2) := div_nonneg (by linarith) hden.le
  rw [key, abs_of_nonneg (mul_nonneg (sq_nonneg _) hq0)]
  calc w ^ 2 * ((s + 6) / (54 * s * (s + 3) ^ 2)) ≤ w ^ 2 * (1 / 300) :=
        mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    _ = w ^ 2 / 300 := by ring

lemma sq_le_quarter {r : ℝ} (hr : |r| ≤ 1 / 2) : r ^ 2 ≤ 1 / 4 := by
  have := pow_le_pow_left₀ (abs_nonneg r) hr 2
  rw [sq_abs] at this
  linarith

/-- `√2 (9/2 - r²/2)^{-1/2} = 2 (9 - r²)^{-1/2}`. -/
lemma sqrt_two_mul_inv (r : ℝ) : √2 * (√(9 / 2 - r ^ 2 / 2))⁻¹ = 2 * (√(9 - r ^ 2))⁻¹ := by
  have e : 9 / 2 - r ^ 2 / 2 = (9 - r ^ 2) / 2 := by ring
  have h2 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  rw [e, sqrt_div' _ zero_le_two, inv_div, div_eq_mul_inv, ← mul_assoc, h2]

lemma inv_sqrt_quarter (r : ℝ) : (√(9 / 4 - r ^ 2 / 4))⁻¹ = 2 * (√(9 - r ^ 2))⁻¹ := by
  have e : 9 / 4 - r ^ 2 / 4 = (9 - r ^ 2) / 2 ^ 2 := by ring
  rw [e, sqrt_div' _ (sq_nonneg _), sqrt_sq zero_le_two, inv_div, div_eq_mul_inv]

/-- `C(r) = 2π r²/27 + O(r⁴)` on `|r| ≤ 1/2`. -/
theorem Cform_expand {r : ℝ} (hr : |r| ≤ 1 / 2) : |Cform r - 2 * π * r ^ 2 / 27| ≤ r ^ 4 := by
  have hu := sq_le_quarter hr
  have h1 := inv_sqrt_expand (w := 4 * r ^ 2) (by positivity) (by linarith)
  have h2 := inv_sqrt_expand (w := r ^ 2) (sq_nonneg r) (by linarith)
  have e : Cform r - 2 * π * r ^ 2 / 27 = 2 * π * (((√(9 - 4 * r ^ 2))⁻¹ - 1 / 3 - 4 * r ^ 2 / 54)
      - 2 * ((√(9 - r ^ 2))⁻¹ - 1 / 3 - r ^ 2 / 54)) := by
    rw [Cform, sqrt_two_mul_inv]; ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have h3 : |((√(9 - 4 * r ^ 2))⁻¹ - 1 / 3 - 4 * r ^ 2 / 54) - 2 * ((√(9 - r ^ 2))⁻¹ - 1 / 3 - r ^ 2 / 54)|
      ≤ (4 * r ^ 2) ^ 2 / 300 + 2 * ((r ^ 2) ^ 2 / 300) := by
    refine (abs_sub _ _).trans (add_le_add h1 ?_)
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left h2 zero_le_two
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  have h4 : 0 ≤ r ^ 4 := by positivity
  nlinarith [pi_le_four, pi_pos, mul_le_mul_of_nonneg_right pi_le_four h4]

/-- `V(r) = 4π r²/27 + O(r⁴)` on `|r| ≤ 1/2`. -/
theorem Vform_expand {r : ℝ} (hr : |r| ≤ 1 / 2) : |Vform r - 4 * π * r ^ 2 / 27| ≤ r ^ 4 := by
  have hu := sq_le_quarter hr
  have h2 := inv_sqrt_expand (w := r ^ 2) (sq_nonneg r) (by linarith)
  have e : Vform r - 4 * π * r ^ 2 / 27 = 8 * π * ((√(9 - r ^ 2))⁻¹ - 1 / 3 - r ^ 2 / 54) := by
    rw [Vform, inv_sqrt_quarter]; ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * π)]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  have h4 : 0 ≤ r ^ 4 := by positivity
  nlinarith [pi_le_four, pi_pos, mul_le_mul_of_nonneg_right pi_le_four h4]

/-- The covariance `2(1-1/N) C(r) + V(r)/N` equals `4π r²/27 + O(r⁴)` uniformly in `N ≥ 1`. -/
theorem cov_form_expand {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : |r| ≤ 1 / 2) :
    |(2 * (1 - 1 / (N : ℝ)) * Cform r + Vform r / N) - 4 * π * r ^ 2 / 27| ≤ 3 * r ^ 4 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set t := 1 / (N : ℝ) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hN0).2 hN1
  have e : (2 * (1 - t) * Cform r + Vform r / N) - 4 * π * r ^ 2 / 27
      = 2 * (1 - t) * (Cform r - 2 * π * r ^ 2 / 27) + t * (Vform r - 4 * π * r ^ 2 / 27) := by
    rw [ht]; ring
  rw [e]
  have h4 : 0 ≤ r ^ 4 := by positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (2 * (1 - t)), abs_mul t, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * (1 - t)), abs_of_nonneg ht0]
  have a := mul_le_mul (by linarith : 2 * (1 - t) ≤ 2) (Cform_expand hr) (abs_nonneg _) zero_le_two
  have b := mul_le_mul ht1 (Vform_expand hr) (abs_nonneg _) zero_le_one
  linarith

/-- `E[H(X,Y) H(X',Y')] = 2π r²/27 + O(r⁴)` on `|r| ≤ 1/2`. -/
theorem integral_gker_mul_gker_expand {r : ℝ} (hr : |r| ≤ 1 / 2) :
    |(∫ z, ∫ w, gker z.1 w.1 * gker z.2 w.2 ∂(corrLaw r) ∂(corrLaw r)) - 2 * π * r ^ 2 / 27| ≤ r ^ 4 := by
  rw [integral_gker_mul_gker (hr.trans (by norm_num))]
  exact Cform_expand hr

/-- `Cov(H(X,X), H(X',X')) = 4π r²/27 + O(r⁴)` on `|r| ≤ 1/2`. -/
theorem cov_gker_diag_expand {r : ℝ} (hr : |r| ≤ 1 / 2) :
    |cov[fun z => gker z.1 z.1, fun z => gker z.2 z.2; corrLaw r] - 4 * π * r ^ 2 / 27| ≤ r ^ 4 := by
  rw [cov_gker_diag (hr.trans (by norm_num))]
  exact Vform_expand hr

/-! ### The statistic of a batch -/

section Batch

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}

/-- The mean of the statistic of an i.i.d. standard normal batch. -/
theorem integral_cfStat (hN : 1 ≤ N) {X : Fin N → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    (hind : iIndepFun X μ) (hlaw : ∀ j, μ.map (X j) = stdN) :
    ∫ ω, cfStat (fun j => X j ω) ∂μ = √(2 * π) * (1 - (√3)⁻¹) := by
  have hd : Measurable fun x : ℝ => (x, x) := measurable_id.prodMk measurable_id
  have h := integral_doubleSum (μ := μ) (P := stdN.map fun x => (x, x)) (N := N) hN
    (Z := fun j ω => (X j ω, X j ω)) (fun j => hd.comp (hX j)) (hind.comp (fun _ x => (x, x)) fun _ => hd)
    (fun j => by rw [← hlaw j, Measure.map_map hd (hX j)]; rfl) measurable_gker ⟨_, abs_gker_le⟩
    (fun x => by
      have hm : Measurable fun z : ℝ × ℝ => gker x z.1 :=
        measurable_gker.comp (measurable_const.prodMk measurable_fst)
      rw [integral_map hd.aemeasurable hm.aestronglyMeasurable]; exact integral_gker x)
  have hm : Measurable fun z : ℝ × ℝ => gker z.1 z.1 :=
    measurable_gker.comp (measurable_fst.prodMk measurable_fst)
  rw [integral_map hd.aemeasurable hm.aestronglyMeasurable, integral_gker_diag] at h
  simp_rw [cfStat_eq_doubleSum hN]
  exact h

/-- The variance of the statistic of an i.i.d. standard normal batch. -/
theorem variance_cfStat (hN : 1 ≤ N) {X : Fin N → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    (hind : iIndepFun X μ) (hlaw : ∀ j, μ.map (X j) = stdN) :
    Var[fun ω => cfStat (fun j => X j ω); μ]
      = 2 * (1 - 1 / (N : ℝ)) * (2 * π * ((√5)⁻¹ - (√2)⁻¹ + 1 / 3))
        + (4 * π * ((√2)⁻¹ - 2 / 3)) / N := by
  simp_rw [cfStat_eq_doubleSum hN]
  rw [var_doubleSum hN hX hind hlaw measurable_gker ⟨_, abs_gker_le⟩ gker_symm integral_gker,
    integral_gker_sq, variance_gker_diag]

/-- The covariance of the statistics of two slices with correlation `r` of one batch. -/
theorem cov_cfStat (hN : 1 ≤ N) {r : ℝ} (hr : |r| ≤ 1) {Z : Fin N → Ω → ℝ × ℝ} (hZ : ∀ j, Measurable (Z j))
    (hind : iIndepFun Z μ) (hlaw : ∀ j, μ.map (Z j) = corrLaw r) :
    cov[fun ω => cfStat (fun j => (Z j ω).1), fun ω => cfStat (fun j => (Z j ω).2); μ]
      = 2 * (1 - 1 / (N : ℝ)) * Cform r + Vform r / N := by
  simp_rw [cfStat_eq_doubleSum hN]
  rw [cov_doubleSum hN hZ hind hlaw measurable_gker measurable_gker ⟨_, abs_gker_le⟩ ⟨_, abs_gker_le⟩
    gker_symm gker_symm
    (fun x => by
      rw [integral_corr_fst r (f := gker x) (measurable_gker.comp (measurable_const.prodMk measurable_id))]
      exact integral_gker x)
    (fun x => by
      rw [integral_corr_snd hr (f := gker x) (measurable_gker.comp (measurable_const.prodMk measurable_id))]
      exact integral_gker x),
    integral_gker_mul_gker hr, cov_gker_diag hr]

end Batch

/-! ### Non-vacuity -/

lemma inv_sqrt_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a * b ^ 2 < 1) : b < (√a)⁻¹ := by
  rw [lt_inv_comm₀ hb (sqrt_pos.2 ha), sqrt_lt' (inv_pos.2 hb), inv_pow, lt_inv_comm₀ ha (by positivity),
    ← one_div, lt_div_iff₀ ha, mul_comm]
  exact h

lemma inv_sqrt_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : 1 < a * b ^ 2) : (√a)⁻¹ < b := by
  rw [inv_lt_comm₀ (sqrt_pos.2 ha) hb, lt_sqrt (inv_pos.2 hb).le, inv_pow, ← one_div,
    div_lt_iff₀ (by positivity)]
  exact h

/-- `C₁ > 0`. -/
theorem C_one_pos : 0 < 2 * π * ((√5)⁻¹ - (√2)⁻¹ + 1 / 3) := by
  have h1 := inv_sqrt_gt (a := 5) (b := 0.447) (by norm_num) (by norm_num) (by norm_num)
  have h2 := inv_sqrt_lt (a := 2) (b := 0.708) (by norm_num) (by norm_num) (by norm_num)
  exact mul_pos (by positivity) (by norm_num at h1 h2 ⊢; linarith)

/-- `V₁ > 0`. -/
theorem V_one_pos : 0 < 4 * π * ((√2)⁻¹ - 2 / 3) := by
  have h := inv_sqrt_gt (a := 2) (b := 0.7) (by norm_num) (by norm_num) (by norm_num)
  exact mul_pos (by positivity) (by norm_num at h ⊢; linarith)

/-- `C(1/2) > 0`, in particular the first constant of the covariance is not identically zero. -/
theorem Cform_half_pos : 0 < Cform (1 / 2) := by
  have h1 := inv_sqrt_gt (a := 8) (b := 0.3535) (by norm_num) (by norm_num) (by norm_num)
  have h2 := inv_sqrt_lt (a := 35 / 4) (b := 0.3381) (by norm_num) (by norm_num) (by norm_num)
  rw [Cform, sqrt_two_mul_inv, show (9 : ℝ) - 4 * (1 / 2) ^ 2 = 8 by norm_num,
    show (9 : ℝ) - (1 / 2) ^ 2 = 35 / 4 by norm_num]
  exact mul_pos (by positivity) (by norm_num at h1 h2 ⊢; linarith)

theorem C_half_ne_zero :
    ∫ z, ∫ w, gker z.1 w.1 * gker z.2 w.2 ∂(corrLaw (1 / 2)) ∂(corrLaw (1 / 2)) ≠ 0 := by
  rw [integral_gker_mul_gker (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num)]
  exact Cform_half_pos.ne'

/-- The kernel is not zero, and for the batch `x = 0` of size one the statistic is positive. -/
theorem kernel_form_content : 0 < cfStat (fun _ : Fin 1 => (0 : ℝ)) := by
  rw [cfStat_eq_doubleSum le_rfl]
  have e : doubleSum gker (fun _ : Fin 1 => (0 : ℝ)) = gker 0 0 := by simp [doubleSum]
  rw [e, gker_diag, zero_pow two_ne_zero, neg_zero, zero_div, exp_zero, mul_one]
  have h1 : √(2 * π / 3) = √(2 * π) * (√3)⁻¹ := by rw [sqrt_div (by positivity), div_eq_mul_inv]
  have h2 : √(2 * π) = √2 * √π := sqrt_mul zero_le_two _
  have h3 := inv_sqrt_gt (a := 3) (b := 0.57) (by norm_num) (by norm_num) (by norm_num)
  have h4 : 1.41 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h5 : 0 < √π := sqrt_pos.2 pi_pos
  rw [h1, h2]
  have h6 : 2 < √2 * (1 + (√3)⁻¹) := by
    have := mul_lt_mul h4 (by linarith : (1.57 : ℝ) ≤ 1 + (√3)⁻¹) (by norm_num) (sqrt_nonneg 2)
    norm_num at this ⊢; linarith
  nlinarith [mul_lt_mul_of_pos_right h6 h5]

/-- The hypotheses of the statements for a batch hold together: two independent pairs with correlation `r`. -/
theorem batch_content (r : ℝ) :
    let μ : Measure (Fin 2 → ℝ × ℝ) := Measure.pi fun _ => corrLaw r
    let Z : Fin 2 → (Fin 2 → ℝ × ℝ) → ℝ × ℝ := fun j ω => ω j
    IsProbabilityMeasure μ ∧ (∀ j, Measurable (Z j)) ∧ iIndepFun Z μ ∧ (∀ j, μ.map (Z j) = corrLaw r) := by
  intro μ Z
  exact ⟨inferInstance, fun j => measurable_pi_apply j,
    iIndepFun_pi (μ := fun _ : Fin 2 => corrLaw r) (X := fun _ x => x) fun _ => aemeasurable_id,
    fun j => (measurePreserving_eval (fun _ : Fin 2 => corrLaw r) j).map_eq⟩

end SigregVar
