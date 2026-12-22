import SigregVar.DoubleSum
import SigregVar.GaussKernel

/-!
# The kernel of the statistic computed by quadrature

Knots `t_l`, weights `w_l > 0`, `g_l = exp(-t_l^2/2)`. The statistic of one slice is the double sum of the kernel
`H(x, y) = Σ_l w_l [(cos t_l x - g_l)(cos t_l y - g_l) + sin t_l x sin t_l y]`. The kernel is degenerate under the
standard normal law; the moments needed for the covariance of two slices of one batch have closed forms.
-/

open MeasureTheory ProbabilityTheory Real

namespace SigregVar

/-- The law of `(X, r X + sqrt(1 - r^2) G)` with `X`, `G` independent standard normal. -/
noncomputable def pairLaw (r : ℝ) : Measure (ℝ × ℝ) :=
  (stdN.prod stdN).map fun p => (p.1, r * p.1 + √(1 - r ^ 2) * p.2)

/-- `g(a) = exp(-a^2/2)`. -/
noncomputable def gW (a : ℝ) : ℝ := exp (-a ^ 2 / 2)

section Kernel

variable {L : ℕ} (t w : Fin L → ℝ)

/-- The kernel of the statistic with knots `t` and weights `w`. -/
noncomputable def quadH (x y : ℝ) : ℝ :=
  ∑ l, w l * ((cos (t l * x) - gW (t l)) * (cos (t l * y) - gW (t l)) + sin (t l * x) * sin (t l * y))

/-- The closed form of `E[H(X,Y) H(X',Y')]`. -/
noncomputable def quadC (r : ℝ) : ℝ :=
  ∑ l, ∑ m, w l * w m * gW (t l) ^ 2 * gW (t m) ^ 2 *
    ((cosh (t l * t m * r) - 1) ^ 2 + sinh (t l * t m * r) ^ 2)

/-- The closed form of `Cov(H(X,X), H(X',X'))`. -/
noncomputable def quadV (r : ℝ) : ℝ :=
  4 * ∑ l, ∑ m, w l * w m * gW (t l) ^ 2 * gW (t m) ^ 2 * (cosh (t l * t m * r) - 1)

/-- `S_2 = Σ_l w_l t_l^2 g_l^2`. -/
noncomputable def quadS2 : ℝ := ∑ l, w l * t l ^ 2 * gW (t l) ^ 2

end Kernel

/-! ### Trigonometric moments of the normal law -/

lemma integrable_cos_comp {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ] {f : α → ℝ}
    (hf : Measurable f) : Integrable (fun a => cos (f a)) ρ :=
  integrable_of_abs_le (measurable_cos.comp hf) 1 fun _ => abs_cos_le_one _

lemma integrable_sin_comp {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ] {f : α → ℝ}
    (hf : Measurable f) : Integrable (fun a => sin (f a)) ρ :=
  integrable_of_abs_le (measurable_sin.comp hf) 1 fun _ => abs_sin_le_one _

lemma integrable_exp_mul_I (a : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (a * x * Complex.I)) stdN := by
  refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
  rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

lemma integral_exp_mul_I (a : ℝ) :
    ∫ x, Complex.exp (a * x * Complex.I) ∂stdN = (gW a : ℂ) := by
  rw [← charFun_apply_real, charFun_gaussianReal]
  simp [gW, neg_div]

/-- `E cos(aX) = exp(-a^2/2)`. -/
theorem integral_cos_mul (a : ℝ) : ∫ x, cos (a * x) ∂stdN = gW a := by
  have h := integral_re (integrable_exp_mul_I a)
  rw [integral_exp_mul_I] at h
  simpa [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re] using h

/-- `E sin(aX) = 0`. -/
theorem integral_sin_mul (a : ℝ) : ∫ x, sin (a * x) ∂stdN = 0 := by
  have h := integral_im (integrable_exp_mul_I a)
  rw [integral_exp_mul_I] at h
  simpa [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im] using h

lemma integral_cos_lin (c d : ℝ) :
    ∫ p, cos (c * p.1 + d * p.2) ∂(stdN.prod stdN) = gW c * gW d := by
  have h1 : Integrable (fun p : ℝ × ℝ => cos (c * p.1) * cos (d * p.2)) (stdN.prod stdN) :=
    (integrable_cos_comp (measurable_const_mul c)).mul_prod (integrable_cos_comp (measurable_const_mul d))
  have h2 : Integrable (fun p : ℝ × ℝ => sin (c * p.1) * sin (d * p.2)) (stdN.prod stdN) :=
    (integrable_sin_comp (measurable_const_mul c)).mul_prod (integrable_sin_comp (measurable_const_mul d))
  simp_rw [cos_add]
  rw [integral_sub h1 h2, integral_prod_mul (fun x => cos (c * x)) (fun y => cos (d * y)),
    integral_prod_mul (fun x => sin (c * x)) (fun y => sin (d * y))]
  simp [integral_cos_mul, integral_sin_mul]

lemma integral_sin_lin (c d : ℝ) :
    ∫ p, sin (c * p.1 + d * p.2) ∂(stdN.prod stdN) = 0 := by
  have h1 : Integrable (fun p : ℝ × ℝ => sin (c * p.1) * cos (d * p.2)) (stdN.prod stdN) :=
    (integrable_sin_comp (measurable_const_mul c)).mul_prod (integrable_cos_comp (measurable_const_mul d))
  have h2 : Integrable (fun p : ℝ × ℝ => cos (c * p.1) * sin (d * p.2)) (stdN.prod stdN) :=
    (integrable_cos_comp (measurable_const_mul c)).mul_prod (integrable_sin_comp (measurable_const_mul d))
  simp_rw [sin_add]
  rw [integral_add h1 h2, integral_prod_mul (fun x => sin (c * x)) (fun y => cos (d * y)),
    integral_prod_mul (fun x => cos (c * x)) (fun y => sin (d * y))]
  simp [integral_sin_mul]

lemma measurable_pairMap (r : ℝ) :
    Measurable fun p : ℝ × ℝ => (p.1, r * p.1 + √(1 - r ^ 2) * p.2) := by fun_prop

instance (r : ℝ) : IsProbabilityMeasure (pairLaw r) :=
  by unfold pairLaw; infer_instance

lemma integral_pairLaw (r : ℝ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂pairLaw r = ∫ p, f (p.1, r * p.1 + √(1 - r ^ 2) * p.2) ∂(stdN.prod stdN) :=
  integral_map (measurable_pairMap r).aemeasurable hf.aestronglyMeasurable

lemma integral_cos_pairLaw {r : ℝ} (hr : |r| ≤ 1) (a b : ℝ) :
    ∫ z, cos (a * z.1 + b * z.2) ∂pairLaw r = gW a * gW b * exp (-(a * b * r)) := by
  have hs : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 :=
    sq_sqrt (by nlinarith [abs_le.1 hr, sq_abs r, abs_nonneg r])
  have e : ∀ p : ℝ × ℝ, a * p.1 + b * (r * p.1 + √(1 - r ^ 2) * p.2)
      = (a + b * r) * p.1 + (b * √(1 - r ^ 2)) * p.2 := fun p => by ring
  rw [integral_pairLaw r (by fun_prop)]
  simp only [e]
  rw [integral_cos_lin]
  simp only [gW, ← exp_add]
  congr 1
  rw [mul_pow b, hs]
  ring

lemma integral_sin_pairLaw (r : ℝ) (a b : ℝ) : ∫ z, sin (a * z.1 + b * z.2) ∂pairLaw r = 0 := by
  have e : ∀ p : ℝ × ℝ, a * p.1 + b * (r * p.1 + √(1 - r ^ 2) * p.2)
      = (a + b * r) * p.1 + (b * √(1 - r ^ 2)) * p.2 := fun p => by ring
  rw [integral_pairLaw r (by fun_prop)]
  simp only [e]
  exact integral_sin_lin _ _

/-- `E cos(aX) cos(bX') = exp(-(a^2+b^2)/2) cosh(abr)`. -/
theorem integral_cos_cos {r : ℝ} (hr : |r| ≤ 1) (a b : ℝ) :
    ∫ z, cos (a * z.1) * cos (b * z.2) ∂pairLaw r = exp (-(a ^ 2 + b ^ 2) / 2) * cosh (a * b * r) := by
  have e : ∀ z : ℝ × ℝ, cos (a * z.1) * cos (b * z.2)
      = (cos (a * z.1 + (-b) * z.2) + cos (a * z.1 + b * z.2)) / 2 := fun z => by
    rw [neg_mul, ← sub_eq_add_neg, cos_sub, cos_add]; ring
  have hg : exp (-(a ^ 2 + b ^ 2) / 2) = gW a * gW b := by
    simp only [gW, ← exp_add]; ring_nf
  simp_rw [e]
  rw [integral_div, integral_add (integrable_cos_comp (by fun_prop)) (integrable_cos_comp (by fun_prop)),
    integral_cos_pairLaw hr, integral_cos_pairLaw hr, hg, cosh_eq]
  have h1 : gW (-b) = gW b := by simp [gW]
  have h2 : -(a * -b * r) = a * b * r := by ring
  rw [h1, h2]
  ring

/-- `E sin(aX) sin(bX') = exp(-(a^2+b^2)/2) sinh(abr)`. -/
theorem integral_sin_sin {r : ℝ} (hr : |r| ≤ 1) (a b : ℝ) :
    ∫ z, sin (a * z.1) * sin (b * z.2) ∂pairLaw r = exp (-(a ^ 2 + b ^ 2) / 2) * sinh (a * b * r) := by
  have e : ∀ z : ℝ × ℝ, sin (a * z.1) * sin (b * z.2)
      = (cos (a * z.1 + (-b) * z.2) - cos (a * z.1 + b * z.2)) / 2 := fun z => by
    rw [neg_mul, ← sub_eq_add_neg, cos_sub, cos_add]; ring
  have hg : exp (-(a ^ 2 + b ^ 2) / 2) = gW a * gW b := by
    simp only [gW, ← exp_add]; ring_nf
  simp_rw [e]
  rw [integral_div, integral_sub (integrable_cos_comp (by fun_prop)) (integrable_cos_comp (by fun_prop)),
    integral_cos_pairLaw hr, integral_cos_pairLaw hr, hg, sinh_eq]
  have h1 : gW (-b) = gW b := by simp [gW]
  have h2 : -(a * -b * r) = a * b * r := by ring
  rw [h1, h2]
  ring

/-- `E sin(aX) cos(bX') = 0`. -/
theorem integral_sin_cos (r a b : ℝ) : ∫ z, sin (a * z.1) * cos (b * z.2) ∂pairLaw r = 0 := by
  have e : ∀ z : ℝ × ℝ, sin (a * z.1) * cos (b * z.2)
      = (sin (a * z.1 + b * z.2) + sin (a * z.1 + (-b) * z.2)) / 2 := fun z => by
    rw [neg_mul, ← sub_eq_add_neg, sin_sub, sin_add]; ring
  simp_rw [e]
  rw [integral_div, integral_add (integrable_sin_comp (by fun_prop)) (integrable_sin_comp (by fun_prop)),
    integral_sin_pairLaw, integral_sin_pairLaw]
  simp

/-- `E cos(aX) sin(bX') = 0`. -/
theorem integral_cos_sin (r a b : ℝ) : ∫ z, cos (a * z.1) * sin (b * z.2) ∂pairLaw r = 0 := by
  have e : ∀ z : ℝ × ℝ, cos (a * z.1) * sin (b * z.2)
      = (sin (a * z.1 + b * z.2) - sin (a * z.1 + (-b) * z.2)) / 2 := fun z => by
    rw [neg_mul, ← sub_eq_add_neg, sin_sub, sin_add]; ring
  simp_rw [e]
  rw [integral_div, integral_sub (integrable_sin_comp (by fun_prop)) (integrable_sin_comp (by fun_prop)),
    integral_sin_pairLaw, integral_sin_pairLaw]
  simp

/-- The first marginal of the pair law is standard normal. -/
theorem pairLaw_map_fst (r : ℝ) : (pairLaw r).map Prod.fst = stdN := by
  rw [pairLaw, Measure.map_map measurable_fst (measurable_pairMap r)]
  exact Measure.fst_prod

/-- The second marginal of the pair law is standard normal. -/
theorem pairLaw_map_snd {r : ℝ} (hr : |r| ≤ 1) : (pairLaw r).map Prod.snd = stdN := by
  refine Measure.ext_of_charFun (funext fun b => ?_)
  have hi : Integrable (fun x : ℝ => Complex.exp (b * x * Complex.I)) ((pairLaw r).map Prod.snd) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real, charFun_apply_real, integral_exp_mul_I]
  have hc : ∫ x, cos (b * x) ∂((pairLaw r).map Prod.snd) = gW b := by
    rw [integral_map measurable_snd.aemeasurable (by fun_prop)]
    have h := integral_cos_cos hr 0 b
    simpa [gW] using h
  have hs : ∫ x, sin (b * x) ∂((pairLaw r).map Prod.snd) = 0 := by
    rw [integral_map measurable_snd.aemeasurable (by fun_prop)]
    have h := integral_cos_sin r 0 b
    simpa using h
  apply Complex.ext
  · have h := integral_re hi
    simp only [RCLike.re_to_complex, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re] at h ⊢
    rw [← h, hc, Complex.ofReal_re]
  · have h := integral_im hi
    simp only [RCLike.im_to_complex, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im] at h ⊢
    rw [← h, hs, Complex.ofReal_im]

/-- Integrals of a function of the first member of the pair are standard normal integrals. -/
lemma integral_pairLaw_fst (r : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ z, f z.1 ∂pairLaw r = ∫ x, f x ∂stdN := by
  rw [← pairLaw_map_fst r, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

/-- Integrals of a function of the second member of the pair are standard normal integrals. -/
lemma integral_pairLaw_snd {r : ℝ} (hr : |r| ≤ 1) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ z, f z.2 ∂pairLaw r = ∫ x, f x ∂stdN := by
  rw [← pairLaw_map_snd hr, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]

/-! ### The kernel -/

section Kernel

variable {L : ℕ} (t w : Fin L → ℝ)

/-- The weighted squared distance of the empirical characteristic function from the normal one, times `N`, is the
double sum of the kernel. -/
theorem statistic_eq_doubleSum {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) :
    ∑ l, w l * ((N : ℝ) * ‖(1 / (N : ℂ)) * ∑ j, Complex.exp (t l * x j * Complex.I) - (gW (t l) : ℂ)‖ ^ 2)
      = doubleSum (quadH t w) x := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have key : ∀ l, (N : ℝ) * ‖(1 / (N : ℂ)) * ∑ j, Complex.exp (t l * x j * Complex.I) - (gW (t l) : ℂ)‖ ^ 2
      = (1 / (N : ℝ)) * ∑ j, ∑ k, ((cos (t l * x j) - gW (t l)) * (cos (t l * x k) - gW (t l))
          + sin (t l * x j) * sin (t l * x k)) := by
    intro l
    have e : (1 / (N : ℂ)) * ∑ j, Complex.exp (t l * x j * Complex.I) - (gW (t l) : ℂ)
        = (((1 / (N : ℝ)) * ∑ j, (cos (t l * x j) - gW (t l)) : ℝ) : ℂ)
          + (((1 / (N : ℝ)) * ∑ j, sin (t l * x j) : ℝ) : ℂ) * Complex.I := by
      have hN'' : (N : ℂ) ≠ 0 := by exact_mod_cast hN'
      simp only [← Complex.ofReal_mul (t l), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul]
      push_cast
      field_simp
      ring
    rw [e, Complex.sq_norm, Complex.normSq_add_mul_I]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul_sum]
    field_simp
  simp_rw [key]
  unfold doubleSum quadH
  have swap : ∑ j : Fin N, ∑ k : Fin N, ∑ l, w l * ((cos (t l * x j) - gW (t l)) * (cos (t l * x k) - gW (t l))
        + sin (t l * x j) * sin (t l * x k))
      = ∑ l, w l * ∑ j, ∑ k, ((cos (t l * x j) - gW (t l)) * (cos (t l * x k) - gW (t l))
        + sin (t l * x j) * sin (t l * x k)) := by
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [swap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma continuous_quadH : Continuous (Function.uncurry (quadH t w)) := by
  unfold quadH Function.uncurry; fun_prop

lemma measurable_quadH : Measurable (Function.uncurry (quadH t w)) := (continuous_quadH t w).measurable

lemma quadH_symm (x y : ℝ) : quadH t w x y = quadH t w y x :=
  Finset.sum_congr rfl fun l _ => by ring

lemma quadH_bounded : ∃ B, ∀ x y, |quadH t w x y| ≤ B := by
  refine ⟨∑ l, |w l| * ((1 + |gW (t l)|) * (1 + |gW (t l)|) + 1 * 1), fun x y => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  have hc : ∀ z, |cos (t l * z) - gW (t l)| ≤ 1 + |gW (t l)| := fun z =>
    (abs_sub _ _).trans (by gcongr; exact abs_cos_le_one _)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (hc x) (hc y) (abs_nonneg _) (by positivity))
    (mul_le_mul (abs_sin_le_one _) (abs_sin_le_one _) (abs_nonneg _) zero_le_one)

/-- The kernel is degenerate under the standard normal law. -/
theorem quadH_degenerate (x : ℝ) : ∫ y, quadH t w x y ∂stdN = 0 := by
  have hc : ∀ l, Integrable (fun y => cos (t l * y)) stdN := fun l =>
    integrable_cos_comp (measurable_const_mul _)
  have hs : ∀ l, Integrable (fun y => sin (t l * y)) stdN := fun l =>
    integrable_sin_comp (measurable_const_mul _)
  have h1 : ∀ l, Integrable (fun y => (cos (t l * x) - gW (t l)) * (cos (t l * y) - gW (t l))) stdN := fun l =>
    ((hc l).sub (integrable_const _)).const_mul _
  have h2 : ∀ l, Integrable (fun y => sin (t l * x) * sin (t l * y)) stdN := fun l => (hs l).const_mul _
  have h3 : ∀ l, Integrable (fun y => w l * ((cos (t l * x) - gW (t l)) * (cos (t l * y) - gW (t l))
      + sin (t l * x) * sin (t l * y))) stdN := fun l => ((h1 l).add (h2 l)).const_mul (w l)
  unfold quadH
  rw [integral_finsetSum _ fun l _ => h3 l]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [integral_const_mul, integral_add (h1 l) (h2 l), integral_const_mul, integral_const_mul,
    integral_sub (hc l) (integrable_const _), integral_cos_mul, integral_sin_mul]
  simp

lemma quadH_diag (x : ℝ) :
    quadH t w x x = (∑ l, w l * (1 + gW (t l) ^ 2)) - ∑ l, 2 * w l * gW (t l) * cos (t l * x) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  linear_combination w l * sin_sq_add_cos_sq (t l * x)

/-- `E H(X,X) = Σ_l w_l (1 - g_l^2)`. -/
theorem integral_quadH_diag : ∫ x, quadH t w x x ∂stdN = ∑ l, w l * (1 - gW (t l) ^ 2) := by
  have hc : ∀ l, Integrable (fun y => 2 * w l * gW (t l) * cos (t l * y)) stdN := fun l =>
    (integrable_cos_comp (measurable_const_mul _)).const_mul _
  simp_rw [quadH_diag]
  rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun l _ => hc l),
    integral_finsetSum _ fun l _ => hc l]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul, integral_cos_mul]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- `E[H(X,Y) H(X',Y')] = C(r)`, with `(X,X')` and `(Y,Y')` independent pairs of correlation `r`. -/
theorem integral_quadH_mul {r : ℝ} (hr : |r| ≤ 1) :
    ∫ z, ∫ v, quadH t w z.1 v.1 * quadH t w z.2 v.2 ∂pairLaw r ∂pairLaw r = quadC t w r := by
  set c : Fin L → ℝ → ℝ := fun l x => cos (t l * x) - gW (t l) with hcdef
  set s : Fin L → ℝ → ℝ := fun l x => sin (t l * x) with hsdef
  have hcm : ∀ l, Measurable (c l) := fun l => by simp only [hcdef]; fun_prop
  have hsm : ∀ l, Measurable (s l) := fun l => by simp only [hsdef]; fun_prop
  have hcb : ∀ l x, |c l x| ≤ 1 + |gW (t l)| := fun l x =>
    (abs_sub _ _).trans (by gcongr; exact abs_cos_le_one _)
  have hsb : ∀ l x, |s l x| ≤ 1 := fun l x => abs_sin_le_one _
  have int : ∀ (f g : ℝ → ℝ), Measurable f → Measurable g → ∀ A B : ℝ, (∀ x, |f x| ≤ A) → (∀ x, |g x| ≤ B) →
      Integrable (fun z : ℝ × ℝ => f z.1 * g z.2) (pairLaw r) := by
    intro f g hf hg A B hA hB
    refine integrable_of_abs_le ((hf.comp measurable_fst).mul (hg.comp measurable_snd)) (A * B) fun z => ?_
    rw [abs_mul]
    exact mul_le_mul (hA _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hA z.1))
  have icc : ∀ l m, Integrable (fun z : ℝ × ℝ => c l z.1 * c m z.2) (pairLaw r) := fun l m =>
    int _ _ (hcm l) (hcm m) _ _ (hcb l) (hcb m)
  have ics : ∀ l m, Integrable (fun z : ℝ × ℝ => c l z.1 * s m z.2) (pairLaw r) := fun l m =>
    int _ _ (hcm l) (hsm m) _ _ (hcb l) (hsb m)
  have isc : ∀ l m, Integrable (fun z : ℝ × ℝ => s l z.1 * c m z.2) (pairLaw r) := fun l m =>
    int _ _ (hsm l) (hcm m) _ _ (hsb l) (hcb m)
  have iss : ∀ l m, Integrable (fun z : ℝ × ℝ => s l z.1 * s m z.2) (pairLaw r) := fun l m =>
    int _ _ (hsm l) (hsm m) _ _ (hsb l) (hsb m)
  -- the moments
  have m1 : ∀ a : ℝ, ∫ z, cos (a * z.1) ∂pairLaw r = gW a := fun a => by
    have h := integral_cos_cos hr a 0
    simpa [gW] using h
  have m2 : ∀ b : ℝ, ∫ z, cos (b * z.2) ∂pairLaw r = gW b := fun b => by
    have h := integral_cos_cos hr 0 b
    simpa [gW] using h
  have s1 : ∀ a : ℝ, ∫ z, sin (a * z.1) ∂pairLaw r = 0 := fun a => by
    have h := integral_sin_cos r a 0
    simpa using h
  have s2 : ∀ b : ℝ, ∫ z, sin (b * z.2) ∂pairLaw r = 0 := fun b => by
    have h := integral_cos_sin r 0 b
    simpa using h
  have hg : ∀ a b : ℝ, exp (-(a ^ 2 + b ^ 2) / 2) = gW a * gW b := fun a b => by
    simp only [gW, ← exp_add]; ring_nf
  have i1 : ∀ a : ℝ, Integrable (fun z : ℝ × ℝ => cos (a * z.1)) (pairLaw r) := fun a =>
    integrable_cos_comp (by fun_prop)
  have i2 : ∀ a : ℝ, Integrable (fun z : ℝ × ℝ => cos (a * z.2)) (pairLaw r) := fun a =>
    integrable_cos_comp (by fun_prop)
  have ecc : ∀ l m, ∫ z, c l z.1 * c m z.2 ∂pairLaw r
      = gW (t l) * gW (t m) * (cosh (t l * t m * r) - 1) := by
    intro l m
    have e : ∀ z : ℝ × ℝ, c l z.1 * c m z.2 = cos (t l * z.1) * cos (t m * z.2) - gW (t m) * cos (t l * z.1)
        - gW (t l) * cos (t m * z.2) + gW (t l) * gW (t m) := fun z => by simp only [hcdef]; ring
    have icc' : Integrable (fun z : ℝ × ℝ => cos (t l * z.1) * cos (t m * z.2)) (pairLaw r) :=
      int (fun x => cos (t l * x)) (fun x => cos (t m * x)) (by fun_prop) (by fun_prop) 1 1
        (fun _ => abs_cos_le_one _) (fun _ => abs_cos_le_one _)
    have j1 : Integrable (fun z : ℝ × ℝ => cos (t l * z.1) * cos (t m * z.2) - gW (t m) * cos (t l * z.1))
        (pairLaw r) := icc'.sub ((i1 _).const_mul _)
    have j2 : Integrable (fun z : ℝ × ℝ => cos (t l * z.1) * cos (t m * z.2) - gW (t m) * cos (t l * z.1)
        - gW (t l) * cos (t m * z.2)) (pairLaw r) := j1.sub ((i2 _).const_mul _)
    simp_rw [e]
    rw [integral_add j2 (integrable_const _), integral_sub j1 ((i2 _).const_mul _),
      integral_sub icc' ((i1 _).const_mul _), integral_cos_cos hr, integral_const_mul, integral_const_mul,
      m1, m2, hg]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have ess : ∀ l m, ∫ z, s l z.1 * s m z.2 ∂pairLaw r = gW (t l) * gW (t m) * sinh (t l * t m * r) := by
    intro l m
    simp only [hsdef]
    rw [integral_sin_sin hr, hg]
  have ecs : ∀ l m, ∫ z, c l z.1 * s m z.2 ∂pairLaw r = 0 := by
    intro l m
    have e : ∀ z : ℝ × ℝ, c l z.1 * s m z.2
        = cos (t l * z.1) * sin (t m * z.2) - gW (t l) * sin (t m * z.2) := fun z => by
      simp only [hcdef, hsdef]; ring
    have i : Integrable (fun z : ℝ × ℝ => cos (t l * z.1) * sin (t m * z.2)) (pairLaw r) :=
      int (fun x => cos (t l * x)) (fun x => sin (t m * x)) (by fun_prop) (by fun_prop) 1 1
        (fun _ => abs_cos_le_one _) (fun _ => abs_sin_le_one _)
    have j : Integrable (fun z : ℝ × ℝ => sin (t m * z.2)) (pairLaw r) := integrable_sin_comp (by fun_prop)
    simp_rw [e]
    rw [integral_sub i (j.const_mul _), integral_cos_sin, integral_const_mul, s2]
    simp
  have esc : ∀ l m, ∫ z, s l z.1 * c m z.2 ∂pairLaw r = 0 := by
    intro l m
    have e : ∀ z : ℝ × ℝ, s l z.1 * c m z.2
        = sin (t l * z.1) * cos (t m * z.2) - gW (t m) * sin (t l * z.1) := fun z => by
      simp only [hcdef, hsdef]; ring
    have i : Integrable (fun z : ℝ × ℝ => sin (t l * z.1) * cos (t m * z.2)) (pairLaw r) :=
      int (fun x => sin (t l * x)) (fun x => cos (t m * x)) (by fun_prop) (by fun_prop) 1 1
        (fun _ => abs_sin_le_one _) (fun _ => abs_cos_le_one _)
    have j : Integrable (fun z : ℝ × ℝ => sin (t l * z.1)) (pairLaw r) := integrable_sin_comp (by fun_prop)
    simp_rw [e]
    rw [integral_sub i (j.const_mul _), integral_sin_cos, integral_const_mul, s1]
    simp
  -- expansion of the product
  have expand : ∀ z v : ℝ × ℝ, quadH t w z.1 v.1 * quadH t w z.2 v.2 = ∑ l, ∑ m, w l * w m *
      ((c l z.1 * c m z.2) * (c l v.1 * c m v.2) + (c l z.1 * s m z.2) * (c l v.1 * s m v.2)
        + (s l z.1 * c m z.2) * (s l v.1 * c m v.2) + (s l z.1 * s m z.2) * (s l v.1 * s m v.2)) := by
    intro z v
    unfold quadH
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by simp only [hcdef, hsdef]; ring
  have inner : ∀ z : ℝ × ℝ, ∫ v, quadH t w z.1 v.1 * quadH t w z.2 v.2 ∂pairLaw r = ∑ l, ∑ m, w l * w m *
      ((c l z.1 * c m z.2) * ∫ v, c l v.1 * c m v.2 ∂pairLaw r
        + (s l z.1 * s m z.2) * ∫ v, s l v.1 * s m v.2 ∂pairLaw r) := by
    intro z
    have i : ∀ l m, Integrable (fun v : ℝ × ℝ => w l * w m *
        ((c l z.1 * c m z.2) * (c l v.1 * c m v.2) + (c l z.1 * s m z.2) * (c l v.1 * s m v.2)
        + (s l z.1 * c m z.2) * (s l v.1 * c m v.2) + (s l z.1 * s m z.2) * (s l v.1 * s m v.2))) (pairLaw r) :=
      fun l m => (((((icc l m).const_mul _).add ((ics l m).const_mul _)).add ((isc l m).const_mul _)).add
        ((iss l m).const_mul _)).const_mul _
    simp_rw [expand z]
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => i l m]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ fun m _ => i l m]
    refine Finset.sum_congr rfl fun m _ => ?_
    have a1 : Integrable (fun v : ℝ × ℝ => (c l z.1 * c m z.2) * (c l v.1 * c m v.2)) (pairLaw r) :=
      (icc l m).const_mul _
    have a2 : Integrable (fun v : ℝ × ℝ => (c l z.1 * s m z.2) * (c l v.1 * s m v.2)) (pairLaw r) :=
      (ics l m).const_mul _
    have a3 : Integrable (fun v : ℝ × ℝ => (s l z.1 * c m z.2) * (s l v.1 * c m v.2)) (pairLaw r) :=
      (isc l m).const_mul _
    have a4 : Integrable (fun v : ℝ × ℝ => (s l z.1 * s m z.2) * (s l v.1 * s m v.2)) (pairLaw r) :=
      (iss l m).const_mul _
    have a12 : Integrable (fun v : ℝ × ℝ => (c l z.1 * c m z.2) * (c l v.1 * c m v.2)
        + (c l z.1 * s m z.2) * (c l v.1 * s m v.2)) (pairLaw r) := a1.add a2
    have a123 : Integrable (fun v : ℝ × ℝ => (c l z.1 * c m z.2) * (c l v.1 * c m v.2)
        + (c l z.1 * s m z.2) * (c l v.1 * s m v.2) + (s l z.1 * c m z.2) * (s l v.1 * c m v.2)) (pairLaw r) :=
      a12.add a3
    rw [integral_const_mul, integral_add a123 a4, integral_add a12 a3, integral_add a1 a2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, ecs, esc]
    ring
  simp_rw [inner]
  have i : ∀ l m, Integrable (fun z : ℝ × ℝ => w l * w m *
      ((c l z.1 * c m z.2) * (∫ v, c l v.1 * c m v.2 ∂pairLaw r)
        + (s l z.1 * s m z.2) * ∫ v, s l v.1 * s m v.2 ∂pairLaw r)) (pairLaw r) :=
    fun l m => (((icc l m).mul_const _).add ((iss l m).mul_const _)).const_mul _
  unfold quadC
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => i l m]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun m _ => i l m]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_add ((icc l m).mul_const _) ((iss l m).mul_const _),
    integral_mul_const, integral_mul_const, ecc, ess]
  ring

/-- `Cov(H(X,X), H(X',X')) = V(r)`. -/
theorem covariance_quadH_diag {r : ℝ} (hr : |r| ≤ 1) :
    cov[fun z => quadH t w z.1 z.1, fun z => quadH t w z.2 z.2; pairLaw r] = quadV t w r := by
  set X : Fin L → ℝ × ℝ → ℝ := fun l z => 2 * w l * gW (t l) * cos (t l * z.1) with hX
  set Y : Fin L → ℝ × ℝ → ℝ := fun l z => 2 * w l * gW (t l) * cos (t l * z.2) with hY
  have mX : ∀ l, MemLp (X l) 2 (pairLaw r) := fun l =>
    MemLp.of_bound (by simp only [hX]; fun_prop) (|2 * w l * gW (t l)|) (ae_of_all _ fun z => by
      simp only [hX, Real.norm_eq_abs]
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
  have mY : ∀ l, MemLp (Y l) 2 (pairLaw r) := fun l =>
    MemLp.of_bound (by simp only [hY]; fun_prop) (|2 * w l * gW (t l)|) (ae_of_all _ fun z => by
      simp only [hY, Real.norm_eq_abs]
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
  have eX : (fun z : ℝ × ℝ => quadH t w z.1 z.1)
      = fun z => (∑ l, w l * (1 + gW (t l) ^ 2)) - (∑ l, X l) z := by
    funext z; rw [quadH_diag, Finset.sum_apply]
  have eY : (fun z : ℝ × ℝ => quadH t w z.2 z.2)
      = fun z => (∑ l, w l * (1 + gW (t l) ^ 2)) - (∑ l, Y l) z := by
    funext z; rw [quadH_diag, Finset.sum_apply]
  have sX : Integrable (∑ l, X l) (pairLaw r) := (memLp_finsetSum' _ fun l _ => mX l).integrable one_le_two
  have sY : Integrable (∑ l, Y l) (pairLaw r) := (memLp_finsetSum' _ fun l _ => mY l).integrable one_le_two
  rw [eX, eY, covariance_const_sub_left sX, covariance_const_sub_right sY, neg_neg,
    covariance_sum_sum mX mY]
  unfold quadV
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have c1 : ∫ z, cos (t l * z.1) ∂pairLaw r = gW (t l) := by
    have h := integral_cos_cos hr (t l) 0
    simpa [gW] using h
  have c2 : ∫ z, cos (t m * z.2) ∂pairLaw r = gW (t m) := by
    have h := integral_cos_cos hr 0 (t m)
    simpa [gW] using h
  have hcov : cov[fun z : ℝ × ℝ => cos (t l * z.1), fun z => cos (t m * z.2); pairLaw r]
      = gW (t l) * gW (t m) * (cosh (t l * t m * r) - 1) := by
    rw [covariance_eq_sub
      (MemLp.of_bound (by fun_prop) 1 (ae_of_all _ fun z => by simpa using abs_cos_le_one _))
      (MemLp.of_bound (by fun_prop) 1 (ae_of_all _ fun z => by simpa using abs_cos_le_one _))]
    simp only [Pi.mul_apply]
    rw [integral_cos_cos hr, c1, c2]
    have hg : exp (-(t l ^ 2 + t m ^ 2) / 2) = gW (t l) * gW (t m) := by
      simp only [gW, ← exp_add]; ring_nf
    rw [hg]; ring
  simp only [hX, hY]
  rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
  ring

/-- Proposition 5 (a) for a batch: two slices of correlation `r` have covariance
`2 (1 - 1/N) C(r) + V(r)/N`. -/
theorem covariance_quadStat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : ℝ} (hr : |r| ≤ 1) {N : ℕ} (hN : 1 ≤ N) {Z : Fin N → Ω → ℝ × ℝ} (hZ : ∀ j, Measurable (Z j))
    (hind : iIndepFun Z μ) (hlaw : ∀ j, μ.map (Z j) = pairLaw r) :
    cov[fun ω => doubleSum (quadH t w) (fun j => (Z j ω).1),
        fun ω => doubleSum (quadH t w) (fun j => (Z j ω).2); μ]
      = 2 * (1 - 1 / (N : ℝ)) * quadC t w r + quadV t w r / N := by
  have hm : ∀ x, Measurable fun y => quadH t w x y := fun x => by
    unfold quadH; fun_prop
  have d1 : ∀ x, ∫ z, quadH t w x z.1 ∂pairLaw r = 0 := fun x =>
    (integral_pairLaw_fst r (hm x)).trans (quadH_degenerate t w x)
  have d2 : ∀ x, ∫ z, quadH t w x z.2 ∂pairLaw r = 0 := fun x =>
    (integral_pairLaw_snd hr (hm x)).trans (quadH_degenerate t w x)
  have h := cov_doubleSum (μ := μ) (P := pairLaw r) (Z := Z) (H := quadH t w) (H' := quadH t w) hN hZ hind hlaw
    (measurable_quadH t w) (measurable_quadH t w) (quadH_bounded t w) (quadH_bounded t w) (quadH_symm t w)
    (quadH_symm t w) d1 d2
  rw [h, integral_quadH_mul t w hr, covariance_quadH_diag t w hr]

/-- The mean of the statistic of one slice is `Σ_l w_l (1 - g_l^2)`. -/
theorem integral_quadStat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : ℝ} {N : ℕ} (hN : 1 ≤ N) {Z : Fin N → Ω → ℝ × ℝ} (hZ : ∀ j, Measurable (Z j))
    (hind : iIndepFun Z μ) (hlaw : ∀ j, μ.map (Z j) = pairLaw r) :
    ∫ ω, doubleSum (quadH t w) (fun j => (Z j ω).1) ∂μ = ∑ l, w l * (1 - gW (t l) ^ 2) := by
  have hm : ∀ x, Measurable fun y => quadH t w x y := fun x => by
    unfold quadH; fun_prop
  have hd : Measurable fun x => quadH t w x x := by
    unfold quadH; fun_prop
  have d1 : ∀ x, ∫ z, quadH t w x z.1 ∂pairLaw r = 0 := fun x =>
    (integral_pairLaw_fst r (hm x)).trans (quadH_degenerate t w x)
  have h := integral_doubleSum (μ := μ) (P := pairLaw r) (Z := Z) (H := quadH t w) hN hZ hind hlaw
    (measurable_quadH t w) (quadH_bounded t w) d1
  exact h.trans ((integral_pairLaw_fst r hd).trans (integral_quadH_diag t w))

end Kernel

/-! ### Expansion at `r = 0` -/

lemma exists_cosh_sinh_bound (U : ℝ) : ∃ K, 0 ≤ K ∧ ∀ u, |u| ≤ U →
    |cosh u - 1 - u ^ 2 / 2| ≤ K * u ^ 4 ∧ |sinh u ^ 2 - u ^ 2| ≤ K * u ^ 4 := by
  set A := cosh U + 1 + U ^ 2 / 2 with hA
  set B := exp U + U ^ 2 + U ^ 2 + 1 with hB
  have hA0 : 0 ≤ A := by have := cosh_pos U; positivity
  refine ⟨1 + A + (exp U) ^ 2 + U ^ 2 + 4, by positivity, fun u hu => ?_⟩
  have hU : 0 ≤ U := (abs_nonneg u).trans hu
  have hu4 : u ^ 4 = |u| ^ 4 := by
    rw [show |u| ^ 4 = (|u| ^ 2) ^ 2 by ring, sq_abs]; ring
  have hu40 : 0 ≤ u ^ 4 := by positivity
  rcases le_or_gt |u| 1 with h1 | h1
  · have e1 := Real.exp_bound h1 (n := 4) (by norm_num)
    have e2 := Real.exp_bound (x := -u) (by rwa [abs_neg]) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg] at e1 e2
    norm_num at e1 e2
    rw [abs_le] at e1 e2
    have hcosh : |cosh u - 1 - u ^ 2 / 2| ≤ |u| ^ 4 := by
      have hp : (0:ℝ) ≤ |u| ^ 4 := by positivity
      rw [cosh_eq, abs_le]
      constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2]
    have hsinh : |sinh u - u - u ^ 3 / 6| ≤ |u| ^ 4 := by
      have hp : (0:ℝ) ≤ |u| ^ 4 := by positivity
      rw [sinh_eq, abs_le]
      constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2]
    refine ⟨?_, ?_⟩
    · refine hcosh.trans ?_
      rw [← hu4]
      nlinarith [sq_nonneg (exp U), sq_nonneg U]
    · have h3 : |sinh u - u| ≤ 2 * |u| ^ 3 := by
        have hb : |u ^ 3 / 6| ≤ |u| ^ 3 := by
          rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 6)]
          exact div_le_self (by positivity) (by norm_num)
        have h43 : |u| ^ 4 ≤ |u| ^ 3 := pow_le_pow_of_le_one (abs_nonneg _) h1 (by norm_num)
        have := abs_add_le (sinh u - u - u ^ 3 / 6) (u ^ 3 / 6)
        rw [sub_add_cancel] at this
        linarith
      have h4 : |sinh u + u| ≤ 4 * |u| := by
        have h31 : |u| ^ 3 ≤ |u| := pow_le_of_le_one (abs_nonneg _) h1 (by norm_num)
        have := abs_add_le (sinh u - u) (2 * u)
        rw [show sinh u - u + 2 * u = sinh u + u by ring, abs_mul, abs_two] at this
        linarith
      have h5 : |sinh u ^ 2 - u ^ 2| ≤ 8 * u ^ 4 := by
        rw [sq_sub_sq, abs_mul, hu4]
        calc |sinh u + u| * |sinh u - u| ≤ (4 * |u|) * (2 * |u| ^ 3) :=
              mul_le_mul h4 h3 (abs_nonneg _) (by positivity)
          _ = 8 * |u| ^ 4 := by ring
      refine h5.trans (mul_le_mul_of_nonneg_right ?_ hu40)
      have hone : 1 ≤ exp U := one_le_exp hU
      have hc1 : 1 ≤ cosh U := one_le_cosh U
      nlinarith [sq_nonneg U]
  · have hu1 : 1 ≤ u ^ 4 := by rw [hu4]; exact one_le_pow₀ h1.le
    have huU : u ^ 2 ≤ U ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    have hcu : cosh u ≤ cosh U := cosh_le_cosh.2 (by rwa [abs_of_nonneg hU])
    refine ⟨?_, ?_⟩
    · have : |cosh u - 1 - u ^ 2 / 2| ≤ A := by
        rw [abs_le, hA]
        constructor <;> nlinarith [one_le_cosh u, sq_nonneg u]
      refine this.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) hu1))
      nlinarith [sq_nonneg (exp U), sq_nonneg U]
    · have hs : |sinh u| ≤ exp U := by
        have h1' : exp u ≤ exp U := exp_le_exp.2 ((le_abs_self u).trans hu)
        have h2' : exp (-u) ≤ exp U := exp_le_exp.2 ((neg_le_abs u).trans hu)
        rw [sinh_eq, abs_le]
        constructor <;> linarith [exp_pos u, exp_pos (-u), exp_pos U]
      have hs2 : sinh u ^ 2 ≤ exp U ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
      have : |sinh u ^ 2 - u ^ 2| ≤ exp U ^ 2 + U ^ 2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (sinh u), sq_nonneg u]
      refine this.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) hu1))
      linarith

/-- Proposition 5 (b): `C(r) = S_2^2 r^2 + O(r^4)` and `V(r) = 2 S_2^2 r^2 + O(r^4)` on `[-1, 1]`, and the
covariance of two slices is `2 S_2^2 r^2 + O(r^4)` uniformly in the batch size. -/
theorem quad_expansion {L : ℕ} (t w : Fin L → ℝ) : ∃ K : ℝ, ∀ r : ℝ, |r| ≤ 1 →
    |quadC t w r - quadS2 t w ^ 2 * r ^ 2| ≤ K * r ^ 4 ∧
    |quadV t w r - 2 * quadS2 t w ^ 2 * r ^ 2| ≤ K * r ^ 4 ∧
    ∀ N : ℕ, 1 ≤ N →
      |2 * (1 - 1 / (N : ℝ)) * quadC t w r + quadV t w r / N - 2 * quadS2 t w ^ 2 * r ^ 2| ≤ 3 * K * r ^ 4 := by
  set M := ∑ l, |t l| with hM
  obtain ⟨K0, hK0, hb⟩ := exists_cosh_sinh_bound (M * M)
  set a : Fin L → Fin L → ℝ := fun l m => w l * w m * gW (t l) ^ 2 * gW (t m) ^ 2 with ha
  set K1 := ∑ l, ∑ m, |a l m| * (((1 / 2 + K0 * (M * M) ^ 2) ^ 2 + K0) * (t l * t m) ^ 4) with hK1
  set K2 := ∑ l, ∑ m, |a l m| * (4 * K0 * (t l * t m) ^ 4) with hK2
  have hK10 : 0 ≤ K1 := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ =>
    mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (by positivity))
  have hK20 : 0 ≤ K2 := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun m _ =>
    mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (by positivity))
  refine ⟨K1 + K2, fun r hr => ?_⟩
  have hr4 : 0 ≤ r ^ 4 := by positivity
  have hS : quadS2 t w ^ 2 * r ^ 2 = ∑ l, ∑ m, a l m * (t l * t m * r) ^ 2 := by
    rw [quadS2, sq (∑ l, _), Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by simp only [ha]; ring
  have hu : ∀ l m, |t l * t m * r| ≤ M * M := by
    intro l m
    have h : ∀ i, |t i| ≤ M := fun i =>
      Finset.single_le_sum (f := fun i => |t i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) hr).trans
      (mul_le_mul (h l) (h m) (abs_nonneg _) ((abs_nonneg _).trans (h l)))
  have sumle : ∀ (f : Fin L → Fin L → ℝ) (c : Fin L → Fin L → ℝ),
      (∀ l m, |f l m| ≤ c l m * r ^ 4) → |∑ l, ∑ m, a l m * f l m| ≤ (∑ l, ∑ m, |a l m| * c l m) * r ^ 4 := by
    intro f c h
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h l m) (abs_nonneg _)
  have hC : |quadC t w r - quadS2 t w ^ 2 * r ^ 2| ≤ K1 * r ^ 4 := by
    have e : quadC t w r - quadS2 t w ^ 2 * r ^ 2 = ∑ l, ∑ m, a l m *
        ((cosh (t l * t m * r) - 1) ^ 2 + sinh (t l * t m * r) ^ 2 - (t l * t m * r) ^ 2) := by
      rw [hS, quadC]
      simp only [mul_sub, Finset.sum_sub_distrib, ha]
    rw [e]
    refine sumle _ _ fun l m => ?_
    set u := t l * t m * r with hudef
    obtain ⟨h1, h2⟩ := hb u (hu l m)
    have hu2 : u ^ 2 ≤ (M * M) ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) (hu l m) 2
    have hu4 : u ^ 4 = (t l * t m) ^ 4 * r ^ 4 := by rw [hudef]; ring
    have h3 : |cosh u - 1| ≤ (1 / 2 + K0 * (M * M) ^ 2) * u ^ 2 := by
      have := abs_add_le (cosh u - 1 - u ^ 2 / 2) (u ^ 2 / 2)
      rw [sub_add_cancel, abs_of_nonneg (by positivity : (0:ℝ) ≤ u ^ 2 / 2)] at this
      have h4 : K0 * u ^ 4 ≤ K0 * (M * M) ^ 2 * u ^ 2 := by
        rw [show u ^ 4 = u ^ 2 * u ^ 2 by ring, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu2 (sq_nonneg _)) hK0
      nlinarith
    have h5 : (cosh u - 1) ^ 2 ≤ (1 / 2 + K0 * (M * M) ^ 2) ^ 2 * u ^ 4 := by
      rw [← sq_abs, show u ^ 4 = (u ^ 2) ^ 2 by ring, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [mul_assoc, ← hu4]
    rw [abs_le] at h2 ⊢
    constructor <;> nlinarith [h2.1, h2.2, sq_nonneg (cosh u - 1)]
  have hV : |quadV t w r - 2 * quadS2 t w ^ 2 * r ^ 2| ≤ K2 * r ^ 4 := by
    have e : quadV t w r - 2 * quadS2 t w ^ 2 * r ^ 2 = ∑ l, ∑ m, a l m *
        (4 * (cosh (t l * t m * r) - 1 - (t l * t m * r) ^ 2 / 2)) := by
      rw [mul_assoc, hS, quadV, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by simp only [ha]; ring
    rw [e]
    refine sumle _ _ fun l m => ?_
    obtain ⟨h1, _⟩ := hb _ (hu l m)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq ?_
    ring
  have hC' : |quadC t w r - quadS2 t w ^ 2 * r ^ 2| ≤ (K1 + K2) * r ^ 4 :=
    hC.trans (mul_le_mul_of_nonneg_right (by linarith) hr4)
  have hV' : |quadV t w r - 2 * quadS2 t w ^ 2 * r ^ 2| ≤ (K1 + K2) * r ^ 4 :=
    hV.trans (mul_le_mul_of_nonneg_right (by linarith) hr4)
  refine ⟨hC', hV', fun N hN => ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set q := 1 / (N : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one (by linarith)]; exact hN'
  have e : 2 * (1 - q) * quadC t w r + quadV t w r / N - 2 * quadS2 t w ^ 2 * r ^ 2
      = 2 * (1 - q) * (quadC t w r - quadS2 t w ^ 2 * r ^ 2)
        + q * (quadV t w r - 2 * quadS2 t w ^ 2 * r ^ 2) := by
    rw [hq]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h2q : 0 ≤ 2 * (1 - q) := by linarith
  rw [abs_mul (2 * (1 - q)), abs_mul q, abs_of_nonneg h2q, abs_of_nonneg hq0]
  have hX : 0 ≤ (K1 + K2) * r ^ 4 := mul_nonneg (by linarith) hr4
  have a1 := mul_le_mul (show 2 * (1 - q) ≤ 2 by linarith) hC' (abs_nonneg _) (by norm_num)
  have a2 := mul_le_mul hq1 hV' (abs_nonneg _) zero_le_one
  linarith

/-! ### Non-vacuity -/

/-- One knot `t = 1` with weight `1`: `C(1)`, `V(1)`, `S_2` and the mean are positive. -/
theorem quad_content :
    0 < quadC (L := 1) (fun _ => 1) (fun _ => 1) 1 ∧ 0 < quadV (L := 1) (fun _ => 1) (fun _ => 1) 1 ∧
      0 < quadS2 (L := 1) (fun _ => 1) (fun _ => 1) ∧ 0 < ∫ x, quadH (L := 1) (fun _ => 1) (fun _ => 1) x x ∂stdN := by
  have hg : 0 < gW 1 := exp_pos _
  have hg1 : gW 1 < 1 := by rw [gW, exp_lt_one_iff]; norm_num
  have hc : 0 < cosh 1 - 1 := sub_pos.2 (one_lt_cosh.2 one_ne_zero)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [quadC, Finset.univ_unique, Finset.sum_singleton, mul_one, one_mul]
    positivity
  · simp only [quadV, Finset.univ_unique, Finset.sum_singleton, mul_one, one_mul]
    positivity
  · simp only [quadS2, Finset.univ_unique, Finset.sum_singleton, one_pow, one_mul]
    positivity
  · have h : gW 1 ^ 2 < 1 := by nlinarith
    rw [integral_quadH_diag]
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    linarith

/-- The hypotheses of `covariance_quadStat` hold together: independent copies of the pair law exist. -/
theorem quad_batch_exists (r : ℝ) (N : ℕ) :
    let μ : Measure (Fin N → ℝ × ℝ) := Measure.pi fun _ => pairLaw r
    let Z : Fin N → (Fin N → ℝ × ℝ) → ℝ × ℝ := fun j ω => ω j
    (∀ j, Measurable (Z j)) ∧ iIndepFun Z μ ∧ ∀ j, μ.map (Z j) = pairLaw r :=
  ⟨fun j => measurable_pi_apply j,
    iIndepFun_pi (μ := fun _ : Fin N => pairLaw r) (X := fun _ z => z) fun _ => aemeasurable_id,
    fun j => (measurePreserving_eval (fun _ : Fin N => pairLaw r) j).map_eq⟩

end SigregVar
