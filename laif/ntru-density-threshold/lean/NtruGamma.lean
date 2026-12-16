import Mathlib
namespace NtruThreshold
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-- change of variables `w = r^2/2` on `(0,∞)` -/
lemma lintegral_sq_half (φ : ℝ → ℝ≥0∞) (_hφ : Measurable φ) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * φ (r ^ 2 / 2) = ∫⁻ w in Ioi (0:ℝ), φ w := by
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivWithinAt (fun r : ℝ => r ^ 2 / 2) x (Ioi 0) x := by
    intro x _
    have := (hasDerivAt_pow 2 x).div_const 2
    simpa using this.hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ => r ^ 2 / 2) (Ioi 0) := by
    intro a ha b hb h
    have ha' : (0:ℝ) < a := ha
    have hb' : (0:ℝ) < b := hb
    simp only at h
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  have := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0:ℝ))) hd hinj φ
  have himg : (fun r : ℝ => r ^ 2 / 2) '' Ioi 0 = Ioi 0 := by
    ext w; constructor
    · rintro ⟨r, hr, rfl⟩
      have : (0:ℝ) < r := hr
      show (0:ℝ) < r ^ 2 / 2
      positivity
    · intro hw
      have hw' : (0:ℝ) < w := hw
      refine ⟨Real.sqrt (2 * w), ?_, ?_⟩
      · show (0:ℝ) < Real.sqrt (2 * w); positivity
      · show Real.sqrt (2 * w) ^ 2 / 2 = w
        rw [Real.sq_sqrt (by positivity)]; ring
  rw [himg] at this
  rw [this]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  have : (0:ℝ) < r := hr
  simp only [abs_of_pos this]
  
lemma gaussian_std_withDensity :
    gaussianReal 0 1 = volume.withDensity (fun x : ℝ => ENNReal.ofReal ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(x ^ 2) / 2))) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  congr 1
  funext x
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]

lemma dens_mul (x y : ℝ) :
    ENNReal.ofReal ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(x ^ 2) / 2)) *
      ENNReal.ofReal ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(y ^ 2) / 2))
    = ENNReal.ofReal ((2 * π)⁻¹ * Real.exp (-((x ^ 2 + y ^ 2) / 2))) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : (Real.sqrt (2 * π))⁻¹ * (Real.sqrt (2 * π))⁻¹ = (2 * π)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have h2 : Real.exp (-(x ^ 2) / 2) * Real.exp (-(y ^ 2) / 2) = Real.exp (-((x ^ 2 + y ^ 2) / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← h1, ← h2]; ring

/-- Rayleigh: for two independent standard normals, `(a²+b²)/2` is exponential. -/
lemma lintegral_rayleigh (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ p : ℝ × ℝ, φ ((p.1 ^ 2 + p.2 ^ 2) / 2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
      = ∫⁻ w in Ioi (0:ℝ), φ w * ENNReal.ofReal (Real.exp (-w)) := by
  set d : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(x ^ 2) / 2)) with hd
  have hdm : Measurable d := by fun_prop
  rw [gaussian_std_withDensity, prod_withDensity hdm hdm,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  rw [← Measure.volume_eq_prod]
  have hf : ∀ a : ℝ × ℝ, ((fun z : ℝ × ℝ => d z.1 * d z.2) * fun p : ℝ × ℝ => φ ((p.1 ^ 2 + p.2 ^ 2) / 2)) a
      = d a.1 * d a.2 * φ ((a.1 ^ 2 + a.2 ^ 2) / 2) := fun a => rfl
  simp_rw [hf]
  rw [← lintegral_comp_polarCoord_symm]
  set H : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal r * (ENNReal.ofReal ((2 * π)⁻¹ * Real.exp (-(r ^ 2 / 2))) * φ (r ^ 2 / 2)) with hH
  have key : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • (d (polarCoord.symm p).1 * d (polarCoord.symm p).2 *
      φ (((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) / 2)) = H p.1 := by
    intro p _
    simp only [polarCoord_symm_apply, hd, dens_mul, smul_eq_mul, hH]
    have : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq p.2]
    rw [this]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet key]
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  rw [← lintegral_sq_half (fun w => φ w * ENNReal.ofReal (Real.exp (-w))) (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  have hr' : (0:ℝ) < r := hr
  simp only [hH]
  have e1 : ENNReal.ofReal (π - -π) = ENNReal.ofReal (2 * π) := by congr 1; ring
  rw [e1]
  have e2 : ENNReal.ofReal ((2 * π)⁻¹ * Real.exp (-(r ^ 2 / 2))) * ENNReal.ofReal (2 * π)
      = ENNReal.ofReal (Real.exp (-(r ^ 2 / 2))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  calc ENNReal.ofReal r * (ENNReal.ofReal ((2 * π)⁻¹ * Real.exp (-(r ^ 2 / 2))) * φ (r ^ 2 / 2)) * ENNReal.ofReal (2 * π)
      = ENNReal.ofReal r * (φ (r ^ 2 / 2) * (ENNReal.ofReal ((2 * π)⁻¹ * Real.exp (-(r ^ 2 / 2))) * ENNReal.ofReal (2 * π))) := by ring
    _ = _ := by rw [e2]


/-- density of the exponential law with rate one -/
noncomputable def expDens (x : ℝ) : ℝ≥0∞ := if 0 ≤ x then ENNReal.ofReal (Real.exp (-x)) else 0
/-- density of the Gamma(2,1) law -/
noncomputable def gam2Dens (x : ℝ) : ℝ≥0∞ := if 0 ≤ x then ENNReal.ofReal (x * Real.exp (-x)) else 0

lemma measurable_expDens : Measurable expDens := by
  unfold expDens; exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
lemma measurable_gam2Dens : Measurable gam2Dens := by
  unfold gam2Dens; exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

attribute [fun_prop] measurable_expDens measurable_gam2Dens

lemma gammaPDF_one_one : gammaPDF 1 1 = expDens := by
  funext x
  by_cases hx : 0 ≤ x
  · simp [gammaPDF_eq, expDens, hx]
  · simp [gammaPDF_eq, expDens, hx]

lemma gammaPDF_two_one : gammaPDF 2 1 = gam2Dens := by
  funext x
  by_cases hx : 0 ≤ x
  · simp [gammaPDF_eq, gam2Dens, hx]
    have : x ^ ((2:ℝ) - 1) = x := by norm_num
    rw [this, ENNReal.ofReal_mul hx]
  · simp [gammaPDF_eq, gam2Dens, hx]

lemma gammaMeasure_one_one : gammaMeasure 1 1 = volume.withDensity expDens := by
  rw [gammaMeasure, gammaPDF_one_one]
lemma gammaMeasure_two_one : gammaMeasure 2 1 = volume.withDensity gam2Dens := by
  rw [gammaMeasure, gammaPDF_two_one]

lemma inner_exp (w : ℝ) :
    ∫⁻ u, expDens u * expDens (w - u) = gam2Dens w := by
  by_cases hw : 0 ≤ w
  · have : ∀ u, expDens u * expDens (w - u) = (Icc 0 w).indicator (fun _ => ENNReal.ofReal (Real.exp (-w))) u := by
      intro u
      by_cases h1 : 0 ≤ u <;> by_cases h2 : 0 ≤ w - u
      · have : u ∈ Icc 0 w := ⟨h1, by linarith⟩
        rw [indicator_of_mem this]
        simp only [expDens, h1, h2, ite_true]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
      all_goals
        have : u ∉ Icc 0 w := fun h => by
          first | exact h1 h.1 | exact h2 (by linarith [h.2])
        rw [indicator_of_notMem this]
        simp [expDens, h1, h2]
    simp_rw [this]
    rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Real.volume_Icc, sub_zero, gam2Dens, ite_eq_left_iff.mpr (fun h => absurd hw h), mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  · have : ∀ u, expDens u * expDens (w - u) = 0 := by
      intro u
      by_cases h1 : 0 ≤ u
      · have : ¬ 0 ≤ w - u := by intro h; apply hw; linarith
        simp [expDens, this]
      · simp [expDens, h1]
    simp_rw [this]
    simp [gam2Dens, hw]

/-- convolution of two exponential laws -/
lemma lintegral_conv_exp (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ p : ℝ × ℝ, φ (p.1 + p.2) ∂((volume.withDensity expDens).prod (volume.withDensity expDens))
      = ∫⁻ w, gam2Dens w * φ w := by
  rw [prod_withDensity measurable_expDens measurable_expDens,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  simp only [Pi.mul_apply]
  have h1 : ∀ u : ℝ, ∫⁻ v, expDens u * expDens v * φ (u + v) = ∫⁻ w, expDens u * expDens (w - u) * φ w := by
    intro u
    have := lintegral_add_left_eq_self (μ := (volume : Measure ℝ)) (fun w => expDens u * expDens (w - u) * φ w) u
    rw [← this]
    simp
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun w => ?_
  have : ∀ u, expDens u * expDens (w - u) * φ w = (expDens u * expDens (w - u)) * φ w := fun u => rfl
  rw [lintegral_mul_const _ (by fun_prop), inner_exp]


lemma lintegral_expDens (φ : ℝ → ℝ≥0∞) :
    ∫⁻ w, expDens w * φ w = ∫⁻ w in Ioi (0:ℝ), φ w * ENNReal.ofReal (Real.exp (-w)) := by
  have : ∀ w, expDens w * φ w = (Ici (0:ℝ)).indicator (fun w => φ w * ENNReal.ofReal (Real.exp (-w))) w := by
    intro w
    by_cases h : 0 ≤ w
    · simp [expDens, h, mul_comm]
    · have : w ∉ Ici (0:ℝ) := h
      simp [expDens, h, this]
  simp_rw [this]
  rw [lintegral_indicator measurableSet_Ici]
  exact (setLIntegral_congr Ioi_ae_eq_Ici).symm

lemma law_rayleigh : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) / 2)
    = gammaMeasure 1 1 := by
  rw [gammaMeasure_one_one]
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_map hφ (by fun_prop), lintegral_rayleigh φ hφ,
    lintegral_withDensity_eq_lintegral_mul _ measurable_expDens hφ]
  exact (lintegral_expDens φ).symm

/-- the sum of the squares of four independent standard normals, halved, is `Gamma(2,1)`. -/
lemma law_four_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Z : Fin 4 → Ω → ℝ) (hm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P)
    (hlaw : ∀ i, P.map (Z i) = gaussianReal 0 1) :
    P.map (fun ω => (Z 0 ω ^ 2 + Z 1 ω ^ 2 + Z 2 ω ^ 2 + Z 3 ω ^ 2) / 2) = gammaMeasure 2 1 := by
  set U : Ω → ℝ := fun ω => (Z 0 ω ^ 2 + Z 1 ω ^ 2) / 2 with hU
  set V : Ω → ℝ := fun ω => (Z 2 ω ^ 2 + Z 3 ω ^ 2) / 2 with hV
  have hUm : Measurable U := by simp only [hU]; have := hm 0; have := hm 1; fun_prop
  have hVm : Measurable V := by simp only [hV]; have := hm 2; have := hm 3; fun_prop
  set h : ℝ × ℝ → ℝ := fun p => (p.1 ^ 2 + p.2 ^ 2) / 2 with hh
  have hhm : Measurable h := by fun_prop
  have hp01 : P.map (fun ω => (Z 0 ω, Z 1 ω)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    have := (indepFun_iff_map_prod_eq_prod_map_map (hm 0).aemeasurable (hm 1).aemeasurable).1
      (hind.indepFun (by decide : (0 : Fin 4) ≠ 1))
    rw [hlaw, hlaw] at this
    exact this
  have hp23 : P.map (fun ω => (Z 2 ω, Z 3 ω)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    have := (indepFun_iff_map_prod_eq_prod_map_map (hm 2).aemeasurable (hm 3).aemeasurable).1
      (hind.indepFun (by decide : (2 : Fin 4) ≠ 3))
    rw [hlaw, hlaw] at this
    exact this
  have hUl : P.map U = gammaMeasure 1 1 := by
    have : U = h ∘ (fun ω => (Z 0 ω, Z 1 ω)) := rfl
    rw [this, ← Measure.map_map hhm (by have := hm 0; have := hm 1; fun_prop), hp01, law_rayleigh]
  have hVl : P.map V = gammaMeasure 1 1 := by
    have : V = h ∘ (fun ω => (Z 2 ω, Z 3 ω)) := rfl
    rw [this, ← Measure.map_map hhm (by have := hm 2; have := hm 3; fun_prop), hp23, law_rayleigh]
  have hind' : IndepFun (fun ω => (Z 0 ω, Z 1 ω)) (fun ω => (Z 2 ω, Z 3 ω)) P :=
    hind.indepFun_prodMk_prodMk hm 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have hUV : IndepFun U V P := hind'.comp hhm hhm
  have hjoint : P.map (fun ω => (U ω, V ω)) = (gammaMeasure 1 1).prod (gammaMeasure 1 1) := by
    have := (indepFun_iff_map_prod_eq_prod_map_map hUm.aemeasurable hVm.aemeasurable).1 hUV
    rw [hUl, hVl] at this
    exact this
  have hsum : (fun ω => (Z 0 ω ^ 2 + Z 1 ω ^ 2 + Z 2 ω ^ 2 + Z 3 ω ^ 2) / 2)
      = (fun p : ℝ × ℝ => p.1 + p.2) ∘ (fun ω => (U ω, V ω)) := by
    funext ω; simp only [hU, hV, Function.comp]; ring
  rw [hsum, ← Measure.map_map (by fun_prop) (by fun_prop), hjoint, gammaMeasure_one_one,
    gammaMeasure_two_one]
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_map hφ (by fun_prop), lintegral_conv_exp φ hφ,
    lintegral_withDensity_eq_lintegral_mul _ measurable_gam2Dens hφ]
  rfl

end NtruThreshold
