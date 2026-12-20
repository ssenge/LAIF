import Mathlib

open scoped Real
open Complex Filter Topology Set MeasureTheory Asymptotics

namespace NtruThreshold.U06Z

/-- The function `t ↦ e^{-t}` with values in `ℂ`. -/
noncomputable def f0 (t : ℝ) : ℂ := ((Real.exp (-t) : ℝ) : ℂ)

/-- The function `t ↦ log t * e^{-t}` with values in `ℂ`. -/
noncomputable def f1 (t : ℝ) : ℂ := ((Real.log t * Real.exp (-t) : ℝ) : ℂ)

lemma norm_f0 (t : ℝ) : ‖f0 t‖ = Real.exp (-t) := by
  unfold f0; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma norm_f1 (t : ℝ) : ‖f1 t‖ = |Real.log t| * Real.exp (-t) := by
  unfold f1; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]

lemma f0_top : f0 =O[atTop] (· ^ (-(3:ℝ))) := by
  refine IsBigO.of_bound 1 ?_
  have h := (isLittleO_exp_neg_mul_rpow_atTop (zero_lt_one : (0:ℝ) < 1) (-3)).bound zero_lt_one
  filter_upwards [h] with t ht
  rw [norm_f0]
  simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using ht

lemma f0_bot : f0 =O[𝓝[>] 0] (· ^ (-(0:ℝ))) := by
  simp_rw [neg_zero, Real.rpow_zero]
  refine isBigO_const_of_tendsto (?_ : Tendsto _ _ (𝓝 (1 : ℂ))) one_ne_zero
  rw [(by simp [f0] : (1 : ℂ) = f0 0)]
  exact (Continuous.continuousAt (by unfold f0; fun_prop)).continuousWithinAt

lemma f1_top : f1 =O[atTop] (· ^ (-(3:ℝ))) := by
  refine IsBigO.of_bound 1 ?_
  have h := (isLittleO_exp_neg_mul_rpow_atTop (zero_lt_one : (0:ℝ) < 1) (-4)).bound zero_lt_one
  filter_upwards [h, eventually_gt_atTop 1] with t ht h1
  rw [norm_f1]
  have ht' : Real.exp (-t) ≤ t ^ (-(4:ℝ)) := by
    simp only [neg_mul, one_mul, Real.norm_eq_abs] at ht
    rwa [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos (by linarith : (0:ℝ) < t) _)] at ht
  have hl : |Real.log t| ≤ t := by
    rw [abs_of_nonneg (Real.log_nonneg h1.le)]; exact Real.log_le_self (by linarith)
  have e : t ^ (-(3:ℝ)) = t * t ^ (-(4:ℝ)) := by
    rw [← Real.rpow_one_add' (by linarith) (by norm_num)]; norm_num
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith : (0:ℝ) < t) _), one_mul, e]
  exact mul_le_mul hl ht' (Real.exp_pos _).le (by linarith)

lemma f1_bot : f1 =O[𝓝[>] 0] (· ^ (-(1:ℝ))) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
  rw [norm_f1]
  have h1 := Real.abs_log_mul_self_lt t ht.1 ht.2.le
  have hexp : Real.exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith [ht.1]
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht.1 _), one_mul, Real.rpow_neg ht.1.le, Real.rpow_one]
  have h2 : |Real.log t| * t < 1 := by rwa [abs_mul, abs_of_pos ht.1] at h1
  have h3 : |Real.log t| ≤ t⁻¹ := by
    rw [← one_div, le_div_iff₀ ht.1]
    exact h2.le
  calc |Real.log t| * Real.exp (-t) ≤ |Real.log t| * 1 := mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
    _ ≤ t⁻¹ := by rw [mul_one]; exact h3


lemma lf0 : LocallyIntegrableOn f0 (Ioi 0) := by
  refine (Continuous.continuousOn ?_).locallyIntegrableOn measurableSet_Ioi
  unfold f0; fun_prop

lemma lf1 : LocallyIntegrableOn f1 (Ioi 0) := by
  refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
  unfold f1
  refine Complex.continuous_ofReal.comp_continuousOn ?_
  exact (Real.continuousOn_log.mono (fun x hx => ne_of_gt hx)).mul (Real.continuous_exp.comp continuous_neg).continuousOn

/-- Integrability of a continuous real function transfers from its complex embedding. -/
lemma integrableOn_of_ofReal {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    (h : IntegrableOn (fun t => ((g t : ℝ) : ℂ)) (Ioi 0)) : IntegrableOn g (Ioi 0) := by
  have h1 : IntegrableOn (fun t => ‖((g t : ℝ) : ℂ)‖) (Ioi 0) := MeasureTheory.Integrable.norm h
  have h2 : IntegrableOn (fun t => ‖g t‖) (Ioi 0) := by
    refine h1.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [Complex.norm_real]
  exact (integrable_norm_iff (hg.aestronglyMeasurable measurableSet_Ioi)).mp h2

lemma cpow_two_sub_one (t : ℝ) : ((t : ℂ)) ^ ((2:ℂ) - 1) = (t : ℂ) := by
  norm_num

lemma mel_f0_term (t : ℝ) :
    ((t : ℂ)) ^ ((2:ℂ) - 1) • (Real.log t • f0 t) = (((t * (Real.log t * Real.exp (-t)) : ℝ)) : ℂ) := by
  rw [cpow_two_sub_one]
  simp [f0, Complex.real_smul]

lemma mel_f1_term (t : ℝ) :
    ((t : ℂ)) ^ ((2:ℂ) - 1) • (Real.log t • f1 t) =
      (((t * (Real.log t * (Real.log t * Real.exp (-t)))) : ℝ) : ℂ) := by
  rw [cpow_two_sub_one]
  simp [f1, Complex.real_smul]

lemma integrable_g1 : IntegrableOn (fun t : ℝ => t * (Real.log t * Real.exp (-t))) (Ioi 0) := by
  have h := (mellin_hasDerivAt_of_isBigO_rpow (E := ℂ) (s := 2) lf0 f0_top (a := 3) (by norm_num)
    f0_bot (b := 0) (by norm_num)).1
  have h' : IntegrableOn (fun t : ℝ => (((t * (Real.log t * Real.exp (-t)) : ℝ)) : ℂ)) (Ioi 0) := by
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    exact mel_f0_term t
  refine integrableOn_of_ofReal ?_ h'
  exact (continuousOn_id.mul ((Real.continuousOn_log.mono (fun x hx => ne_of_gt hx)).mul
    (Real.continuous_exp.comp continuous_neg).continuousOn))

lemma integrable_g2 : IntegrableOn (fun t : ℝ => t * (Real.log t * (Real.log t * Real.exp (-t)))) (Ioi 0) := by
  have h := (mellin_hasDerivAt_of_isBigO_rpow (E := ℂ) (s := 2) lf1 f1_top (a := 3) (by norm_num)
    f1_bot (b := 1) (by norm_num)).1
  have h' : IntegrableOn (fun t : ℝ => (((t * (Real.log t * (Real.log t * Real.exp (-t)))) : ℝ) : ℂ)) (Ioi 0) := by
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    exact mel_f1_term t
  refine integrableOn_of_ofReal ?_ h'
  have hl := Real.continuousOn_log.mono (fun x (hx : x ∈ Ioi (0:ℝ)) => ne_of_gt hx)
  exact (continuousOn_id.mul (hl.mul (hl.mul (Real.continuous_exp.comp continuous_neg).continuousOn)))

end NtruThreshold.U06Z
