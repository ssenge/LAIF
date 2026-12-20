import Mathlib
import U06Z_Trigamma
import U06Z_Second

open scoped Real
open Complex Filter Topology Set MeasureTheory Asymptotics

namespace NtruThreshold.U06Z

lemma deriv_Gamma_eq_mellin {s : ℂ} (hs : 0 < s.re) : deriv Gamma s = mellin f1 s := by
  rw [(hasDerivAt_Gamma_of_re_pos hs).deriv]
  unfold mellin
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  simp [f1, smul_eq_mul]

lemma hasDerivAt_deriv_Gamma_two :
    HasDerivAt (deriv Gamma) (mellin (fun t => Real.log t • f1 t) 2) 2 := by
  have h := (mellin_hasDerivAt_of_isBigO_rpow (E := ℂ) (s := 2) lf1 f1_top (a := 3) (by norm_num)
    f1_bot (b := 1) (by norm_num)).2
  have hev : mellin f1 =ᶠ[𝓝 (2:ℂ)] deriv Gamma := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (2:ℂ) ∈ {z : ℂ | 0 < z.re} by simp)] with s hs
    exact (deriv_Gamma_eq_mellin hs).symm
  exact h.congr_of_eventuallyEq hev.symm

/-- Real second moment integral. -/
noncomputable def I2 : ℝ := ∫ t in Ioi (0:ℝ), t * (Real.log t * (Real.log t * Real.exp (-t)))
/-- Real first moment integral. -/
noncomputable def I1 : ℝ := ∫ t in Ioi (0:ℝ), t * (Real.log t * Real.exp (-t))

lemma mellin_f2_two : mellin (fun t => Real.log t • f1 t) 2 = (I2 : ℂ) := by
  unfold mellin I2
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  exact mel_f1_term t

lemma deriv_Gamma_two_I1 : deriv Gamma 2 = (I1 : ℂ) := by
  rw [deriv_Gamma_eq_mellin (by simp)]
  unfold mellin I1
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  rw [cpow_two_sub_one]
  simp [f1, smul_eq_mul]

lemma Gamma_two_c : Gamma 2 = 1 := by
  have := Complex.Gamma_nat_eq_factorial 1
  simpa using this

lemma digamma_two_val : digamma 2 = 1 - Real.eulerMascheroniConstant := by
  have := digamma_nat_add_one 1
  rw [show (2:ℂ) = ((1:ℕ):ℂ) + 1 by norm_num]
  simpa using this

lemma I1_val : I1 = 1 - Real.eulerMascheroniConstant := by
  have h1 : deriv Gamma 2 = digamma 2 * Gamma 2 := by
    rw [digamma_def, logDeriv_apply, Gamma_two_c]; simp
  rw [deriv_Gamma_two_I1, Gamma_two_c, digamma_two_val] at h1
  exact_mod_cast (by simpa using h1 : (I1 : ℂ) = ((1 - Real.eulerMascheroniConstant : ℝ) : ℂ))

lemma I2_val : I2 = Real.pi ^ 2 / 6 - 1 + (1 - Real.eulerMascheroniConstant) ^ 2 := by
  have hG : HasDerivAt Gamma (deriv Gamma 2) 2 :=
    (differentiableAt_Gamma 2 (re_ne_neg_nat (by simp))).hasDerivAt
  have hq := hasDerivAt_deriv_Gamma_two.div hG (by rw [Gamma_two_c]; exact one_ne_zero)
  have hd : digamma = fun z => deriv Gamma z / Gamma z := by
    funext z; rw [digamma_def, logDeriv_apply]
  have hψ : HasDerivAt digamma (trigamma 2) 2 := hasDerivAt_digamma (by simp)
  rw [hd] at hψ
  have := hψ.unique hq
  rw [trigamma_two, mellin_f2_two, Gamma_two_c, deriv_Gamma_two_I1, I1_val] at this
  have h2 : ((I2 : ℝ) : ℂ) = ((Real.pi ^ 2 / 6 - 1 + (1 - Real.eulerMascheroniConstant) ^ 2 : ℝ) : ℂ) := by
    push_cast at this ⊢
    linear_combination -this
  exact_mod_cast h2

end NtruThreshold.U06Z
