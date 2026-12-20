import Mathlib
import NtruMain
import U06Z_Bridge

open scoped Real
open Complex Filter Topology Set MeasureTheory

namespace NtruThreshold.U06Z

lemma integrable_g0 : IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  show Real.exp (-t) * t ^ ((2:ℝ) - 1) = t * Real.exp (-t)
  rw [show ((2:ℝ) - 1) = 1 by norm_num, Real.rpow_one, mul_comm]

lemma I0_val : ∫ t in Ioi (0:ℝ), t * Real.exp (-t) = 1 := by
  have h := Real.Gamma_eq_integral (s := 2) (by norm_num)
  have h2 : Real.Gamma 2 = 1 := by
    simpa using Real.Gamma_nat_eq_factorial 1
  rw [h2] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  show t * Real.exp (-t) = Real.exp (-t) * t ^ ((2:ℝ) - 1)
  rw [show ((2:ℝ) - 1) = 1 by norm_num, Real.rpow_one, mul_comm]

/-- The first and second moments of `log` of a Gamma(2,1) variable. -/
theorem GammaLogMoments_proved : GammaLogMoments := by
  have e1 : ∫ x in Ioi (0:ℝ), Real.log x * (x * Real.exp (-x)) = 1 - Real.eulerMascheroniConstant := by
    rw [← I1_val]
    unfold I1
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  refine ⟨e1, ?_⟩
  set m := 1 - Real.eulerMascheroniConstant with hm
  have hint : ∀ x ∈ Ioi (0:ℝ), (Real.log x - m) ^ 2 * (x * Real.exp (-x)) =
      (x * (Real.log x * (Real.log x * Real.exp (-x)))
        - 2 * m * (x * (Real.log x * Real.exp (-x))) + m ^ 2 * (x * Real.exp (-x))) := by
    intro x _; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hint]
  have iB : IntegrableOn (fun x : ℝ => 2 * m * (x * (Real.log x * Real.exp (-x)))) (Ioi 0) :=
    integrable_g1.const_mul _
  have iC : IntegrableOn (fun x : ℝ => m ^ 2 * (x * Real.exp (-x))) (Ioi 0) :=
    integrable_g0.const_mul _
  have iAB : IntegrableOn (fun x : ℝ => x * (Real.log x * (Real.log x * Real.exp (-x)))
      - 2 * m * (x * (Real.log x * Real.exp (-x)))) (Ioi 0) := integrable_g2.sub iB
  rw [integral_add iAB iC, integral_sub integrable_g2 iB, integral_const_mul, integral_const_mul]
  have h1 : ∫ t in Ioi (0:ℝ), t * (Real.log t * Real.exp (-t)) = m := I1_val
  have h2 : ∫ t in Ioi (0:ℝ), t * (Real.log t * (Real.log t * Real.exp (-t))) =
      Real.pi ^ 2 / 6 - 1 + m ^ 2 := I2_val
  rw [h1, h2, I0_val]
  ring

end NtruThreshold.U06Z
