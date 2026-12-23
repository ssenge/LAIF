/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- Ported from CslibFrontier/Foundations/Probability/Gaussian/Standard.lean

import LVUnique.Port.Measure

set_option maxHeartbeats 1600000

open MeasureTheory Module
open scoped FourierTransform NNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem charFun_gaussianWeight (s : ℝ) (hs : 0 < s) (t : E) :
    charFun (volume.withDensity
      (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))) t =
      (gaussianWeight (1 / s) (-(2 * Real.pi)⁻¹ • t) : ℂ) := by
  rw [charFun_eq_fourierIntegral', VectorFourier.fourierIntegral,
    integral_withDensity_eq_integral_toReal_smul (by unfold gaussianWeight; fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (div_nonneg (gaussianWeight_pos s _).le (pow_pos hs _).le),
    Pi.one_apply, innerₗ_apply_apply, Circle.smul_def, smul_eq_mul, mul_one, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_pow, div_mul_eq_mul_div, integral_div]
  simp_rw [mul_comm (gaussianWeight s _ : ℂ), ← smul_eq_mul, ← Circle.smul_def]
  rw [← Real.fourier_eq, fourier_gaussianWeight s hs]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))

/-- The positive-width normalized Gaussian density is a scaled standard Gaussian measure. -/
theorem gaussianWeight_withDensity_eq_map_stdGaussian (s : ℝ) (hs : 0 < s) :
    volume.withDensity
        (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E)) =
      (stdGaussian E).map (fun x ↦ (s / Real.sqrt (2 * Real.pi)) • x) := by
  let := isProbabilityMeasure_gaussianWeight (E := E) s hs
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_gaussianWeight s hs, charFun_map_smul, charFun_stdGaussian,
    gaussianWeight, Complex.ofReal_exp]
  have hexp : -Real.pi * ‖-(2 * Real.pi)⁻¹ • t‖ ^ 2 / (1 / s) ^ 2 =
      -‖(s / Real.sqrt (2 * Real.pi)) • t‖ ^ 2 / 2 := by
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt Real.two_pi_pos.le]
    field_simp
  rw [hexp]
  push_cast
  rfl

end ProbabilityTheory
