/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
-- Ported from TauCeti/Probability/Distributions/Gaussian/ChiSquared.lean

import Mathlib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace LVUnique.Port

private theorem integral_exp_sq {t : ℝ} (ht : t < 2⁻¹) :
    (∫ x, exp (t * x ^ 2) ∂gaussianReal 0 1) = (√(1 - 2 * t))⁻¹ := by
  have hb : 0 < 1 - 2 * t := by linarith
  have hcomplete (x : ℝ) :
      -x ^ 2 / 2 + t * x ^ 2 = -((1 - 2 * t) / 2) * x ^ 2 := by ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  simp_rw [mul_assoc, ← exp_add, hcomplete]
  rw [integral_const_mul, integral_gaussian]
  have hdiv : π / ((1 - 2 * t) / 2) = (2 * π) / (1 - 2 * t) := by field_simp
  rw [hdiv, sqrt_div (by positivity)]
  have hp : √(2 * π) ≠ 0 := by positivity
  field_simp

theorem sum_sq_gaussian_cgf (n : ℕ) {t : ℝ} (ht : t < 2⁻¹) :
    Integrable (fun g : Fin n → ℝ => exp (t * ∑ i, g i ^ 2))
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) ∧
    cgf (fun g : Fin n → ℝ => ∑ i, g i ^ 2) (Measure.pi fun _ : Fin n => gaussianReal 0 1) t =
      -((n : ℝ) / 2) * log (1 - 2 * t) := by
  have hb : 0 < 1 - 2 * t := by linarith
  have hm : mgf (fun g : Fin n → ℝ => ∑ i, g i ^ 2) (Measure.pi fun _ : Fin n => gaussianReal 0 1) t =
      (√(1 - 2 * t))⁻¹ ^ n := by
    unfold mgf
    simp_rw [Finset.mul_sum, Real.exp_sum]
    rw [integral_fintype_prod_eq_pow (ι := Fin n) (μ := gaussianReal 0 1)
      (fun x : ℝ => exp (t * x ^ 2)),
      integral_exp_sq ht, Fintype.card_fin]
  constructor
  · by_contra h
    have hz : (√(1 - 2 * t))⁻¹ ^ n = 0 := hm.symm.trans (integral_undef h)
    exact (by positivity : (√(1 - 2 * t))⁻¹ ^ n ≠ 0) hz
  · rw [cgf, hm, log_pow, log_inv, log_sqrt hb.le]
    ring

end LVUnique.Port
