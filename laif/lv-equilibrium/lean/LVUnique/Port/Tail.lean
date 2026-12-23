/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams
-/
-- Ported from TauCeti/Probability/Distributions/ChiSquared/Tail.lean

import Mathlib

open MeasureTheory ProbabilityTheory Real

namespace LVUnique.Port

theorem chiSquared_tails_of_cgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t)
    (hc : ∀ {s : ℝ}, s < 2⁻¹ →
      Integrable (fun z => exp (s * X z)) μ ∧ cgf X μ s = -(k / 2) * log (1 - 2 * s)) :
    μ.real {z | k + 2 * √(k * t) + 2 * t ≤ X z} ≤ exp (-t) ∧
    μ.real {z | X z ≤ k - 2 * √(k * t)} ≤ exp (-t) := by
  set q := √k
  set r := √t
  have hq : 0 < q := sqrt_pos.2 hk
  have hr : 0 ≤ r := sqrt_nonneg t
  have hkq : k = q ^ 2 := (sq_sqrt hk.le).symm
  have htr : t = r ^ 2 := (sq_sqrt ht).symm
  have hkt : √(k * t) = q * r := sqrt_mul hk.le t
  constructor
  · have hq2r : 0 < q + 2 * r := by positivity
    set s := r / (q + 2 * r)
    have hs : 0 ≤ s := by positivity
    have hs2 : s < 2⁻¹ := by
      rw [div_lt_iff₀ hq2r]
      linarith
    refine (measure_ge_le_exp_cgf (X := X) _ hs (hc hs2).1).trans (exp_le_exp.2 ?_)
    rw [(hc hs2).2]
    set y := (q + 2 * r) / q
    have hy : 1 ≤ y := by rw [le_div_iff₀ hq]; linarith
    have hy0 : 0 < y := by positivity
    have h1 : 1 - 2 * s = y⁻¹ := by
      simp only [s, y]
      field_simp
      ring
    have hlog : log y ≤ (y - y⁻¹) / 2 := by
      rw [← sinh_log hy0]
      exact self_le_sinh_iff.2 (log_nonneg hy)
    rw [h1, log_inv, hkt, hkq, htr]
    have key :
        -s * (q ^ 2 + 2 * (q * r) + 2 * r ^ 2) + q ^ 2 / 2 * ((y - y⁻¹) / 2) = -r ^ 2 := by
      simp only [s, y]
      field_simp
      ring
    linarith only [key, mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ q ^ 2 / 2)]
  · set l := r / q
    have hl : 0 ≤ l := by positivity
    have hs : -l < 2⁻¹ := by linarith
    refine (measure_le_le_exp_cgf (X := X) _ (neg_nonpos.2 hl) (hc hs).1).trans (exp_le_exp.2 ?_)
    rw [(hc hs).2]
    have hlog : 2 * (2 * l) / (2 * l + 2) ≤ log (1 + 2 * l) :=
      le_log_one_add_of_nonneg (by positivity)
    have hrate : 1 - 2 * -l = 1 + 2 * l := by ring
    rw [hkt, hkq, htr, hrate]
    have key : - -l * (q ^ 2 - 2 * (q * r)) + -(q ^ 2 / 2) * (2 * (2 * l) / (2 * l + 2)) =
        -r ^ 2 - r ^ 3 / (q + r) := by
      simp only [l]
      field_simp
      ring
    have hr3 : 0 ≤ r ^ 3 / (q + r) := by positivity
    linarith only [key, hr3, mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ q ^ 2 / 2)]

end LVUnique.Port
