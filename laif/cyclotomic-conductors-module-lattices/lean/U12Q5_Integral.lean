import Mathlib

/-!
# The integral `∫_0^∞ ε' ^ exp(2λ) dλ`

For `0 < ε' ≤ exp(-5)` the integral of `ε' ^ exp(2λ)` over `λ ∈ (0, ∞)` is at most
`ε' / (2 ln(1/ε')) ≤ ε' / 10`.  The proof compares `exp(2λ) ≥ 1 + 2λ`, so that the integrand is at most
`ε' * exp(-2 ln(1/ε') λ)`.  The threshold cannot be moved to `ε' = 1/2`: there the integral exceeds `ε' / 10`.
-/

open MeasureTheory Set Real

namespace U12Q5

/-- The integrand `λ ↦ ε' ^ exp(2λ)`. -/
noncomputable def integrand (e : ℝ) (l : ℝ) : ℝ := e ^ Real.exp (2 * l)

lemma integrand_eq {e : ℝ} (he : 0 < e) (l : ℝ) :
    integrand e l = Real.exp (Real.log e * Real.exp (2 * l)) := by
  unfold integrand; rw [Real.rpow_def_of_pos he]

lemma integrand_le {e : ℝ} (he : 0 < e) (he1 : e < 1) (l : ℝ) :
    integrand e l ≤ e * Real.exp ((2 * Real.log e) * l) := by
  rw [integrand_eq he]
  have hL : Real.log e < 0 := Real.log_neg he he1
  have h1 : 1 + 2 * l ≤ Real.exp (2 * l) := by linarith [Real.add_one_le_exp (2 * l)]
  have : Real.log e * Real.exp (2 * l) ≤ Real.log e + (2 * Real.log e) * l := by nlinarith
  calc Real.exp (Real.log e * Real.exp (2 * l)) ≤ Real.exp (Real.log e + (2 * Real.log e) * l) :=
        Real.exp_le_exp.mpr this
    _ = e * Real.exp ((2 * Real.log e) * l) := by rw [Real.exp_add, Real.exp_log he]

lemma integrand_pos {e : ℝ} (he : 0 < e) (l : ℝ) : 0 < integrand e l := by
  rw [integrand_eq he]; exact Real.exp_pos _

lemma continuous_integrand {e : ℝ} (he : 0 < e) : Continuous (integrand e) := by
  have : integrand e = fun l => Real.exp (Real.log e * Real.exp (2 * l)) := by
    funext l; exact integrand_eq he l
  rw [this]; fun_prop

lemma integrableOn_integrand {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    IntegrableOn (integrand e) (Ioi 0) := by
  have hL : 2 * Real.log e < 0 := by have := Real.log_neg he he1; linarith
  have hg : IntegrableOn (fun l : ℝ => e * Real.exp ((2 * Real.log e) * l)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi hL 0).const_mul e
  refine Integrable.mono' hg (continuous_integrand he).aestronglyMeasurable ?_
  refine (ae_of_all _ fun l => ?_)
  rw [Real.norm_of_nonneg (integrand_pos he l).le]
  exact integrand_le he he1 l

/-- `∫_0^∞ ε' ^ exp(2λ) dλ ≤ ε' / (2 ln(1/ε'))` for `0 < ε' < 1`. -/
theorem integral_le_aux {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    ∫ l in Ioi (0:ℝ), integrand e l ≤ e / (2 * Real.log (1 / e)) := by
  have hL : 2 * Real.log e < 0 := by have := Real.log_neg he he1; linarith
  have hg : IntegrableOn (fun l : ℝ => e * Real.exp ((2 * Real.log e) * l)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi hL 0).const_mul e
  have h1 : ∫ l in Ioi (0:ℝ), integrand e l ≤ ∫ l in Ioi (0:ℝ), e * Real.exp ((2 * Real.log e) * l) :=
    setIntegral_mono_on (integrableOn_integrand he he1) hg measurableSet_Ioi
      (fun l _ => integrand_le he he1 l)
  rw [integral_const_mul, integral_exp_mul_Ioi hL] at h1
  have h2 : e * (-Real.exp (2 * Real.log e * 0) / (2 * Real.log e)) = e / (2 * Real.log (1 / e)) := by
    rw [one_div, Real.log_inv]; simp; field_simp
  linarith

/-- `ε' / (2 ln(1/ε')) ≤ ε' / 10` once `ε' ≤ exp(-5)`. -/
lemma aux_le_tenth {e : ℝ} (he : 0 < e) (he5 : e ≤ Real.exp (-5)) :
    e / (2 * Real.log (1 / e)) ≤ e / 10 := by
  have hL : 5 ≤ Real.log (1 / e) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log he he5
    rw [Real.log_exp] at this; linarith
  apply div_le_div_of_nonneg_left he.le (by norm_num) (by linarith)

/-- Main integral bound: for `0 < ε' ≤ exp(-5)`,
`∫_0^∞ ε' ^ exp(2λ) dλ ≤ ε' / (2 ln(1/ε')) ≤ ε' / 10`. -/
theorem integral_pow_exp_le {e : ℝ} (he : 0 < e) (he5 : e ≤ Real.exp (-5)) :
    (∫ l in Ioi (0:ℝ), integrand e l) ≤ e / (2 * Real.log (1 / e)) ∧
      e / (2 * Real.log (1 / e)) ≤ e / 10 := by
  have he1 : e < 1 := lt_of_le_of_lt he5 (by
    have : Real.exp (-5) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    simpa using this)
  exact ⟨integral_le_aux he he1, aux_le_tenth he he5⟩

lemma integral_pow_exp_le_tenth {e : ℝ} (he : 0 < e) (he5 : e ≤ Real.exp (-5)) :
    (∫ l in Ioi (0:ℝ), integrand e l) ≤ e / 10 :=
  (integral_pow_exp_le he he5).1.trans (integral_pow_exp_le he he5).2

/-- Non-vacuity: a concrete admissible value, `ε' = 10^{-3}`. -/
lemma integral_nonvac : (∫ l in Ioi (0:ℝ), integrand (1/1000) l) ≤ (1/1000) / 10 := by
  apply integral_pow_exp_le_tenth (by norm_num)
  have : (-5 : ℝ) ≥ -5 := le_refl _
  have h := Real.add_one_le_exp (5 : ℝ)
  have h2 : Real.exp (-5) = (Real.exp 5)⁻¹ := Real.exp_neg 5
  rw [h2]
  have h5 : Real.exp 5 ≤ 1000 := by
    have := Real.exp_one_lt_d9
    have h : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    have h0 := Real.exp_pos 1
    have : (Real.exp 1) ^ 5 ≤ (2.7182818286) ^ 5 := pow_le_pow_left₀ h0.le this.le 5
    linarith [show ((2.7182818286:ℝ)) ^ 5 ≤ 1000 by norm_num]
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos 5) (by linarith)

/-- Failure case: for `ε' = 1/2` the bound `∫ ≤ ε' / 10` is false. -/
lemma integral_fails_half : (1/2 : ℝ) / 10 < ∫ l in Ioi (0:ℝ), integrand (1/2) l := by
  have he : (0:ℝ) < 1/2 := by norm_num
  have he1 : (1/2:ℝ) < 1 := by norm_num
  have hint := integrableOn_integrand he he1
  have hsub : Ioc (0:ℝ) (1/2) ⊆ Ioi 0 := fun x hx => hx.1
  have h1 : ∫ l in Ioc (0:ℝ) (1/2), integrand (1/2) l ≤ ∫ l in Ioi (0:ℝ), integrand (1/2) l :=
    setIntegral_mono_set hint (ae_of_all _ fun l => (integrand_pos he l).le)
      (ae_of_all _ hsub)
  have h2 : ∫ l in Ioc (0:ℝ) (1/2), (1/8 : ℝ) ≤ ∫ l in Ioc (0:ℝ) (1/2), integrand (1/2) l := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub) measurableSet_Ioc ?_
    intro l hl
    rw [integrand_eq he]
    have hl2 : Real.exp (2 * l) ≤ 3 := by
      have : Real.exp (2 * l) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hl.2])
      linarith [Real.exp_one_lt_d9]
    have hlog : Real.log (1/2) = - Real.log 2 := by rw [one_div, Real.log_inv]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have h3 : 3 * Real.log (1/2) ≤ Real.log (1/2) * Real.exp (2 * l) := by
      have h0 : Real.log (1/2) < 0 := by rw [hlog]; linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
      nlinarith
    have h4 : Real.exp (3 * Real.log (1/2)) = 1/8 := by
      have : Real.exp (((3:ℕ):ℝ) * Real.log (1/2)) = Real.exp (Real.log (1/2)) ^ 3 := Real.exp_nat_mul _ 3
      push_cast at this
      rw [this, Real.exp_log he]; norm_num
    have := Real.exp_le_exp.mpr h3
    linarith
  have h3 : ∫ l in Ioc (0:ℝ) (1/2), (1/8 : ℝ) = 1/16 := by
    simp [Measure.real]; norm_num
  linarith
