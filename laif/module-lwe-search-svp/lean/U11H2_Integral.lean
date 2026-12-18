import Mathlib

/-!
# An integral bound

For `0 < a ≤ 1/2` the function `λ ↦ a^{exp(2λ)}` has integral at most `a` over `[0, ∞)`.
-/

open Real MeasureTheory

noncomputable section

namespace U11H2

/-- Pointwise: `a^{exp(2x)} ≤ a exp(-2 L x)` for `x ≥ 0`, with `L = -log a`. -/
theorem rpow_exp_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {x : ℝ} (hx : 0 ≤ x) :
    a ^ (Real.exp (2 * x)) ≤ a * Real.exp (-(2 * (-Real.log a)) * x) := by
  have hlog : Real.log a < 0 := Real.log_neg ha0 ha1
  rw [Real.rpow_def_of_pos ha0]
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : Real.log a * Real.exp (2 * x) ≤ Real.log a * (1 + 2 * x) :=
    mul_le_mul_of_nonpos_left h1 hlog.le
  calc Real.exp (Real.log a * Real.exp (2 * x)) ≤ Real.exp (Real.log a * (1 + 2 * x)) :=
        Real.exp_le_exp.2 h2
    _ = a * Real.exp (-(2 * (-Real.log a)) * x) := by
        rw [show Real.log a * (1 + 2 * x) = Real.log a + (-(2 * (-Real.log a)) * x) by ring,
          Real.exp_add, Real.exp_log ha0]

/-- `∫_0^∞ a^{exp(2λ)} dλ ≤ a` for `0 < a ≤ 1/2`. -/
theorem lintegral_rpow_exp_le {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) :
    ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (a ^ (Real.exp (2 * x))) ≤ ENNReal.ofReal a := by
  have ha1 : a < 1 := by linarith
  have hlog : Real.log a ≤ -Real.log 2 := by
    have : Real.log a ≤ Real.log (1 / 2) := Real.log_le_log ha0 ha
    simpa [Real.log_inv] using this
  have hL : 1 ≤ 2 * (-Real.log a) := by
    have := Real.log_two_gt_d9
    linarith
  have hlog' : Real.log a < 0 := Real.log_neg ha0 ha1
  set b : ℝ := -(2 * (-Real.log a)) with hb
  have hbneg : b < 0 := by rw [hb]; linarith
  calc ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (a ^ (Real.exp (2 * x)))
      ≤ ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (a * Real.exp (b * x)) := by
        apply setLIntegral_mono' measurableSet_Ici
        intro x hx
        exact ENNReal.ofReal_le_ofReal (rpow_exp_le ha0 ha1 hx)
    _ = ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (a * Real.exp (b * x)) := by
        exact (setLIntegral_congr Ioi_ae_eq_Ici).symm
    _ = ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), a * Real.exp (b * x)) := by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · exact ((integrableOn_exp_mul_Ioi hbneg 0).const_mul a)
        · exact Filter.Eventually.of_forall fun x => by positivity
    _ ≤ ENNReal.ofReal a := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_const_mul, integral_exp_mul_Ioi hbneg 0]
        have : -Real.exp (b * 0) / b = 1 / (2 * (-Real.log a)) := by
          have hne : Real.log a ≠ 0 := hlog'.ne
          rw [hb]; simp; field_simp
        rw [this]
        have hpos : 0 < 2 * (-Real.log a) := by linarith
        calc a * (1 / (2 * (-Real.log a))) ≤ a * 1 := by
              apply mul_le_mul_of_nonneg_left _ ha0.le
              rw [div_le_one hpos]; exact hL
          _ = a := mul_one a

end U11H2

end
