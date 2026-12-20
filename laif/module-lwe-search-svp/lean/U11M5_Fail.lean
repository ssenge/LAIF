import Mathlib
import U11K_Main
/-! Gaussian estimates for one coordinate: a wide law puts little mass near the origin, a narrow
law puts almost all of its mass there. -/
open MeasureTheory ProbabilityTheory Real

namespace U11M5

lemma gv_coe {a : ℝ} : ((MlweA.gv (a ^ 2) : NNReal) : ℝ) = a ^ 2 / (2 * π) := by
  unfold MlweA.gv
  rw [Real.coe_toNNReal _ (by positivity)]

lemma gv_ne {a : ℝ} (ha : a ≠ 0) : MlweA.gv (a ^ 2) ≠ 0 := by
  intro h
  have := gv_coe (a := a)
  rw [h] at this
  have h2 : a ^ 2 / (2 * π) ≠ 0 := by positivity
  exact h2 (by simpa using this.symm)

/-- Wide law: mass of `(-1/10, 1/10)` under the rate-`1` law is at most `1/5`. -/
lemma normal_one_small : (U11K.normal 1).real {y | |y| < 1 / 10} ≤ 1 / 5 := by
  unfold U11K.normal
  have hv := gv_ne (a := 1) one_ne_zero
  have hc : ((MlweA.gv ((1 : ℝ) ^ 2) : NNReal) : ℝ) = 1 / (2 * π) := by
    rw [gv_coe]; norm_num
  have hsub : {y : ℝ | |y| < 1 / 10} ⊆ Set.Icc (-(1 / 10)) (1 / 10) := fun y (hy : |y| < 1 / 10) =>
    ⟨by have := abs_lt.1 hy; linarith [this.1], by have := abs_lt.1 hy; linarith [this.2]⟩
  have hpdf : ∀ x, gaussianPDFReal 0 (MlweA.gv ((1 : ℝ) ^ 2)) x ≤ 1 := by
    intro x
    unfold gaussianPDFReal
    have h1 : (√(2 * π * ((MlweA.gv ((1 : ℝ) ^ 2) : NNReal) : ℝ)))⁻¹ = 1 := by
      rw [hc]
      have : 2 * π * (1 / (2 * π)) = 1 := by field_simp
      rw [this]; simp
    rw [h1, one_mul]
    apply Real.exp_le_one_iff.2
    have : 0 ≤ (x - 0) ^ 2 / (2 * ((MlweA.gv ((1 : ℝ) ^ 2) : NNReal) : ℝ)) := by positivity
    rw [neg_div]; linarith
  have hI : ∫ x in Set.Icc (-(1 / 10 : ℝ)) (1 / 10), gaussianPDFReal 0 (MlweA.gv ((1 : ℝ) ^ 2)) x
      ≤ 1 / 5 := by
    calc _ ≤ ∫ _ in Set.Icc (-(1 / 10 : ℝ)) (1 / 10), (1 : ℝ) := by
          apply setIntegral_mono_on ((integrable_gaussianPDFReal _ _).restrict) (by simp)
            measurableSet_Icc (fun x _ => hpdf x)
      _ = 1 / 5 := by simp; norm_num
  have hm := measure_mono (μ := gaussianReal 0 (MlweA.gv ((1 : ℝ) ^ 2))) hsub
  have hE := gaussianReal_apply_eq_integral 0 hv (Set.Icc (-(1 / 10 : ℝ)) (1 / 10))
  rw [Measure.real]
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (hm.trans ?_)
  rw [hE]
  exact ENNReal.ofReal_le_ofReal hI

/-- Narrow law: mass outside `(-1/10, 1/10)` under the rate-`1/100` law is at most `1/500`. -/
lemma normal_small_tail : (U11K.normal (1 / 100)).real {y | 1 / 10 ≤ |y|} ≤ 1 / 500 := by
  unfold U11K.normal
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 (MlweA.gv ((1 / 100 : ℝ) ^ 2))) :=
    memLp_id_gaussianReal 2
  have h := meas_ge_le_variance_div_sq hmem (c := 1 / 10) (by norm_num)
  have hint : ∫ x, id x ∂(gaussianReal 0 (MlweA.gv ((1 / 100 : ℝ) ^ 2))) = 0 :=
    integral_id_gaussianReal
  rw [hint] at h
  have hvar : variance id (gaussianReal 0 (MlweA.gv ((1 / 100 : ℝ) ^ 2))) =
      ((MlweA.gv ((1 / 100 : ℝ) ^ 2) : NNReal) : ℝ) := variance_id_gaussianReal
  rw [hvar, gv_coe] at h
  have hb : (1 / 100 : ℝ) ^ 2 / (2 * π) / (1 / 10) ^ 2 ≤ 1 / 500 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  simp only [id, sub_zero] at h
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (h.trans (ENNReal.ofReal_le_ofReal hb))

end U11M5
