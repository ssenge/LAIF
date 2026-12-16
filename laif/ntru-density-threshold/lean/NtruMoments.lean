import Mathlib
import NtruGamma
namespace NtruThreshold
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

lemma gam2Dens_toReal (x : ℝ) :
    (gam2Dens x).toReal = (Ici (0:ℝ)).indicator (fun x => x * Real.exp (-x)) x := by
  by_cases h : 0 ≤ x
  · have hi : x ∈ Ici (0:ℝ) := h
    rw [indicator_of_mem hi]
    simp only [gam2Dens, h, ite_true]
    exact ENNReal.toReal_ofReal (by positivity)
  · have : x ∉ Ici (0:ℝ) := h
    simp [gam2Dens, h, this]

lemma gam2Dens_lt_top : ∀ x, gam2Dens x < ∞ := by
  intro x; unfold gam2Dens; split_ifs <;> simp

lemma gamma2_integral (ψ : ℝ → ℝ) :
    ∫ x, ψ x ∂(gammaMeasure 2 1) = ∫ x in Ioi (0:ℝ), ψ x * (x * Real.exp (-x)) := by
  rw [gammaMeasure_two_one, integral_withDensity_eq_integral_toReal_smul measurable_gam2Dens
    (Filter.Eventually.of_forall gam2Dens_lt_top)]
  simp_rw [gam2Dens_toReal, smul_eq_mul]
  have : ∀ x, (Ici (0:ℝ)).indicator (fun x => x * Real.exp (-x)) x * ψ x
      = (Ici (0:ℝ)).indicator (fun x => ψ x * (x * Real.exp (-x))) x := by
    intro x
    by_cases h : 0 ≤ x
    · have : x ∈ Ici (0:ℝ) := h
      simp [indicator_of_mem this, mul_comm]
    · have : x ∉ Ici (0:ℝ) := h
      simp [indicator_of_notMem this]
  simp_rw [this]
  rw [integral_indicator measurableSet_Ici]
  exact setIntegral_congr_set Ioi_ae_eq_Ici.symm

lemma gamma2_integrable (ψ : ℝ → ℝ) (hψ : Measurable ψ) :
    Integrable ψ (gammaMeasure 2 1) ↔ IntegrableOn (fun x => ψ x * (x * Real.exp (-x))) (Ioi (0:ℝ)) := by
  rw [gammaMeasure_two_one, integrable_withDensity_iff_integrable_smul' measurable_gam2Dens
    (Filter.Eventually.of_forall gam2Dens_lt_top)]
  simp_rw [gam2Dens_toReal, smul_eq_mul]
  have : ∀ x, (Ici (0:ℝ)).indicator (fun x => x * Real.exp (-x)) x * ψ x
      = (Ici (0:ℝ)).indicator (fun x => ψ x * (x * Real.exp (-x))) x := by
    intro x
    by_cases h : 0 ≤ x
    · have : x ∈ Ici (0:ℝ) := h
      simp [indicator_of_mem this, mul_comm]
    · have : x ∉ Ici (0:ℝ) := h
      simp [indicator_of_notMem this]
  simp_rw [this]
  rw [integrable_indicator_iff measurableSet_Ici]
  exact integrableOn_congr_set_ae Ioi_ae_eq_Ici.symm |>.trans (by rfl) 

lemma gamma2_ae_pos : ∀ᵐ x ∂(gammaMeasure 2 1), 0 < x := by
  rw [gammaMeasure_two_one, ae_withDensity_iff measurable_gam2Dens]
  refine Filter.Eventually.of_forall fun x hx => ?_
  by_contra hneg
  apply hx
  unfold gam2Dens
  split_ifs with h
  · have : x = 0 := le_antisymm (not_lt.mp hneg) h
    simp [this]
  · rfl

end NtruThreshold
