import Mathlib
import NtruMoments

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace U06W1

open NtruThreshold

/-- For `x > 0`, `exp (-s log x) * (x e^{-x}) = e^{-x} x^{(2-s)-1}`. -/
lemma integrand_eq (s x : ℝ) (hx : 0 < x) :
    Real.exp (-s * Real.log x) * (x * Real.exp (-x)) = Real.exp (-x) * x ^ ((2 - s) - 1) := by
  rw [show (2 - s) - 1 = (1 - s) by ring, Real.rpow_def_of_pos hx, show -s * Real.log x = (-s) * Real.log x by ring,
    show Real.log x * (1 - s) = Real.log x + (-s * Real.log x) by ring, Real.exp_add, Real.exp_log hx]
  ring

/-- The moment generating function of `log Γ`, `Γ ~ Gamma(2,1)`, at `-s`, `0 < s < 2`, is
`Γ(2 - s)`; the integrand is integrable. -/
theorem mgf_log_gamma2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → ℝ) (hm : Measurable G) (hlaw : P.map G = gammaMeasure 2 1) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    Integrable (fun ω => Real.exp (-s * Real.log (G ω))) P ∧
      mgf (fun ω => Real.log (G ω)) P (-s) = Real.Gamma (2 - s) := by
  have hmeasf : Measurable (fun x : ℝ => Real.exp (-s * Real.log x)) := by fun_prop
  have hconv : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ ((2 - s) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by linarith)
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-s * Real.log x) * (x * Real.exp (-x))) (Ioi 0) :=
    hconv.congr_fun (fun x hx => (integrand_eq s x hx).symm) measurableSet_Ioi
  have hintg : Integrable (fun x : ℝ => Real.exp (-s * Real.log x)) (gammaMeasure 2 1) :=
    (gamma2_integrable _ hmeasf).2 hint
  refine ⟨?_, ?_⟩
  · rw [← hlaw] at hintg
    exact (integrable_map_measure hmeasf.aestronglyMeasurable hm.aemeasurable).1 hintg
  · unfold mgf
    have := integral_map (μ := P) (φ := G) (f := fun x : ℝ => Real.exp (-s * Real.log x)) hm.aemeasurable
      hmeasf.aestronglyMeasurable
    rw [hlaw, gamma2_integral] at this
    simp only [show ∀ ω, -s * Real.log (G ω) = -s * Real.log (G ω) from fun _ => rfl]
    have e : (fun ω => Real.exp (-s * Real.log (G ω))) = fun ω => (fun x : ℝ => Real.exp (-s * Real.log x)) (G ω) := rfl
    rw [show (∫ ω, Real.exp (-s * Real.log (G ω)) ∂P) = ∫ ω, (fun x : ℝ => Real.exp (-s * Real.log x)) (G ω) ∂P from rfl,
      ← this, Real.Gamma_eq_integral (by linarith)]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => integrand_eq s x hx)

end U06W1
