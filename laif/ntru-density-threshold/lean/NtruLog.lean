import Mathlib
import NtruMoments
namespace NtruThreshold
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

lemma log_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Γ : Ω → ℝ) (hm : Measurable Γ) (hlaw : P.map Γ = gammaMeasure 2 1)
    (h1 : (∫ x in Ioi (0:ℝ), Real.log x * (x * Real.exp (-x))) = 1 - Real.eulerMascheroniConstant)
    (h2 : (∫ x in Ioi (0:ℝ), (Real.log x - (1 - Real.eulerMascheroniConstant)) ^ 2 * (x * Real.exp (-x)))
      = Real.pi ^ 2 / 6 - 1) :
    MemLp (fun ω => Real.log (Γ ω)) 2 P ∧ ∫ ω, Real.log (Γ ω) ∂P = 1 - Real.eulerMascheroniConstant ∧
      variance (fun ω => Real.log (Γ ω)) P = Real.pi ^ 2 / 6 - 1 := by
  set μ := 1 - Real.eulerMascheroniConstant with hμ
  have hlogm : Measurable (fun ω => Real.log (Γ ω)) := Real.measurable_log.comp hm
  have hmean : ∫ ω, Real.log (Γ ω) ∂P = μ := by
    have := integral_map (μ := P) (φ := Γ) (f := Real.log) hm.aemeasurable
      (by rw [hlaw]; exact Real.measurable_log.aestronglyMeasurable)
    rw [hlaw, gamma2_integral] at this
    rw [← this, h1]
  have hγ : Real.eulerMascheroniConstant < 1 := by
    have := Real.eulerMascheroniConstant_lt_two_thirds; linarith
  have hμ0 : μ ≠ 0 := by simp only [hμ]; linarith
  have hπ : (0:ℝ) < Real.pi ^ 2 / 6 - 1 := by
    have := Real.pi_gt_three; nlinarith
  have hint : IntegrableOn (fun x => (Real.log x - μ) ^ 2 * (x * Real.exp (-x))) (Ioi (0:ℝ)) :=
    Integrable.of_integral_ne_zero (by rw [h2]; exact hπ.ne')
  have hintg : Integrable (fun x => (Real.log x - μ) ^ 2) (gammaMeasure 2 1) :=
    (gamma2_integrable _ (by fun_prop)).2 hint
  have hintP : Integrable (fun ω => (Real.log (Γ ω) - μ) ^ 2) P := by
    rw [← hlaw] at hintg
    exact (integrable_map_measure (by fun_prop) hm.aemeasurable).1 hintg
  have hL2c : MemLp (fun ω => Real.log (Γ ω) - μ) 2 P := by
    rw [memLp_two_iff_integrable_sq (by exact (hlogm.sub_const μ).aestronglyMeasurable)]
    exact hintP
  have hL2 : MemLp (fun ω => Real.log (Γ ω)) 2 P := by
    have := hL2c.add (memLp_const (μ := P) μ)
    have e : ((fun ω => Real.log (Γ ω) - μ) + fun _ => μ) = fun ω => Real.log (Γ ω) := by
      funext ω; simp
    rwa [e] at this
  refine ⟨hL2, hmean, ?_⟩
  rw [variance_eq_integral hlogm.aemeasurable]
  have e : (fun ω => (Real.log (Γ ω) - P[fun ω => Real.log (Γ ω)]) ^ 2) = fun ω => (Real.log (Γ ω) - μ) ^ 2 := by
    funext ω; rw [hmean]
  rw [e]
  have := integral_map (μ := P) (φ := Γ) (f := fun x => (Real.log x - μ) ^ 2) hm.aemeasurable
    (by rw [hlaw]; exact (by fun_prop : Measurable fun x : ℝ => (Real.log x - μ) ^ 2).aestronglyMeasurable)
  rw [hlaw, gamma2_integral, h2] at this
  exact this.symm

end NtruThreshold
