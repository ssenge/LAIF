import Mathlib
import U11K_Main
/-! Integrals of a test with values in `[0,1]` against two probability measures differ by at
most the statistical distance `U11K.sd`. -/
open MeasureTheory

namespace U11M5

variable {Ω : Type} [MeasurableSpace Ω]

/-- For `ρ ≤ σ` finite and `f` measurable with values in `[0,1]`, the integral gap lies between
`0` and the mass gap. -/
lemma integral_gap_of_le {ρ σ : Measure Ω} [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (h : ρ ≤ σ)
    {f : Ω → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    0 ≤ ∫ x, f x ∂σ - ∫ x, f x ∂ρ ∧
      ∫ x, f x ∂σ - ∫ x, f x ∂ρ ≤ σ.real Set.univ - ρ.real Set.univ := by
  have : IsFiniteMeasure (σ - ρ) := isFiniteMeasure_of_le σ (Measure.sub_le (μ := σ) (ν := ρ))
  have hint : ∀ ν : Measure Ω, IsFiniteMeasure ν → Integrable f ν := fun ν _ =>
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)
  have hσ : σ = (σ - ρ) + ρ := (Measure.sub_add_cancel_of_le h).symm
  have hsplit : ∫ x, f x ∂σ = ∫ x, f x ∂(σ - ρ) + ∫ x, f x ∂ρ := by
    conv_lhs => rw [hσ]
    exact integral_add_measure (hint _ inferInstance) (hint _ inferInstance)
  have hm : (σ - ρ).real Set.univ = σ.real Set.univ - ρ.real Set.univ := by
    conv_rhs => rw [hσ]
    rw [Measure.real, Measure.real, Measure.real, Measure.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hnn : 0 ≤ ∫ x, f x ∂(σ - ρ) := integral_nonneg h0
  have hle : ∫ x, f x ∂(σ - ρ) ≤ (σ - ρ).real Set.univ := by
    have := integral_mono_of_nonneg (μ := σ - ρ) (f := f) (g := fun _ => (1 : ℝ))
      (Filter.Eventually.of_forall h0) (integrable_const _) (Filter.Eventually.of_forall h1)
    simpa [Measure.real] using this
  constructor <;> linarith

/-- (1) The acceptance gap of a `[0,1]`-valued test is at most the statistical distance. -/
theorem acc_abs_le_sd {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ U11K.sd μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hint : ∀ ξ : Measure Ω, IsFiniteMeasure ξ → Integrable f ξ := fun ξ _ =>
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)
  have hsplit : ∀ ξ : Measure Ω, IsFiniteMeasure ξ →
      ∫ x, f x ∂ξ = ∫ x, f x ∂(ξ.restrict s) + ∫ x, f x ∂(ξ.restrict sᶜ) := fun ξ hξ =>
    (integral_add_compl hs.measurableSet (hint ξ hξ)).symm
  obtain ⟨a0, a1⟩ := integral_gap_of_le hs.le_on hf h0 h1
  obtain ⟨b0, b1⟩ := integral_gap_of_le hs.ge_on_compl hf h0 h1
  have htv := hs.tvDist_eq
  have hμ : μ.real s + μ.real sᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hs.measurableSet]; simp
  have hν : ν.real s + ν.real sᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hs.measurableSet]; simp
  have e1 : (ν.restrict s).real Set.univ = ν.real s := by simp [Measure.real]
  have e2 : (μ.restrict s).real Set.univ = μ.real s := by simp [Measure.real]
  have e3 : (μ.restrict sᶜ).real Set.univ = μ.real sᶜ := by simp [Measure.real]
  have e4 : (ν.restrict sᶜ).real Set.univ = ν.real sᶜ := by simp [Measure.real]
  rw [e1, e2] at a1
  rw [e3, e4] at b1
  rw [hsplit μ inferInstance, hsplit ν inferInstance]
  unfold U11K.sd
  rw [htv, abs_le]
  constructor <;> linarith

end U11M5
