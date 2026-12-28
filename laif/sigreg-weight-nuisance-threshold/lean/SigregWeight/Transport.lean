import Mathlib

/-! # A law without atoms on a standard Borel space can be mapped to every law on a standard Borel space -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval

namespace SigregWeight

/-- The distribution function of a law on `ℝ` without atoms is continuous. -/
theorem cdf_continuous (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (h0 : ∀ x, ρ {x} = 0) : Continuous (cdf ρ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [(monotone_cdf ρ).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h1 := (cdf ρ).measure_singleton x
  rw [measure_cdf, h0] at h1
  have h2 := ENNReal.ofReal_eq_zero.1 h1.symm
  exact le_antisymm ((monotone_cdf ρ).leftLim_le le_rfl) (by linarith)

/-- A law on `ℝ` without atoms is mapped to the uniform law on `[0, 1]` by its distribution function. -/
theorem map_cdf (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (h0 : ∀ x, ρ {x} = 0) :
    ρ.map (fun x => (⟨cdf ρ x, cdf_nonneg ρ x, cdf_le_one ρ x⟩ : I)) = volume := by
  have hc := cdf_continuous ρ h0
  have hm : Measurable fun x => (⟨cdf ρ x, cdf_nonneg ρ x, cdf_le_one ρ x⟩ : I) := (hc.subtype_mk _).measurable
  have : IsProbabilityMeasure (ρ.map fun x => (⟨cdf ρ x, cdf_nonneg ρ x, cdf_le_one ρ x⟩ : I)) :=
    inferInstance
  have hr : ∀ c : ℝ, 0 < c → c < 1 → ∃ y, cdf ρ y = c := fun c c0 c1 =>
    mem_range_of_exists_le_of_exists_ge hc
      (((tendsto_cdf_atBot ρ).eventually_lt_const c0).exists.imp fun _ h => h.le)
      (((tendsto_cdf_atTop ρ).eventually_const_lt c1).exists.imp fun _ h => h.le)
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hm measurableSet_Iic, unitInterval.volume_Iic]
  have hs : (fun x => (⟨cdf ρ x, cdf_nonneg ρ x, cdf_le_one ρ x⟩ : I)) ⁻¹' Iic a = {x | cdf ρ x ≤ a} := rfl
  rw [hs, ← ofReal_measureReal]
  congr 1
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    have h1 : ρ.real {x | cdf ρ x ≤ a} ≤ 1 := measureReal_le_one
    have ha0 : (0 : ℝ) ≤ a := a.2.1
    obtain ⟨y, hy⟩ := hr ((a + ρ.real {x | cdf ρ x ≤ a}) / 2) (by linarith) (by linarith)
    have h2 : ρ.real {x | cdf ρ x ≤ a} ≤ ρ.real (Iic y) := by
      refine measureReal_mono (fun x hx => ?_)
      by_contra hxy
      have h3 := monotone_cdf ρ (not_le.1 hxy).le
      have h4 : cdf ρ x ≤ a := hx
      linarith
    rw [← cdf_eq_real, hy] at h2
    linarith
  · rcases a.2.1.eq_or_lt with ha | ha
    · rw [← ha]; exact measureReal_nonneg
    · rcases a.2.2.eq_or_lt with hb | hb
      · have : {x | cdf ρ x ≤ (a : ℝ)} = univ := by
          ext x; simpa [hb] using cdf_le_one ρ x
        rw [this, probReal_univ, hb]
      · obtain ⟨y, hy⟩ := hr a ha hb
        have : ρ.real (Iic y) ≤ ρ.real {x | cdf ρ x ≤ a} :=
          measureReal_mono fun x hx => (monotone_cdf ρ hx).trans hy.le
        rwa [← cdf_eq_real, hy] at this

/-- Every law on a standard Borel space is the image of a given law without atoms. -/
theorem exists_map_eq {S Y : Type*} [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (ρ : Measure S) [IsProbabilityMeasure ρ] [NullSingletonClass ρ]
    (μ : Measure Y) [IsProbabilityMeasure μ] : ∃ φ : S → Y, Measurable φ ∧ ρ.map φ = μ := by
  have he := measurableEmbedding_embeddingReal S
  have : IsProbabilityMeasure (ρ.map (embeddingReal S)) := inferInstance
  have h0 : ∀ x, (ρ.map (embeddingReal S)) {x} = 0 := fun x => by
    rw [he.map_apply]
    exact (subsingleton_singleton.preimage he.injective).measure_zero ρ
  obtain ⟨f, hf, hfμ⟩ := μ.exists_measurable_map_eq
  have hg : Measurable fun x => (⟨cdf (ρ.map (embeddingReal S)) x, cdf_nonneg _ x, cdf_le_one _ x⟩ : I) :=
    ((cdf_continuous _ h0).subtype_mk _).measurable
  refine ⟨_, hf.comp (hg.comp he.measurable), ?_⟩
  rw [← Measure.map_map hf (hg.comp he.measurable), ← Measure.map_map hg he.measurable, map_cdf _ h0, hfμ]

end SigregWeight
