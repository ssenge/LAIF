import SigregWeight.Defs

/-! # The uniform law on the unit sphere satisfies `E (θ·y)² = |y|²/d` -/

open MeasureTheory Finset
open scoped Pointwise

namespace SigregWeight

/-- A rotation-invariant law on the unit sphere has `E (θ·y)² = |y|²/d`. -/
theorem isDirectionLaw_of_invariant {d : ℕ} (hd : 0 < d) (ϑ : Measure (E d)) [IsProbabilityMeasure ϑ]
    (h1 : ∀ᵐ θ ∂ϑ, ‖θ‖ = 1) (hinv : ∀ f : E d ≃ₗᵢ[ℝ] E d, ϑ.map f = ϑ) : IsDirectionLaw ϑ := by
  refine ⟨inferInstance, fun y => ?_⟩
  have hcont : ∀ v : E d, Continuous fun θ : E d => (inner ℝ θ v) ^ 2 := fun v => by fun_prop
  have hint : ∀ v : E d, Integrable (fun θ : E d => (inner ℝ θ v) ^ 2) ϑ := fun v => by
    refine Integrable.of_bound (hcont v).aestronglyMeasurable (‖v‖ ^ 2) ?_
    filter_upwards [h1] with θ hθ
    have := abs_real_inner_le_norm θ v
    rw [hθ, one_mul] at this
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have heq : ∀ v v' : E d, ‖v‖ = ‖v'‖ → ∫ θ, (inner ℝ θ v') ^ 2 ∂ϑ = ∫ θ, (inner ℝ θ v) ^ 2 ∂ϑ := by
    intro v v' hv
    obtain ⟨f, hf⟩ : ∃ f : E d ≃ₗᵢ[ℝ] E d, f v = v' := ⟨_, Submodule.reflection_sub hv⟩
    conv_lhs => rw [← hinv f]
    rw [integral_map f.continuous.measurable.aemeasurable (hcont v').aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [← hf, LinearIsometryEquiv.inner_map_map]
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hsum : ∑ i, ∫ θ, (inner ℝ θ (‖y‖ • b i)) ^ 2 ∂ϑ = ‖y‖ ^ 2 := by
    rw [← integral_finsetSum _ fun i _ => hint _]
    have : (fun θ : E d => ∑ i, (inner ℝ θ (‖y‖ • b i)) ^ 2) =ᵐ[ϑ] fun _ => ‖y‖ ^ 2 := by
      filter_upwards [h1] with θ hθ
      have hb : ∑ i, (inner ℝ θ (b i)) ^ 2 = 1 :=
        (sum_congr rfl fun i _ => by rw [real_inner_comm]).trans
          ((b.sum_sq_inner_right θ).trans (by rw [hθ, one_pow]))
      simp_rw [inner_smul_right, mul_pow]
      rw [← mul_sum, hb, mul_one]
    rw [integral_congr_ae this]; simp
  have hall : ∀ i, ∫ θ, (inner ℝ θ (‖y‖ • b i)) ^ 2 ∂ϑ = ∫ θ, (inner ℝ θ y) ^ 2 ∂ϑ := fun i =>
    heq _ _ (by rw [norm_smul, b.norm_eq_one, mul_one, norm_norm])
  simp_rw [hall] at hsum
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have : (d : ℝ) ≠ 0 := by positivity
  rw [← hsum]; field_simp

/-- The uniform law on the unit sphere of `ℝᵈ`: the normalized surface measure. -/
noncomputable def sphereLaw (d : ℕ) : Measure (E d) :=
  (((volume : Measure (E d)).toSphere Set.univ)⁻¹ • (volume : Measure (E d)).toSphere).map Subtype.val

theorem sphereLaw_apply {d : ℕ} {s : Set (E d)} (hs : MeasurableSet s) :
    sphereLaw d s = ((volume : Measure (E d)).toSphere Set.univ)⁻¹ *
      (Module.finrank ℝ (E d) * volume (Set.Ioo (0 : ℝ) 1 • (Metric.sphere (0 : E d) 1 ∩ s))) := by
  rw [sphereLaw, Measure.map_apply measurable_subtype_coe hs, Measure.smul_apply, smul_eq_mul,
    Measure.toSphere_apply' _ (measurable_subtype_coe hs), Subtype.image_preimage_coe]

theorem sphereLaw_prob {d : ℕ} (hd : 0 < d) : IsProbabilityMeasure (sphereLaw d) := by
  have h0 : (volume : Measure (E d)).toSphere Set.univ ≠ 0 := by
    rw [Ne, Measure.measure_univ_eq_zero, Measure.toSphere_eq_zero_iff_finrank]
    simpa using hd.ne'
  have : IsProbabilityMeasure (((volume : Measure (E d)).toSphere Set.univ)⁻¹ • (volume : Measure (E d)).toSphere) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)⟩
  unfold sphereLaw
  infer_instance

theorem sphereLaw_norm (d : ℕ) : ∀ᵐ θ ∂(sphereLaw d), ‖θ‖ = 1 := by
  rw [sphereLaw, ae_map_iff measurable_subtype_coe.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
  exact ae_of_all _ fun θ => by simpa using θ.2

theorem sphereLaw_map {d : ℕ} (f : E d ≃ₗᵢ[ℝ] E d) : (sphereLaw d).map f = sphereLaw d := by
  ext s hs
  have hf : Measurable f := f.continuous.measurable
  rw [Measure.map_apply hf hs, sphereLaw_apply (hf hs), sphereLaw_apply hs]
  have hset : Set.Ioo (0 : ℝ) 1 • (Metric.sphere (0 : E d) 1 ∩ f ⁻¹' s)
      = f ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Metric.sphere (0 : E d) 1 ∩ s)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_smul]
    constructor
    · rintro ⟨r, hr, y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨r, hr, f y, ⟨by simpa using hy1, hy2⟩, by simp⟩
    · rintro ⟨r, hr, y, ⟨hy1, hy2⟩, hxy⟩
      refine ⟨r, hr, f.symm y, ⟨by simpa using hy1, by simpa using hy2⟩, ?_⟩
      apply f.injective
      simpa using hxy
  rw [hset, f.measurePreserving.measure_preimage_emb f.toHomeomorph.measurableEmbedding]

/-- The uniform law on the unit sphere is a direction law. -/
theorem sphereLaw_isDirectionLaw {d : ℕ} (hd : 0 < d) : IsDirectionLaw (sphereLaw d) :=
  have := sphereLaw_prob hd
  isDirectionLaw_of_invariant hd _ (sphereLaw_norm d) sphereLaw_map

end SigregWeight
