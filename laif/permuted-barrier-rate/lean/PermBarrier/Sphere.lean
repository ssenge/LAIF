import PermBarrier.Defs

/-!
# Invariance of the uniform sphere law under isometries
-/

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace
open Submodule

namespace PermBarrier

variable {d : ℕ}

/-- The restriction of a linear isometry to the unit sphere. -/
def sph (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  fun x => ⟨e x, by simp⟩

lemma sph_continuous (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Continuous (sph e) := by
  unfold sph; fun_prop

lemma sphereLaw_isProbability' (hd : 1 ≤ d) : IsProbabilityMeasure (sphereLaw d) := by
  have hne : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have h0 : ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ) ≠ 0 := by
    have := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere_ne_zero
    intro h
    exact this (Measure.measure_univ_eq_zero.mp h)
  have h1 : ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ) ≠ ⊤ :=
    measure_ne_top _ _
  refine ⟨?_⟩
  simp only [sphereLaw, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 h1


lemma toSphere_preimage (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hs : MeasurableSet s) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere (sph e ⁻¹' s)
      = (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere s := by
  have hm : MeasurableSet (sph e ⁻¹' s) := (sph_continuous e).measurable hs
  rw [Measure.toSphere_apply' _ hm, Measure.toSphere_apply' _ hs]
  congr 1
  have himg : (Set.Ioo (0:ℝ) 1) • (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      EuclideanSpace ℝ (Fin d)) '' (sph e ⁻¹' s)) =
      e.symm '' ((Set.Ioo (0:ℝ) 1) • (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      EuclideanSpace ℝ (Fin d)) '' s)) := by
    ext y
    constructor
    · rintro ⟨c, hc, w, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨c • e z.1, ⟨c, hc, e z.1, ⟨sph e z, hz, rfl⟩, rfl⟩, by simp⟩
    · rintro ⟨w, ⟨c, hc, v, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      refine ⟨c, hc, e.symm z.1, ⟨⟨e.symm z.1, by simp⟩, ?_, rfl⟩, by simp⟩
      show sph e ⟨e.symm z.1, _⟩ ∈ s
      have : sph e ⟨e.symm z.1, by simp⟩ = z := Subtype.ext (by simp [sph])
      rw [this]; exact hz
  rw [himg]
  have hpre : ∀ T : Set (EuclideanSpace ℝ (Fin d)), e.symm '' T = e ⁻¹' T := by
    intro T; ext y; simp [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩; simpa using hz
    · intro h; exact ⟨e y, h, by simp⟩
  rw [hpre]
  exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _


lemma sph_measurePreserving (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (sph e) (sphereLaw d) (sphereLaw d) := by
  refine ⟨(sph_continuous e).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sph_continuous e).measurable hs]
  simp only [sphereLaw, Measure.smul_apply]
  rw [toSphere_preimage e hs]

lemma sph_injective (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Function.Injective (sph e) := by
  intro x y h
  apply Subtype.ext
  have := congrArg Subtype.val h
  simpa [sph] using this

lemma sph_measurableEmbedding (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurableEmbedding (sph e) :=
  ((sph_continuous e).isClosedEmbedding (sph_injective e)).measurableEmbedding

/-- Integrals over the sphere are invariant under linear isometries. -/
lemma integral_sph (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) :
    ∫ x, f (sph e x) ∂(sphereLaw d) = ∫ x, f x ∂(sphereLaw d) :=
  (sph_measurePreserving e).integral_comp (sph_measurableEmbedding e) f


instance instProb [NeZero d] : IsProbabilityMeasure (sphereLaw d) :=
  sphereLaw_isProbability' (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))

/-- Every continuous function on the sphere is integrable. -/
lemma integrable_of_continuous [NeZero d] {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hf : Continuous f) : Integrable f (sphereLaw d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The coordinate of a point of the sphere. -/
def co (j : Fin d) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ := (x : EuclideanSpace ℝ (Fin d)) j

lemma co_continuous (j : Fin d) : Continuous (co j) := by
  unfold co; fun_prop

lemma sum_sq_co (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ∑ j, (co j x) ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin d))
  have h1 : ‖(x : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  rw [h1] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  unfold co; linarith

lemma co_sq_le (j : Fin d) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : (co j x) ^ 2 ≤ 1 := by
  rw [← sum_sq_co x]
  exact Finset.single_le_sum (f := fun j => (co j x) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)

/-- Integral of a function of the inner product with a unit vector. -/
lemma integral_proj (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) (j : Fin d) (f : ℝ → ℝ) :
    ∫ x, f (inner ℝ u (x : EuclideanSpace ℝ (Fin d))) ∂(sphereLaw d) = ∫ x, f (co j x) ∂(sphereLaw d) := by
  set ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1 with hej
  have hn : ‖u‖ = ‖ej‖ := by simp [hej, hu]
  set R := Submodule.reflection (ℝ ∙ (u - ej))ᗮ with hR
  have hRu : R u = ej := Submodule.reflection_sub hn
  have key : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      inner ℝ u (x : EuclideanSpace ℝ (Fin d)) = co j (sph R x) := by
    intro x
    have : inner ℝ u (x : EuclideanSpace ℝ (Fin d)) = inner ℝ (R u) (R (x : EuclideanSpace ℝ (Fin d))) :=
      (R.inner_map_map u x).symm
    rw [this, hRu]
    simp [co, sph, hej, EuclideanSpace.inner_single_left]
  simp_rw [key]
  exact integral_sph R (fun y => f (co j y))

/-- The integral of a function of the `j`-th coordinate does not depend on `j`. -/
lemma integral_co_comm (i j : Fin d) (f : ℝ → ℝ) :
    ∫ x, f (co i x) ∂(sphereLaw d) = ∫ x, f (co j x) ∂(sphereLaw d) := by
  have := integral_proj (EuclideanSpace.single i (1:ℝ)) (by simp) j f
  rw [← this]
  congr 1; ext x; simp [co, EuclideanSpace.inner_single_left]

/-- Flipping the sign of coordinate `b` preserves the sphere law. -/
lemma integral_flip {a b : Fin d} (hab : a ≠ b) (F : ℝ → ℝ → ℝ) :
    ∫ x, F (co a x) (co b x) ∂(sphereLaw d) = ∫ x, F (co a x) (- co b x) ∂(sphereLaw d) := by
  set eb : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single b 1 with heb
  set R := Submodule.reflection (ℝ ∙ eb)ᗮ with hR
  have hRb : R eb = -eb := Submodule.reflection_orthogonalComplement_singleton_eq_neg eb
  have hRc : ∀ c : Fin d, c ≠ b → R (EuclideanSpace.single c (1:ℝ)) = EuclideanSpace.single c 1 := by
    intro c hc
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [heb, EuclideanSpace.inner_single_left, hc.symm]
  have hco : ∀ (c : Fin d) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      co c (sph R x) = inner ℝ (R (EuclideanSpace.single c (1:ℝ))) (x : EuclideanSpace ℝ (Fin d)) := by
    intro c x
    have : inner ℝ (EuclideanSpace.single c (1:ℝ)) (R (x : EuclideanSpace ℝ (Fin d)))
        = inner ℝ (R (EuclideanSpace.single c (1:ℝ))) (x : EuclideanSpace ℝ (Fin d)) := by
      have h := R.inner_map_map (EuclideanSpace.single c (1:ℝ)) (R (x : EuclideanSpace ℝ (Fin d)))
      rw [Submodule.reflection_reflection] at h
      exact h.symm
    rw [← this]
    simp [co, sph, EuclideanSpace.inner_single_left]
  have ha : ∀ x, co a (sph R x) = co a x := by
    intro x; rw [hco, hRc a hab]; simp [co, EuclideanSpace.inner_single_left]
  have hb : ∀ x, co b (sph R x) = - co b x := by
    intro x; rw [hco, ← heb, hRb]; simp [co, heb, EuclideanSpace.inner_single_left]
  have := integral_sph R (fun y => F (co a y) (co b y))
  simp only [ha, hb] at this
  exact this.symm

end PermBarrier
