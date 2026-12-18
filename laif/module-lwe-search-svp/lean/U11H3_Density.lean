import U11H3_Prod
import U11H3_Elem

/-!
# Densities within a bounded ratio and acceptance probabilities

Two probability laws on a sample space have densities `f` and `f0` with respect to a common
measure, each bounded by `R` times the other. Then the acceptance probability of any test of
`m` independent samples changes by a factor at most `R^m`, and the logarithms of the two
acceptance probabilities differ by at most `m ln R`. For `R = (1+ε')/(1-ε')` and `ε' ≤ 1/3`
this is at most `3 m ε'`.
-/

open MeasureTheory ProbabilityTheory ENNReal

namespace U11H3

variable {S : Type*} [MeasurableSpace S]

/-- Dividing a density by a larger-or-equal reference density gives a bounded ratio. -/
theorem withDensity_ratio (ν : Measure S) {f f0 : S → ℝ≥0∞} (hf : Measurable f)
    (hf0 : Measurable f0) {R : ℝ≥0∞} (h1 : ∀ s, f s ≤ R * f0 s)
    (hfin : ∀ᵐ s ∂ν, f0 s < ⊤) :
    (ν.withDensity f0).withDensity (fun s => f s * (f0 s)⁻¹) = ν.withDensity f := by
  rw [show (fun s => f s * (f0 s)⁻¹) = f * f0⁻¹ from rfl, ← withDensity_mul _ hf0 (hf.mul hf0.inv)]
  refine withDensity_congr_ae ?_
  filter_upwards [hfin] with s hs
  show f0 s * (f s * (f0 s)⁻¹) = f s
  by_cases h0 : f0 s = 0
  · have : f s = 0 := by
      have := h1 s
      rw [h0, mul_zero] at this
      exact le_antisymm this zero_le
    rw [h0, this]; simp
  · rw [mul_comm (f s), ← mul_assoc, ENNReal.mul_inv_cancel h0 hs.ne, one_mul]

/-- The acceptance bound for tests of `m` independent samples, both directions. -/
theorem accept_compare {m : ℕ} (ν : Measure S) {f f0 : S → ℝ≥0∞} (hf : Measurable f)
    (hf0 : Measurable f0) [IsProbabilityMeasure (ν.withDensity f)]
    [IsProbabilityMeasure (ν.withDensity f0)] {R : ℝ≥0∞} (hR : R ≠ ⊤)
    (h1 : ∀ s, f s ≤ R * f0 s) (h2 : ∀ s, f0 s ≤ R * f s)
    (φ : (Fin m → S) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂(Measure.pi fun _ : Fin m => ν.withDensity f) ≤
        R ^ m * ∫⁻ x, φ x ∂(Measure.pi fun _ : Fin m => ν.withDensity f0) ∧
    ∫⁻ x, φ x ∂(Measure.pi fun _ : Fin m => ν.withDensity f0) ≤
        R ^ m * ∫⁻ x, φ x ∂(Measure.pi fun _ : Fin m => ν.withDensity f) := by
  have hfin : ∀ (g : S → ℝ≥0∞), Measurable g → IsProbabilityMeasure (ν.withDensity g) →
      ∀ᵐ s ∂ν, g s < ⊤ := by
    intro g hg hp
    have : ∫⁻ s, g s ∂ν < ⊤ := by
      have h := withDensity_apply g (MeasurableSet.univ : MeasurableSet (Set.univ : Set S)) (μ := ν)
      rw [Measure.restrict_univ, measure_univ] at h
      rw [← h]; exact ENNReal.one_lt_top
    exact ae_lt_top hg this.ne
  constructor
  · have e := withDensity_ratio ν hf hf0 h1 (hfin f0 hf0 inferInstance)
    have hb : ∀ s, f s * (f0 s)⁻¹ ≤ R := fun s => ENNReal.div_le_of_le_mul (h1 s)
    have : IsFiniteMeasure ((ν.withDensity f0).withDensity (fun s => f s * (f0 s)⁻¹)) := by
      rw [e]; infer_instance
    have := lintegral_pi_le (m := m) (ν.withDensity f0) (h := fun s => f s * (f0 s)⁻¹)
      (hf.mul hf0.inv) hR hb φ hφ
    simpa [e] using this
  · have e := withDensity_ratio ν hf0 hf h2 (hfin f hf inferInstance)
    have hb : ∀ s, f0 s * (f s)⁻¹ ≤ R := fun s => ENNReal.div_le_of_le_mul (h2 s)
    have : IsFiniteMeasure ((ν.withDensity f).withDensity (fun s => f0 s * (f s)⁻¹)) := by
      rw [e]; infer_instance
    have := lintegral_pi_le (m := m) (ν.withDensity f) (h := fun s => f0 s * (f s)⁻¹)
      (hf0.mul hf.inv) hR hb φ hφ
    simpa [e] using this

/-- Acceptance probability of a (randomized) test `φ ∈ [0,1]` on `m` independent samples of `P`. -/
noncomputable def accProb {m : ℕ} (P : Measure S) (φ : (Fin m → S) → ℝ) : ℝ :=
  ∫ x, φ x ∂(Measure.pi fun _ : Fin m => P)

theorem ofReal_accProb {m : ℕ} (P : Measure S) [IsProbabilityMeasure P]
    {φ : (Fin m → S) → ℝ} (hφ : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    ENNReal.ofReal (accProb P φ) = ∫⁻ x, ENNReal.ofReal (φ x) ∂(Measure.pi fun _ : Fin m => P) := by
  unfold accProb
  refine ofReal_integral_eq_lintegral_ofReal ?_ (Filter.Eventually.of_forall h0)
  refine Integrable.of_bound hφ.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x

theorem accProb_nonneg {m : ℕ} (P : Measure S) {φ : (Fin m → S) → ℝ} (h0 : ∀ x, 0 ≤ φ x) :
    0 ≤ accProb P φ := integral_nonneg h0

/-- Real form of the comparison, with `r ≥ 1` the density ratio bound. -/
theorem accProb_compare {m : ℕ} (ν : Measure S) {f f0 : S → ℝ≥0∞} (hf : Measurable f)
    (hf0 : Measurable f0) [IsProbabilityMeasure (ν.withDensity f)]
    [IsProbabilityMeasure (ν.withDensity f0)] {r : ℝ} (hr : 1 ≤ r)
    (h1 : ∀ s, f s ≤ ENNReal.ofReal r * f0 s) (h2 : ∀ s, f0 s ≤ ENNReal.ofReal r * f s)
    {φ : (Fin m → S) → ℝ} (hφ : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (hle : ∀ x, φ x ≤ 1) :
    accProb (ν.withDensity f) φ ≤ r ^ m * accProb (ν.withDensity f0) φ ∧
    accProb (ν.withDensity f0) φ ≤ r ^ m * accProb (ν.withDensity f) φ := by
  have hm : Measurable fun x => ENNReal.ofReal (φ x) := ENNReal.measurable_ofReal.comp hφ
  obtain ⟨a, b⟩ := accept_compare (m := m) ν hf hf0 ENNReal.ofReal_ne_top h1 h2 _ hm
  have e1 := ofReal_accProb (ν.withDensity f) hφ h0 hle
  have e0 := ofReal_accProb (ν.withDensity f0) hφ h0 hle
  have hr0 : 0 ≤ r := by linarith
  have p1 := accProb_nonneg (ν.withDensity f) h0
  have p0 := accProb_nonneg (ν.withDensity f0) h0
  constructor
  · have : ENNReal.ofReal (accProb (ν.withDensity f) φ) ≤
        ENNReal.ofReal (r ^ m * accProb (ν.withDensity f0) φ) := by
      rw [e1, ENNReal.ofReal_mul (pow_nonneg hr0 _), e0]
      simpa [ENNReal.ofReal_pow hr0] using a
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  · have : ENNReal.ofReal (accProb (ν.withDensity f0) φ) ≤
        ENNReal.ofReal (r ^ m * accProb (ν.withDensity f) φ) := by
      rw [e0, ENNReal.ofReal_mul (pow_nonneg hr0 _), e1]
      simpa [ENNReal.ofReal_pow hr0] using b
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this

/-- Logarithms of two nonnegative numbers that are within the factor `r^m` of each other. -/
theorem abs_log_sub_le {m : ℕ} {F F0 r : ℝ} (hr : 1 ≤ r) (hF : 0 ≤ F) (hF0 : 0 ≤ F0)
    (h1 : F ≤ r ^ m * F0) (h2 : F0 ≤ r ^ m * F) :
    |Real.log F - Real.log F0| ≤ m * Real.log r := by
  have hr0 : 0 < r := by linarith
  have hlr : 0 ≤ Real.log r := Real.log_nonneg hr
  have hrm : 0 < r ^ m := pow_pos hr0 m
  rcases hF0.eq_or_lt with h | h
  · have : F = 0 := le_antisymm (by rw [← h] at h1; simpa using h1) hF
    subst this; rw [← h]; simp; positivity
  · have hFp : 0 < F := by
      have : F0 ≤ r ^ m * F := h2
      by_contra hc
      have : F = 0 := le_antisymm (not_lt.1 hc) hF
      rw [this] at h2; linarith
    have a : Real.log F ≤ m * Real.log r + Real.log F0 := by
      calc Real.log F ≤ Real.log (r ^ m * F0) := Real.log_le_log hFp h1
        _ = m * Real.log r + Real.log F0 := by
          rw [Real.log_mul hrm.ne' h.ne', Real.log_pow]
    have b : Real.log F0 ≤ m * Real.log r + Real.log F := by
      calc Real.log F0 ≤ Real.log (r ^ m * F) := Real.log_le_log h h2
        _ = m * Real.log r + Real.log F := by
          rw [Real.log_mul hrm.ne' hFp.ne', Real.log_pow]
    rw [abs_le]; constructor <;> linarith

end U11H3
