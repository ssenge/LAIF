import U11H3_Meas
import U11H3_Density
import U11H3_Norm

/-!
# Proposition 20.9(c) for slot parameter triples

The experiment draws a pair `s` of the sample space with the law `expLaw`, the density
`K * expDens`; the pure noise law with slot rates `ς_j` is `noiseLaw`, the density
`K0 * noiseDens`. Both are probability laws. Under `Fact23a` and `LinearImages`, for `X`
`s`-smooth at level `ε' ≤ 1/3` with `s ≤ σ / c̄` and `‖J‖ ≤ c̄`, the two densities are within
the factor `(1+ε')/(1-ε')` of each other at every point, for `m` independent samples the
acceptance probabilities `F` and `F0` of any test differ by the factor
`((1+ε')/(1-ε'))^m`, and `|ln F - ln F0| ≤ m ln((1+ε')/(1-ε')) ≤ 3 m ε'`.
-/

open MeasureTheory ProbabilityTheory ENNReal Real

namespace U11H3

variable {n N : ℕ} {S : Type*} [MeasurableSpace S]

/-- The law of a pair of the experiment, with normalizing constant `K`. -/
noncomputable def expLaw (ν : Measure S) (K : ℝ≥0∞) (D : SlotData n N) (σ : ℝ)
    (χ : Fin N → ℝ) (b : Fin n → Vn n) (pa : S → Vn n) (bt : S → Rn N) : Measure S :=
  ν.withDensity (fun s => K * expDens D σ χ b (pa s) (bt s))

/-- The law of a pair with secret `0` and slot noise rates `ς_j`, with constant `K0`. -/
noncomputable def noiseLaw (ν : Measure S) (K0 : ℝ≥0∞) (D : SlotData n N)
    (χ : Fin N → ℝ) (bt : S → Rn N) : Measure S :=
  ν.withDensity (fun s => K0 * noiseDens D χ (bt s))

theorem ratio_pos {ε' : ℝ} (h0 : 0 ≤ ε') (h1 : ε' < 1) : 1 ≤ (1 + ε') / (1 - ε') := by
  rw [le_div_iff₀ (by linarith)]; linarith

/-- Abstract form: two unnormalized densities within the factors `c1`, `c2` of each other give
the bounds for tests of `m` independent samples. -/
theorem compare_from_bounds (ν : Measure S) {q q0 : S → ℝ≥0∞} (hq : Measurable q)
    (hq0 : Measurable q0) {c1 c2 : ℝ} (hc1 : 0 < c1) (hc12 : c1 ≤ c2)
    (h1 : ∀ s, ENNReal.ofReal c1 * q0 s ≤ q s) (h2 : ∀ s, q s ≤ ENNReal.ofReal c2 * q0 s)
    {K K0 : ℝ≥0∞} (hK : ∫⁻ s, K * q s ∂ν = 1) (hK0 : ∫⁻ s, K0 * q0 s ∂ν = 1)
    (hr1 : 1 ≤ c2 / c1) {m : ℕ} {φ : (Fin m → S) → ℝ} (hφ : Measurable φ)
    (h0 : ∀ x, 0 ≤ φ x) (hle : ∀ x, φ x ≤ 1) :
    (∀ s, K * q s ≤ ENNReal.ofReal (c2 / c1) * (K0 * q0 s) ∧
      K0 * q0 s ≤ ENNReal.ofReal (c2 / c1) * (K * q s)) ∧
    (accProb (ν.withDensity fun s => K * q s) φ ≤
        (c2 / c1) ^ m * accProb (ν.withDensity fun s => K0 * q0 s) φ ∧
      accProb (ν.withDensity fun s => K0 * q0 s) φ ≤
        (c2 / c1) ^ m * accProb (ν.withDensity fun s => K * q s) φ) ∧
    |Real.log (accProb (ν.withDensity fun s => K * q s) φ) -
        Real.log (accProb (ν.withDensity fun s => K0 * q0 s) φ)| ≤
      m * Real.log (c2 / c1) := by
  have hnr := fun s => normalized_ratio ν hq hq0 hc1 hc12 h1 h2 hK hK0 s
  have hP : IsProbabilityMeasure (ν.withDensity fun s => K * q s) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hK⟩
  have hP0 : IsProbabilityMeasure (ν.withDensity fun s => K0 * q0 s) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hK0⟩
  have hcomp := accProb_compare (m := m) ν (f := fun s => K * q s) (f0 := fun s => K0 * q0 s)
    (hq.const_mul K) (hq0.const_mul K0) hr1 (fun s => (hnr s).1) (fun s => (hnr s).2)
    hφ h0 hle
  have a0 := accProb_nonneg (ν.withDensity fun s => K * q s) h0
  have a1 := accProb_nonneg (ν.withDensity fun s => K0 * q0 s) h0
  exact ⟨hnr, hcomp, abs_log_sub_le hr1 a0 a1 hcomp.1 hcomp.2⟩

/-- **Proposition 20.9(c), slot version.** -/
theorem prop209c_slot (hF : Fact23a) (hLI : LinearImages) (D : SlotData n N) {σ : ℝ}
    (hσ : 0 < σ) {χ : Fin N → ℝ} (hχ : ∀ j, 0 < χ j) {b : Fin n → Vn n}
    (hb : LinearIndependent ℝ b) {cb : ℝ} (hc : 0 < cb)
    (hJ : ∀ p : Vn n, ‖D.J p‖ ≤ cb * ‖p‖) {ε' s : ℝ} (hε : 0 ≤ ε') (hε3 : ε' ≤ 1 / 3)
    (hs : 0 < s) (hsm : Smooth ε' b s) (hsσ : s ≤ σ / cb)
    (ν : Measure S) {pa : S → Vn n} {bt : S → Rn N} (hpa : Measurable pa) (hbt : Measurable bt)
    {K K0 : ℝ≥0∞} (hP : IsProbabilityMeasure (expLaw ν K D σ χ b pa bt))
    (hP0 : IsProbabilityMeasure (noiseLaw ν K0 D χ bt)) {m : ℕ}
    {φ : (Fin m → S) → ℝ} (hφ : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    (∀ s, K * expDens D σ χ b (pa s) (bt s) ≤
        ENNReal.ofReal ((1 + ε') / (1 - ε')) * (K0 * noiseDens D χ (bt s)) ∧
      K0 * noiseDens D χ (bt s) ≤
        ENNReal.ofReal ((1 + ε') / (1 - ε')) * (K * expDens D σ χ b (pa s) (bt s))) ∧
    (accProb (expLaw ν K D σ χ b pa bt) φ ≤
        ((1 + ε') / (1 - ε')) ^ m * accProb (noiseLaw ν K0 D χ bt) φ ∧
      accProb (noiseLaw ν K0 D χ bt) φ ≤
        ((1 + ε') / (1 - ε')) ^ m * accProb (expLaw ν K D σ χ b pa bt) φ) ∧
    |Real.log (accProb (expLaw ν K D σ χ b pa bt) φ) -
        Real.log (accProb (noiseLaw ν K0 D χ bt) φ)| ≤
      m * Real.log ((1 + ε') / (1 - ε')) ∧
    |Real.log (accProb (expLaw ν K D σ χ b pa bt) φ) -
        Real.log (accProb (noiseLaw ν K0 D χ bt) φ)| ≤ 3 * m * ε' := by
  have hε1 : ε' < 1 := by linarith
  have hdf := detFactor_pos D hσ hb
  have hqm : Measurable fun s => expDens D σ χ b (pa s) (bt s) :=
    measurable_expDens_comp D σ χ b hpa hbt
  have hq0m : Measurable fun s => noiseDens D χ (bt s) := measurable_noiseDens_comp D χ hbt
  have hKq : ∫⁻ s, K * expDens D σ χ b (pa s) (bt s) ∂ν = 1 := by
    have := hP.measure_univ
    unfold expLaw at this
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hKq0 : ∫⁻ s, K0 * noiseDens D χ (bt s) ∂ν = 1 := by
    have := hP0.measure_univ
    unfold noiseLaw at this
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hc1 : 0 < detFactor D σ b * (1 - ε') := mul_pos hdf (by linarith)
  have hc12 : detFactor D σ b * (1 - ε') ≤ detFactor D σ b * (1 + ε') :=
    mul_le_mul_of_nonneg_left (by linarith) hdf.le
  have hr : detFactor D σ b * (1 + ε') / (detFactor D σ b * (1 - ε')) = (1 + ε') / (1 - ε') :=
    mul_div_mul_left _ _ hdf.ne'
  have hr1 : 1 ≤ detFactor D σ b * (1 + ε') / (detFactor D σ b * (1 - ε')) := by
    rw [hr]; exact ratio_pos hε hε1
  have key := compare_from_bounds ν hqm hq0m hc1 hc12
    (fun s => (expDens_bounds hF hLI D hσ hχ hb hc hJ hε hs hsm hsσ (pa s) (bt s)).1)
    (fun s => (expDens_bounds hF hLI D hσ hχ hb hc hJ hε hs hsm hsσ (pa s) (bt s)).2)
    hKq hKq0 hr1 hφ h0 h1
  rw [hr] at key
  obtain ⟨k1, k2, k3⟩ := key
  exact ⟨k1, k2, k3, k3.trans (m_log_ratio_le hε hε3)⟩

end U11H3
