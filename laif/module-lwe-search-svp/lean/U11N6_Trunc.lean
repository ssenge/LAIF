import U11N6_Iface

/-!
# The ball-truncated discrete Gaussian

Basic facts on `condLaw` and `ballFin`: the mass formula for `dgM`, the finite support, the
normalisation, and the distance bound from a tail bound.
-/

open MeasureTheory Real

namespace U11N6

open U11M3

lemma dgRaw_apply {n : ℕ} (L : Submodule ℤ (En n)) (σ : ℝ) (c : En n) {A : Set (En n)}
    (hA : MeasurableSet A) :
    dgRaw L σ c A = ∑' x : L, gw σ ((x : En n) + c) * A.indicator 1 ((x : En n) + c) := by
  simp [dgRaw, Measure.sum_apply _ hA, Measure.dirac_apply' _ hA]

lemma dgM_apply {n : ℕ} (L : Submodule ℤ (En n)) (σ : ℝ) (c : En n) (A : Set (En n)) :
    dgM L σ c A = (dgRaw L σ c Set.univ)⁻¹ * dgRaw L σ c A := by
  simp [dgM]

/-- The mass of the complement of the lattice is zero. -/
lemma dgRaw_compl_lattice {n : ℕ} (L : Submodule ℤ (En n)) (σ : ℝ)
    {A : Set (En n)} (hA : MeasurableSet A) (hAL : ∀ x ∈ A, x ∉ L) :
    dgRaw L σ 0 A = 0 := by
  rw [dgRaw_apply L σ 0 hA]
  refine ENNReal.tsum_eq_zero.mpr fun x => ?_
  have : (x : En n) + 0 ∉ A := fun h => hAL _ h (by simpa using x.2)
  rw [Set.indicator_of_notMem this, mul_zero]

lemma dgRaw_zero_pos {n : ℕ} (L : Submodule ℤ (En n)) (σ : ℝ) {A : Set (En n)}
    (hA : MeasurableSet A) (h0 : (0 : En n) ∈ A) : 0 < dgRaw L σ 0 A := by
  rw [dgRaw_apply L σ 0 hA]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum (⟨0, L.zero_mem⟩ : L))
  simp only [add_zero, ZeroMemClass.coe_zero]
  rw [Set.indicator_of_mem h0]
  simpa [gw] using Real.exp_pos _

lemma dgM_ball_pos {n : ℕ} {L : Submodule ℤ (En n)} (hL : IsLat L) {σ : ℝ} (hσ : 0 < σ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < dgM L σ 0 (Metric.closedBall 0 ρ) := by
  obtain ⟨h0, ht⟩ := dgRaw_univ_pos_ne_top hL hσ 0
  rw [dgM_apply]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ht) ?_
  exact (dgRaw_zero_pos L σ Metric.isClosed_closedBall.measurableSet
    (Metric.mem_closedBall_self hρ)).ne'

lemma condLaw_univ {n : ℕ} {L : Submodule ℤ (En n)} (hL : IsLat L) {σ : ℝ} (hσ : 0 < σ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : condLaw L σ ρ Set.univ = 1 := by
  haveI := dgM_prob hL hσ (0 : En n)
  have hp := dgM_ball_pos hL hσ hρ
  have hne : dgM L σ 0 (Metric.closedBall 0 ρ) ≠ ⊤ := measure_ne_top _ _
  simp only [condLaw, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hp.ne' hne

/-- The truncated law is a probability measure for a nonnegative radius. -/
theorem condLaw_prob {n : ℕ} {L : Submodule ℤ (En n)} (hL : IsLat L) {σ : ℝ} (hσ : 0 < σ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : IsProbabilityMeasure (condLaw L σ ρ) :=
  ⟨condLaw_univ hL hσ hρ⟩

lemma mem_ballFin {n : ℕ} {L : Submodule ℤ (En n)} (hL : IsLat L) (ρ : ℝ) {x : En n} :
    x ∈ ballFin L ρ ↔ x ∈ L ∧ ‖x‖ ≤ ρ := by
  simp [ballFin, hL]

/-- The truncated law gives no mass outside the finite set `ballFin`. -/
theorem condLaw_supp {n : ℕ} {L : Submodule ℤ (En n)} (hL : IsLat L) (σ ρ : ℝ) :
    condLaw L σ ρ ((ballFin L ρ : Set (En n))ᶜ) = 0 := by
  have hm : MeasurableSet ((ballFin L ρ : Set (En n))ᶜ) := (Finset.measurableSet _).compl
  simp only [condLaw, Measure.smul_apply, Measure.restrict_apply hm, smul_eq_mul]
  have : dgM L σ 0 (((ballFin L ρ : Set (En n))ᶜ) ∩ Metric.closedBall 0 ρ) = 0 := by
    rw [dgM_apply, dgRaw_compl_lattice L σ (hm.inter Metric.isClosed_closedBall.measurableSet), mul_zero]
    rintro x ⟨hx1, hx2⟩ hxL
    apply hx1
    rw [Finset.mem_coe, mem_ballFin hL]
    exact ⟨hxL, by simpa using hx2⟩
  rw [this, mul_zero]

end U11N6
