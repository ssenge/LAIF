import Mathlib

/-!
# Product of densities

For a probability measure `P0` and a density `h`, the law of `m` independent samples of
`P0.withDensity h` has density `x ↦ ∏ i, h (x i)` with respect to the law of `m` independent
samples of `P0`. Consequently a pointwise bound `h ≤ R` gives `R^m` for the acceptance
probabilities of any test of `m` samples.
-/

open MeasureTheory ProbabilityTheory ENNReal

namespace U11H3

variable {S : Type*} [MeasurableSpace S]

/-- The product of the densities is the density of the product measure. -/
theorem pi_withDensity {m : ℕ} (P0 : Measure S) [IsProbabilityMeasure P0] {h : S → ℝ≥0∞}
    [IsFiniteMeasure (P0.withDensity h)] (hh : Measurable h) :
    Measure.pi (fun _ : Fin m => P0.withDensity h) =
      (Measure.pi fun _ : Fin m => P0).withDensity (fun x => ∏ i, h (x i)) := by
  apply Measure.pi_eq
  intro s hs
  have hmeas : Measurable (fun x : Fin m → S => ∏ i, h (x i)) :=
    Finset.measurable_prod _ (fun i _ => hh.comp (measurable_pi_apply i))
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Fin m → S, (Set.pi Set.univ s).indicator (fun x => ∏ i, h (x i)) x =
      ∏ i, (s i).indicator h (x i) := by
    intro x
    by_cases hx : x ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      have : ∃ i, x i ∉ s i := by
        by_contra hcon
        exact hx (fun i _ => by by_contra hc; exact hcon ⟨i, hc⟩)
      obtain ⟨i, hi⟩ := this
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Set.indicator_of_notMem hi]
  simp_rw [hind]
  have hind' : iIndepFun (fun i (x : Fin m → S) => (s i).indicator h (x i))
      (Measure.pi fun _ : Fin m => P0) :=
    iIndepFun_pi (μ := fun _ : Fin m => P0) (X := fun i => (s i).indicator h)
      (fun i => (hh.indicator (hs i)).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun i (x : Fin m → S) => (s i).indicator h (x i)) hind'
    (fun i => (hh.indicator (hs i)).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have := lintegral_map (μ := Measure.pi fun _ : Fin m => P0)
    (f := (s i).indicator h) (hh.indicator (hs i)) (measurable_pi_apply i)
  rw [← this, (measurePreserving_eval (fun _ : Fin m => P0) i).map_eq,
    lintegral_indicator (hs i), withDensity_apply _ (hs i)]

/-- A density bounded by `R` gives the bound `R^m` for tests of `m` independent samples. -/
theorem lintegral_pi_le {m : ℕ} (P0 : Measure S) [IsProbabilityMeasure P0] {h : S → ℝ≥0∞}
    [IsFiniteMeasure (P0.withDensity h)]
    (hh : Measurable h) {R : ℝ≥0∞} (hRtop : R ≠ ⊤) (hR : ∀ s, h s ≤ R) (φ : (Fin m → S) → ℝ≥0∞)
    (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂(Measure.pi fun _ : Fin m => P0.withDensity h) ≤
      R ^ m * ∫⁻ x, φ x ∂(Measure.pi fun _ : Fin m => P0) := by
  have hmeas : Measurable (fun x : Fin m → S => ∏ i, h (x i)) :=
    Finset.measurable_prod _ (fun i _ => hh.comp (measurable_pi_apply i))
  rw [pi_withDensity P0 hh, lintegral_withDensity_eq_lintegral_mul _ hmeas hφ,
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hRtop)]
  refine lintegral_mono (fun x => ?_)
  have : ∏ i, h (x i) ≤ R ^ m := by
    calc ∏ i, h (x i) ≤ ∏ _i : Fin m, R := Finset.prod_le_prod' (fun i _ => hR _)
      _ = R ^ m := by simp
  show (∏ i, h (x i)) * φ x ≤ R ^ m * φ x
  exact mul_le_mul_left this _

end U11H3
