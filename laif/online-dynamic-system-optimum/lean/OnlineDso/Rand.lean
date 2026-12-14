import OnlineDso.Lower

/-!
# Theorem 1 for randomized online rules

A randomized online rule is a family of online rules indexed by a random seed `ω` of a probability space,
jointly measurable in the seed and in time on the burst that never ends. Its cost on an inflow is the
expected cost. The bound of Theorem 1 holds for it as well: the mean of the paths of the rules satisfies the
hypotheses of `lower_core`.
-/

namespace OnlineDso

open Real MeasureTheory Set intervalIntegral Filter Topology

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Theorem 1 for randomized rules: a randomized online rule with expected competitive ratio `c` on the
bursts has `c ≥ (1 - ρ) e/(e - 1)`, where `ρ = 1/ν`. -/
theorem lower_bound_random {ν : ℝ} (hν : 1 < ν) (P : Measure Ω) [IsProbabilityMeasure P]
    (rule : Ω → (ℝ → ℝ) → ℝ → ℝ) (hcausal : ∀ ω, Causal (rule ω))
    (hmeas : Measurable fun p : Ω × ℝ => rule p.1 (burstInf ν) p.2) (c : ℝ)
    (hc : ∀ T, 0 ≤ T → (∀ ω, Feasible ν (burst ν T) (rule ω (burst ν T))) ∧
      Integrable (fun ω => cost ν (burst ν T) (rule ω (burst ν T))) P ∧
      ∫ ω, cost ν (burst ν T) (rule ω (burst ν T)) ∂P ≤ c * opt ν (burst ν T)) :
    (1 - 1 / ν) * (exp 1 / (exp 1 - 1)) ≤ c := by
  have hpp := fun ω => path_props hν (hcausal ω) fun T hT => (hc T hT).1 ω
  set Z : Ω × ℝ → ℝ := fun p => pathZ ν (rule p.1) p.2 with hZ
  have hZm : Measurable Z := by
    simp only [hZ, pathZ]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) hmeas measurable_const
  have hYc : ∀ ω, Continuous (pathY ν (rule ω)) := fun ω =>
    intervalIntegral.continuous_primitive (hpp ω).2.2.1 0
  have hum : ∀ t, Measurable fun ω => pathY ν (rule ω) t := by
    intro t
    have h1 := (hZm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 t))).measurable
    have h2 := (hZm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc t 0))).measurable
    exact h1.sub h2
  have hbound : ∀ t ω, ‖pathY ν (rule ω) t‖ ≤ (ν + 1) * |t| := by
    intro t ω
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := ν + 1)
      (f := pathZ ν (rule ω)) fun s _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg ((hpp ω).1 s)]; exact (hpp ω).2.1 s
    simpa [pathY] using this
  have huint : ∀ t, Integrable (fun ω => pathY ν (rule ω) t) P := fun t =>
    Integrable.of_bound (hum t).aestronglyMeasurable ((ν + 1) * |t|) (ae_of_all _ (hbound t))
  have hjoint : Measurable (Function.uncurry fun t ω => pathY ν (rule ω) t) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => hYc ω) hum
  -- the mean path
  set Y : ℝ → ℝ := fun t => ∫ ω, pathY ν (rule ω) t ∂P with hY
  have hYcont : Continuous Y := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    refine continuousAt_of_dominated (bound := fun _ => (ν + 1) * (|x| + 1))
      (Eventually.of_forall fun t => (hum t).aestronglyMeasurable) ?_ (integrable_const _)
      (ae_of_all _ fun ω => (hYc ω).continuousAt)
    refine eventually_of_mem (Metric.ball_mem_nhds x one_pos) fun t ht => ae_of_all _ fun ω => ?_
    refine le_trans (hbound t ω) (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have := abs_sub_abs_le_abs_sub t x
    linarith
  have hu_nonneg : ∀ t ω, 0 ≤ t → 0 ≤ pathY ν (rule ω) t := fun t ω ht =>
    intervalIntegral.integral_nonneg ht fun s _ => (hpp ω).1 s
  have hu_mono : ∀ t T ω, 0 ≤ t → t ≤ T → pathY ν (rule ω) t ≤ pathY ν (rule ω) T := by
    intro t T ω _ htT
    have := intervalIntegral.integral_add_adjacent_intervals ((hpp ω).2.2.1 0 t) ((hpp ω).2.2.1 t T)
    have h2 : 0 ≤ ∫ s in t..T, pathZ ν (rule ω) s :=
      intervalIntegral.integral_nonneg htT fun s _ => (hpp ω).1 s
    simp only [pathY]; linarith
  refine lower_core hν Y hYcont (fun t ht => integral_nonneg fun ω => hu_nonneg t ω ht)
    (fun t T ht htT => integral_mono (huint t) (huint T) fun ω => hu_mono t T ω ht htT) fun T hT => ?_
  -- Fubini on `[0, T] × Ω`
  set μT := volume.restrict (Ioc (0:ℝ) T) with hμT
  have hprod : Integrable (Function.uncurry fun t ω => pathY ν (rule ω) t) (μT.prod P) := by
    refine Integrable.of_bound hjoint.aestronglyMeasurable ((ν + 1) * T) ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hjoint.norm measurable_const)]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht => ae_of_all _ fun ω => ?_)
    refine le_trans (hbound t ω) (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [abs_of_pos ht.1]; exact ht.2
  set I : Ω → ℝ := fun ω => ∫ t in (0:ℝ)..T, pathY ν (rule ω) t with hI
  have hIint : Integrable I P := by
    have := hprod.integral_prod_right
    exact this.congr (ae_of_all _ fun ω => (intervalIntegral.integral_of_le hT).symm)
  have hfub : ∫ t in (0:ℝ)..T, Y t = ∫ ω, I ω ∂P := by
    rw [intervalIntegral.integral_of_le hT]
    calc ∫ t in Ioc 0 T, Y t = ∫ t, ∫ ω, pathY ν (rule ω) t ∂P ∂μT := rfl
      _ = ∫ ω, ∫ t, pathY ν (rule ω) t ∂μT ∂P := integral_integral_swap hprod
      _ = ∫ ω, I ω ∂P := by
        congr 1; funext ω; exact (intervalIntegral.integral_of_le hT).symm
  have h_each : ∀ ω, T ^ 2 / 2 - I ω + pathY ν (rule ω) T ≤ cost ν (burst ν T) (rule ω (burst ν T)) := by
    intro ω
    have h := (hpp ω).2.2.2 T hT
    have e : ∫ t in (0:ℝ)..T, (t - pathY ν (rule ω) t) = T ^ 2 / 2 - I ω := by
      rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
        ((hYc ω).intervalIntegrable _ _), integral_id]
      simp only [hI]; ring
    linarith
  have hmean : T ^ 2 / 2 - ∫ ω, I ω ∂P + Y T ≤ ∫ ω, cost ν (burst ν T) (rule ω (burst ν T)) ∂P := by
    have h1 : ∫ ω, (T ^ 2 / 2 - I ω + pathY ν (rule ω) T) ∂P ≤
        ∫ ω, cost ν (burst ν T) (rule ω (burst ν T)) ∂P :=
      integral_mono (((integrable_const (T ^ 2 / 2)).sub hIint).add (huint T)) (hc T hT).2.1 h_each
    rw [integral_add (f := fun ω => T ^ 2 / 2 - I ω) (g := fun ω => pathY ν (rule ω) T)
        ((integrable_const _).sub hIint) (huint T),
      integral_sub (f := fun _ => T ^ 2 / 2) (g := I) (integrable_const _) hIint,
      MeasureTheory.integral_const, probReal_univ, one_smul] at h1
    exact h1
  have e2 : (∫ t in (0:ℝ)..T, (t - Y t)) = T ^ 2 / 2 - ∫ t in (0:ℝ)..T, Y t := by
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      (hYcont.intervalIntegrable _ _), integral_id]; ring
  rw [e2, hfub]
  exact le_trans hmean (hc T hT).2.2

end

end OnlineDso
