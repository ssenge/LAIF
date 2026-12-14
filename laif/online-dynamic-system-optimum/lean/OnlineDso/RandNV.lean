import OnlineDso.Rand
import OnlineDso.NonVac

/-!
# Non-vacuity of the randomized lower bound

The hypotheses of `lower_bound_random` hold for a point seed with the threshold rule and the ratio
`16 + 4/(ν - 1)`.
-/

namespace OnlineDso

open Real MeasureTheory Set

noncomputable section

theorem nonvacuous_random {ν : ℝ} (hν : 1 < ν) :
    (∀ _ : Unit, Causal (thr ν)) ∧ Measurable (fun p : Unit × ℝ => thr ν (burstInf ν) p.2) ∧
      ∀ T, 0 ≤ T → (∀ _ : Unit, Feasible ν (burst ν T) (thr ν (burst ν T))) ∧
        Integrable (fun _ : Unit => cost ν (burst ν T) (thr ν (burst ν T))) (Measure.dirac ()) ∧
        ∫ _ : Unit, cost ν (burst ν T) (thr ν (burst ν T)) ∂(Measure.dirac ()) ≤
          (16 + 4 / (ν - 1)) * opt ν (burst ν T) := by
  refine ⟨fun _ => causal_thr ν, ?_, fun T hT => ?_⟩
  · simp only [thr, burstInf, show ν < ν + 1 by linarith, and_true]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const measurable_const
  · obtain ⟨hF, hc⟩ := competitive_thr hν T hT
    refine ⟨fun _ => hF, integrable_const _, ?_⟩
    rw [integral_const, probReal_univ, one_smul]
    exact hc

end

end OnlineDso
