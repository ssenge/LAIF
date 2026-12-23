/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- Ported from CslibFrontier/Foundations/Probability/Gaussian/Multivariate.lean

import Mathlib

set_option maxHeartbeats 1600000

open MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The law of a projection.** Under the standard Gaussian measure, `⟪u, ·⟫` is a centered
Gaussian of variance `‖u‖ ^ 2`. -/
theorem stdGaussian_map_inner (u : E) :
    (stdGaussian E).map (fun x => ⟪u, x⟫) = gaussianReal 0 (‖u‖₊ ^ 2) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ u)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm,
    Real.toNNReal_pow (norm_nonneg u), norm_toNNReal] at h
  exact h

/-- Under `stdGaussian E`, a unit vector projects to `gaussianReal 0 1`. -/
theorem stdGaussian_map_inner_unit {u : E} (hu : ‖u‖ = 1) :
    (stdGaussian E).map (fun x => ⟪u, x⟫) = gaussianReal 0 1 := by
  have hn : ‖u‖₊ = 1 := NNReal.eq hu
  simp [stdGaussian_map_inner, hn]

theorem measurePreserving_toLp_pi_gaussianReal (ι : Type*) [Fintype ι] :
    MeasurePreserving (WithLp.toLp 2) (Measure.pi fun _ : ι => gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
  ⟨by fun_prop, map_pi_eq_stdGaussian⟩

end ProbabilityTheory
