/-
Copyright (c) 2026 Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vincent Liew
-/
-- Ported from CslibFrontier/Foundations/Probability/Gaussian/Moments.lean

import Mathlib

set_option maxHeartbeats 1600000

open MeasureTheory Real Set Filter Topology
open scoped NNReal

namespace ProbabilityTheory

/-- The second moment of the standard Gaussian is `1`. -/
theorem integral_sq_gaussianReal : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero (memLp_id_gaussianReal 2).aemeasurable
    integral_id_gaussianReal] at h
  simpa using h

end ProbabilityTheory
