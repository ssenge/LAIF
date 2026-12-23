/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- Ported from CslibFrontier/Foundations/Probability/Gaussian/Discrete.lean

import Mathlib

set_option maxHeartbeats 1600000

noncomputable section
namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E]

/-- The unnormalized Gaussian weight of width `s`. The width is required to be positive when
constructing a distribution. -/
def gaussianWeight (s : ℝ) (x : E) : ℝ :=
  Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2)

/-- Gaussian weights are strictly positive. -/
theorem gaussianWeight_pos (s : ℝ) (x : E) : 0 < gaussianWeight s x :=
  Real.exp_pos _

end ProbabilityTheory
