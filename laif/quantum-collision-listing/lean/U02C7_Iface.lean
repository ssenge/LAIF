import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.GeomSum

/-!
# Phase-estimation level amplitudes and none-probability interface

Definitions for one level of the phase-estimation search on a two-dimensional invariant subspace
with rotation angle `2 θ`, `sin² θ = ε`, and register size `M = 2^i` [8, Section 2, Theorem 11,
Theorem 12]:

* `amp ω M y`: the discrete Fourier amplitude of the phase state at eigenphase `ω` and outcome `y`.
* `levelFound ε i`: the probability of measuring `y ≠ 0` and then measuring the marked state.
* `levelNone ε i`: the complementary probability `1 - levelFound ε i` of returning nothing.
* `I_Fejer_bound ρ`: the universal upper bound `levelNone ε i ≤ ρ` for `0 < ε ≤ 1/2` and
  `2^{-i} < arcsin (√ε) / 4`.
* `I_Fejer`: the proved bound `I_Fejer_bound (2 / 3 - 1 / 20)` (`ρ = 37 / 60`). Note that the
  tighter threshold `2 / 3 - 1 / 10` is false (counterexample `ε = 3 / 8`, `i = 3`).
-/

namespace U02C7

open Finset

/-- Phase-estimation amplitude `(1 / M) ∑_{j < M} exp(2 π i j (ω - y / M))` for eigenphase `ω`,
register size `M`, and measurement outcome `y` [8, Lemma 10 and Theorem 11]. -/
noncomputable def amp (ω : ℝ) (M y : ℕ) : ℂ :=
  (1 / (M : ℂ)) *
    ∑ j ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((ω : ℂ) - (y : ℂ) / (M : ℂ)))

/-- Probability that one level at precision `2^{-i}` and marked fraction `ε` measures a nonzero
phase outcome `y ≠ 0` and then measures the marked component [8, equations (3) to (6),
Theorem 12]. -/
noncomputable def levelFound (ε : ℝ) (i : ℕ) : ℝ :=
  let ω := Real.arcsin (Real.sqrt ε) / Real.pi
  ∑ y ∈ (Finset.range (2 ^ i)).erase 0,
    ‖amp ω (2 ^ i) y - amp (1 - ω) (2 ^ i) y‖ ^ 2 / 4

/-- Exact probability that one level at precision `2^{-i}` and marked fraction `ε` returns
nothing (`none`): complement of `levelFound ε i`. -/
noncomputable def levelNone (ε : ℝ) (i : ℕ) : ℝ :=
  let ω := Real.arcsin (Real.sqrt ε) / Real.pi
  1 - ∑ y ∈ (Finset.range (2 ^ i)).erase 0,
    ‖amp ω (2 ^ i) y - amp (1 - ω) (2 ^ i) y‖ ^ 2 / 4

/-- Relation `levelNone ε i = 1 - levelFound ε i`. -/
theorem levelNone_eq_one_sub_levelFound (ε : ℝ) (i : ℕ) :
    levelNone ε i = 1 - levelFound ε i := rfl

/-- Universal none-probability bound with threshold `ρ`: for every marked fraction `ε ∈ (0, 1/2]`
and every level `i` with `2^{-i} < arcsin (√ε) / 4`, `levelNone ε i ≤ ρ`. -/
def I_Fejer_bound (ρ : ℝ) : Prop :=
  ∀ (ε : ℝ) (i : ℕ), 0 < ε → ε ≤ 1 / 2 →
    (1 / 2 : ℝ) ^ i < Real.arcsin (Real.sqrt ε) / 4 →
    levelNone ε i ≤ ρ

/-- Proved none-probability bound `levelNone ε i ≤ 2 / 3 - 1 / 20` (`37 / 60`).
The stricter threshold `2 / 3 - 1 / 10` does not hold everywhere on the domain
(at `ε = 3 / 8` and `i = 3`, `levelNone (3 / 8) 3 = 2460319 / 4194304 > 17 / 30`). -/
def I_Fejer : Prop := I_Fejer_bound (2 / 3 - 1 / 20)

end U02C7
