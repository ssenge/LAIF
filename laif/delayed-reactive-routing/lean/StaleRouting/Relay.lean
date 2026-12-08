import Mathlib

/-!
# Delayed reactive routing on two parallel links: the arithmetic of the cycle bound

On two parallel point-queue links with capacity `ν`, inflow `u` with `ν < u` and information delay `Δ`, the cost
difference `g` rises at rate at least `(u - ν) / ν` for `Δ` time units after each zero, reaching a peak `P` with
`(u - ν) Δ / ν ≤ P ≤ u Δ / ν`, and then falls at rate at least `(u - ν) / ν` until its next zero.

* `cycle_length_le`: a cycle (from one zero of `g` to the next) is at most `Δ (2u - ν) / (u - ν)` long.
* `cycle_average`: the integral of `|g|` over the rise alone, `(u - ν) Δ² / (2ν)`, is at least
  `(u - ν)² Δ / (2ν (2u - ν))` times any cycle length allowed by `cycle_length_le`.
* `ratio_bound`: with mean travel time at least `τ + a - b` and optimum at most `τ + d`, the ratio is at least
  `1 + (a - b - d) / (τ + d)`.
* `cycle_nonvacuous`: the hypotheses hold for `ν = 1`, `u = 2`, `Δ = 1`.
* `orbit_map_fixed`, `orbit_map_continuous`: the zero-state map `x ↦ a (x + a Δ) / u` below `ν Δ` and
  `x ↦ x - (ν - a) Δ` above it (with `u = ν + a`) agree at `ν Δ` and fix `x* = a² Δ / ν`.
* `orbit_mean_wait`: on the limit orbit the integral of `Q` over a half-cycle of length `u Δ / ν`, divided by that
  length and by `u`, is `u a Δ / (2 ν²)`.
* `ratio_bound_nonvacuous`: the hypotheses of `ratio_bound` hold with `a - b - d ≥ 0`, so its first alternative
  has content.
-/

namespace StaleRouting

theorem cycle_length_le (u ν Δ P L : ℝ) (hν : 0 < ν) (huν : ν < u) (hΔ : 0 < Δ)
    (hP : P ≤ u * Δ / ν) (hL : L ≤ Δ + P * ν / (u - ν)) :
    L ≤ Δ * (2 * u - ν) / (u - ν) := by
  have hd : 0 < u - ν := by linarith
  have h1 : P * ν / (u - ν) ≤ (u * Δ / ν) * ν / (u - ν) := by
    apply div_le_div_of_nonneg_right _ hd.le
    exact mul_le_mul_of_nonneg_right hP hν.le
  have h2 : (u * Δ / ν) * ν / (u - ν) = u * Δ / (u - ν) := by field_simp
  have h3 : Δ + u * Δ / (u - ν) = Δ * (2 * u - ν) / (u - ν) := by field_simp; ring
  linarith

theorem cycle_average (u ν Δ L : ℝ) (hν : 0 < ν) (huν : ν < u) (hΔ : 0 < Δ) (hL0 : 0 ≤ L)
    (hL : L ≤ Δ * (2 * u - ν) / (u - ν)) :
    (u - ν) ^ 2 * Δ / (2 * ν * (2 * u - ν)) * L ≤ (u - ν) * Δ ^ 2 / (2 * ν) := by
  have hd : 0 < u - ν := by linarith
  have he : 0 < 2 * u - ν := by linarith
  have hc : 0 ≤ (u - ν) ^ 2 * Δ / (2 * ν * (2 * u - ν)) := by positivity
  have hd' : u - ν ≠ 0 := hd.ne'
  have he' : 2 * u - ν ≠ 0 := he.ne'
  have hν' : ν ≠ 0 := hν.ne'
  have he2 : u * 2 - ν ≠ 0 := by intro h; linarith
  calc (u - ν) ^ 2 * Δ / (2 * ν * (2 * u - ν)) * L
      ≤ (u - ν) ^ 2 * Δ / (2 * ν * (2 * u - ν)) * (Δ * (2 * u - ν) / (u - ν)) :=
        mul_le_mul_of_nonneg_left hL hc
    _ = (u - ν) * Δ ^ 2 / (2 * ν) := by field_simp

theorem ratio_bound (τ a b d m o : ℝ) (hτ : 0 < τ) (hd : 0 ≤ d) (hm : τ + a - b ≤ m) (ho : o ≤ τ + d)
    (ho0 : 0 < o) : 1 + (a - b - d) / (τ + d) ≤ m / o ∨ a - b - d < 0 := by
  by_cases h : a - b - d < 0
  · exact Or.inr h
  · left
    push_neg at h
    have hτd : 0 < τ + d := by linarith
    have e1 : 1 + (a - b - d) / (τ + d) = (τ + a - b) / (τ + d) := by field_simp; ring
    rw [e1]
    have hpos : 0 ≤ τ + a - b := by linarith
    calc (τ + a - b) / (τ + d) ≤ (τ + a - b) / o := div_le_div_of_nonneg_left hpos ho0 ho
      _ ≤ m / o := div_le_div_of_nonneg_right hm ho0.le

/-- The hypotheses of `cycle_length_le` and `cycle_average` hold for `ν = 1`, `u = 2`, `Δ = 1`, with peak `P = 2`
and cycle length `L = 3`, where the bound is attained. -/
theorem cycle_nonvacuous :
    ∃ u ν Δ P L : ℝ, 0 < ν ∧ ν < u ∧ 0 < Δ ∧ (u - ν) * Δ / ν ≤ P ∧ P ≤ u * Δ / ν ∧
      L = Δ + P * ν / (u - ν) ∧ L = Δ * (2 * u - ν) / (u - ν) :=
  ⟨2, 1, 1, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem orbit_map_fixed (a ν Δ : ℝ) (hν : 0 < ν) (ha : 0 < a) :
    a * (a ^ 2 * Δ / ν + a * Δ) / (ν + a) = a ^ 2 * Δ / ν := by
  have h1 : ν + a ≠ 0 := by positivity
  have h2 : ν ≠ 0 := hν.ne'
  field_simp; ring

theorem orbit_map_continuous (a ν Δ : ℝ) (hν : 0 < ν) (ha : 0 < a) :
    a * (ν * Δ + a * Δ) / (ν + a) = ν * Δ - (ν - a) * Δ := by
  have h1 : ν + a ≠ 0 := by positivity
  field_simp; ring

/-- The limit orbit: at a zero both queues equal `x = a² Δ / ν`. During the rise (length `Δ`) the chosen queue
grows at rate `a` and the other drains at rate `ν` until it is empty at time `x / ν < Δ`; during the fall (length
`s = a Δ / ν`) the queues move at rates `-ν` and `a`. The three pieces of the integral of `Q` sum to
`a Δ² (ν + a)³ / (2 ν³)`, and dividing by the half-cycle length `(ν + a) Δ / ν` and by `u = ν + a` gives the mean
waiting time. -/
theorem orbit_mean_wait (a ν Δ : ℝ) (hν : 0 < ν) (ha : 0 < a) (hΔ : 0 < Δ) :
    let x := a ^ 2 * Δ / ν
    let s := a * Δ / ν
    let I1 := 2 * x ^ 2 / ν + (a - ν) * x ^ 2 / (2 * ν ^ 2)
    let I2 := x * (Δ - x / ν) + a * (Δ ^ 2 - x ^ 2 / ν ^ 2) / 2
    let I3 := (x + a * Δ) * s + (a - ν) * s ^ 2 / 2
    (I1 + I2 + I3) / ((ν + a) * Δ / ν) / (ν + a) = (ν + a) * a * Δ / (2 * ν ^ 2) := by
  intro x s I1 I2 I3
  have h1 : ν + a ≠ 0 := by positivity
  have h2 : ν ≠ 0 := hν.ne'
  have h3 : Δ ≠ 0 := hΔ.ne'
  simp only [x, s, I1, I2, I3]
  field_simp; ring

/-- The hypotheses of `ratio_bound` hold with `a - b - d ≥ 0`: `τ = 1`, `a = 1`, `b = d = 0`, `m = 2`, `o = 1`,
where the bound `1 + 1 ≤ 2` is attained. -/
theorem ratio_bound_nonvacuous :
    ∃ τ a b d m o : ℝ, 0 < τ ∧ 0 ≤ d ∧ τ + a - b ≤ m ∧ o ≤ τ + d ∧ 0 < o ∧ 0 ≤ a - b - d ∧
      1 + (a - b - d) / (τ + d) = m / o :=
  ⟨1, 1, 0, 0, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end StaleRouting
