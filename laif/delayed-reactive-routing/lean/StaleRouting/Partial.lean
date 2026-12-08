import Mathlib

/-!
# The waiting time of Theorem 9 (m links, load ν < u ≤ (m - 1) ν)

Every holding of the inflow lasts `Δ` and starts at an empty link, so a particle entering at offset `r` into a
holding waits `(u - ν) r / ν`.

* `holding_wait`: the average of `(u - ν) r / ν` over `r ∈ [0, Δ]` is `(u - ν) Δ / (2 ν)`.
* `drain_fits`: a link left with the queue `(u - ν) Δ` empties after `(u - ν) Δ / ν ≤ (m - 2) Δ` exactly when
  `u ≤ (m - 1) ν`, so at every switch at most `m - 2` links other than the new one hold a queue.
* `holding_wait_nonvacuous`: for `u = 2`, `ν = 1`, `Δ = 1` the waiting time is `1 / 2`, not `0`.
-/

namespace StaleRouting

theorem holding_wait (u ν Δ : ℝ) (hν : 0 < ν) (hΔ : 0 < Δ) :
    (∫ r in (0 : ℝ)..Δ, (u - ν) * r / ν) / Δ = (u - ν) * Δ / (2 * ν) := by
  have h : ∫ r in (0 : ℝ)..Δ, (u - ν) * r / ν = (u - ν) / ν * (Δ ^ 2 / 2) := by
    have e : (fun r : ℝ => (u - ν) * r / ν) = fun r => (u - ν) / ν * r := by ext r; ring
    rw [e, intervalIntegral.integral_const_mul, integral_id]; ring
  rw [h]; field_simp

theorem drain_fits (u ν Δ : ℝ) (m : ℕ) (hν : 0 < ν) (hΔ : 0 < Δ) :
    (u - ν) * Δ / ν ≤ ((m : ℝ) - 2) * Δ ↔ u ≤ ((m : ℝ) - 1) * ν := by
  rw [div_le_iff₀ hν]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem holding_wait_nonvacuous :
    (∫ r in (0 : ℝ)..1, (2 - 1) * r / 1) / 1 = (1 : ℝ) / 2 := by
  rw [holding_wait 2 1 1 (by norm_num) (by norm_num)]; norm_num

end StaleRouting
