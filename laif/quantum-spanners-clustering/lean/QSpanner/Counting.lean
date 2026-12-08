import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Ring.GeomSum

/-!
# Counting steps of the quantum clustering spanner

* `geom_le_inv`: `Σ_{j<N} (1-p)^j ≤ 1/p`, the expected number of clusters a vertex scans before it meets a sampled one.
* `sum_sqrt_le`: `(Σ_v √(d_v))² ≤ n Σ_v d_v`, so `Σ_v √(d_v a) ≤ √(a n · 2m)`.
* `doubling_sum`: if `x_{j+1}² = 2 x_j²` then `Σ_{j ≤ J} x_j ≤ 4 x_J`, the cost of the doubling search for the number of
  lighter clusters.
-/

namespace QSpanner

open Finset

theorem geom_le_inv {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (N : ℕ) :
    ∑ j ∈ range N, (1 - p) ^ j ≤ 1 / p := by
  rw [le_div_iff₀ hp]
  have h := geom_sum_mul_neg (1 - p) N
  have : 0 ≤ (1 - p) ^ N := pow_nonneg (by linarith) N
  nlinarith [h]

/-- The bound is attained in the limit: for `p = 1` the sum is `1` once `N ≥ 1`. -/
theorem geom_content : ∑ j ∈ range 1, (1 - (1 : ℝ)) ^ j = 1 / 1 := by simp

theorem sum_sqrt_le {ι : Type*} (s : Finset ι) (d : ι → ℝ) (hd : ∀ i ∈ s, 0 ≤ d i) :
    (∑ i ∈ s, Real.sqrt (d i)) ^ 2 ≤ s.card * ∑ i ∈ s, d i := by
  calc (∑ i ∈ s, Real.sqrt (d i)) ^ 2 ≤ s.card * ∑ i ∈ s, Real.sqrt (d i) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = s.card * ∑ i ∈ s, d i := by
      congr 1; exact sum_congr rfl fun i hi => Real.sq_sqrt (hd i hi)

theorem doubling_sum (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) (h2 : ∀ j, x (j + 1) ^ 2 = 2 * x j ^ 2) :
    ∀ J, ∑ j ∈ range (J + 1), x j ≤ 4 * x J
  | 0 => by simp; linarith [hx 0]
  | J + 1 => by
    rw [sum_range_succ]
    have ih := doubling_sum x hx h2 J
    have h := h2 J
    have : 4 * x J ≤ 3 * x (J + 1) := by nlinarith [hx J, hx (J + 1)]
    linarith

end QSpanner
