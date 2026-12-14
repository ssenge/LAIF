import Mathlib

/-!
# Cost bounds for quantum pattern matching under weighted edit distance

Costs are real numbers. The text of length `n` is split into `N ≤ 2n/m` segments. The decision version searches
over the segments, and search over `N` items checked at cost `c` each costs at most `S · √N · c`, where `S`
collects polylogarithmic factors (amplitude amplification with bounded-error checks, a standard result). The
reporting version handles every segment. Per segment, the query cost is at most `A · √(W k m)`, with `W ≥ 1` the
bound on the capped weights; in the read-all case `4K' > m` with `K' ≤ c k` this is `seg_read_le`.

* `seg_read_le`: `m ≤ 2 √c · √(W k m)`.
* `decision_le`: `S √N · A √(W k m) ≤ √2 · S A · √(W k n)`.
* `reporting_le`: `N · A √(W k m) ≤ 2 A · √(W k) · n / √m`.
* `general_weights_le`: for `W ≤ k + 1` and `k ≥ 1`, `√(W k n) ≤ √2 · k · √n`.
* `improves_previous`: for `k ≥ 2` and `m ≥ 4`, `k n / √m + k⁴ n / m < k⁴ n / √m`.
-/

namespace WeightedEdit.PMCost

theorem seg_read_le {m k K c W : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (hc : 0 ≤ c) (hW : 1 ≤ W)
    (hK : m < 4 * K) (hK' : K ≤ c * k) : m ≤ 2 * Real.sqrt c * Real.sqrt (W * k * m) := by
  have hmk : m ≤ 4 * (c * k) := by linarith
  have hkW : c * k ≤ c * (W * k) := mul_le_mul_of_nonneg_left (by nlinarith) hc
  have hsq : m * m ≤ (4 * c) * (W * k * m) := by
    nlinarith [mul_le_mul_of_nonneg_right hmk hm, mul_le_mul_of_nonneg_right hkW hm]
  have hrhs : Real.sqrt ((4 * c) * (W * k * m)) = 2 * Real.sqrt c * Real.sqrt (W * k * m) := by
    rw [show (4 * c) * (W * k * m) = (2 ^ 2 * c) * (W * k * m) by ring,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2 * c) (W * k * m),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) c, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  calc m = Real.sqrt (m * m) := (Real.sqrt_mul_self hm).symm
    _ ≤ Real.sqrt ((4 * c) * (W * k * m)) := Real.sqrt_le_sqrt hsq
    _ = 2 * Real.sqrt c * Real.sqrt (W * k * m) := hrhs

theorem decision_le {n m N k W A S : ℝ} (hm : 0 < m) (hN0 : 0 ≤ N) (hN : N ≤ 2 * n / m)
    (hk : 0 ≤ k) (hW : 0 ≤ W) (hA : 0 ≤ A) (hS : 0 ≤ S) :
    S * Real.sqrt N * (A * Real.sqrt (W * k * m)) ≤
      Real.sqrt 2 * S * A * Real.sqrt (W * k * n) := by
  have key : Real.sqrt N * Real.sqrt (W * k * m) ≤ Real.sqrt 2 * Real.sqrt (W * k * n) := by
    rw [← Real.sqrt_mul hN0, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    have h1 : N * (W * k * m) ≤ 2 * n / m * (W * k * m) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h2 : 2 * n / m * (W * k * m) = 2 * (W * k * n) := by field_simp
    linarith
  have := mul_le_mul_of_nonneg_left key (mul_nonneg hS hA)
  nlinarith

theorem reporting_le {n m N k W A : ℝ} (hm : 0 < m) (hN : N ≤ 2 * n / m)
    (hk : 0 ≤ k) (hW : 0 ≤ W) (hA : 0 ≤ A) :
    N * (A * Real.sqrt (W * k * m)) ≤ 2 * A * Real.sqrt (W * k) * n / Real.sqrt m := by
  have hsplit : Real.sqrt (W * k * m) = Real.sqrt (W * k) * Real.sqrt m :=
    Real.sqrt_mul (by positivity) m
  have h1 : N * (A * Real.sqrt (W * k * m)) ≤ 2 * n / m * (A * Real.sqrt (W * k * m)) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have h2 : 2 * n / m * (A * Real.sqrt (W * k * m)) = 2 * A * Real.sqrt (W * k) * n / Real.sqrt m := by
    rw [hsplit]
    calc 2 * n / m * (A * (Real.sqrt (W * k) * Real.sqrt m))
        = 2 * A * Real.sqrt (W * k) * n * (Real.sqrt m / m) := by ring
      _ = 2 * A * Real.sqrt (W * k) * n * (1 / Real.sqrt m) := by rw [Real.sqrt_div_self']
      _ = 2 * A * Real.sqrt (W * k) * n / Real.sqrt m := by ring
  linarith

theorem general_weights_le {n k W : ℝ} (hn : 0 ≤ n) (hk : 1 ≤ k) (hW0 : 0 ≤ W) (hW : W ≤ k + 1) :
    Real.sqrt (W * k * n) ≤ Real.sqrt 2 * k * Real.sqrt n := by
  have h : W * k * n ≤ 2 * k ^ 2 * n := by
    have : W * k ≤ 2 * k ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hn
  calc Real.sqrt (W * k * n) ≤ Real.sqrt (2 * k ^ 2 * n) := Real.sqrt_le_sqrt h
    _ = Real.sqrt 2 * k * Real.sqrt n := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq (by linarith)]

/-- Core inequality with `s = √m`: `k n s + k⁴ n < k⁴ n s` for `s ≥ 2`, `k ≥ 2`, `n > 0`. -/
theorem core_ineq {n s k : ℝ} (hn : 0 < n) (hs : 2 ≤ s) (hk : 2 ≤ k) :
    k * n * s + k ^ 4 * n < k ^ 4 * n * s := by
  have hk0 : 0 < k := by linarith
  have hs0 : 0 < s := by linarith
  have hk3 : 2 < k ^ 3 := by nlinarith [sq_nonneg k]
  have a1 : k * n * s < k ^ 4 * n * s / 2 := by
    nlinarith [mul_pos (mul_pos (mul_pos hk0 hn) hs0) (show 0 < k ^ 3 / 2 - 1 by linarith)]
  have a2 : k ^ 4 * n ≤ k ^ 4 * n * s / 2 := by
    nlinarith [mul_nonneg (le_of_lt (mul_pos (pow_pos hk0 4) hn)) (show 0 ≤ s / 2 - 1 by linarith)]
  linarith

/-- The new reporting time is below the previous `k⁴ n / √m` for `k ≥ 2`, `m ≥ 4`, `n > 0`. -/
theorem improves_previous {n m k : ℝ} (hn : 0 < n) (hm : 4 ≤ m) (hk : 2 ≤ k) :
    k * n / Real.sqrt m + k ^ 4 * n / m < k ^ 4 * n / Real.sqrt m := by
  have hm0 : 0 < m := by linarith
  have hs : 2 ≤ Real.sqrt m := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hm
  have hs0 : 0 < Real.sqrt m := by linarith
  have hm' : k ^ 4 * n / m = k ^ 4 * n / Real.sqrt m / Real.sqrt m := by
    rw [div_div, Real.mul_self_sqrt hm0.le]
  rw [hm']
  have core := core_ineq hn hs hk
  have e : k * n / Real.sqrt m + k ^ 4 * n / Real.sqrt m / Real.sqrt m =
      (k * n * Real.sqrt m + k ^ 4 * n) / (Real.sqrt m * Real.sqrt m) := by
    field_simp
  rw [e, div_lt_div_iff₀ (by positivity) hs0]
  nlinarith [mul_lt_mul_of_pos_right core hs0]

end WeightedEdit.PMCost
