import Mathlib
import U01C5_Log
import U01C5_GDeriv

/-!
Numerical values of the exponent function at the chosen point.
-/

namespace U01C5

open Real

lemma log_ge (q c : ℝ) (n : ℕ) (hq : 1 < q) (h : c ≤ logPart ((q - 1) / (q + 1)) n) :
    c ≤ Real.log q := h.trans (log_bounds q hq n).1

lemma log_le (q c : ℝ) (n : ℕ) (hq : 1 < q)
    (h : logPart ((q - 1) / (q + 1)) n +
      2 * ((q - 1) / (q + 1)) ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * (1 - ((q - 1) / (q + 1)) ^ 2)) ≤ c) :
    Real.log q ≤ c := (log_bounds q hq n).2.trans h

lemma log_scale (q r : ℝ) (m : ℕ) (hq : 0 < q) (h : r = q * 2 ^ m) :
    Real.log q = Real.log r - m * Real.log 2 := by
  rw [h, Real.log_mul hq.ne' (by positivity), Real.log_pow]; ring

lemma l2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
lemma l2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9

lemma lg_a : (0.2824685 : ℝ) ≤ Real.log (1.3264 : ℝ) ∧ Real.log (1.3264 : ℝ) ≤ 0.2824687 := by
  constructor
  · apply log_ge _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]
  · apply log_le _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]

lemma lg_b : (0.4966455 : ℝ) ≤ Real.log (1.6432 : ℝ) ∧ Real.log (1.6432 : ℝ) ≤ 0.4966457 := by
  constructor
  · apply log_ge _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]
  · apply log_le _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]

lemma lg_c : (0.4779717 : ℝ) ≤ Real.log (1.6128 : ℝ) ∧ Real.log (1.6128 : ℝ) ≤ 0.4779719 := by
  constructor
  · apply log_ge _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]
  · apply log_le _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]

lemma lg_d : (0.4054651 : ℝ) ≤ Real.log (1.5 : ℝ) ∧ Real.log (1.5 : ℝ) ≤ 0.4054653 := by
  constructor
  · apply log_ge _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]
  · apply log_le _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]

lemma lg_e : (0.5927742 : ℝ) ≤ Real.log (1.809 : ℝ) ∧ Real.log (1.809 : ℝ) ≤ 0.5927744 := by
  constructor
  · apply log_ge _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]
  · apply log_le _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]

lemma lg_f : (0.0912108 : ℝ) ≤ Real.log (1.0955 : ℝ) ∧ Real.log (1.0955 : ℝ) ≤ 0.0912110 := by
  constructor
  · apply log_ge _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]
  · apply log_le _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]

lemma lg_g : (0.4014570 : ℝ) ≤ Real.log (1.494 : ℝ) ∧ Real.log (1.494 : ℝ) ≤ 0.4014572 := by
  constructor
  · apply log_ge _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]
  · apply log_le _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]

lemma lg_h : (0.1915838 : ℝ) ≤ Real.log (2191/1809 : ℝ) ∧ Real.log (2191/1809 : ℝ) ≤ 0.1915840 := by
  constructor
  · apply log_ge _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]
  · apply log_le _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]

lemma lg_i : (0.3442695 : ℝ) ≤ Real.log (103/73 : ℝ) ∧ Real.log (103/73 : ℝ) ≤ 0.3442697 := by
  constructor
  · apply log_ge _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]
  · apply log_le _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]

lemma lg_j : (0.5632783 : ℝ) ≤ Real.log (4103/2336 : ℝ) ∧ Real.log (4103/2336 : ℝ) ≤ 0.5632785 := by
  constructor
  · apply log_ge _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]
  · apply log_le _ _ 8 (by norm_num); unfold logPart; norm_num [Finset.sum_range_succ]

lemma log_x0 : Real.log (0.1658 : ℝ) = Real.log 1.3264 - 3 * Real.log 2 := by
  have := log_scale (0.1658 : ℝ) 1.3264 3 (by norm_num) (by norm_num); simpa using this
lemma log_y0 : Real.log (0.8216 : ℝ) = Real.log 1.6432 - 1 * Real.log 2 := by
  have := log_scale (0.8216 : ℝ) 1.6432 1 (by norm_num) (by norm_num); simpa using this
lemma log_z0 : Real.log (0.0126 : ℝ) = Real.log 1.6128 - 7 * Real.log 2 := by
  have := log_scale (0.0126 : ℝ) 1.6128 7 (by norm_num) (by norm_num); simpa using this
lemma log_six : Real.log (6 : ℝ) = Real.log 1.5 + 2 * Real.log 2 := by
  have := log_scale (1.5 : ℝ) 6 2 (by norm_num) (by norm_num); simp at this; linarith
lemma log_v0 : Real.log (0.45225 : ℝ) = Real.log 1.809 - 2 * Real.log 2 := by
  have := log_scale (0.45225 : ℝ) 1.809 2 (by norm_num) (by norm_num); simpa using this
lemma log_w0 : Real.log (0.54775 : ℝ) = Real.log 1.0955 - 1 * Real.log 2 := by
  have := log_scale (0.54775 : ℝ) 1.0955 1 (by norm_num) (by norm_num); simpa using this
lemma log_target : Real.log (5.976 : ℝ) = Real.log 1.494 + 2 * Real.log 2 := by
  have := log_scale (1.494 : ℝ) 5.976 2 (by norm_num) (by norm_num); simp at this; linarith

/-- Value at the chosen point: `g(x0,y0) + 0.158/1300 ≤ log 5.976`. -/
theorem g0_bound : gfun 0.1658 0.8216 + 0.158 / 1300 ≤ Real.log 5.976 := by
  unfold gfun ent
  have e1 : (1 - 0.1658 - 0.8216 : ℝ) = 0.0126 := by norm_num
  have e2 : ((0.1658 + 2 * 0.8216) / 4 : ℝ) = 0.45225 := by norm_num
  have e3 : (1 - 0.45225 : ℝ) = 0.54775 := by norm_num
  rw [e1, e2, e3, log_x0, log_y0, log_z0, log_six, log_v0, log_w0, log_target]
  have := lg_a; have := lg_b; have := lg_c; have := lg_d; have := lg_e; have := lg_f; have := lg_g
  have := l2_lo; have := l2_hi
  nlinarith [lg_a, lg_b, lg_c, lg_d, lg_e, lg_f, lg_g, l2_lo, l2_hi]

end U01C5
