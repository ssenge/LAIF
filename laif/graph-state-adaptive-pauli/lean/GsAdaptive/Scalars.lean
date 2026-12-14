import Mathlib

/-!
# Scalar steps of Theorem A

`cd d = 2 log 18 + 2 + log d`.

* `failure_bound`: if `p = d/(n-1) ≤ 1/2` and `s ≥ n √(cd d / d) + 1`, then
  `2 · 3^n · C(n, s) · (3 √d)^n · (1 - p)^C(s, 2) ≤ exp (-n)`.
* `sstar_lt_content`: at `d = 100`, `n = 201` (so `p ≤ 1/2`), `⌈n √(cd d / d)⌉ + 1 < n`, so the
  bound of Theorem A is not trivial there.
-/

namespace GsAdaptive

open Real

/-- The constant `c_d = 2 ln 18 + 2 + ln d`. -/
noncomputable def cd (d : ℕ) : ℝ := 2 * log 18 + 2 + log d

theorem cd_pos (d : ℕ) (hd : 1 ≤ d) : 2 * log 2 < cd d := by
  have h18 : log 2 < log 18 := log_lt_log (by norm_num) (by norm_num)
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hld : 0 ≤ log (d : ℝ) := log_nonneg (by exact_mod_cast hd)
  unfold cd; linarith

theorem failure_bound (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hp : (d : ℝ) / (n - 1) ≤ 1 / 2) (s : ℕ)
    (hs : (n : ℝ) * sqrt (cd d / d) + 1 ≤ s) :
    2 * 3 ^ n * (n.choose s : ℝ) * (3 * sqrt d) ^ n * (1 - (d : ℝ) / (n - 1)) ^ (s.choose 2)
      ≤ exp (-n) := by
  set p : ℝ := (d : ℝ) / (n - 1) with hpdef
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hp0 : 0 ≤ p := div_nonneg hdpos.le hn1.le
  have hcd : 0 < cd d := lt_trans (by have := log_pos (by norm_num : (1:ℝ) < 2); linarith)
    (cd_pos d hd)
  set x : ℝ := (n : ℝ) * sqrt (cd d / d) with hx
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg n) (sqrt_nonneg _)
  have hx2 : x ^ 2 = (n : ℝ) ^ 2 * cd d / d := by
    rw [hx, mul_pow, sq_sqrt (div_nonneg hcd.le hdpos.le)]; ring
  -- C(s, 2) ≥ x² / 2
  have hchoose : x ^ 2 / 2 ≤ (s.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    have hs1 : x ≤ (s : ℝ) - 1 := by linarith
    have : x ^ 2 ≤ (s : ℝ) * ((s : ℝ) - 1) := by nlinarith
    linarith
  -- p · C(s, 2) ≥ n cd/2 + cd/2
  have hpc : (n : ℝ) * cd d / 2 + cd d / 2 ≤ p * (s.choose 2 : ℝ) := by
    have h1 : p * (x ^ 2 / 2) = (n : ℝ) ^ 2 * cd d / (2 * (n - 1)) := by
      rw [hx2, hpdef]; field_simp
    have h2 : (n : ℝ) * cd d / 2 + cd d / 2 ≤ (n : ℝ) ^ 2 * cd d / (2 * (n - 1)) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    calc (n : ℝ) * cd d / 2 + cd d / 2 ≤ p * (x ^ 2 / 2) := by rw [h1]; exact h2
      _ ≤ p * (s.choose 2 : ℝ) := mul_le_mul_of_nonneg_left hchoose hp0
  -- each factor as an exponential
  have hC : (n.choose s : ℝ) ≤ 2 ^ n := by
    have := Nat.choose_le_two_pow n s; exact_mod_cast this
  have h1p : (1 - p) ^ (s.choose 2) ≤ exp (-(p * (s.choose 2 : ℝ))) := by
    have hb : 0 ≤ 1 - p := by linarith
    calc (1 - p) ^ (s.choose 2) ≤ (exp (-p)) ^ (s.choose 2) :=
          pow_le_pow_left₀ hb (by linarith [add_one_le_exp (-p)]) _
      _ = exp (-(p * (s.choose 2 : ℝ))) := by rw [← exp_nat_mul]; ring_nf
  have hsq : (3 * sqrt d) ^ n = exp (n * (log 3 + log d / 2)) := by
    rw [← rpow_natCast, rpow_def_of_pos (by positivity), log_mul (by norm_num)
      (sqrt_pos.2 hdpos).ne', log_sqrt hdpos.le]; ring_nf
  have h3 : (3 : ℝ) ^ n = exp (n * log 3) := by
    rw [← rpow_natCast, rpow_def_of_pos (by norm_num)]; ring_nf
  have h2 : (2 : ℝ) ^ n = exp (n * log 2) := by
    rw [← rpow_natCast, rpow_def_of_pos (by norm_num)]; ring_nf
  have h18 : log 18 = log 2 + 2 * log 3 := by
    rw [show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    push_cast; ring
  have hl2 : log 2 < cd d / 2 := by have := cd_pos d hd; linarith
  have hC0 : (0 : ℝ) ≤ n.choose s := Nat.cast_nonneg _
  calc 2 * 3 ^ n * (n.choose s : ℝ) * (3 * sqrt d) ^ n * (1 - p) ^ (s.choose 2)
      ≤ 2 * 3 ^ n * 2 ^ n * (3 * sqrt d) ^ n * exp (-(p * (s.choose 2 : ℝ))) := by
        gcongr <;> first | exact pow_nonneg (by linarith) _ | assumption | positivity
    _ = exp (log 2 + n * log 3 + n * log 2 + n * (log 3 + log d / 2)
          - p * (s.choose 2 : ℝ)) := by
        rw [hsq, h3, h2, show (2 : ℝ) * exp (n * log 3) = exp (log 2 + n * log 3) by
          rw [exp_add, exp_log (by norm_num)]]
        simp only [← exp_add]; congr 1 <;> ring
    _ ≤ exp (-n) := by
        apply exp_le_exp.2
        unfold cd at hpc hl2
        rw [h18] at hpc hl2
        nlinarith

theorem log18_lt : log 18 < 3 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have := exp_one_gt_d9
  calc (18 : ℝ) < 2.7182818283 ^ 3 := by norm_num
    _ < exp 1 ^ 3 := by gcongr
    _ = exp 3 := by rw [← exp_nat_mul]; norm_num

theorem log100_lt : log 100 < 5 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have := exp_one_gt_d9
  calc (100 : ℝ) < 2.7182818283 ^ 5 := by norm_num
    _ < exp 1 ^ 5 := by gcongr
    _ = exp 5 := by rw [← exp_nat_mul]; norm_num

/-- Content: at `d = 100`, `n = 201` one has `p = 1/2` and `⌈n √(c_d/d)⌉ + 1 < n`. -/
theorem sstar_lt_content :
    ((100 : ℕ) : ℝ) / ((201 : ℕ) - 1) ≤ 1 / 2 ∧
      ⌈((201 : ℕ) : ℝ) * sqrt (cd 100 / 100)⌉₊ + 1 < 201 := by
  refine ⟨by norm_num, ?_⟩
  have hc : cd 100 / 100 < 0.1369 := by
    unfold cd; have := log18_lt; have := log100_lt; push_cast; linarith
  have hs : sqrt (cd 100 / 100) < 0.37 := by
    rw [sqrt_lt' (by norm_num)]; linarith
  have : ((201 : ℕ) : ℝ) * sqrt (cd 100 / 100) < 75 := by push_cast; linarith
  have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ ((201 : ℕ) : ℝ) * sqrt (cd 100 / 100))
  have : (⌈((201 : ℕ) : ℝ) * sqrt (cd 100 / 100)⌉₊ : ℝ) < 76 := by linarith
  have : ⌈((201 : ℕ) : ℝ) * sqrt (cd 100 / 100)⌉₊ < 76 := by exact_mod_cast this
  omega

end GsAdaptive
