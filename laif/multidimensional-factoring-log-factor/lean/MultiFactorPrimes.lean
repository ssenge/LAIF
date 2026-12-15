import Mathlib
namespace MultiFactor

open Finset Nat.Prime Chebyshev

/-- Chebyshev type lower bound for the density of primes: `⌊e^{21 d}⌋ ≤ 84 d π(⌊e^{21 d}⌋)`. -/
theorem pi_density (d : ℕ) (hd : 1 ≤ d) :
    ((⌊Real.exp (21 * d)⌋₊ : ℕ) : ℝ) ≤ 84 * d * (Nat.primeCounting ⌊Real.exp (21 * d)⌋₊ : ℝ) := by
  set x := Real.exp (21 * (d : ℝ)) with hx
  set n := ⌊x⌋₊ with hn
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx22 : (22 : ℝ) ≤ x := by
    have := Real.add_one_le_exp (21 * (d : ℝ)); linarith
  have hnle : (n : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hnge : x - 1 < n := Nat.sub_one_lt_floor x
  have hn11 : (11 : ℝ) ≤ n := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogn : Real.log n ≤ 21 * d := by
    calc Real.log n ≤ Real.log x := Real.log_le_log hnpos hnle
      _ = 21 * d := by rw [hx, Real.log_exp]
  have hpsi1 := psi_le_primeCounting_mul_log n
  have hpsi2 := psi_ge n
  have hpi0 : (0 : ℝ) ≤ Nat.primeCounting n := Nat.cast_nonneg _
  have hlog2 : (0.6931 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog4 : Real.log (n + 1) ≤ n / 4 + 0.6363 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have : Real.log ((n + 1 : ℝ) / 4) ≤ (n + 1) / 4 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have e : Real.log ((n + 1 : ℝ) / 4) = Real.log (n + 1) - Real.log 4 := by
      rw [Real.log_div (by positivity) (by norm_num)]
    linarith
  have hpsi : (n : ℝ) / 4 ≤ Chebyshev.psi n := by nlinarith
  have hmain : (n : ℝ) / 4 ≤ Nat.primeCounting n * (21 * d) := by
    calc (n : ℝ) / 4 ≤ Chebyshev.psi n := hpsi
      _ ≤ Nat.primeCounting n * Real.log n := hpsi1
      _ ≤ Nat.primeCounting n * (21 * d) := mul_le_mul_of_nonneg_left hlogn hpi0
  have hdpos : (0 : ℝ) < d := by linarith
  nlinarith

/-- Chebyshev type lower bound: `π(⌊e^{21 d}⌋) ≥ 4 d²` for `d ≥ 1`. -/
theorem pi_lower (d : ℕ) (hd : 1 ≤ d) :
    4 * (d : ℝ) ^ 2 ≤ (Nat.primeCounting ⌊Real.exp (21 * d)⌋₊ : ℝ) := by
  have hdens := pi_density d hd
  set x := Real.exp (21 * (d : ℝ)) with hx
  set n := ⌊x⌋₊ with hn
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx22 : (22 : ℝ) ≤ x := by
    have := Real.add_one_le_exp (21 * (d : ℝ)); linarith
  have hnge : x - 1 < n := Nat.sub_one_lt_floor x
  have hexp : (21 * (d : ℝ)) ^ 4 / 24 ≤ x := by
    have := Real.pow_div_factorial_le_exp (21 * (d : ℝ)) (by positivity) 4
    have hf : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rwa [hf] at this
  have hd3 : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
  have hx3 : 672 * (d : ℝ) ^ 3 ≤ x := by
    have : (21 * (d : ℝ)) ^ 4 / 24 = 8103.375 * (d : ℝ) ^ 3 * d := by ring
    rw [this] at hexp
    nlinarith
  have hn2 : x / 2 ≤ n := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  by_contra hcon
  rw [not_le] at hcon
  have h2 : (Nat.primeCounting n : ℝ) * (84 * d) < 4 * d ^ 2 * (84 * d) :=
    mul_lt_mul_of_pos_right hcon (by positivity)
  nlinarith

end MultiFactor
