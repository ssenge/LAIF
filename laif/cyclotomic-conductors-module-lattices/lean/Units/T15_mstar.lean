import Mathlib

/-!
# Theorem 15, the bound `m*` and its absorption of polynomial factors

`m* = ⌈(2n)^(C (k+r)²) · 2^(C (k+r)⁴)⌉` with `n = p - 1`, `r = P((p-1)/2)`. The new factors of items 1, 5, 6, 8, 9 of the proof are polynomial in `n`, `(2n)^a` for a constant `a`, and are absorbed by replacing `C`
by `C + a` (`k + r ≥ 1`); so `ln m*` keeps the form `C((k+r)² ln 2n + (k+r)⁴)`. For `k + r ≤ (ln 2n)^s` this is at most `C((ln 2n)^(2s+1) + (ln 2n)^(4s))`, quasi-polynomial in `p`.

Proof: README, proof of Theorem 15, last paragraph; statement ("These bounds are quasi-polynomial in `p` for the primes with `k + P(p-1) ≤ log^O(1) p`").
Existing: `CycD.mstarReal`, `CycD.log_mstar_le`. No cited hypothesis.
-/

open scoped NumberField

namespace Targets

/-- `m*` before rounding. -/
noncomputable def mstarR (C : ℝ) (n k r : ℕ) : ℝ := (2 * (n : ℝ)) ^ (C * ((k : ℝ) + r) ^ 2) * 2 ^ (C * ((k : ℝ) + r) ^ 4)

/-- Absorption of a polynomial factor `(2n)^a`. -/
theorem mstarR_absorb (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a) (n k r : ℕ) (hn : 1 ≤ n) (hkr : 1 ≤ k + r) :
    mstarR C n k r * (2 * (n : ℝ)) ^ a ≤ mstarR (C + a) n k r := by
  unfold mstarR
  have hx : (1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs : (1 : ℝ) ≤ (k : ℝ) + r := by exact_mod_cast hkr
  have hs2 : (1 : ℝ) ≤ ((k : ℝ) + r) ^ 2 := one_le_pow₀ hs
  have hs4 : (1 : ℝ) ≤ ((k : ℝ) + r) ^ 4 := one_le_pow₀ hs
  have hx0 : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have h1 : (2 * (n : ℝ)) ^ (C * ((k : ℝ) + r) ^ 2) * (2 * (n : ℝ)) ^ a
      ≤ (2 * (n : ℝ)) ^ ((C + a) * ((k : ℝ) + r) ^ 2) := by
    rw [← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx
    nlinarith
  have h2 : (2 : ℝ) ^ (C * ((k : ℝ) + r) ^ 4) ≤ 2 ^ ((C + a) * ((k : ℝ) + r) ^ 4) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  calc (2 * (n : ℝ)) ^ (C * ((k : ℝ) + r) ^ 2) * 2 ^ (C * ((k : ℝ) + r) ^ 4) * (2 * (n : ℝ)) ^ a
      = ((2 * (n : ℝ)) ^ (C * ((k : ℝ) + r) ^ 2) * (2 * (n : ℝ)) ^ a) * 2 ^ (C * ((k : ℝ) + r) ^ 4) := by ring
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)

/-- Polylogarithmic growth of `ln m*` when `k + r ≤ (ln 2n)^s`. -/
theorem log_mstarR_polylog (C : ℝ) (hC : 0 ≤ C) (n k r s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hkr : (k : ℝ) + r ≤ Real.log (2 * n) ^ s) (hlog : 1 ≤ Real.log (2 * n)) :
    Real.log (mstarR C n k r) ≤ C * (Real.log (2 * n) ^ (2 * s + 1) + Real.log (2 * n) ^ (4 * s)) := by
  unfold mstarR
  have hx0 : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set L := Real.log (2 * (n : ℝ)) with hL
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx0, Real.log_rpow (by norm_num)]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) + r := by positivity
  have hs2 : ((k : ℝ) + r) ^ 2 ≤ L ^ (2 * s) := by
    rw [pow_mul']; exact pow_le_pow_left₀ hk0 hkr 2
  have hs4 : ((k : ℝ) + r) ^ 4 ≤ L ^ (4 * s) := by
    rw [pow_mul']; exact pow_le_pow_left₀ hk0 hkr 4
  have hL0 : 0 ≤ L := by linarith
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have e1 : C * ((k : ℝ) + r) ^ 2 * L ≤ C * L ^ (2 * s + 1) := by
    have e : L ^ (2 * s + 1) = L ^ (2 * s) * L := pow_succ _ _
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs2 hL0) hC
  have e2 : C * ((k : ℝ) + r) ^ 4 * Real.log 2 ≤ C * L ^ (4 * s) := by
    have h := mul_le_mul hs4 hl2 hl20 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h hC]
  nlinarith

/-- Non-vacuity: `C = 0` gives `m* = 1`; and `C = 1`, `n = 1`, `k + r = 1`: `m* = 2 · 2 = 4`. -/
theorem mstarR_instance : mstarR 0 5 1 1 = 1 ∧ mstarR 1 1 0 1 = 4 := by
  unfold mstarR
  constructor
  · simp
  · norm_num

end Targets
