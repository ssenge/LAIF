import Mathlib
import MlweD
/-! # Numeric conditions of Theorem 7 for an explicit parameter family

The parameters are the conductor `c = 3` (so `N = φ(3) = 2`), `d = k = 1`, the field size `q`,
the number of samples `m = q²`, the noise width `α = 1/2`, the advantage `δ = 1/4` and `ℓ = 1`.
For every constant `C ≥ 1` and every `q` with `(10^11 C^6)^4 ≤ q`, the three numeric
conditions of `theorem7_model` (the definition of `ε`, the definition of `κ`, and the inequality
`C √(N d) κ ((M₁ N)^{1/4}) ≤ α q`) are shown to hold, and the resulting `ε`, `κ` are positive.
The arithmetic uses explicit bounds on the logarithm only. -/
open Real MlweD

namespace MlweL

/-- The number of runs for the explicit family. -/
lemma T8_bounds (q : ℕ) (hq : 1 ≤ q) :
    1 ≤ T8 2 1 q (1/4) ∧
      (T8 2 1 q (1/4) : ℝ) ≤ 8193 * log (32 * q) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL3 : 3 ≤ log (32 * (q : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have h0 := (Real.exp_pos 1).le
    nlinarith [pow_le_pow_left₀ h0 h1.le 3]
  have hT : T8 2 1 q (1/4) = ⌈8192 * log (32 * (q : ℝ))⌉₊ := by
    unfold T8
    congr 1
    push_cast
    ring_nf
  rw [hT]
  refine ⟨?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (by
      intro h
      have := Nat.ceil_eq_zero.1 h
      linarith)
  · have := Nat.ceil_lt_add_one (a := 8192 * log (32 * (q : ℝ))) (by linarith)
    linarith


lemma M8_eq (q : ℕ) :
    (M8 (q ^ 2) 2 1 q (1/4) : ℝ) = 2 * (q : ℝ) ^ 3 * (T8 2 1 q (1/4) : ℝ) := by
  unfold M8
  push_cast
  ring

/-- Bounds on `log (32 q)` in terms of `y = q^(1/4)`. -/
lemma log_le_four_y {y : ℝ} (hy : 1 ≤ y) : log (32 * y ^ 4) ≤ 4 * y := by
  have h32 : log 32 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 : 2.7 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h3 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) h1.le 4]
  have hy0 : 0 < y := by linarith
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have := Real.log_le_sub_one_of_pos hy0
  push_cast
  linarith


set_option maxHeartbeats 2000000 in
/-- **The numeric conditions of Theorem 7 for the explicit family.**  For `C ≥ 1` and
`(10^11 C^6)^4 ≤ q` (`q ≥ 1` natural), with `ε` and `κ` defined as in the theorem, `κ² = C log B`
and `C √2 κ ((M+1) 2)^{1/4} ≤ q / 2`. -/
theorem numeric_family {C : ℝ} (hC : 1 ≤ C) (q : ℕ) (hq : (10 ^ 11 * C ^ 6) ^ 4 ≤ (q : ℝ))
    (ε κ : ℝ)
    (hε : ε = (((2 * 1 : ℕ) : ℝ) * (M8 (q ^ 2) 2 1 q (1/4) : ℕ) * log (2 / (1/2))) ^ (-C))
    (hκ : κ = sqrt (log (1 / ε) + log 1)) :
    0 < ε ∧ ε < 1 ∧ 1 ≤ κ ∧
    C * sqrt ((2 * 1 : ℕ) : ℝ) * κ * ((((M8 (q ^ 2) 2 1 q (1/4) : ℕ) : ℝ) + 1) * (2 : ℕ)) ^ ((1 : ℝ) / 4)
      ≤ (1 / 2) * q := by
  have hC0 : 0 < C := by linarith
  have hq1 : (1 : ℕ) ≤ q := by
    have : (1 : ℝ) ≤ (q : ℝ) := by
      refine le_trans ?_ hq
      have h1 : (1 : ℝ) ≤ 10 ^ 11 * C ^ 6 := by
        have : (1 : ℝ) ≤ C ^ 6 := one_le_pow₀ hC
        nlinarith
      exact one_le_pow₀ h1
    exact_mod_cast this
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  obtain ⟨hT1, hT2⟩ := T8_bounds q hq1
  have hT1' : (1 : ℝ) ≤ (T8 2 1 q (1/4) : ℝ) := by exact_mod_cast hT1
  set T : ℝ := (T8 2 1 q (1/4) : ℝ) with hTdef
  set L : ℝ := log (32 * (q : ℝ)) with hL
  have hL3 : 3 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by positivity)]
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have h0 := (Real.exp_pos 1).le
    nlinarith [pow_le_pow_left₀ h0 h1.le 3]
  set M : ℝ := ((M8 (q ^ 2) 2 1 q (1/4) : ℕ) : ℝ) with hMdef
  have hM : M = 2 * (q : ℝ) ^ 3 * T := M8_eq q
  have hMlo : 2 * (q : ℝ) ^ 3 ≤ M := by
    rw [hM]; nlinarith [pow_pos (by linarith : (0:ℝ) < q) 3]
  have hMhi : M ≤ 16386 * (q : ℝ) ^ 3 * L := by
    rw [hM]
    have : T ≤ 8193 * L := hT2
    have h3 : 0 ≤ (q : ℝ) ^ 3 := by positivity
    nlinarith
  have hq3 : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ hqr
  have hlog4 : log 4 < 1.4 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  have hlog4' : 1 ≤ log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h24 : (2 : ℝ) / (1 / 2) = 4 := by norm_num
  rw [h24] at hε
  set B : ℝ := ((2 * 1 : ℕ) : ℝ) * M * log 4 with hB
  have hB1 : 1 < B := by
    rw [hB]; push_cast; nlinarith
  have hB0 : 0 < B := by linarith
  have hBhi : B ≤ 3 * M := by
    rw [hB]; push_cast; nlinarith
  have hB4 : 4 ≤ B := by
    rw [hB]; push_cast; nlinarith
  clear_value B
  have hεpos : 0 < ε := by rw [hε]; exact Real.rpow_pos_of_pos hB0 _
  have hlogε : log (1 / ε) + log 1 = C * log B := by
    rw [hε, Real.rpow_neg hB0.le, one_div, inv_inv, Real.log_rpow hB0, Real.log_one, add_zero]
  have hlogB : log B ≤ 8 * L := by
    have hBle : B ≤ 49158 * (q : ℝ) ^ 3 * L := by nlinarith
    have hq3L : 0 < (q : ℝ) ^ 3 * L := by positivity
    have h1 : log B ≤ log (49158 * (q : ℝ) ^ 3 * L) := Real.log_le_log hB0 hBle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow] at h1
    have h49 : log 49158 ≤ 12 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 : 2.7 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h3 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) h1.le 12]
    have hlq : log (q : ℝ) ≤ L := by
      rw [hL]; exact Real.log_le_log (by positivity) (by nlinarith)
    have hlL : log L ≤ L := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < L)]
    push_cast at h1
    linarith
  have hx : log (1 / ε) + log 1 ≤ 8 * C * L := by
    rw [hlogε]; nlinarith
  have hx0 : 0 ≤ log (1 / ε) + log 1 := by
    rw [hlogε]; exact mul_nonneg hC0.le (Real.log_nonneg hB1.le)
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact Real.sqrt_nonneg _
  have hκ2 : κ ^ 2 ≤ 8 * C * L := by
    rw [hκ, Real.sq_sqrt hx0]; exact hx
  have hε1 : ε < 1 := by
    rw [hε]; exact Real.rpow_lt_one_of_one_lt_of_neg hB1 (by linarith)
  have hlogB1 : 1 ≤ log B := by
    rw [Real.le_log_iff_exp_le hB0]
    have := Real.exp_one_lt_d9
    linarith
  have hκ1 : 1 ≤ κ := by
    rw [hκ, hlogε]
    exact Real.one_le_sqrt.2 (by nlinarith)
  refine ⟨hεpos, hε1, hκ1, ?_⟩
  -- fourth powers
  set X : ℝ := ((M + 1) * ((2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) with hXdef
  have hX0 : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have hX4 : X ^ 4 = (M + 1) * 2 := by
    rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hs4 : (sqrt ((2 * 1 : ℕ) : ℝ)) ^ 4 = 4 := by
    have : (sqrt ((2 * 1 : ℕ) : ℝ)) ^ 2 = 2 := by
      rw [Real.sq_sqrt (by positivity)]; norm_num
    calc _ = ((sqrt ((2 * 1 : ℕ) : ℝ)) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [this]; norm_num
  -- y with y^4 = q
  set y : ℝ := sqrt (sqrt (q : ℝ)) with hy
  have hy4 : y ^ 4 = (q : ℝ) := by
    have h2 : y ^ 2 = sqrt (q : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (q : ℝ) := by rw [h2]; exact Real.sq_sqrt (by positivity)
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hyC : 10 ^ 11 * C ^ 6 ≤ y := by
    by_contra h
    have h := not_le.1 h
    have := pow_lt_pow_left₀ h (by positivity) (by norm_num : (4 : ℕ) ≠ 0)
    rw [← hy4] at hq
    linarith
  have hy1 : 1 ≤ y := by
    refine le_trans ?_ hyC
    have : (1 : ℝ) ≤ C ^ 6 := one_le_pow₀ hC
    nlinarith
  have hL4 : L ≤ 4 * y := by
    have := log_le_four_y hy1
    rw [hy4] at this; exact this
  have hL0 : 0 ≤ L := by linarith
  -- main chain
  have hmain : (C * sqrt ((2 * 1 : ℕ) : ℝ) * κ * X) ^ 4 ≤ ((1 / 2) * (q : ℝ)) ^ 4 := by
    have e1 : (C * sqrt ((2 * 1 : ℕ) : ℝ) * κ * X) ^ 4 =
        C ^ 4 * 4 * (κ ^ 2) ^ 2 * ((M + 1) * 2) := by
      rw [mul_pow, mul_pow, mul_pow, hs4, hX4]; ring
    rw [e1]
    have hk : (κ ^ 2) ^ 2 ≤ (8 * C * L) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hκ2 2
    have hM1 : (M + 1) * 2 ≤ 32774 * (q : ℝ) ^ 3 * L := by nlinarith
    have hL3' : L ^ 3 ≤ 64 * y ^ 3 := by
      calc L ^ 3 ≤ (4 * y) ^ 3 := pow_le_pow_left₀ hL0 hL4 3
        _ = 64 * y ^ 3 := by ring
    calc C ^ 4 * 4 * (κ ^ 2) ^ 2 * ((M + 1) * 2)
        ≤ C ^ 4 * 4 * (8 * C * L) ^ 2 * (32774 * (q : ℝ) ^ 3 * L) := by gcongr
      _ = 8390144 * C ^ 6 * L ^ 3 * (q : ℝ) ^ 3 := by ring
      _ ≤ 8390144 * C ^ 6 * (64 * y ^ 3) * (q : ℝ) ^ 3 := by gcongr
      _ = 8390144 * 64 * C ^ 6 * y ^ 3 * (y ^ 4) ^ 3 := by rw [hy4]; ring
      _ ≤ ((1 / 2) * (q : ℝ)) ^ 4 := by
        rw [mul_pow, ← hy4]
        have h6 : 0 ≤ C ^ 6 := by positivity
        have hpow : 0 ≤ y ^ 15 := by positivity
        have : 8390144 * 64 * C ^ 6 ≤ y / 16 := by nlinarith
        calc 8390144 * 64 * C ^ 6 * y ^ 3 * (y ^ 4) ^ 3 = (8390144 * 64 * C ^ 6) * y ^ 15 := by ring
          _ ≤ (y / 16) * y ^ 15 := by gcongr
          _ = (1 / 2) ^ 4 * (y ^ 4) ^ 4 := by ring
  have hbase : 0 ≤ C * sqrt ((2 * 1 : ℕ) : ℝ) * κ * X := by positivity
  exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) hmain

end MlweL
