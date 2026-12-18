import Mathlib
/-! Real-number arithmetic for the numerical part of the dilation-and-reduce procedure:
rounding precision, constants of one dilation, the product bound, and the counting inequality. -/

namespace U12Q1
open Real

/-! ### Rounding precision -/

/-- The rounding precision `p = ⌈log₂ (40 n^{3/2})⌉`. -/
noncomputable def roundP (n : ℕ) : ℕ := ⌈Real.logb 2 (40 * (n : ℝ) ^ ((3 : ℝ) / 2))⌉₊

/-- `2^p ≥ 40 n^{3/2}` for the rounding precision `p`. -/
lemma two_pow_roundP (n : ℕ) (hn : 1 ≤ n) : 40 * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 ^ roundP n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < 40 * (n : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have h1 : Real.logb 2 (40 * (n : ℝ) ^ ((3 : ℝ) / 2)) ≤ (roundP n : ℝ) := Nat.le_ceil _
  calc 40 * (n : ℝ) ^ ((3 : ℝ) / 2)
      = (2 : ℝ) ^ (Real.logb 2 (40 * (n : ℝ) ^ ((3 : ℝ) / 2))) := (Real.rpow_logb (by norm_num)
          (by norm_num) hpos).symm
    _ ≤ (2 : ℝ) ^ (roundP n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = 2 ^ roundP n := Real.rpow_natCast _ _

/-- The rounding error of an entry vector: `√n · 2^{-(p+1)} ≤ 1/(80 n)` for `n ≥ 1`. -/
lemma round_error_le (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt n * (1 / 2 ^ (roundP n + 1)) ≤ 1 / (80 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := two_pow_roundP n hn
  have hs : (n : ℝ) ^ ((3 : ℝ) / 2) = n * Real.sqrt n := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hn', Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hs] at h
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have h2 : (0 : ℝ) < 2 ^ (roundP n + 1) := by positivity
  rw [mul_one_div, div_le_div_iff₀ h2 (by positivity)]
  rw [pow_succ]
  nlinarith [mul_pos hn' hsq]

/-! ### Rounded vectors in an inner product space -/

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalising two vectors that are close, the first of norm at least one:
the unit vectors differ by at most twice the distance over the norm. -/
lemma unit_close (x y : E) (hx : 1 ≤ ‖x‖) :
    ‖(‖y‖⁻¹ • y) - (‖x‖⁻¹ • x)‖ ≤ 2 * ‖x - y‖ / ‖x‖ := by
  have hx0 : 0 < ‖x‖ := by linarith
  by_cases hy : y = 0
  · subst hy
    simp [norm_smul, hx0.ne']
  · have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    have key : (‖y‖⁻¹ • y) - (‖x‖⁻¹ • x)
        = (‖y‖⁻¹ - ‖x‖⁻¹) • y + ‖x‖⁻¹ • (y - x) := by
      rw [smul_sub, sub_smul]; abel
    rw [key]
    calc ‖(‖y‖⁻¹ - ‖x‖⁻¹) • y + ‖x‖⁻¹ • (y - x)‖
        ≤ ‖(‖y‖⁻¹ - ‖x‖⁻¹) • y‖ + ‖‖x‖⁻¹ • (y - x)‖ := norm_add_le _ _
      _ = |‖y‖⁻¹ - ‖x‖⁻¹| * ‖y‖ + ‖x‖⁻¹ * ‖y - x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx0)]
      _ ≤ ‖x - y‖ / ‖x‖ + ‖x - y‖ / ‖x‖ := by
          have e1 : |‖y‖⁻¹ - ‖x‖⁻¹| * ‖y‖ = |‖x‖ - ‖y‖| / ‖x‖ := by
            rw [show ‖y‖⁻¹ - ‖x‖⁻¹ = (‖x‖ - ‖y‖) / (‖x‖ * ‖y‖) by field_simp]
            rw [abs_div, abs_of_pos (mul_pos hx0 hy0)]
            field_simp
          have e2 : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le _ _
          have e3 : ‖y - x‖ = ‖x - y‖ := norm_sub_rev _ _
          rw [e1, e3, inv_mul_eq_div]
          gcongr
      _ = 2 * ‖x - y‖ / ‖x‖ := by ring

/-- Rounding arithmetic of the dilation lemma. Let `P` be a linear map of norm at most one,
`x` a vector of norm at least one fixed by `P`, and `y` a vector with `‖x - y‖ ≤ 1/(80 n)`,
`n ≥ 2`. Then `(79/80) ‖y‖ ≤ ‖P y‖`. -/
theorem proj_lower_bound (P : E →ₗ[ℝ] E) (hP : ∀ z, ‖P z‖ ≤ ‖z‖) (x y : E) (n : ℕ)
    (hn : 2 ≤ n) (hx : 1 ≤ ‖x‖) (hPx : P x = x) (hxy : ‖x - y‖ ≤ 1 / (80 * n)) :
    (79 / 80) * ‖y‖ ≤ ‖P y‖ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < ‖x‖ := by linarith
  have hsmall : 1 / (80 * (n : ℝ)) ≤ 1 / 160 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hy0 : 0 < ‖y‖ := by
    have : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
      calc ‖x‖ = ‖y + (x - y)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have hu := unit_close x y hx
  have hd : ‖(‖y‖⁻¹ • y) - (‖x‖⁻¹ • x)‖ ≤ 1 / 80 := by
    refine hu.trans ?_
    rw [div_le_iff₀ hx0]
    nlinarith
  set u := ‖x‖⁻¹ • x with hu_def
  set w := ‖y‖⁻¹ • y with hw_def
  have hPu : P u = u := by rw [hu_def, map_smul, hPx]
  have hnu : ‖u‖ = 1 := by rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  have h1 : ‖P w‖ ≥ 79 / 80 := by
    have : P w = u + P (w - u) := by rw [map_sub, hPu]; abel
    have h2 : ‖u‖ ≤ ‖P w‖ + ‖P (w - u)‖ := by
      calc ‖u‖ = ‖P w - P (w - u)‖ := by rw [map_sub P w u, hPu]; congr 1; abel
        _ ≤ ‖P w‖ + ‖P (w - u)‖ := norm_sub_le _ _
    have h3 := hP (w - u)
    linarith
  have hyw : y = ‖y‖ • w := by
    rw [hw_def, smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]
  have : ‖P y‖ = ‖y‖ * ‖P w‖ := by
    conv_lhs => rw [hyw]
    rw [map_smul, norm_smul, norm_norm]
  rw [this]; nlinarith

end Geometry

/-! ### Constants of one dilation -/

/-- With `θ = 0.15/n`: `1 + 3θ² ≤ 1 + 0.07/n²`. -/
lemma one_add_three_theta_sq_le (n : ℕ) (hn : 1 ≤ n) :
    1 + 3 * (0.15 / (n : ℝ)) ^ 2 ≤ 1 + 0.07 / (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : 3 * (0.15 / (n : ℝ)) ^ 2 = 0.0675 / (n : ℝ) ^ 2 := by field_simp; norm_num
  rw [this]
  have : 0.0675 / (n : ℝ) ^ 2 ≤ 0.07 / (n : ℝ) ^ 2 := by
    gcongr; norm_num
  linarith

/-- The determinant factor of one dilation: `1 + (79/80)² ≥ 1.97`. -/
lemma det_factor_ge : (1.97 : ℝ) ≤ 1 + (79 / 80) ^ 2 := by norm_num

/-- The factor `1 + (79/80)²` is not below `1.97`, and `1.97 ≤ 1 + ρ²` whenever `79/80 ≤ ρ`. -/
lemma det_factor_of_le {ρ : ℝ} (h : 79 / 80 ≤ ρ) : (1.97 : ℝ) ≤ 1 + ρ ^ 2 := by
  nlinarith

/-- `e^{0.21} ≤ 1.44 = 1.2²`, and `e^{0.21} ≤ 1.22² = 1.4884`. -/
lemma exp_021_le : Real.exp 0.21 ≤ 1.44 := by
  have h : Real.exp (-0.21) ≥ 1 - 0.21 := by
    have := Real.add_one_le_exp (-0.21); linarith
  have hp : 0 < Real.exp 0.21 := Real.exp_pos _
  have : Real.exp 0.21 * Real.exp (-0.21) = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- `e^{0.105} ≤ 1.2`. -/
lemma exp_0105_le : Real.exp 0.105 ≤ 1.2 := by
  have h : Real.exp (-0.105) ≥ 1 - 0.105 := by
    have := Real.add_one_le_exp (-0.105); linarith
  have hp : 0 < Real.exp 0.105 := Real.exp_pos _
  have : Real.exp 0.105 * Real.exp (-0.105) = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- Product bound: `(1 + 0.07/n²)^J ≤ e^{0.21}` for `J ≤ 3 n²`, `n ≥ 1`. -/
lemma pow_le_exp (n J : ℕ) (hn : 1 ≤ n) (hJ : J ≤ 3 * n ^ 2) :
    (1 + 0.07 / (n : ℝ) ^ 2) ^ J ≤ Real.exp 0.21 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hJ' : (J : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by exact_mod_cast hJ
  have hx : (0 : ℝ) ≤ 0.07 / (n : ℝ) ^ 2 := by positivity
  calc (1 + 0.07 / (n : ℝ) ^ 2) ^ J
      ≤ (Real.exp (0.07 / (n : ℝ) ^ 2)) ^ J := by
        gcongr; linarith [Real.add_one_le_exp (0.07 / (n : ℝ) ^ 2)]
    _ = Real.exp (J * (0.07 / (n : ℝ) ^ 2)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 0.21 := by
        apply Real.exp_le_exp.2
        calc (J : ℝ) * (0.07 / (n : ℝ) ^ 2) ≤ 3 * (n : ℝ) ^ 2 * (0.07 / (n : ℝ) ^ 2) := by gcongr
          _ = 0.21 := by field_simp; norm_num

/-- Square-root form: after `J ≤ 3 n²` dilations the norm factor is at most `1.2`:
`(1 + 0.07/n²)^J ≤ 1.2²`, hence `√((1 + 0.07/n²)^J) ≤ 1.2`. -/
lemma pow_le_144 (n J : ℕ) (hn : 1 ≤ n) (hJ : J ≤ 3 * n ^ 2) :
    (1 + 0.07 / (n : ℝ) ^ 2) ^ J ≤ 1.2 ^ 2 := by
  have := pow_le_exp n J hn hJ
  have h2 := exp_021_le
  linarith

/-- The half-power form: `(1 + 0.07/n²)^{3n²/2} ≤ 1.2`, with the
exponent `3 n² / 2` as a real number. -/
lemma pow_half_le (n : ℕ) (hn : 1 ≤ n) :
    (1 + 0.07 / (n : ℝ) ^ 2) ^ ((3 * (n : ℝ) ^ 2) / 2) ≤ 1.2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (0 : ℝ) ≤ 0.07 / (n : ℝ) ^ 2 := by positivity
  have hb : (0 : ℝ) < 1 + 0.07 / (n : ℝ) ^ 2 := by linarith
  calc (1 + 0.07 / (n : ℝ) ^ 2) ^ ((3 * (n : ℝ) ^ 2) / 2)
      ≤ (Real.exp (0.07 / (n : ℝ) ^ 2)) ^ ((3 * (n : ℝ) ^ 2) / 2) := by
        apply Real.rpow_le_rpow hb.le _ (by positivity)
        linarith [Real.add_one_le_exp (0.07 / (n : ℝ) ^ 2)]
    _ = Real.exp (0.07 / (n : ℝ) ^ 2 * ((3 * (n : ℝ) ^ 2) / 2)) := by
        rw [← Real.exp_mul]
    _ = Real.exp 0.105 := by congr 1; field_simp; norm_num
    _ ≤ 1.2 := exp_0105_le

/-! ### The counting inequality -/

/-- The constant `h = 2^{(n+1)/2}`. -/
noncomputable def hC (n : ℕ) : ℝ := (2 : ℝ) ^ (((n : ℝ) + 1) / 2)

lemma hC_pos (n : ℕ) : 0 < hC n := by unfold hC; positivity

/-- `log (2 h √n) = ((n+3)/2) log 2 + (1/2) log n`. -/
lemma log_two_h_sqrt (n : ℕ) (hn : 1 ≤ n) :
    Real.log (2 * hC n * Real.sqrt n) = ((n + 3) / 2) * Real.log 2 + (1 / 2) * Real.log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  rw [Real.log_mul (by have := hC_pos n; positivity) hs.ne',
    Real.log_mul (by norm_num) (hC_pos n).ne', hC, Real.log_rpow (by norm_num),
    Real.log_sqrt hn'.le]
  ring

/-- Numerical bounds on logarithms. -/
lemma log_two_le : Real.log 2 ≤ 0.6932 := by
  have := Real.log_two_lt_d9; linarith

lemma log_197_ge : 0.6778 ≤ Real.log 1.97 := by
  have h2 : 0.6931 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h : Real.log (1.97 / 2) ≥ 1 - 1 / (1.97 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.97 / 2 by norm_num)
    simpa [one_div] using this
  have e : Real.log 1.97 = Real.log (1.97 / 2) + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have : (1 : ℝ) - 1 / (1.97 / 2) ≥ -0.0154 := by norm_num
  linarith

/-- **Counting inequality.** For all `n ≥ 2`, with `h = 2^{(n+1)/2}`:
`n log (2 h √n) ≤ 2 n² log 1.97`.
Proof: dividing by `n`, the left side is `((n+3)/2) log 2 + (1/2) log n`, which is at most
`0.3466 n + 1.04 + 0.5 (n - 1)` since `log n ≤ n - 1`, while the right side is at least `1.3558 n`;
the difference of the two sides is increasing in `n` and non-negative at `n = 2`. -/
theorem count_ineq (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * Real.log (2 * hC n * Real.sqrt n) ≤ 2 * (n : ℝ) ^ 2 * Real.log 1.97 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [log_two_h_sqrt n (by omega)]
  have h1 := log_two_le
  have h2 := log_197_ge
  have hl : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos hn0
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have key : ((n + 3) / 2) * Real.log 2 + (1 / 2) * Real.log n ≤ 2 * n * Real.log 1.97 := by
    nlinarith
  nlinarith

/-- `2 n² + 1 ≤ 3 n²` for `n ≥ 1`. -/
lemma two_sq_add_one_le (n : ℕ) (hn : 1 ≤ n) : 2 * n ^ 2 + 1 ≤ 3 * n ^ 2 := by nlinarith

/-- **Counting.** Let `n ≥ 2`, `0 ≤ r₀ ≤ n₁ ≤ n`, and suppose
`J log 1.97 ≤ r₀ log 1.2 + (n₁ - r₀) log (2 h √n)`. Then `J ≤ 2 n²`, so
`J + 1 ≤ 2 n² + 1 ≤ 3 n²`. -/
theorem count_bound (n n₁ r₀ J : ℕ) (hn : 2 ≤ n) (hr : r₀ ≤ n₁) (hn₁ : n₁ ≤ n)
    (hJ : (J : ℝ) * Real.log 1.97 ≤
      r₀ * Real.log 1.2 + ((n₁ : ℝ) - r₀) * Real.log (2 * hC n * Real.sqrt n)) :
    J ≤ 2 * n ^ 2 ∧ J + 1 ≤ 2 * n ^ 2 + 1 ∧ 2 * n ^ 2 + 1 ≤ 3 * n ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnn : (n₁ : ℝ) ≤ n := by exact_mod_cast hn₁
  have hrr : (r₀ : ℝ) ≤ n₁ := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  -- 2 h √n ≥ 1.2, so log 1.2 ≤ log (2 h √n) and log (2 h √n) ≥ 0
  have hge : (1.2 : ℝ) ≤ 2 * hC n * Real.sqrt n := by
    have h1 : (1 : ℝ) ≤ hC n := by
      unfold hC; apply Real.one_le_rpow (by norm_num); positivity
    have h2 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    nlinarith
  have hL : Real.log 1.2 ≤ Real.log (2 * hC n * Real.sqrt n) := Real.log_le_log (by norm_num) hge
  have hL0 : 0 ≤ Real.log (2 * hC n * Real.sqrt n) := le_trans (Real.log_nonneg (by norm_num)) hL
  have step1 : (r₀ : ℝ) * Real.log 1.2 + ((n₁ : ℝ) - r₀) * Real.log (2 * hC n * Real.sqrt n)
      ≤ (n : ℝ) * Real.log (2 * hC n * Real.sqrt n) := by
    nlinarith [mul_le_mul_of_nonneg_left hL hr0, mul_nonneg (sub_nonneg.2 (hnn.trans' hrr)) hL0,
      mul_nonneg (sub_nonneg.2 hnn) hL0]
  have h197 : 0 < Real.log 1.97 := Real.log_pos (by norm_num)
  have hc := count_ineq n hn
  have : (J : ℝ) * Real.log 1.97 ≤ 2 * (n : ℝ) ^ 2 * Real.log 1.97 := by linarith
  have hJ2 : (J : ℝ) ≤ 2 * (n : ℝ) ^ 2 := le_of_mul_le_mul_right this h197
  have hJ3 : J ≤ 2 * n ^ 2 := by exact_mod_cast hJ2
  exact ⟨hJ3, by omega, two_sq_add_one_le n (by omega)⟩

end U12Q1
