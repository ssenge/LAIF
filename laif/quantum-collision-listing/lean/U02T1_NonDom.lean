import Mathlib

/-!
# Neither bound of Theorem 1 is smaller for all inputs

`BA N K S = N^{2/3} (1+K)^{1/3} + N^{1/2} K^{3/4} + √N S` (walk reused over the classes) and
`BB N L S = N^{2/3} (1+L)^{2/3} + √N S` (a new walk for each class), where `K` is the number of colliding
pairs, `L` the number of classes and `S = Σ_u √c_u`.

* One class of `c = N^{0.3}` elements: `BB` is smaller by a polynomial factor.
* `L = K = N^{0.1}` classes of two elements: `BA` is smaller by a polynomial factor.
-/

namespace U02T1

open Real

/-- The bound of the first algorithm. -/
noncomputable def BA (N K S : ℝ) : ℝ :=
  N ^ ((2 : ℝ) / 3) * (1 + K) ^ ((1 : ℝ) / 3) + √N * K ^ ((3 : ℝ) / 4) + √N * S

/-- The bound of the second algorithm. -/
noncomputable def BB (N L S : ℝ) : ℝ :=
  N ^ ((2 : ℝ) / 3) * (1 + L) ^ ((2 : ℝ) / 3) + √N * S

theorem rp {x : ℝ} (hx : 0 ≤ x) (n m : ℕ) (q : ℝ) (h : (n : ℝ) * q = m) : (x ^ n) ^ q = x ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, h, Real.rpow_natCast]

theorem sqrt_pow_even {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √(x ^ (2 * n)) = x ^ n := by
  rw [pow_mul', Real.sqrt_sq (by positivity)]

/-- One class with `c = u^18` elements, `N = u^60`: the second bound is smaller than the first by any
prescribed factor. -/
theorem nondom_one_class (M : ℝ) :
    ∃ u0 : ℝ, 1 ≤ u0 ∧ ∀ u : ℝ, u0 ≤ u →
      M * BB (u ^ 60) 1 (√(u ^ 18)) < BA (u ^ 60) ((u ^ 18) * (u ^ 18 - 1) / 2) (√(u ^ 18)) := by
  refine ⟨24 * |M| + 2, by nlinarith [abs_nonneg M], fun u hu => ?_⟩
  have hu1 : 1 ≤ u := by nlinarith [abs_nonneg M]
  have hu0 : 0 ≤ u := by linarith
  have e1 : (u ^ 60) ^ ((2 : ℝ) / 3) = u ^ 40 := rp hu0 60 40 _ (by norm_num)
  have e2 : √(u ^ 60) = u ^ 30 := sqrt_pow_even hu0 30
  have e3 : √(u ^ 18) = u ^ 9 := sqrt_pow_even hu0 9
  have hc : u ^ 36 / 16 ≤ (u ^ 18) * (u ^ 18 - 1) / 2 := by
    have : 2 ≤ u ^ 18 := by
      have h2 : 2 ≤ u := by nlinarith [abs_nonneg M]
      exact h2.trans (le_self_pow₀ hu1 (by norm_num))
    have h36 : u ^ 36 = u ^ 18 * u ^ 18 := by ring
    nlinarith
  have hK : u ^ 27 / 8 ≤ ((u ^ 18) * (u ^ 18 - 1) / 2) ^ ((3 : ℝ) / 4) := by
    have h1 : (u ^ 9 / 2) ^ 4 ≤ (u ^ 18) * (u ^ 18 - 1) / 2 := by
      calc (u ^ 9 / 2) ^ 4 = u ^ 36 / 16 := by ring
        _ ≤ _ := hc
    have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [rp (by positivity) 4 3 _ (by norm_num)] at this
    calc u ^ 27 / 8 = (u ^ 9 / 2) ^ 3 := by ring
      _ ≤ _ := this
  have e4 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 := by
    calc (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by simp
  have h11 : (1 + (1 : ℝ)) = 2 := by norm_num
  unfold BA BB
  rw [e1, e2, e3, h11]
  have hpos : 0 ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hB : (u ^ 40 * (2 : ℝ) ^ ((2 : ℝ) / 3) + u ^ 30 * u ^ 9) ≤ 3 * u ^ 40 := by
    have : u ^ 30 * u ^ 9 ≤ u ^ 40 := by
      have : u ^ 39 ≤ u ^ 40 := pow_le_pow_right₀ hu1 (by norm_num)
      nlinarith
    nlinarith [pow_pos (by linarith : (0:ℝ) < u) 40, mul_le_mul_of_nonneg_left e4 (by positivity : (0:ℝ) ≤ u ^ 40)]
  have hA : u ^ 30 * (u ^ 27 / 8) ≤ u ^ 30 * ((u ^ 18 * (u ^ 18 - 1) / 2) ^ ((3 : ℝ) / 4)) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  have hbase : 0 ≤ 1 + u ^ 18 * (u ^ 18 - 1) / 2 := by
    have : 1 ≤ u ^ 18 := one_le_pow₀ hu1
    nlinarith
  have hnonneg1 : 0 ≤ u ^ 40 * (1 + (u ^ 18 * (u ^ 18 - 1) / 2)) ^ ((1 : ℝ) / 3) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hbase _)
  have hnonneg2 : 0 ≤ u ^ 30 * u ^ 9 := by positivity
  have hu17 : 24 * |M| < u ^ 17 := by
    have : u ≤ u ^ 17 := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ 17 := pow_le_pow_right₀ hu1 (by norm_num)
    linarith
  have h57 : u ^ 30 * (u ^ 27 / 8) = u ^ 57 / 8 := by ring
  have h57' : u ^ 57 = u ^ 40 * u ^ 17 := by ring
  have hu40 : 0 < u ^ 40 := by positivity
  have hBnn : 0 ≤ 2 * u ^ 40 + u ^ 39 := by positivity
  have hMB : M * (u ^ 40 * 2 ^ ((2 : ℝ) / 3) + u ^ 30 * u ^ 9)
      ≤ |M| * (u ^ 40 * 2 ^ ((2 : ℝ) / 3) + u ^ 30 * u ^ 9) :=
    mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)
  nlinarith [mul_lt_mul_of_pos_left hu17 hu40, mul_le_mul_of_nonneg_left hB (abs_nonneg M)]

/-- `L = K = v^12` classes of two elements, `N = v^120`: the first bound is smaller than the second by
any prescribed factor. -/
theorem nondom_many_pairs (M : ℝ) :
    ∃ v0 : ℝ, 1 ≤ v0 ∧ ∀ v : ℝ, v0 ≤ v →
      M * BA (v ^ 120) (v ^ 12) (v ^ 12 * √2) < BB (v ^ 120) (v ^ 12) (v ^ 12 * √2) := by
  refine ⟨5 * |M| + 2, by nlinarith [abs_nonneg M], fun v hv => ?_⟩
  have hv1 : 1 ≤ v := by nlinarith [abs_nonneg M]
  have hv0 : 0 ≤ v := by linarith
  have e1 : (v ^ 120) ^ ((2 : ℝ) / 3) = v ^ 80 := rp hv0 120 80 _ (by norm_num)
  have e2 : √(v ^ 120) = v ^ 60 := sqrt_pow_even hv0 60
  have e3 : (v ^ 12) ^ ((3 : ℝ) / 4) = v ^ 9 := rp hv0 12 9 _ (by norm_num)
  have e4 : (1 + v ^ 12) ^ ((1 : ℝ) / 3) ≤ 2 * v ^ 4 := by
    have h1 : 1 + v ^ 12 ≤ (2 * v ^ 4) ^ 3 := by
      have : 1 ≤ v ^ 12 := one_le_pow₀ hv1
      nlinarith [pow_pos (by linarith : (0:ℝ) < v) 12]
    have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [rp (by positivity) 3 1 _ (by norm_num)] at this
    simpa using this
  have e5 : v ^ 8 ≤ (1 + v ^ 12) ^ ((2 : ℝ) / 3) := by
    have h1 : v ^ 12 ≤ 1 + v ^ 12 := by linarith
    have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [rp hv0 12 8 _ (by norm_num)] at this
    exact this
  have e6 : √2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  have e6' : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg _
  have hs2 : (1 : ℝ) ≤ √2 := by
    exact Real.le_sqrt_of_sq_le (by norm_num)
  unfold BA BB
  rw [e1, e2, e3]
  have hv12 : 0 < v ^ 12 := by positivity
  have hA : v ^ 80 * (1 + v ^ 12) ^ ((1 : ℝ) / 3) + v ^ 60 * v ^ 9 + v ^ 60 * (v ^ 12 * √2) ≤ 5 * v ^ 84 := by
    have h1 : v ^ 80 * (1 + v ^ 12) ^ ((1 : ℝ) / 3) ≤ v ^ 80 * (2 * v ^ 4) :=
      mul_le_mul_of_nonneg_left e4 (by positivity)
    have h2 : v ^ 60 * v ^ 9 ≤ v ^ 84 := by
      have : v ^ 69 ≤ v ^ 84 := pow_le_pow_right₀ hv1 (by norm_num)
      nlinarith
    have h3 : v ^ 60 * (v ^ 12 * √2) ≤ 2 * v ^ 84 := by
      have : v ^ 72 ≤ v ^ 84 := pow_le_pow_right₀ hv1 (by norm_num)
      have h4 : v ^ 60 * (v ^ 12 * √2) ≤ v ^ 60 * (v ^ 12 * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e6 hv12.le) (by positivity)
      nlinarith
    nlinarith
  have hB : v ^ 80 * v ^ 8 ≤ v ^ 80 * (1 + v ^ 12) ^ ((2 : ℝ) / 3) + v ^ 60 * (v ^ 12 * √2) := by
    have := mul_le_mul_of_nonneg_left e5 (by positivity : (0 : ℝ) ≤ v ^ 80)
    have : 0 ≤ v ^ 60 * (v ^ 12 * √2) := by positivity
    nlinarith
  have hv4 : 5 * |M| < v ^ 4 := by
    have : v ≤ v ^ 4 := by
      calc v = v ^ 1 := (pow_one v).symm
        _ ≤ v ^ 4 := pow_le_pow_right₀ hv1 (by norm_num)
    linarith
  have h88 : v ^ 80 * v ^ 8 = v ^ 84 * v ^ 4 := by ring
  have hpos : 0 < v ^ 84 := by positivity
  have hAnn : 0 ≤ v ^ 80 * (1 + v ^ 12) ^ ((1 : ℝ) / 3) + v ^ 60 * v ^ 9 + v ^ 60 * (v ^ 12 * √2) := by
    positivity
  have hMA := mul_le_mul_of_nonneg_right (le_abs_self M) hAnn
  nlinarith [mul_lt_mul_of_pos_left hv4 hpos, mul_le_mul_of_nonneg_left hA (abs_nonneg M)]

end U02T1
