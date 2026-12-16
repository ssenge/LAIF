import Mathlib
import U04T1_Product

/-!
# Parameter arithmetic for the product circuit

`n` is the input size, `k ∈ {1,2}` the number of extra elements, `D0 = ⌈√n⌉`, `d = D0 - k` the
number of primes, each of at most `31 d` bits, and `2^l` the least power of two at least `d`.
-/

namespace U04T1

open Circ

/-- The parameters of the construction. -/
structure Params (n k d D0 l : ℕ) : Prop where
  hn : 115600 ≤ n
  hk : 1 ≤ k ∧ k ≤ 2
  hD0 : D0 = ⌈Real.sqrt n⌉₊
  hd : d = D0 - k
  hl : d ≤ 2 ^ l ∧ 2 ^ l < 2 * d

theorem Params.sqrt_bounds {n k d D0 l : ℕ} (h : Params n k d D0 l) :
    Real.sqrt n - 2 ≤ d ∧ (d : ℝ) < Real.sqrt n := by
  obtain ⟨hn, ⟨hk1, hk2⟩, hD0, hd, -⟩ := h
  have hs : (340 : ℝ) ≤ Real.sqrt n := by
    rw [show (340 : ℝ) = Real.sqrt (340 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 340 ^ 2 ≤ n))
  have h1 : Real.sqrt n ≤ D0 := by rw [hD0]; exact Nat.le_ceil _
  have h2 : (D0 : ℝ) < Real.sqrt n + 1 := by rw [hD0]; exact Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hDk : k ≤ D0 := by
    have : (340 : ℝ) ≤ D0 := le_trans hs h1
    have : 340 ≤ D0 := by exact_mod_cast this
    omega
  have hd' : (d : ℝ) = D0 - k := by rw [hd]; push_cast [Nat.cast_sub hDk]; ring
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk2' : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
  constructor <;> linarith

/-- With `L = log₂ n`: `x = 31 d 2^l` lies strictly between `n` and `62 n`, and `l + 1 ≤ L`. -/
theorem Params.x_bounds {n k d D0 l : ℕ} (h : Params n k d D0 l) :
    (n : ℝ) < 31 * d * 2 ^ l ∧ (31 * d * 2 ^ l : ℝ) < 62 * n ∧
      ((l : ℝ) + 1) ≤ Real.logb 2 n ∧ 16 ≤ Real.logb 2 n := by
  obtain ⟨hs1, hs2⟩ := h.sqrt_bounds
  obtain ⟨hdl, hld⟩ := h.hl
  have hn : (115600 : ℝ) ≤ n := by exact_mod_cast h.hn
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
  have hs : (340 : ℝ) ≤ Real.sqrt n := by nlinarith [Real.sqrt_nonneg n]
  have hdl' : (d : ℝ) ≤ 2 ^ l := by exact_mod_cast hdl
  have hld' : (2 : ℝ) ^ l < 2 * d := by exact_mod_cast hld
  have hd0 : (0 : ℝ) < d := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos hd0 hd0]
  · nlinarith
  · have hpow : (2 : ℝ) ^ (l + 1) ≤ n := by
      rw [pow_succ]; nlinarith
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    rw [show ((l : ℝ) + 1) = ((l + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact hpow
  · rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    have : (65536 : ℝ) ≤ n := by linarith
    norm_num
    exact_mod_cast this

/-- The size of the product circuit at the parameters is `O(n log² n)`. -/
theorem Params.size_arith {n k d D0 l : ℕ} (h : Params n k d D0 l) (c : ℝ) (hc : 0 ≤ c) :
    c * (31 * d * 2 ^ l : ℕ) * (l + 1) * Real.logb 2 (31 * d * 2 ^ l : ℕ) ≤
      87 * c * n * (Real.logb 2 n) ^ 2 := by
  obtain ⟨b1, b2, b3, b4⟩ := h.x_bounds
  have hn : (115600 : ℝ) ≤ n := by exact_mod_cast h.hn
  push_cast
  set L := Real.logb 2 (n : ℝ)
  set x : ℝ := 31 * d * 2 ^ l
  have hx0 : 0 < x := by linarith
  have hlog : Real.logb 2 x ≤ 1.4 * L := by
    have : Real.logb 2 x ≤ Real.logb 2 (62 * n) :=
      Real.logb_le_logb_of_le (by norm_num) hx0 b2.le
    rw [Real.logb_mul (by norm_num : (62 : ℝ) ≠ 0) (ne_of_gt (by linarith : (0 : ℝ) < n))] at this
    have h62 : Real.logb 2 (62 : ℝ) ≤ 6 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
    linarith
  have hlpos : 0 ≤ (l : ℝ) + 1 := by positivity
  have hLpos : 0 ≤ L := by linarith
  have e1 : x * ((l : ℝ) + 1) * Real.logb 2 x ≤ (62 * n) * L * (1.4 * L) := by
    have : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) (by linarith)
    calc x * ((l : ℝ) + 1) * Real.logb 2 x ≤ (62 * n) * L * Real.logb 2 x := by
          apply mul_le_mul_of_nonneg_right _ this
          exact mul_le_mul b2.le b3 hlpos (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  have := mul_le_mul_of_nonneg_left e1 hc
  nlinarith [mul_nonneg hc (mul_nonneg (by linarith : (0:ℝ) ≤ n) (sq_nonneg L))]

end U04T1
