import CollListMain

/-!
# Algorithm B: a new walk for each class

For `N ≥ 512` and `1 ≤ g < √N` let `x = N^{2/3} / g^{1/3}` and let `r` be a walk size with
`x ≤ r ≤ 2 x` (the ceiling of `x`). One stage costs
`g r + g √r + N √(g/r) + N/√r ≤ 6 N^{2/3} g^{2/3}`, and the stages `g = 1, 2, 4, …, 2^G` add up to at most
`18 N^{2/3} (2^G)^{2/3}`.
-/

namespace U02T1

open Finset Real

theorem algB_stage {N g r : ℝ} (hN : 512 ≤ N) (hg : 1 ≤ g) (hgN : g < √N)
    (hr1 : N ^ ((2 : ℝ) / 3) / g ^ ((1 : ℝ) / 3) ≤ r)
    (hr2 : r ≤ 2 * (N ^ ((2 : ℝ) / 3) / g ^ ((1 : ℝ) / 3))) :
    g * r + g * √r + N * √(g / r) + N / √r ≤ 6 * (N ^ ((2 : ℝ) / 3) * g ^ ((2 : ℝ) / 3)) := by
  have hN0 : 0 < N := by linarith
  have hg0 : 0 < g := by linarith
  -- cube roots
  set a := N ^ ((1 : ℝ) / 3) with ha
  set b := g ^ ((1 : ℝ) / 3) with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hNa : N = a ^ 3 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hgb : g = b ^ 3 := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hg0.le]; norm_num
  have hN23 : N ^ ((2 : ℝ) / 3) = a ^ 2 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hg23 : g ^ ((2 : ℝ) / 3) = b ^ 2 := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hg0.le]; norm_num
  rw [hN23] at hr1 hr2
  rw [hN23, hg23]
  have ha1 : 8 ≤ a := by
    by_contra h
    push_neg at h
    nlinarith [pow_lt_pow_left₀ h ha0.le (by norm_num : (3:ℕ) ≠ 0)]
  have hb1 : 1 ≤ b := by
    by_contra h
    push_neg at h
    nlinarith [pow_lt_pow_left₀ h hb0.le (by norm_num : (3:ℕ) ≠ 0)]
  have hg2 : g ^ 2 < N := by
    have := Real.sq_sqrt hN0.le
    nlinarith [Real.sqrt_nonneg N]
  have hb2 : b ^ 2 < a := by
    by_contra h
    push_neg at h
    have : a ^ 3 ≤ (b ^ 2) ^ 3 := pow_le_pow_left₀ ha0.le h 3
    rw [hgb, hNa] at hg2
    nlinarith
  have hba : b ≤ a := by nlinarith
  rw [hgb] at hgN ⊢
  rw [hNa] at hN hgN ⊢
  set x := a ^ 2 / b with hx
  have hx0 : 0 < x := by positivity
  have hr0 : 0 < r := lt_of_lt_of_le hx0 hr1
  have hxb : x * b = a ^ 2 := by rw [hx]; field_simp
  -- the four terms
  have T1 : b ^ 3 * r ≤ 2 * (a ^ 2 * b ^ 2) := by
    have : b ^ 3 * r ≤ b ^ 3 * (2 * x) := mul_le_mul_of_nonneg_left hr2 (by positivity)
    nlinarith [hxb]
  have T2 : b ^ 3 * √r ≤ 2 * (a ^ 2 * b ^ 2) := by
    have hs : √r ≤ 2 * a ^ 2 / b := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc r ≤ 2 * x := hr2
        _ ≤ (2 * a ^ 2 / b) ^ 2 := by
          rw [hx, div_pow, mul_pow, le_div_iff₀ (by positivity)]
          have h1 : b ≤ 2 * a ^ 2 := by nlinarith
          field_simp
          nlinarith [mul_pos ha0 hb0, pow_pos ha0 4, pow_pos hb0 2]
    calc b ^ 3 * √r ≤ b ^ 3 * (2 * a ^ 2 / b) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 2 * (a ^ 2 * b ^ 2) := by field_simp
  have T3 : a ^ 3 * √(b ^ 3 / r) ≤ a ^ 2 * b ^ 2 := by
    have hs : √(b ^ 3 / r) ≤ b ^ 2 / a := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hr0, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : a ^ 2 / b ≤ r := hr1
      rw [div_le_iff₀ hb0] at this
      nlinarith [pow_pos hb0 3, pow_pos ha0 2]
    calc a ^ 3 * √(b ^ 3 / r) ≤ a ^ 3 * (b ^ 2 / a) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = a ^ 2 * b ^ 2 := by field_simp
  have T4 : a ^ 3 / √r ≤ a ^ 2 * b ^ 2 := by
    have hs : a / b ^ 2 ≤ √r := by
      apply Real.le_sqrt_of_sq_le
      calc (a / b ^ 2) ^ 2 = a ^ 2 / b ^ 4 := by field_simp
        _ ≤ a ^ 2 / b := by
          apply div_le_div_of_nonneg_left (by positivity) hb0
          nlinarith [pow_le_pow_right₀ hb1 (by norm_num : 1 ≤ 4)]
        _ ≤ r := hr1
    have hsr : 0 < √r := Real.sqrt_pos.2 hr0
    rw [div_le_iff₀ hsr]
    have : a ^ 3 ≤ a ^ 2 * b ^ 2 * (a / b ^ 2) := by field_simp; nlinarith
    calc a ^ 3 ≤ a ^ 2 * b ^ 2 * (a / b ^ 2) := this
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  nlinarith

/-- Geometric sum of the stages of Algorithm B, ratio at least `3/2`. -/
theorem geometric_rate32 (p : ℝ) (hp : 2 / 3 ≤ p) (G : ℕ) :
    ∑ i ∈ range (G + 1), ((2 : ℝ) ^ i) ^ p ≤ 3 * ((2 : ℝ) ^ G) ^ p := by
  have hratio : (3 : ℝ) / 2 ≤ 2 ^ p := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp)
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) / 3 * ↑(3 : ℕ) = 2 by norm_num]
    norm_num
  induction G with
  | zero => norm_num
  | succ G ih =>
    rw [sum_range_succ, pow_succ (2 : ℝ) G, Real.mul_rpow (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ ((2 : ℝ) ^ G) ^ p)]

/-- **Result B, stage sum.** -/
theorem algB_sum {N : ℝ} (hN : 512 ≤ N) (G : ℕ) (hG : (2 : ℝ) ^ G < √N)
    (r : ℕ → ℝ)
    (hr1 : ∀ i ≤ G, N ^ ((2 : ℝ) / 3) / ((2 : ℝ) ^ i) ^ ((1 : ℝ) / 3) ≤ r i)
    (hr2 : ∀ i ≤ G, r i ≤ 2 * (N ^ ((2 : ℝ) / 3) / ((2 : ℝ) ^ i) ^ ((1 : ℝ) / 3))) :
    ∑ i ∈ range (G + 1), ((2 : ℝ) ^ i * r i + (2 : ℝ) ^ i * √(r i) + N * √((2 : ℝ) ^ i / r i)
        + N / √(r i))
      ≤ 18 * (N ^ ((2 : ℝ) / 3) * ((2 : ℝ) ^ G) ^ ((2 : ℝ) / 3)) := by
  have hstage : ∀ i ∈ range (G + 1), (2 : ℝ) ^ i * r i + (2 : ℝ) ^ i * √(r i)
      + N * √((2 : ℝ) ^ i / r i) + N / √(r i)
      ≤ 6 * (N ^ ((2 : ℝ) / 3) * ((2 : ℝ) ^ i) ^ ((2 : ℝ) / 3)) := by
    intro i hi
    have hiG : i ≤ G := by simpa [Nat.lt_succ_iff] using hi
    refine algB_stage hN (one_le_pow₀ (by norm_num)) ((pow_le_pow_right₀ (by norm_num) hiG).trans_lt hG)
      (hr1 i hiG) (hr2 i hiG)
  refine (sum_le_sum hstage).trans ?_
  rw [← mul_sum, ← mul_sum]
  have := geometric_rate32 (2 / 3) le_rfl G
  have hN0 : 0 ≤ N ^ ((2 : ℝ) / 3) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hN0]

/-! ## Non-vacuity -/

/-- `N = 2^18`, `g = 1`: the walk size `r = 2^12 = N^{2/3}` satisfies the hypotheses and the bound. -/
theorem algB_stage_content :
    (1 : ℝ) * 4096 + 1 * √4096 + 2 ^ 18 * √(1 / 4096) + 2 ^ 18 / √4096
      ≤ 6 * (((2 : ℝ) ^ 18) ^ ((2 : ℝ) / 3) * 1 ^ ((2 : ℝ) / 3)) := by
  have h : ((2 : ℝ) ^ 18) ^ ((2 : ℝ) / 3) = 4096 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h64 : √(4096 : ℝ) = 64 := by
    rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h64' : √(1 / 4096 : ℝ) = 1 / 64 := by
    rw [show (1 / 4096 : ℝ) = (1 / 64) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h, h64, h64']
  norm_num

/-- The stage hypotheses hold in this instance: `N = 2^18`, `g = 1`, `r = 4096`. -/
theorem algB_stage_hyps :
    (512 : ℝ) ≤ 2 ^ 18 ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) < √(2 ^ 18) := by
  refine ⟨by norm_num, le_rfl, ?_⟩
  rw [show ((2 : ℝ) ^ 18) = 512 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Without the upper bound `r ≤ 2 N^{2/3}/g^{1/3}` the stage bound fails: take
`N = 2^18`, `g = 1`, `r = 2^18`. -/
theorem algB_stage_needs_r :
    ¬ ((1 : ℝ) * 2 ^ 18 + 1 * √(2 ^ 18) + 2 ^ 18 * √(1 / 2 ^ 18) + 2 ^ 18 / √(2 ^ 18)
      ≤ 6 * (((2 : ℝ) ^ 18) ^ ((2 : ℝ) / 3) * 1 ^ ((2 : ℝ) / 3))) := by
  have h : ((2 : ℝ) ^ 18) ^ ((2 : ℝ) / 3) = 4096 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h]
  have : (0 : ℝ) ≤ √(2 ^ 18) := Real.sqrt_nonneg _
  have h2 : (0 : ℝ) ≤ 2 ^ 18 * √(1 / 2 ^ 18) := by positivity
  have h3 : (0 : ℝ) ≤ 2 ^ 18 / √(2 ^ 18) := by positivity
  norm_num

end U02T1
