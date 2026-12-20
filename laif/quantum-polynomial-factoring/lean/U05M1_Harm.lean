import Mathlib

/-!
Harmonic-type sums with logarithmic weights, and a counting form of the
second-moment tail bound.
-/

namespace U05M1
open Finset

/-- For `x ≥ 2`: `1/x ≤ log x - log (x - 1) ≤ 1/(x - 1)`. -/
theorem log_step {x : ℝ} (hx : 2 ≤ x) :
    1 / x ≤ Real.log x - Real.log (x - 1) ∧ Real.log x - Real.log (x - 1) ≤ 1 / (x - 1) := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x - 1 := by linarith
  have hq : 0 < x / (x - 1) := by positivity
  have hl : Real.log (x / (x - 1)) = Real.log x - Real.log (x - 1) :=
    Real.log_div h0.ne' h1.ne'
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hq
    rw [hl] at this
    have e : 1 - (x / (x - 1))⁻¹ = 1 / x := by
      field_simp
      ring
    linarith
  · have := Real.log_le_sub_one_of_pos hq
    rw [hl] at this
    have e : x / (x - 1) - 1 = 1 / (x - 1) := by
      field_simp
      ring
    linarith

/-- Weighted harmonic estimate, first power of the logarithm. -/
theorem harm1_aux (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, Real.log d / d ≤ Real.log n ^ 2 / 2 + 1 / 2 - 1 / (2 * n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hx : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast; linarith
    obtain ⟨h1, h2⟩ := log_step hx
    set x : ℝ := ((n + 1 : ℕ) : ℝ) with hxdef
    have hxn : x - 1 = (n : ℝ) := by rw [hxdef]; push_cast; ring
    rw [hxn] at h1 h2
    set a := Real.log n with ha
    set b := Real.log x with hb
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have ha0 : 0 ≤ a := Real.log_natCast_nonneg n
    have hab : a ≤ b := by
      have : 0 < 1 / x := by positivity
      linarith
    have hx0 : 0 < x := by linarith
    have hn0 : (0 : ℝ) < n := by linarith
    -- b / x ≤ (b² - a²)/2 + (b - a)/(2x)
    have k1 : b / x ≤ (b ^ 2 - a ^ 2) / 2 + (b - a) / (2 * x) := by
      have : (b - a) * (a + b) / 2 ≥ (1 / x) * (a + b) / 2 := by
        have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ a + b)
        linarith
      have e : (b - a) / (2 * x) = (b - a) * (1 / (2 * x)) := by ring
      have e2 : b / x = (1 / x) * (a + b) / 2 + (b - a) / (2 * x) := by
        field_simp
        ring
      nlinarith [this, e2]
    have k2 : (b - a) / (2 * x) ≤ 1 / (2 * n) - 1 / (2 * x) := by
      have h3 : (b - a) / (2 * x) ≤ (1 / (n : ℝ)) / (2 * x) :=
        div_le_div_of_nonneg_right h2 (by positivity)
      have e : (1 / (n : ℝ)) / (2 * x) = 1 / (2 * n) - 1 / (2 * x) := by
        have : x = n + 1 := by rw [hxdef]; push_cast; ring
        rw [this]
        field_simp
        ring
      linarith
    calc _ ≤ a ^ 2 / 2 + 1 / 2 - 1 / (2 * n) + b / x := by linarith
      _ ≤ _ := by linarith

theorem harm1_le (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, Real.log d / d ≤ Real.log n ^ 2 / 2 + 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have := harm1_aux n h
    have : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    linarith

/-- Weighted harmonic estimate, second power of the logarithm. -/
theorem harm2_aux (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, Real.log d ^ 2 / d ≤
      Real.log n ^ 3 / 3 + 2 - (Real.log n + 2) / n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hx : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast; linarith
    obtain ⟨h1, h2⟩ := log_step hx
    set x : ℝ := ((n + 1 : ℕ) : ℝ) with hxdef
    have hxn : x - 1 = (n : ℝ) := by rw [hxdef]; push_cast; ring
    rw [hxn] at h1 h2
    set a := Real.log n with ha
    set b := Real.log x with hb
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have ha0 : 0 ≤ a := Real.log_natCast_nonneg n
    have hx0 : 0 < x := by linarith
    have hn0 : (0 : ℝ) < n := by linarith
    have hxe : x = n + 1 := by rw [hxdef]; push_cast; ring
    have hab : a ≤ b := by
      have : 0 < 1 / x := by positivity
      linarith
    have hb0 : 0 ≤ b := by linarith
    set δ := b - a with hδ
    have hδ1 : 1 / x ≤ δ := h1
    have hδ2 : δ ≤ 1 / n := h2
    -- b^2/x ≤ (b^3 - a^3)/3 + b δ / x
    have k1 : b ^ 2 / x ≤ (b ^ 3 - a ^ 3) / 3 + b * δ / x := by
      have e : b ^ 3 - a ^ 3 = δ * (a ^ 2 + a * b + b ^ 2) := by rw [hδ]; ring
      have hq : 0 ≤ a ^ 2 + a * b + b ^ 2 := by positivity
      have h3 : (1 / x) * (a ^ 2 + a * b + b ^ 2) ≤ δ * (a ^ 2 + a * b + b ^ 2) :=
        mul_le_mul_of_nonneg_right hδ1 hq
      have e2 : a = b - δ := by rw [hδ]; ring
      have h4 : 3 * b ^ 2 - 3 * b * δ ≤ a ^ 2 + a * b + b ^ 2 := by
        rw [e2]; nlinarith [sq_nonneg δ]
      have h5 : (1 / x) * (3 * b ^ 2 - 3 * b * δ) ≤ (1 / x) * (a ^ 2 + a * b + b ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have e3 : b ^ 2 / x = (1 / x) * (3 * b ^ 2 - 3 * b * δ) / 3 + b * δ / x := by
        field_simp
        ring
      rw [e, e3]
      linarith
    have k2 : b * δ / x ≤ (a + 2) / n - (b + 2) / x := by
      have hd : x * δ ≤ 2 := by
        have : x * δ ≤ x * (1 / n) := mul_le_mul_of_nonneg_left hδ2 hx0.le
        have e : x * (1 / (n : ℝ)) = 1 + 1 / n := by rw [hxe]; field_simp
        have : 1 / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn0]; exact hn1
        linarith
      have hbd : b * δ / x ≤ b / (x * n) := by
        rw [div_le_div_iff₀ hx0 (by positivity)]
        have : δ * n ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hδ2 hn0.le
          rwa [one_div, inv_mul_cancel₀ hn0.ne'] at this
        nlinarith [mul_nonneg hb0 hx0.le]
      have e : (a + 2) / n - (b + 2) / x - b / (x * n) = (2 - x * δ) / (x * n) := by
        have : a = b - δ := by rw [hδ]; ring
        rw [this, hxe]
        field_simp
        ring
      have : 0 ≤ (2 - x * δ) / (x * n) := by
        apply div_nonneg (by linarith) (by positivity)
      linarith
    calc _ ≤ a ^ 3 / 3 + 2 - (a + 2) / n + b ^ 2 / x := by linarith
      _ ≤ _ := by linarith

theorem harm2_le (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, Real.log d ^ 2 / d ≤ Real.log n ^ 3 + 1 := by
  have hl2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  by_cases h4 : 4 ≤ n
  · have h := harm2_aux n (by omega)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog : Real.log 4 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast h4)
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    set L := Real.log n
    have hL : 1.38 ≤ L := by linarith
    have hpos : 0 ≤ (L + 2) / n := by positivity
    have hc : 1 ≤ 2 * L ^ 3 / 3 := by nlinarith [sq_nonneg L]
    linarith
  · interval_cases n
    · simp
    · simp
    · have : Real.log 3 ≥ 1 := by
        rw [ge_iff_le, Real.le_log_iff_exp_le (by norm_num)]
        have := Real.exp_one_lt_d9
        linarith
      have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      simp [Finset.sum_Icc_succ_top]
      have p : 0 < Real.log 2 := by linarith
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3), pow_pos p 3]
    · have : Real.log 3 ≥ 1 := by
        rw [ge_iff_le, Real.le_log_iff_exp_le (by norm_num)]
        have := Real.exp_one_lt_d9
        linarith
      have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      simp [Finset.sum_Icc_succ_top]
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]

/-- Counting Chebyshev inequality. -/
theorem count_tail_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (Y : Ω → ℝ) (m v lam : ℝ)
    (hlam : 0 < lam) (hv : ∑ x, (Y x - m) ^ 2 ≤ v) :
    (((Finset.univ.filter fun x => lam ≤ Y x - m).card : ℕ) : ℝ) ≤ v / lam ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  calc _ = ∑ _x ∈ Finset.univ.filter (fun x => lam ≤ Y x - m), lam ^ 2 := by simp [mul_comm]
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x => lam ≤ Y x - m), (Y x - m) ^ 2 := by
        apply Finset.sum_le_sum
        intro x hx
        have := (Finset.mem_filter.mp hx).2
        nlinarith
    _ ≤ ∑ x, (Y x - m) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)
    _ ≤ v := hv

end U05M1
