import Mathlib
import Histogram.Few
import Histogram.ExactCost

/-!
# Theorem 3: the cost bound

On every good path the cost is at most
`⌈K₁ √(n V) (log₂ n + 1) + K₂ √n (log₂ n + 1)²⌉` with `V` the number of valleys,
`K₁ = 40 c₂ c₆ + 12 c₂ c₄ + 9 c₂ + 7` and `K₂ = c₇ (3 c₄² + 4 c₄ + 1)`.
-/

namespace Histogram

open QueryModel QueryModel.Prog Finset
open scoped ENNReal Classical

theorem core_bound3 {c₂ : ℝ} (hc₂ : 0 ≤ c₂) {n w G : ℕ} (hw : 1 ≤ w) (hwn : w ≤ n) (hG : 1 ≤ G) :
    Real.sqrt (numMult n w) * stairE3 c₂ G w ≤ 8 * c₂ * Real.sqrt (n * G) ∧
    stairE3 c₂ G w ≤ 6 * c₂ * Real.sqrt (n * G) := by
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hwn' : (w : ℝ) ≤ n := by exact_mod_cast hwn
  have hG' : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have hwpos : (0 : ℝ) < w := by linarith
  have hnw : (1 : ℝ) ≤ n / w := (one_le_div hwpos).2 hwn'
  have hN : (numMult n w : ℝ) ≤ 2 * (n / w) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) / w by positivity)
    unfold numMult; linarith
  have hX : 2 * ((G : ℝ) + 3) * w ≤ 8 * G * w := by nlinarith
  have hNX : (numMult n w : ℝ) * (2 * ((G : ℝ) + 3) * w) ≤ 16 * (n * G) := by
    have h1 : (numMult n w : ℝ) * (2 * ((G : ℝ) + 3) * w) ≤ (2 * (n / w)) * (8 * G * w) :=
      mul_le_mul hN hX (by positivity) (by positivity)
    have h2 : (2 * ((n : ℝ) / w)) * (8 * G * w) = 16 * (n * G) := by field_simp; ring
    linarith
  have hnG : (1 : ℝ) ≤ n * G := by
    have : (1 : ℝ) ≤ n := by linarith
    nlinarith
  have hsq : Real.sqrt ((numMult n w : ℝ) * (2 * ((G : ℝ) + 3) * w)) ≤ 4 * Real.sqrt (n * G) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  constructor
  · unfold stairE3
    rw [← mul_assoc, mul_comm (Real.sqrt _) (2 * c₂), mul_assoc, ← Real.sqrt_mul (by positivity)]
    calc 2 * c₂ * Real.sqrt ((numMult n w : ℝ) * (2 * ((G : ℝ) + 3) * w))
        ≤ 2 * c₂ * (4 * Real.sqrt (n * G)) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 8 * c₂ * Real.sqrt (n * G) := by ring
  · unfold stairE3
    have : Real.sqrt (2 * ((G : ℝ) + 3) * w) ≤ 3 * Real.sqrt (n * G) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    calc 2 * c₂ * Real.sqrt (2 * ((G : ℝ) + 3) * w) ≤ 2 * c₂ * (3 * Real.sqrt (n * G)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 6 * c₂ * Real.sqrt (n * G) := by ring

theorem costC_flag_le {c₂ c₄ c₆ c₇ : ℝ} (hc₂ : 0 ≤ c₂) (hc₆ : 0 ≤ c₆) {n a G : ℕ} (hn : 1 ≤ n)
    (ha : 2 ^ a ≤ n) (hG : 1 ≤ G) :
    (costC n c₂ c₄ c₆ c₇ (QC.flag a G) : ℝ) ≤ (8 * c₂ * c₆ + 1) * Real.sqrt (n * G) := by
  have hc := (core_bound3 hc₂ (Nat.one_le_two_pow (n := a)) ha hG).1
  have h1 := sqrt_nG_ge hn hG
  have hx : c₆ * Real.sqrt (numMult n (2 ^ a)) * stairE3 c₂ G (2 ^ a) ≤ 8 * c₂ * c₆ * Real.sqrt (n * G) := by
    calc c₆ * Real.sqrt (numMult n (2 ^ a)) * stairE3 c₂ G (2 ^ a)
        = c₆ * (Real.sqrt (numMult n (2 ^ a)) * stairE3 c₂ G (2 ^ a)) := by ring
      _ ≤ c₆ * (8 * c₂ * Real.sqrt (n * G)) := mul_le_mul_of_nonneg_left hc hc₆
      _ = 8 * c₂ * c₆ * Real.sqrt (n * G) := by ring
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ c₆ * Real.sqrt (numMult n (2 ^ a)) * stairE3 c₂ G (2 ^ a) by
    unfold stairE3; positivity)
  simp only [costC]
  nlinarith

theorem costC_best_le {c₂ c₄ c₆ c₇ : ℝ} (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) (hc₇ : 0 ≤ c₇) {n a G : ℕ} (hn : 1 ≤ n)
    (ha : 2 ^ a ≤ n) (hG : 1 ≤ G) :
    (costC n c₂ c₄ c₆ c₇ (QC.best a G) : ℝ) ≤ (8 * c₂ * c₄ + 6 * c₂ + 1) * Real.sqrt (n * G) +
      c₇ * (3 * c₄ ^ 2 + 4 * c₄ + 1) * (a + 1) * Real.sqrt n := by
  obtain ⟨hc, hc'⟩ := core_bound3 hc₂ (Nat.one_le_two_pow (n := a)) ha hG
  have h1 := sqrt_nG_ge hn hG
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 hn'
  have hw1 : (1 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hwn : ((2 ^ a : ℕ) : ℝ) ≤ n := by exact_mod_cast ha
  have hwpos : (0 : ℝ) < ((2 ^ a : ℕ) : ℝ) := by linarith
  have hN : (numMult n (2 ^ a) : ℝ) ≤ 2 * (n / ((2 ^ a : ℕ) : ℝ)) := by
    have hnw : (1 : ℝ) ≤ n / ((2 ^ a : ℕ) : ℝ) := (one_le_div hwpos).2 hwn
    have := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) / ((2 ^ a : ℕ) : ℝ) by positivity)
    unfold numMult; linarith
  have hN2 : Real.sqrt (numMult n (2 ^ a)) ≤ 2 * Real.sqrt n := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (n : ℝ) / ((2 ^ a : ℕ) : ℝ) ≤ n := div_le_self (by positivity) hw1
    nlinarith
  have hW2 : Real.sqrt (4 * ((2 ^ a : ℕ) : ℝ)) ≤ 2 * Real.sqrt n := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hNW : Real.sqrt (numMult n (2 ^ a)) * Real.sqrt (4 * ((2 ^ a : ℕ) : ℝ)) ≤ 3 * Real.sqrt n := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (numMult n (2 ^ a) : ℝ) * (4 * ((2 ^ a : ℕ) : ℝ)) ≤ (2 * (n / ((2 ^ a : ℕ) : ℝ))) * (4 * ((2 ^ a : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have e : (2 * ((n : ℝ) / ((2 ^ a : ℕ) : ℝ))) * (4 * ((2 ^ a : ℕ) : ℝ)) = 8 * n := by field_simp; norm_num
    nlinarith
  have hlast : (c₄ * Real.sqrt (numMult n (2 ^ a)) + 1) * (c₄ * Real.sqrt (4 * ((2 ^ a : ℕ) : ℝ)) + 1) ≤
      (3 * c₄ ^ 2 + 4 * c₄ + 1) * Real.sqrt n := by
    have e : (c₄ * Real.sqrt (numMult n (2 ^ a)) + 1) * (c₄ * Real.sqrt (4 * ((2 ^ a : ℕ) : ℝ)) + 1) =
        c₄ ^ 2 * (Real.sqrt (numMult n (2 ^ a)) * Real.sqrt (4 * ((2 ^ a : ℕ) : ℝ))) +
        c₄ * Real.sqrt (numMult n (2 ^ a)) + c₄ * Real.sqrt (4 * ((2 ^ a : ℕ) : ℝ)) + 1 := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hNW (sq_nonneg c₄)
    have := mul_le_mul_of_nonneg_left hN2 hc₄
    have := mul_le_mul_of_nonneg_left hW2 hc₄
    nlinarith
  have hA : (0 : ℝ) ≤ c₇ * ((a : ℝ) + 1) := by positivity
  have hx : (c₄ * Real.sqrt (numMult n (2 ^ a)) + 1) *
      (stairE3 c₂ G (2 ^ a) + (c₄ * Real.sqrt (4 * 2 ^ a) + 1) * (c₇ * (a + 1))) ≤
      (8 * c₂ * c₄ + 6 * c₂) * Real.sqrt (n * G) +
      c₇ * (3 * c₄ ^ 2 + 4 * c₄ + 1) * (a + 1) * Real.sqrt n := by
    have e : (c₄ * Real.sqrt (numMult n (2 ^ a)) + 1) *
        (stairE3 c₂ G (2 ^ a) + (c₄ * Real.sqrt (4 * 2 ^ a) + 1) * (c₇ * (a + 1))) =
        c₄ * (Real.sqrt (numMult n (2 ^ a)) * stairE3 c₂ G (2 ^ a)) + stairE3 c₂ G (2 ^ a) +
        ((c₄ * Real.sqrt (numMult n (2 ^ a)) + 1) * (c₄ * Real.sqrt (4 * 2 ^ a) + 1)) * (c₇ * (a + 1)) := by ring
    rw [e]
    have e1 := mul_le_mul_of_nonneg_left hc hc₄
    have e2 := mul_le_mul_of_nonneg_right hlast hA
    have e3 : ((4 * 2 ^ a : ℝ)) = 4 * ((2 ^ a : ℕ) : ℝ) := by push_cast; ring
    rw [e3] at *
    nlinarith
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (c₄ * Real.sqrt (numMult n (2 ^ a)) + 1) *
      (stairE3 c₂ G (2 ^ a) + (c₄ * Real.sqrt (4 * 2 ^ a) + 1) * (c₇ * (a + 1))) by
    unfold stairE3; positivity)
  simp only [costC]
  nlinarith

theorem FlC_le {c₂ c₄ c₆ c₇ : ℝ} (hc₂ : 0 ≤ c₂) (hc₆ : 0 ≤ c₆) {n : ℕ} (hn : 1 ≤ n) {G : ℕ} (hG : 1 ≤ G) :
    (FlC n c₂ c₄ c₆ c₇ (List.range (Nat.log 2 n + 1)) G : ℝ) ≤
      (Nat.log 2 n + 1) * ((8 * c₂ * c₆ + 1) * Real.sqrt (n * G)) := by
  have := list_sum_le (f := fun a => costC n c₂ c₄ c₆ c₇ (QC.flag a G))
    (M := (8 * c₂ * c₆ + 1) * Real.sqrt (n * G))
    (sc := List.range (Nat.log 2 n + 1)) fun a ha => by
      have : a ≤ Nat.log 2 n := by simpa [Nat.lt_succ_iff] using ha
      exact costC_flag_le hc₂ hc₆ hn
        ((Nat.pow_le_pow_right (by norm_num) this).trans (Nat.pow_log_le_self 2 (by omega))) hG
  simpa [FlC] using this

theorem BsC_le {c₂ c₄ c₆ c₇ : ℝ} (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) (hc₇ : 0 ≤ c₇) {n : ℕ} (hn : 1 ≤ n) {G : ℕ}
    (hG : 1 ≤ G) :
    (BsC n c₂ c₄ c₆ c₇ (List.range (Nat.log 2 n + 1)) G : ℝ) ≤
      (Nat.log 2 n + 1) * ((8 * c₂ * c₄ + 6 * c₂ + 1) * Real.sqrt (n * G) +
        c₇ * (3 * c₄ ^ 2 + 4 * c₄ + 1) * (Nat.log 2 n + 1) * Real.sqrt n) := by
  have := list_sum_le (f := fun a => costC n c₂ c₄ c₆ c₇ (QC.best a G))
    (M := (8 * c₂ * c₄ + 6 * c₂ + 1) * Real.sqrt (n * G) +
        c₇ * (3 * c₄ ^ 2 + 4 * c₄ + 1) * (Nat.log 2 n + 1) * Real.sqrt n)
    (sc := List.range (Nat.log 2 n + 1)) fun a ha => by
      have hal : a ≤ Nat.log 2 n := by simpa [Nat.lt_succ_iff] using ha
      refine (costC_best_le (c₆ := c₆) hc₂ hc₄ hc₇ hn
        ((Nat.pow_le_pow_right (by norm_num) hal).trans (Nat.pow_log_le_self 2 (by omega))) hG).trans ?_
      have : (a : ℝ) ≤ Nat.log 2 n := by exact_mod_cast hal
      have hk : 0 ≤ c₇ * (3 * c₄ ^ 2 + 4 * c₄ + 1) * Real.sqrt n := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (show (a : ℝ) + 1 ≤ Nat.log 2 n + 1 by linarith) hk]
  simpa [BsC] using this

/-- The geometric sum of the guesses, with the additive term of the last stage. -/
theorem CdC_le {c₂ c₄ c₆ c₇ : ℝ} (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) (hc₆ : 0 ≤ c₆) (hc₇ : 0 ≤ c₇) {n : ℕ}
    (hn : 1 ≤ n) :
    ∀ (d j : ℕ), (CdC n c₂ c₄ c₆ c₇ (List.range (Nat.log 2 n + 1)) j d : ℝ) ≤
      (Nat.log 2 n + 1) * Real.sqrt n * ((8 * c₂ * c₆ + 1) * (3.5 * Real.sqrt 2 ^ (j + d) - 2.5 * Real.sqrt 2 ^ j)
        + (8 * c₂ * c₄ + 6 * c₂ + 1) * Real.sqrt 2 ^ (j + d)) +
      (Nat.log 2 n + 1) * (Nat.log 2 n + 1) * (c₇ * (3 * c₄ ^ 2 + 4 * c₄ + 1) * Real.sqrt n)
  | 0, j => by
    have h1 := FlC_le (c₄ := c₄) (c₇ := c₇) hc₂ hc₆ hn (G := 2 ^ j) (Nat.one_le_two_pow)
    have h2 := BsC_le (c₆ := c₆) hc₂ hc₄ hc₇ hn (G := 2 ^ j) (Nat.one_le_two_pow)
    have e : Real.sqrt ((n : ℝ) * ((2 ^ j : ℕ) : ℝ)) = Real.sqrt n * Real.sqrt 2 ^ j := by
      rw [Real.sqrt_mul (by positivity), sqrt_two_pow]
    rw [e] at h1 h2
    simp only [CdC, Nat.cast_add, add_zero]
    nlinarith
  | d + 1, j => by
    have ih := CdC_le hc₂ hc₄ hc₆ hc₇ hn d (j + 1)
    have h1 := FlC_le (c₄ := c₄) (c₇ := c₇) hc₂ hc₆ hn (G := 2 ^ j) (Nat.one_le_two_pow)
    have e : Real.sqrt ((n : ℝ) * ((2 ^ j : ℕ) : ℝ)) = Real.sqrt n * Real.sqrt 2 ^ j := by
      rw [Real.sqrt_mul (by positivity), sqrt_two_pow]
    rw [e] at h1
    simp only [CdC, Nat.cast_add]
    have hr : (1.4142 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hpj : (0 : ℝ) ≤ Real.sqrt 2 ^ j := by positivity
    have hA : (0 : ℝ) ≤ (Nat.log 2 n + 1) * Real.sqrt n := by positivity
    have hα : (0 : ℝ) ≤ 8 * c₂ * c₆ + 1 := by positivity
    have e1 : j + 1 + d = j + (d + 1) := by omega
    rw [e1] at ih
    have e2 : Real.sqrt 2 ^ (j + 1) = Real.sqrt 2 * Real.sqrt 2 ^ j := by rw [pow_succ]; ring
    rw [e2] at ih
    have key : (8 * c₂ * c₆ + 1) * (Real.sqrt 2 ^ j) ≤
        (8 * c₂ * c₆ + 1) * (2.5 * (Real.sqrt 2 * Real.sqrt 2 ^ j) - 2.5 * Real.sqrt 2 ^ j) := by
      apply mul_le_mul_of_nonneg_left _ hα
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key hA]

theorem CdC_final {c₂ c₄ c₆ c₇ : ℝ} (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) (hc₆ : 0 ≤ c₆) (hc₇ : 0 ≤ c₇) (h : ℤ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    (CdC n c₂ c₄ c₆ c₇ (List.range (Nat.log 2 n + 1)) 0 (Nat.clog 2 (valleyCount h n)) : ℝ) ≤
      (40 * c₂ * c₆ + 12 * c₂ * c₄ + 9 * c₂ + 7) * Real.sqrt (n * valleyCount h n) * (Real.logb 2 n + 1) +
      c₇ * (3 * c₄ ^ 2 + 4 * c₄ + 1) * Real.sqrt n * (Real.logb 2 n + 1) ^ 2 := by
  set d := Nat.clog 2 (valleyCount h n) with hd
  set Hh := valleyCount h n with hHh
  have hH1 : 1 ≤ Hh := valleyCount_pos h hn
  have h0 := CdC_le hc₂ hc₄ hc₆ hc₇ hn d 0
  have hr : (1.4142 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hrd : Real.sqrt 2 ^ d ≤ Real.sqrt 2 * Real.sqrt Hh := by
    rw [← sqrt_two_pow, ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    have := two_pow_clog_le Hh hH1
    exact_mod_cast this
  have hrd0 : (0 : ℝ) ≤ Real.sqrt 2 ^ d := by positivity
  have hα : (0 : ℝ) ≤ 8 * c₂ * c₆ + 1 := by positivity
  have hβ : (0 : ℝ) ≤ 8 * c₂ * c₄ + 6 * c₂ + 1 := by positivity
  have hA : (0 : ℝ) ≤ (Nat.log 2 n + 1) * Real.sqrt n := by positivity
  have hlog : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.logb 2 n := by
    have := Real.natLog_le_logb n 2; simpa using this
  have e : Real.sqrt ((n : ℝ) * Hh) = Real.sqrt n * Real.sqrt Hh := Real.sqrt_mul (by positivity) _
  rw [e]
  simp only [zero_add, pow_zero] at h0
  have hsn : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hsH : (0 : ℝ) ≤ Real.sqrt Hh := Real.sqrt_nonneg _
  have step1 : (8 * c₂ * c₆ + 1) * (3.5 * Real.sqrt 2 ^ d - 2.5 * 1) + (8 * c₂ * c₄ + 6 * c₂ + 1) * Real.sqrt 2 ^ d
      ≤ (3.5 * (8 * c₂ * c₆ + 1) + (8 * c₂ * c₄ + 6 * c₂ + 1)) * Real.sqrt 2 ^ d := by nlinarith
  have step2 : (3.5 * (8 * c₂ * c₆ + 1) + (8 * c₂ * c₄ + 6 * c₂ + 1)) * Real.sqrt 2 ^ d ≤
      (40 * c₂ * c₆ + 12 * c₂ * c₄ + 9 * c₂ + 7) * Real.sqrt Hh := by
    have hc : 0 ≤ 3.5 * (8 * c₂ * c₆ + 1) + (8 * c₂ * c₄ + 6 * c₂ + 1) := by positivity
    have hr2 : Real.sqrt 2 ≤ 1.4143 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    calc _ ≤ (3.5 * (8 * c₂ * c₆ + 1) + (8 * c₂ * c₄ + 6 * c₂ + 1)) * (Real.sqrt 2 * Real.sqrt Hh) :=
          mul_le_mul_of_nonneg_left hrd hc
      _ ≤ _ := by
        have hp : 0 ≤ c₂ * c₆ := by positivity
        have hq : 0 ≤ c₂ * c₄ := by positivity
        nlinarith [mul_nonneg hp hsH, mul_nonneg hq hsH, mul_nonneg hc₂ hsH]
  have hA' : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ Real.logb 2 n + 1 := by linarith
  have hmain : (Nat.log 2 n + 1 : ℝ) * Real.sqrt n *
      ((8 * c₂ * c₆ + 1) * (3.5 * Real.sqrt 2 ^ d - 2.5 * 1) + (8 * c₂ * c₄ + 6 * c₂ + 1) * Real.sqrt 2 ^ d) ≤
      (Nat.log 2 n + 1 : ℝ) * Real.sqrt n * ((40 * c₂ * c₆ + 12 * c₂ * c₄ + 9 * c₂ + 7) * Real.sqrt Hh) :=
    mul_le_mul_of_nonneg_left (step1.trans step2) hA
  have hK : (0 : ℝ) ≤ (40 * c₂ * c₆ + 12 * c₂ * c₄ + 9 * c₂ + 7) * (Real.sqrt n * Real.sqrt Hh) := by positivity
  have hK2 : (0 : ℝ) ≤ c₇ * (3 * c₄ ^ 2 + 4 * c₄ + 1) * Real.sqrt n := by positivity
  have hsq : ((Nat.log 2 n : ℕ) + 1 : ℝ) * ((Nat.log 2 n : ℕ) + 1) ≤ (Real.logb 2 n + 1) ^ 2 := by
    have : (0 : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) + 1 := by positivity
    nlinarith
  have f2 := mul_le_mul_of_nonneg_right hsq hK2
  have t2 : ((Nat.log 2 n : ℕ) + 1 : ℝ) * ((Nat.log 2 n : ℕ) + 1) * (c₇ * (3 * c₄ ^ 2 + 4 * c₄ + 1) * Real.sqrt n) ≤
      c₇ * (3 * c₄ ^ 2 + 4 * c₄ + 1) * Real.sqrt n * (Real.logb 2 n + 1) ^ 2 := by
    calc _ ≤ (Real.logb 2 n + 1) ^ 2 * (c₇ * (3 * c₄ ^ 2 + 4 * c₄ + 1) * Real.sqrt n) := f2
      _ = _ := by ring
  have t1 : ((Nat.log 2 n : ℕ) + 1 : ℝ) * Real.sqrt n * ((40 * c₂ * c₆ + 12 * c₂ * c₄ + 9 * c₂ + 7) * Real.sqrt Hh) ≤
      (40 * c₂ * c₆ + 12 * c₂ * c₄ + 9 * c₂ + 7) * (Real.sqrt n * Real.sqrt Hh) * (Real.logb 2 n + 1) := by
    have := mul_le_mul_of_nonneg_left hA' hK
    calc _ = (40 * c₂ * c₆ + 12 * c₂ * c₄ + 9 * c₂ + 7) * (Real.sqrt n * Real.sqrt Hh) *
          ((Nat.log 2 n : ℕ) + 1 : ℝ) := by ring
      _ ≤ _ := this
  linarith

/-- **Theorem 3.** For `n ≥ 1` bars with nonnegative heights, `V` the number of valleys, and every answer of the
cited subroutines good except with probability `δ`: with probability at least
`1 - (⌈log₂ n⌉ + 1)(⌊log₂ n⌋ + 1) δ` the program outputs an interval of largest area (and its area), and the total
cost is at most `⌈K₁ √(n V) (log₂ n + 1) + K₂ √n (log₂ n + 1)²⌉` with `K₁ = 40 c₂ c₆ + 12 c₂ c₄ + 9 c₂ + 7` and
`K₂ = c₇ (3 c₄² + 4 c₄ + 1)`, where `c₂, c₄, c₆, c₇ ≥ 0` are the constants of the cited bounds. -/
theorem thm3 {c₂ c₄ c₆ c₇ : ℝ} (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) (hc₆ : 0 ≤ c₆) (hc₇ : 0 ≤ c₇) {δ : ℝ≥0∞}
    (h : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n) (hnn : ∀ i : ℤ, 0 ≤ i → i < n → 0 ≤ h i)
    (ans : (q : QC) → PMF (RC q)) (hans : GoodAnswers ans (goodC h n) δ) :
    (Prog.eval ans (costC n c₂ c₄ c₆ c₇) (thm3Prog n)).toOuterMeasure
      {x | ¬ (Valid n x.1.1 x.1.2.1 ∧ x.1.2.2 = area h x.1.1 x.1.2.1 ∧ x.1.2.2 = OPT h n) ∨
        ⌈(40 * c₂ * c₆ + 12 * c₂ * c₄ + 9 * c₂ + 7) * Real.sqrt (n * valleyCount h n) * (Real.logb 2 n + 1) +
          c₇ * (3 * c₄ ^ 2 + 4 * c₄ + 1) * Real.sqrt n * (Real.logb 2 n + 1) ^ 2⌉₊ < x.2}
      ≤ ((Nat.clog 2 n + 1) * (Nat.log 2 n + 1) : ℕ) * δ := by
  have hs := thm3_safe hc₂ hc₄ hc₇ (c₆ := c₆) h hn hnn
  have hB : CdC n c₂ c₄ c₆ c₇ (List.range (Nat.log 2 n + 1)) 0 (Nat.clog 2 (valleyCount h n)) ≤
      ⌈(40 * c₂ * c₆ + 12 * c₂ * c₄ + 9 * c₂ + 7) * Real.sqrt (n * valleyCount h n) * (Real.logb 2 n + 1) +
          c₇ * (3 * c₄ ^ 2 + 4 * c₄ + 1) * Real.sqrt n * (Real.logb 2 n + 1) ^ 2⌉₊ :=
    Nat.cast_le.1 ((CdC_final hc₂ hc₄ hc₆ hc₇ h hn).trans (Nat.le_ceil _))
  exact (hs.mono le_rfl hB).fail_le ans hans

end Histogram
