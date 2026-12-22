import Mathlib
import Histogram.Exact

/-!
# Theorem 1: the cost bound

On every good path the cost is at most `⌈K √(n H) (log₂ n + 1)⌉` with `H` the number of distinct heights and
`K = 30 c₂ c₆ + 9 c₂ c₄ + 6 c₂ + 7`.
-/

namespace Histogram

open QueryModel QueryModel.Prog Finset
open scoped ENNReal Classical

theorem sqrt_two_pow (i : ℕ) : Real.sqrt ((2 ^ i : ℕ) : ℝ) = Real.sqrt 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), ih]
    simp

theorem core_bound {c₂ : ℝ} (hc₂ : 0 ≤ c₂) {n w G : ℕ} (hw : 1 ≤ w) (hwn : w ≤ n) (hG : 1 ≤ G) :
    Real.sqrt (numMult n w) * stairE c₂ G w ≤ 6 * c₂ * Real.sqrt (n * G) ∧
    stairE c₂ G w ≤ 4 * c₂ * Real.sqrt (n * G) := by
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hwn' : (w : ℝ) ≤ n := by exact_mod_cast hwn
  have hG' : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have hwpos : (0 : ℝ) < w := by linarith
  have hnw : (1 : ℝ) ≤ n / w := (one_le_div hwpos).2 hwn'
  have hN : (numMult n w : ℝ) ≤ 2 * (n / w) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) / w by positivity)
    unfold numMult; linarith
  have hX : 2 * ((G : ℝ) + 1) * w ≤ 4 * G * w := by nlinarith
  have hNX : (numMult n w : ℝ) * (2 * ((G : ℝ) + 1) * w) ≤ 9 * (n * G) := by
    have h1 : (numMult n w : ℝ) * (2 * ((G : ℝ) + 1) * w) ≤ (2 * (n / w)) * (4 * G * w) :=
      mul_le_mul hN hX (by positivity) (by positivity)
    have h2 : (2 * ((n : ℝ) / w)) * (4 * G * w) = 8 * (n * G) := by field_simp; ring
    have : (0 : ℝ) ≤ n * G := by positivity
    linarith
  have hnG : (1 : ℝ) ≤ n * G := by
    have : (1 : ℝ) ≤ n := by linarith
    nlinarith
  have hsq : Real.sqrt ((numMult n w : ℝ) * (2 * ((G : ℝ) + 1) * w)) ≤ 3 * Real.sqrt (n * G) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  constructor
  · unfold stairE
    rw [← mul_assoc, mul_comm (Real.sqrt _) (2 * c₂), mul_assoc, ← Real.sqrt_mul (by positivity)]
    calc 2 * c₂ * Real.sqrt ((numMult n w : ℝ) * (2 * ((G : ℝ) + 1) * w))
        ≤ 2 * c₂ * (3 * Real.sqrt (n * G)) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 6 * c₂ * Real.sqrt (n * G) := by ring
  · unfold stairE
    have : Real.sqrt (2 * ((G : ℝ) + 1) * w) ≤ 2 * Real.sqrt (n * G) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    calc 2 * c₂ * Real.sqrt (2 * ((G : ℝ) + 1) * w) ≤ 2 * c₂ * (2 * Real.sqrt (n * G)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 4 * c₂ * Real.sqrt (n * G) := by ring

theorem sqrt_nG_ge {n G : ℕ} (hn : 1 ≤ n) (hG : 1 ≤ G) : (1 : ℝ) ≤ Real.sqrt (n * G) := by
  apply Real.one_le_sqrt.2
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (1 : ℝ) ≤ G := by exact_mod_cast hG
  nlinarith

theorem costB_flag_le {c₂ c₄ c₆ : ℝ} (hc₂ : 0 ≤ c₂) (hc₆ : 0 ≤ c₆) {n a G : ℕ} (hn : 1 ≤ n)
    (ha : 2 ^ a ≤ n) (hG : 1 ≤ G) :
    (costB n c₂ c₄ c₆ (QB.flag a G) : ℝ) ≤ (6 * c₂ * c₆ + 1) * Real.sqrt (n * G) := by
  have hc := (core_bound hc₂ (Nat.one_le_two_pow (n := a)) ha hG).1
  have h1 := sqrt_nG_ge hn hG
  have hx : c₆ * Real.sqrt (numMult n (2 ^ a)) * stairE c₂ G (2 ^ a) ≤ 6 * c₂ * c₆ * Real.sqrt (n * G) := by
    calc c₆ * Real.sqrt (numMult n (2 ^ a)) * stairE c₂ G (2 ^ a)
        = c₆ * (Real.sqrt (numMult n (2 ^ a)) * stairE c₂ G (2 ^ a)) := by ring
      _ ≤ c₆ * (6 * c₂ * Real.sqrt (n * G)) := mul_le_mul_of_nonneg_left hc hc₆
      _ = 6 * c₂ * c₆ * Real.sqrt (n * G) := by ring
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ c₆ * Real.sqrt (numMult n (2 ^ a)) * stairE c₂ G (2 ^ a) by
    unfold stairE; positivity)
  simp only [costB]
  nlinarith

theorem costB_best_le {c₂ c₄ c₆ : ℝ} (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) {n a G : ℕ} (hn : 1 ≤ n)
    (ha : 2 ^ a ≤ n) (hG : 1 ≤ G) :
    (costB n c₂ c₄ c₆ (QB.best a G) : ℝ) ≤ (6 * c₂ * c₄ + 4 * c₂ + 1) * Real.sqrt (n * G) := by
  obtain ⟨hc, hc'⟩ := core_bound hc₂ (Nat.one_le_two_pow (n := a)) ha hG
  have h1 := sqrt_nG_ge hn hG
  have hx : (c₄ * Real.sqrt (numMult n (2 ^ a)) + 1) * stairE c₂ G (2 ^ a) ≤
      6 * c₂ * c₄ * Real.sqrt (n * G) + 4 * c₂ * Real.sqrt (n * G) := by
    calc (c₄ * Real.sqrt (numMult n (2 ^ a)) + 1) * stairE c₂ G (2 ^ a)
        = c₄ * (Real.sqrt (numMult n (2 ^ a)) * stairE c₂ G (2 ^ a)) + stairE c₂ G (2 ^ a) := by ring
      _ ≤ c₄ * (6 * c₂ * Real.sqrt (n * G)) + 4 * c₂ * Real.sqrt (n * G) :=
          add_le_add (mul_le_mul_of_nonneg_left hc hc₄) hc'
      _ = _ := by ring
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (c₄ * Real.sqrt (numMult n (2 ^ a)) + 1) * stairE c₂ G (2 ^ a) by
    unfold stairE; positivity)
  simp only [costB]
  nlinarith

theorem list_sum_le {f : ℕ → ℕ} {M : ℝ} : ∀ {sc : List ℕ}, (∀ a ∈ sc, (f a : ℝ) ≤ M) →
    (((sc.map f).sum : ℕ) : ℝ) ≤ sc.length * M
  | [], _ => by simp
  | a :: as, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_succ]
    have := list_sum_le (sc := as) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h a (by simp)
    nlinarith

theorem Fl_le {c₂ c₄ c₆ : ℝ} (hc₂ : 0 ≤ c₂) (hc₆ : 0 ≤ c₆) {n : ℕ} (hn : 1 ≤ n) {G : ℕ} (hG : 1 ≤ G) :
    (Fl n c₂ c₄ c₆ (List.range (Nat.log 2 n + 1)) G : ℝ) ≤
      (Nat.log 2 n + 1) * ((6 * c₂ * c₆ + 1) * Real.sqrt (n * G)) := by
  have := list_sum_le (f := fun a => costB n c₂ c₄ c₆ (QB.flag a G)) (M := (6 * c₂ * c₆ + 1) * Real.sqrt (n * G))
    (sc := List.range (Nat.log 2 n + 1)) fun a ha => by
      have : a ≤ Nat.log 2 n := by simpa [Nat.lt_succ_iff] using ha
      exact costB_flag_le (c₄ := c₄) hc₂ hc₆ hn
        ((Nat.pow_le_pow_right (by norm_num) this).trans (Nat.pow_log_le_self 2 (by omega))) hG
  simpa [Fl] using this

theorem Bs_le {c₂ c₄ c₆ : ℝ} (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) {n : ℕ} (hn : 1 ≤ n) {G : ℕ} (hG : 1 ≤ G) :
    (Bs n c₂ c₄ c₆ (List.range (Nat.log 2 n + 1)) G : ℝ) ≤
      (Nat.log 2 n + 1) * ((6 * c₂ * c₄ + 4 * c₂ + 1) * Real.sqrt (n * G)) := by
  have := list_sum_le (f := fun a => costB n c₂ c₄ c₆ (QB.best a G))
    (M := (6 * c₂ * c₄ + 4 * c₂ + 1) * Real.sqrt (n * G))
    (sc := List.range (Nat.log 2 n + 1)) fun a ha => by
      have : a ≤ Nat.log 2 n := by simpa [Nat.lt_succ_iff] using ha
      exact costB_best_le (c₆ := c₆) hc₂ hc₄ hn
        ((Nat.pow_le_pow_right (by norm_num) this).trans (Nat.pow_log_le_self 2 (by omega))) hG
  simpa [Bs] using this

/-- The geometric sum of the guesses. -/
theorem Cd_le {c₂ c₄ c₆ : ℝ} (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) (hc₆ : 0 ≤ c₆) {n : ℕ} (hn : 1 ≤ n) :
    ∀ (d j : ℕ), (Cd n c₂ c₄ c₆ (List.range (Nat.log 2 n + 1)) j d : ℝ) ≤
      (Nat.log 2 n + 1) * Real.sqrt n * ((6 * c₂ * c₆ + 1) * (3.5 * Real.sqrt 2 ^ (j + d) - 2.5 * Real.sqrt 2 ^ j)
        + (6 * c₂ * c₄ + 4 * c₂ + 1) * Real.sqrt 2 ^ (j + d))
  | 0, j => by
    have h1 := Fl_le (c₄ := c₄) hc₂ hc₆ hn (G := 2 ^ j) (Nat.one_le_two_pow)
    have h2 := Bs_le (c₆ := c₆) hc₂ hc₄ hn (G := 2 ^ j) (Nat.one_le_two_pow)
    have e : Real.sqrt ((n : ℝ) * ((2 ^ j : ℕ) : ℝ)) = Real.sqrt n * Real.sqrt 2 ^ j := by
      rw [Real.sqrt_mul (by positivity), sqrt_two_pow]
    rw [e] at h1 h2
    simp only [Cd, Nat.cast_add, add_zero]
    nlinarith
  | d + 1, j => by
    have ih := Cd_le hc₂ hc₄ hc₆ hn d (j + 1)
    have h1 := Fl_le (c₄ := c₄) hc₂ hc₆ hn (G := 2 ^ j) (Nat.one_le_two_pow)
    have e : Real.sqrt ((n : ℝ) * ((2 ^ j : ℕ) : ℝ)) = Real.sqrt n * Real.sqrt 2 ^ j := by
      rw [Real.sqrt_mul (by positivity), sqrt_two_pow]
    rw [e] at h1
    simp only [Cd, Nat.cast_add]
    have hr : (1.4142 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hpj : (0 : ℝ) ≤ Real.sqrt 2 ^ j := by positivity
    have hA : (0 : ℝ) ≤ (Nat.log 2 n + 1) * Real.sqrt n := by positivity
    have hα : (0 : ℝ) ≤ 6 * c₂ * c₆ + 1 := by positivity
    have e1 : j + 1 + d = j + (d + 1) := by omega
    rw [e1] at ih
    have e2 : Real.sqrt 2 ^ (j + 1) = Real.sqrt 2 * Real.sqrt 2 ^ j := by rw [pow_succ]; ring
    rw [e2] at ih
    have key : (6 * c₂ * c₆ + 1) * (Real.sqrt 2 ^ j) ≤
        (6 * c₂ * c₆ + 1) * (2.5 * (Real.sqrt 2 * Real.sqrt 2 ^ j) - 2.5 * Real.sqrt 2 ^ j) := by
      apply mul_le_mul_of_nonneg_left _ hα
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key hA]

theorem two_pow_clog_le (H : ℕ) (hH : 1 ≤ H) : 2 ^ Nat.clog 2 H ≤ 2 * H := by
  rcases Nat.lt_or_ge 1 H with h | h
  · have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    simp only [Nat.pred_eq_sub_one] at this
    have hc : 0 < Nat.clog 2 H := Nat.clog_pos (by norm_num) h
    have e : 2 ^ Nat.clog 2 H = 2 * 2 ^ (Nat.clog 2 H - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  · have : H = 1 := by omega
    subst this; simp

theorem Cd_final {c₂ c₄ c₆ : ℝ} (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) (hc₆ : 0 ≤ c₆) (h : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (Cd n c₂ c₄ c₆ (List.range (Nat.log 2 n + 1)) 0 (Nat.clog 2 (distinctH h n)) : ℝ) ≤
      (30 * c₂ * c₆ + 9 * c₂ * c₄ + 6 * c₂ + 7) * Real.sqrt (n * distinctH h n) * (Real.logb 2 n + 1) := by
  set d := Nat.clog 2 (distinctH h n) with hd
  set Hh := distinctH h n with hHh
  have hH1 : 1 ≤ Hh := distinctH_pos h hn
  have h0 := Cd_le hc₂ hc₄ hc₆ hn d 0
  have hr : (1.4142 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hr2 : Real.sqrt 2 ≤ 1.4143 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hrd : Real.sqrt 2 ^ d ≤ Real.sqrt 2 * Real.sqrt Hh := by
    rw [← sqrt_two_pow, ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    have := two_pow_clog_le Hh hH1
    exact_mod_cast this
  have hrd0 : (0 : ℝ) ≤ Real.sqrt 2 ^ d := by positivity
  have hα : (0 : ℝ) ≤ 6 * c₂ * c₆ + 1 := by positivity
  have hβ : (0 : ℝ) ≤ 6 * c₂ * c₄ + 4 * c₂ + 1 := by positivity
  have hA : (0 : ℝ) ≤ (Nat.log 2 n + 1) * Real.sqrt n := by positivity
  have hlog : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.logb 2 n := by
    have := Real.natLog_le_logb n 2; simpa using this
  have e : Real.sqrt ((n : ℝ) * Hh) = Real.sqrt n * Real.sqrt Hh := Real.sqrt_mul (by positivity) _
  rw [e]
  simp only [zero_add, pow_zero] at h0
  have hsn : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hsH : (0 : ℝ) ≤ Real.sqrt Hh := Real.sqrt_nonneg _
  have step1 : (6 * c₂ * c₆ + 1) * (3.5 * Real.sqrt 2 ^ d - 2.5 * 1) + (6 * c₂ * c₄ + 4 * c₂ + 1) * Real.sqrt 2 ^ d
      ≤ (3.5 * (6 * c₂ * c₆ + 1) + (6 * c₂ * c₄ + 4 * c₂ + 1)) * Real.sqrt 2 ^ d := by nlinarith
  have step2 : (3.5 * (6 * c₂ * c₆ + 1) + (6 * c₂ * c₄ + 4 * c₂ + 1)) * Real.sqrt 2 ^ d ≤
      (30 * c₂ * c₆ + 9 * c₂ * c₄ + 6 * c₂ + 7) * Real.sqrt Hh := by
    have hc : 0 ≤ 3.5 * (6 * c₂ * c₆ + 1) + (6 * c₂ * c₄ + 4 * c₂ + 1) := by positivity
    calc _ ≤ (3.5 * (6 * c₂ * c₆ + 1) + (6 * c₂ * c₄ + 4 * c₂ + 1)) * (Real.sqrt 2 * Real.sqrt Hh) :=
          mul_le_mul_of_nonneg_left hrd hc
      _ ≤ _ := by
        have hp : 0 ≤ c₂ * c₆ := by positivity
        have hq : 0 ≤ c₂ * c₄ := by positivity
        nlinarith [mul_nonneg hp hsH, mul_nonneg hq hsH, mul_nonneg hc₂ hsH]
  have hA' : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ Real.logb 2 n + 1 := by linarith
  have hmain : (Nat.log 2 n + 1 : ℝ) * Real.sqrt n *
      ((6 * c₂ * c₆ + 1) * (3.5 * Real.sqrt 2 ^ d - 2.5 * 1) + (6 * c₂ * c₄ + 4 * c₂ + 1) * Real.sqrt 2 ^ d) ≤
      (Nat.log 2 n + 1 : ℝ) * Real.sqrt n * ((30 * c₂ * c₆ + 9 * c₂ * c₄ + 6 * c₂ + 7) * Real.sqrt Hh) :=
    mul_le_mul_of_nonneg_left (step1.trans step2) hA
  refine h0.trans (hmain.trans ?_)
  have hK : (0 : ℝ) ≤ (30 * c₂ * c₆ + 9 * c₂ * c₄ + 6 * c₂ + 7) * (Real.sqrt n * Real.sqrt Hh) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hA' hK]

/-- **Theorem 1.** For `n ≥ 1` bars with nonnegative heights, `H` the number of distinct heights, and every
answer of the cited subroutines good except with probability `δ`: with probability at least
`1 - (⌈log₂ n⌉ + 1)(⌊log₂ n⌋ + 1) δ`, the program outputs an interval of largest area (and its area), and the total
cost is at most `⌈(30 c₂ c₆ + 9 c₂ c₄ + 6 c₂ + 7) √(n H) (log₂ n + 1)⌉`, where `c₂, c₄, c₆ ≥ 0` are the constants of
the cited bounds. -/
theorem thm1 {c₂ c₄ c₆ : ℝ} (hc₂ : 0 ≤ c₂) (hc₄ : 0 ≤ c₄) (hc₆ : 0 ≤ c₆) {δ : ℝ≥0∞} (h : ℤ → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (hnn : ∀ i : ℤ, 0 ≤ i → i < n → 0 ≤ h i)
    (ans : (q : QB) → PMF (RB q)) (hans : GoodAnswers ans (goodB h n) δ) :
    (Prog.eval ans (costB n c₂ c₄ c₆) (thm1Prog n)).toOuterMeasure
      {x | ¬ (Valid n x.1.1 x.1.2.1 ∧ x.1.2.2 = area h x.1.1 x.1.2.1 ∧ x.1.2.2 = OPT h n) ∨
        ⌈(30 * c₂ * c₆ + 9 * c₂ * c₄ + 6 * c₂ + 7) * Real.sqrt (n * distinctH h n) * (Real.logb 2 n + 1)⌉₊ < x.2}
      ≤ ((Nat.clog 2 n + 1) * (Nat.log 2 n + 1) : ℕ) * δ := by
  have hs := thm1_safe hc₂ hc₄ (c₆ := c₆) h hn hnn
  have hB : Cd n c₂ c₄ c₆ (List.range (Nat.log 2 n + 1)) 0 (Nat.clog 2 (distinctH h n)) ≤
      ⌈(30 * c₂ * c₆ + 9 * c₂ * c₄ + 6 * c₂ + 7) * Real.sqrt (n * distinctH h n) * (Real.logb 2 n + 1)⌉₊ :=
    Nat.cast_le.1 ((Cd_final hc₂ hc₄ hc₆ h hn).trans (Nat.le_ceil _))
  exact (hs.mono le_rfl hB).fail_le ans hans

end Histogram
