import Mathlib

/-!
# Boosting by majority with amplified filtering, and many labels: counting steps

* `potential_step`, `potential_skip`: the potential step of boosting by majority with `γ = 1/4`.
* `quarter_sum`: `Σ_{n ≤ N} n^{-1/4} ≤ 1 + (4/3) N^{3/4}`.
* `ne_subset_bits`: two labels that agree on every binary digit are equal, so the error region of a
  multi-class hypothesis is the union of the error regions of its digits.
* `bit_vc_bound`: the arithmetic step behind the VC dimension of a digit class,
  `2^t ≤ 2 t k² → t ≤ 4 log₂ k + 6`.
-/

namespace WhiteboxPAC.Boost

open Finset

/-- Potential step of boosting by majority: with `β = (3/4) b₁ + (1/4) b₀` (`b₁ = β_{t+1}(r+1)`,
`b₀ = β_{t+1}(r)`), moving to `b₁` (correct vote, `I = 1`) or `b₀` (`I = 0`) changes the potential by
`(3/4 − I) α` with `α = b₀ − b₁`. -/
theorem potential_step (b₀ b₁ I : ℝ) :
    (I * b₁ + (1 - I) * b₀) - (3 / 4 * b₁ + 1 / 4 * b₀) = (3 / 4 - I) * (b₀ - b₁) := by
  ring

/-- A skipped round raises the potential at a point by at most `α`. -/
theorem potential_skip {b₀ b₁ I : ℝ} (hα : 0 ≤ b₀ - b₁) (hI : 0 ≤ I) :
    (I * b₁ + (1 - I) * b₀) - (3 / 4 * b₁ + 1 / 4 * b₀) ≤ b₀ - b₁ := by
  rw [potential_step]; nlinarith

/-- Content: a correct vote strictly lowers the potential when `α > 0`. -/
theorem potential_content : (1 * 0 + (1 - 1) * 1 : ℝ) - (3 / 4 * 0 + 1 / 4 * 1) < 0 := by
  norm_num

/-- `Σ_{n=1}^{N} n^{-1/4} ≤ 1 + (4/3) N^{3/4}`, by comparison with the integral. -/
theorem quarter_sum (N : ℕ) :
    ∑ i ∈ Finset.range N, ((i : ℝ) + 1) ^ (-(1 / 4 : ℝ)) ≤ 1 + 4 / 3 * (N : ℝ) ^ (3 / 4 : ℝ) := by
  rcases N with _ | a
  · simp
  rw [Finset.sum_range_succ']
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(1 / 4 : ℝ))) (Set.Icc 1 (1 + a)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by norm_num)
  have hs := hanti.sum_le_integral
  have hint : ∫ x in (1 : ℝ)..1 + a, x ^ (-(1 / 4 : ℝ)) =
      ((1 + a) ^ (-(1 / 4 : ℝ) + 1) - 1 ^ (-(1 / 4 : ℝ) + 1)) / (-(1 / 4 : ℝ) + 1) :=
    integral_rpow (Or.inl (by norm_num))
  have hterm : ∀ i ∈ Finset.range a, (((i + 1 : ℕ) : ℝ) + 1) ^ (-(1 / 4 : ℝ)) =
      (1 + ((i + 1 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) := by
    intro i _; ring_nf
  rw [Finset.sum_congr rfl hterm]
  have h34 : (-(1 / 4 : ℝ) + 1) = 3 / 4 := by norm_num
  rw [hint, h34] at hs
  have hpos : (0 : ℝ) ≤ (1 + a) ^ (3 / 4 : ℝ) := by positivity
  push_cast
  have hfirst : ((0 : ℝ) + 1) ^ (-(1 / 4 : ℝ)) = 1 := by simp
  rw [hfirst]
  have : (1 : ℝ) + a = (a : ℝ) + 1 := by ring
  rw [this] at hs
  simp only [Real.one_rpow] at hs
  push_cast at hs
  linarith

/-- Content: the order `N^{3/4}` is attained, every term is at least `N^{-1/4}`. -/
theorem quarter_content (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) ^ (3 / 4 : ℝ) ≤ ∑ i ∈ Finset.range N, ((i : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ i ∈ Finset.range N, (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ((i : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ N := by
      have := Finset.mem_range.mp hi; exact_mod_cast this
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hi' (by norm_num)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have : (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) = (N : ℝ) ^ (3 / 4 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN0]; norm_num
  linarith

/-- Labels that agree on every binary digit are equal. -/
theorem ne_subset_bits {X : Type*} (h c : X → ℕ) :
    {x | h x ≠ c x} ⊆ ⋃ j : ℕ, {x | (h x).testBit j ≠ (c x).testBit j} := by
  intro x hx
  by_contra hno
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hno
  exact hx (Nat.eq_of_testBit_eq hno)

/-- Content: the digit decomposition is not trivial, `1` and `3` differ only in digit `1`. -/
theorem bits_content : (1 : ℕ).testBit 0 = (3 : ℕ).testBit 0 ∧ (1 : ℕ).testBit 1 ≠ (3 : ℕ).testBit 1 := by
  decide

/-- Arithmetic step for the VC dimension of a digit class: `2^t ≤ 2 t k²` forces
`t ≤ 4 log₂ k + 6` (here `t = m / d_N` and the left side comes from shattering). -/
theorem bit_vc_bound {t k : ℝ} (ht : 0 ≤ t) (hk : 1 ≤ k)
    (h : (2 : ℝ) ^ t ≤ 2 * t * k ^ 2) : t ≤ 4 * Real.logb 2 k + 6 := by
  by_contra hlt
  push Not at hlt
  have hk0 : 0 < k := by linarith
  set a := Real.logb 2 k with ha
  have ha0 : 0 ≤ a := Real.logb_nonneg (by norm_num) hk
  have hk2 : k ^ 2 = (2 : ℝ) ^ (2 * a) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_two, ha,
      Real.rpow_logb (by norm_num) (by norm_num) hk0]
  -- 2^(t/2) > t/4 from exp(x) ≥ 1 + x
  have hexp : t / 4 < (2 : ℝ) ^ (t / 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have h1 := Real.add_one_le_exp (Real.log 2 * (t / 2))
    have hl : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    nlinarith [mul_le_mul_of_nonneg_right hl.le ht]
  have hsplit : (2 : ℝ) ^ t = (2 : ℝ) ^ (t / 2) * (2 : ℝ) ^ (t / 2) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  -- t/2 > 2a + 3, so 2^(t/2) ≥ 8 · 2^(2a)
  have hbig : (8 : ℝ) * (2 : ℝ) ^ (2 * a) ≤ (2 : ℝ) ^ (t / 2) := by
    have : (8 : ℝ) * (2 : ℝ) ^ (2 * a) = (2 : ℝ) ^ (2 * a + 3) := by
      rw [Real.rpow_add (by norm_num), mul_comm]; norm_num
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpos : 0 < (2 : ℝ) ^ (2 * a) := by positivity
  have hpos2 : 0 < (2 : ℝ) ^ (t / 2) := by positivity
  rw [hk2, hsplit] at h
  have h8 : 0 < 8 * (2 : ℝ) ^ (2 * a) := by positivity
  nlinarith [mul_lt_mul_of_pos_right hexp h8, mul_le_mul_of_nonneg_left hbig hpos2.le]

/-- Content: the bound is not vacuous, `t = 20` violates the premise for `k = 2`
(`2^20 > 2 · 20 · 4`). -/
theorem bit_vc_content : ¬ ((2 : ℝ) ^ (20 : ℝ) ≤ 2 * 20 * 2 ^ 2) := by
  norm_num

end WhiteboxPAC.Boost
