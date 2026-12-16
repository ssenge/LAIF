import Targets.Defs

/-!
# T07: the endings of a run by reading the whole function

A run ends by reading `f` in `O(N)` time in three cases: `N < 12`; the guess reaches `N^(2/3)`; the domain
drops below `N/2`. Each costs at most the bound of Theorem 1: with `K` colliding pairs, `N <= 3 N^(2/3) (K+1)^(1/3)`
in the first case; `N <= 6000 √N K^(3/4)` in the second, since the guess `2^I >= N^(2/3)` follows a stage with
`2^(I-1) <= 32 K / eta` or `2 * 2^(I-1) <= K`; `N <= 2 √N K^(3/4)` in the third, since the removed classes
number at least `N/2` elements and `c <= 2 C(c,2)`.
-/

namespace Targets

/-- Cubing the exponent `2/3`. -/
lemma rpow_two_thirds_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((2:ℝ) / 3)) ^ 3 = x ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast]
  norm_num

/-- `x^(2/3) ≤ y` follows from `x^2 ≤ y^3`. -/
lemma rpow_two_thirds_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 3) :
    x ^ ((2:ℝ) / 3) ≤ y := by
  have h0 : 0 ≤ x ^ ((2:ℝ) / 3) := Real.rpow_nonneg hx _
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hy ?_
  rw [rpow_two_thirds_cube hx]; exact h

/-- Fourth power of `K^(3/4)`. -/
lemma rpow_three_quarters_pow4 {K : ℝ} (hK : 0 ≤ K) : (K ^ ((3:ℝ) / 4)) ^ 4 = K ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hK, ← Real.rpow_natCast]
  norm_num

/-- If `N^2 ≤ c^4 K^3` then `N ≤ c √N K^(3/4)`. -/
lemma scan_key {N K c : ℝ} (hN : 0 ≤ N) (hK : 0 ≤ K) (hc : 0 ≤ c) (h : N ^ 2 ≤ c ^ 4 * K ^ 3) :
    N ≤ c * Real.sqrt N * K ^ ((3:ℝ) / 4) := by
  set t := K ^ ((3:ℝ) / 4) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hK _
  have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have h4 : (Real.sqrt N) ^ 4 ≤ (c * t) ^ 4 := by
    have : (Real.sqrt N) ^ 4 = N ^ 2 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hN]
    rw [this, mul_pow, ht, rpow_three_quarters_pow4 hK]; exact h
  have h1 : Real.sqrt N ≤ c * t :=
    le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (mul_nonneg hc ht0) h4
  calc N = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN).symm
    _ ≤ Real.sqrt N * (c * t) := mul_le_mul_of_nonneg_left h1 hs0
    _ = c * Real.sqrt N * t := by ring

/-- First ending: `N < 12`. -/
theorem scan_small {N K : ℝ} (hN : 1 ≤ N) (h12 : N < 12) (hK : 0 ≤ K) :
    N ≤ 3 * N ^ ((2:ℝ) / 3) * (K + 1) ^ ((1:ℝ) / 3) := by
  have hN0 : 0 ≤ N := by linarith
  have h1 : (1:ℝ) ≤ (K + 1) ^ ((1:ℝ) / 3) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have h2 : N ≤ 3 * N ^ ((2:ℝ) / 3) := by
    have hp : 0 < N ^ ((2:ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
    have hc : (N ^ ((2:ℝ) / 3)) ^ 3 = N ^ 2 := rpow_two_thirds_cube hN0
    -- N ≤ 3 p with p^3 = N^2: otherwise N > 3p gives N^3 > 27 p^3 = 27 N^2, so N > 27
    by_contra hcon
    rw [not_le] at hcon
    have h3 : (3 * N ^ ((2:ℝ) / 3)) ^ 3 < N ^ 3 :=
      pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
    rw [mul_pow, hc] at h3
    nlinarith [sq_nonneg N]
  calc N ≤ 3 * N ^ ((2:ℝ) / 3) := h2
    _ = 3 * N ^ ((2:ℝ) / 3) * 1 := by ring
    _ ≤ 3 * N ^ ((2:ℝ) / 3) * (K + 1) ^ ((1:ℝ) / 3) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Second ending: the guess reaches `N^(2/3)`. -/
theorem scan_threshold {N K : ℝ} (hN : 12 ≤ N) (hK : 0 ≤ K) (I : ℕ)
    (hprev : ∀ i < I, (2:ℝ) ^ i ≤ 32 * K / (1 / 1500) ∨ 2 * (2:ℝ) ^ i ≤ K)
    (hI : N ^ ((2:ℝ) / 3) ≤ (2:ℝ) ^ I) : N ≤ 6000 * Real.sqrt N * K ^ ((3:ℝ) / 4) := by
  have hN0 : 0 ≤ N := by linarith
  apply scan_key hN0 hK (by norm_num)
  have hp : 0 ≤ N ^ ((2:ℝ) / 3) := Real.rpow_nonneg hN0 _
  have hc : (N ^ ((2:ℝ) / 3)) ^ 3 = N ^ 2 := rpow_two_thirds_cube hN0
  -- N^(2/3) ≥ 1 since N ≥ 12
  have hge : 1 ≤ N ^ ((2:ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  cases I with
  | zero =>
    exfalso
    have h1 : (N ^ ((2:ℝ) / 3)) ^ 3 ≤ 1 := pow_le_one₀ hp (by simpa using hI)
    rw [hc] at h1
    nlinarith
  | succ J =>
    have hJ := hprev J (Nat.lt_succ_self J)
    have hpow : (2:ℝ) ^ (J + 1) = 2 * 2 ^ J := by ring
    rw [hpow] at hI
    have hK3 : 0 ≤ K ^ 3 := by positivity
    rcases hJ with h | h
    · -- 2^J ≤ 48000 K, so N^(2/3) ≤ 96000 K
      have h' : N ^ ((2:ℝ) / 3) ≤ 96000 * K := by linarith
      have h3 : (N ^ ((2:ℝ) / 3)) ^ 3 ≤ (96000 * K) ^ 3 := pow_le_pow_left₀ hp h' 3
      rw [hc] at h3
      calc N ^ 2 ≤ (96000 * K) ^ 3 := h3
        _ = 96000 ^ 3 * K ^ 3 := by ring
        _ ≤ 6000 ^ 4 * K ^ 3 := by
          apply mul_le_mul_of_nonneg_right _ hK3; norm_num
    · -- 2 * 2^J ≤ K
      have h' : N ^ ((2:ℝ) / 3) ≤ K := by linarith
      have h3 : (N ^ ((2:ℝ) / 3)) ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ hp h' 3
      rw [hc] at h3
      calc N ^ 2 ≤ K ^ 3 := h3
        _ = 1 * K ^ 3 := by ring
        _ ≤ 6000 ^ 4 * K ^ 3 := by
          apply mul_le_mul_of_nonneg_right _ hK3; norm_num

/-- Third ending: the domain drops below `N/2`, `removed` elements lie in classes, `removed <= 2K`. -/
theorem scan_domain {N K removed : ℝ} (hN : 12 ≤ N) (hd : N / 2 < removed) (hk : removed ≤ 2 * K) :
    N ≤ 2 * Real.sqrt N * K ^ ((3:ℝ) / 4) := by
  have hN0 : 0 ≤ N := by linarith
  have hK4 : N / 4 < K := by linarith
  have hK : 0 ≤ K := by linarith
  apply scan_key hN0 hK (by norm_num)
  have h1 : (N / 4) ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ (by linarith) hK4.le 3
  nlinarith [sq_nonneg N, mul_nonneg hN0 (sq_nonneg N)]

/-- Non-vacuity: `N = 10^6`, `K = N^(2/3)`, `I = 17` satisfy the hypotheses of the second ending. -/
theorem scan_threshold_content : ∃ N K : ℝ, 12 ≤ N ∧ 0 ≤ K ∧ N ^ ((2:ℝ) / 3) ≤ (2:ℝ) ^ 17 ∧
    ∀ i < 17, (2:ℝ) ^ i ≤ 32 * K / (1 / 1500) ∨ 2 * (2:ℝ) ^ i ≤ K := by
  refine ⟨10 ^ 6, 10 ^ 4, by norm_num, by norm_num, ?_, ?_⟩
  · exact rpow_two_thirds_le (by norm_num) (by norm_num) (by norm_num)
  · intro i hi
    left
    have : (2:ℝ) ^ i ≤ 2 ^ 16 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2:ℝ) ^ 16 ≤ 32 * 10 ^ 4 / (1 / 1500) := by norm_num
    linarith

/-- Failing case: with a small `K` and a large guess the conclusion fails (the hypothesis `hprev` excludes it). -/
theorem scan_threshold_needs_prev : ∃ N K : ℝ, 12 ≤ N ∧ 0 ≤ K ∧ ∃ I : ℕ, N ^ ((2:ℝ) / 3) ≤ (2:ℝ) ^ I ∧
    ¬ N ≤ 6000 * Real.sqrt N * K ^ ((3:ℝ) / 4) := by
  refine ⟨12, 0, by norm_num, le_refl _, 4, ?_, ?_⟩
  · exact rpow_two_thirds_le (by norm_num) (by norm_num) (by norm_num)
  · rw [Real.zero_rpow (by norm_num)]; norm_num

end Targets
