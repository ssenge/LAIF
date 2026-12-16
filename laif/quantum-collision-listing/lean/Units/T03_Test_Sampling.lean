import Targets.Defs

/-!
# T03: the classical test of a stage

A stage draws `n` independent uniformly random `r`-subsets of the domain `D` and counts the marked ones. A
random `r`-subset is marked with probability `p = markedFrac f D r`. The test passes when at most `3 eta n / 2` of
the samples are marked. Chernoff bounds: if `p > 2 eta` the test passes with probability at most
`exp(-eta n / 16)`, and if `p <= eta` it fails with probability at most `exp(-eta n / 12)`; with
`n >= 16 c ln N / eta` these are at most `N^(-c)`.
Proof: README, Section 3, paragraph "It starts with a test".
-/

namespace Targets
open CollList

/-- The probability that a binomial variable with parameters `n`, `p` is at most `t`. -/
noncomputable def binomLE (n : ℕ) (p t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), if (k : ℝ) ≤ t then (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) else 0

/-- The probability that a binomial variable with parameters `n`, `p` exceeds `t`. -/
noncomputable def binomGT (n : ℕ) (p t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), if t < (k : ℝ) then (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) else 0

/-- Exponential moment bound for the lower tail. -/
theorem binomLE_le_mgf (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t l : ℝ) (hl : 0 ≤ l) :
    binomLE n p t ≤ Real.exp (l * t) * (1 - p + p * Real.exp (-l)) ^ n := by
  have key : ∀ k ∈ Finset.range (n + 1),
      (if (k : ℝ) ≤ t then (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) else 0) ≤
        Real.exp (l * t) * ((n.choose k : ℝ) * (p * Real.exp (-l)) ^ k * (1 - p) ^ (n - k)) := by
    intro k _
    have hw : 0 ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    have e : Real.exp (l * t) * ((n.choose k : ℝ) * (p * Real.exp (-l)) ^ k * (1 - p) ^ (n - k)) =
        Real.exp (l * (t - k)) * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
      rw [mul_pow, ← Real.exp_nat_mul, show l * (t - k) = l * t + (-l) * k by ring, Real.exp_add]
      ring_nf
    rw [e]
    split_ifs with h
    · have : 1 ≤ Real.exp (l * (t - k)) := Real.one_le_exp (by nlinarith)
      nlinarith
    · positivity
  calc binomLE n p t ≤ ∑ k ∈ Finset.range (n + 1),
        Real.exp (l * t) * ((n.choose k : ℝ) * (p * Real.exp (-l)) ^ k * (1 - p) ^ (n - k)) :=
        Finset.sum_le_sum key
    _ = Real.exp (l * t) * (1 - p + p * Real.exp (-l)) ^ n := by
      rw [← Finset.mul_sum, show 1 - p + p * Real.exp (-l) = p * Real.exp (-l) + (1 - p) by ring, add_pow]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring

/-- Exponential moment bound for the upper tail. -/
theorem binomGT_le_mgf (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t l : ℝ) (hl : 0 ≤ l) :
    binomGT n p t ≤ Real.exp (-(l * t)) * (1 - p + p * Real.exp l) ^ n := by
  have key : ∀ k ∈ Finset.range (n + 1),
      (if t < (k : ℝ) then (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) else 0) ≤
        Real.exp (-(l * t)) * ((n.choose k : ℝ) * (p * Real.exp l) ^ k * (1 - p) ^ (n - k)) := by
    intro k _
    have hw : 0 ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    have e : Real.exp (-(l * t)) * ((n.choose k : ℝ) * (p * Real.exp l) ^ k * (1 - p) ^ (n - k)) =
        Real.exp (l * (k - t)) * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
      rw [mul_pow, ← Real.exp_nat_mul, show l * (k - t) = -(l * t) + l * k by ring, Real.exp_add]
      ring_nf
    rw [e]
    split_ifs with h
    · have : 1 ≤ Real.exp (l * (k - t)) := Real.one_le_exp (by nlinarith)
      nlinarith
    · positivity
  calc binomGT n p t ≤ ∑ k ∈ Finset.range (n + 1),
        Real.exp (-(l * t)) * ((n.choose k : ℝ) * (p * Real.exp l) ^ k * (1 - p) ^ (n - k)) :=
        Finset.sum_le_sum key
    _ = Real.exp (-(l * t)) * (1 - p + p * Real.exp l) ^ n := by
      rw [← Finset.mul_sum, show 1 - p + p * Real.exp l = p * Real.exp l + (1 - p) by ring, add_pow]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring

theorem exp_neg_quarter_le : Real.exp (-(1/4 : ℝ)) ≤ 25/32 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 1/4) (by norm_num)
  rw [Real.exp_neg]
  have hp := Real.exp_pos (1/4 : ℝ)
  rw [inv_le_comm₀ hp (by norm_num)]
  norm_num at h ⊢
  linarith

theorem exp_half_le : Real.exp (1/2 : ℝ) ≤ 5/3 := by
  have h1 : Real.exp (1/2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 := Real.exp_one_lt_d9
  have hp := Real.exp_pos (1/2 : ℝ)
  nlinarith

/-- A random `r`-subset of `D` is marked with probability `markedFrac f D r`. -/
theorem sample_marked_prob {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (D : Finset α) (r : ℕ) :
    markedFrac f D r = (markedCount D f r : ℝ) / ((D.powersetCard r).card : ℝ) := by
  rw [Finset.card_powersetCard]
  rfl

/-- Soundness: a test that passes although the marked fraction exceeds `2 eta` has probability at most
`exp(-eta n / 16)`. -/
theorem test_sound {η p : ℝ} (hη : 0 < η) (hp : 2 * η < p) (hp1 : p ≤ 1) (n : ℕ) :
    binomLE n p (3 * η * n / 2) ≤ Real.exp (-(η * n) / 16) := by
  have hp0 : 0 ≤ p := by linarith
  refine (binomLE_le_mgf n hp0 hp1 (3 * η * n / 2) (1/4) (by norm_num)).trans ?_
  have hq : 0 ≤ 1 - p + p * Real.exp (-(1/4:ℝ)) := by
    have := Real.exp_pos (-(1/4:ℝ)); nlinarith
  have hb : 1 - p + p * Real.exp (-(1/4:ℝ)) ≤ Real.exp (-(7/32) * p) := by
    have := exp_neg_quarter_le
    have h2 := Real.add_one_le_exp (-(7/32) * p)
    nlinarith
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  calc Real.exp (1/4 * (3 * η * n / 2)) * (1 - p + p * Real.exp (-(1/4:ℝ))) ^ n
      ≤ Real.exp (1/4 * (3 * η * n / 2)) * (Real.exp (-(7/32) * p)) ^ n := by
        gcongr
    _ = Real.exp (1/4 * (3 * η * n / 2) + (-(7/32) * p) * n) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(η * n) / 16) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg (show (0:ℝ) ≤ p - 2 * η by linarith) hn]

/-- Completeness: a test fails although the marked fraction is at most `eta` with probability at most
`exp(-eta n / 12)`. -/
theorem test_complete {η p : ℝ} (hη : 0 < η) (hp0 : 0 ≤ p) (hp : p ≤ η) (n : ℕ) :
    binomGT n p (3 * η * n / 2) ≤ Real.exp (-(η * n) / 12) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  by_cases hη2 : 2 / 3 ≤ η
  · have h0 : binomGT n p (3 * η * n / 2) = 0 := by
      unfold binomGT
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [if_neg]
      push Not
      nlinarith
    rw [h0]; exact (Real.exp_pos _).le
  · push Not at hη2
    have hp1 : p ≤ 1 := by linarith
    refine (binomGT_le_mgf n hp0 hp1 (3 * η * n / 2) (1/2) (by norm_num)).trans ?_
    have hE := exp_half_le
    have hE1 : 1 ≤ Real.exp (1/2 : ℝ) := Real.one_le_exp (by norm_num)
    have hq : 0 ≤ 1 - p + p * Real.exp (1/2:ℝ) := by nlinarith
    have hb : 1 - p + p * Real.exp (1/2:ℝ) ≤ Real.exp ((2/3) * η) := by
      have h2 := Real.add_one_le_exp ((2/3) * η)
      nlinarith
    calc Real.exp (-(1/2 * (3 * η * n / 2))) * (1 - p + p * Real.exp (1/2:ℝ)) ^ n
        ≤ Real.exp (-(1/2 * (3 * η * n / 2))) * (Real.exp ((2/3) * η)) ^ n := by gcongr
      _ = Real.exp (-(1/2 * (3 * η * n / 2)) + ((2/3) * η) * n) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(η * n) / 12) := by
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg hη.le hn]

/-- The sample count: `n >= 16 c ln N / eta` gives error at most `N^(-c)`. -/
theorem test_samples {η c N : ℝ} {n : ℕ} (hη : 0 < η) (hc : 0 ≤ c) (hN : 2 ≤ N)
    (hn : 16 * c * Real.log N / η ≤ n) :
    Real.exp (-(η * n) / 16) ≤ N ^ (-c) ∧ Real.exp (-(η * n) / 12) ≤ N ^ (-c) := by
  have hN0 : 0 < N := by linarith
  rw [Real.rpow_def_of_pos hN0]
  have h1 : c * Real.log N ≤ η * n / 16 := by
    rw [div_le_iff₀ hη] at hn
    nlinarith
  have hn0 : 0 ≤ η * n := mul_nonneg hη.le (Nat.cast_nonneg n)
  constructor
  · apply Real.exp_le_exp.mpr; nlinarith
  · apply Real.exp_le_exp.mpr; nlinarith

/-- Non-vacuity: one sample, `eta = 1/4`, marked probability `p = 3/4`: the soundness bound is below one. -/
theorem test_content : binomLE 1 (3/4) (3 * (1/4) * 1 / 2) ≤ Real.exp (-((1/4:ℝ) * 1) / 16) ∧
    Real.exp (-((1/4:ℝ) * 1) / 16) < 1 := by
  constructor
  · have h1 : binomLE 1 (3/4) (3 * (1/4) * 1 / 2) = 1/4 := by
      unfold binomLE
      simp [Finset.sum_range_succ]
      norm_num
    rw [h1]
    have := Real.add_one_le_exp (-((1/4:ℝ) * 1) / 16)
    linarith
  · exact (Real.exp_lt_exp.mpr (by norm_num : -((1/4:ℝ) * 1) / 16 < 0)).trans_eq Real.exp_zero

/-- Failing case: with no samples the test always passes, so the soundness bound fails for `p > 2 eta`. -/
theorem test_needs_samples : ¬ (binomLE 0 (3/4) (3 * (1/4) * 0 / 2) ≤ 0) := by
  unfold binomLE
  simp

end Targets
