import Mathlib

/-!
# The sampling test

A test draws `m` independent uniformly random `r`-subsets of the current domain and counts the marked ones. The
count is binomial with success probability `p` equal to the marked fraction. The test passes when at most a
`1/1000` fraction of the samples are marked. If `p ≤ 1/1500` the test fails with probability at most
`exp(-m/24000)`, and if `p > 1/750` the test passes with probability at most `exp(-m/24000)`.
-/

namespace CollListG

open Finset Real
open scoped ENNReal

/-- The binomial weight `C(m, k) p^k (1-p)^(m-k)`. -/
noncomputable def binomW (m k : ℕ) (p : ℝ) : ℝ := (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)

theorem binomW_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (m k : ℕ) : 0 ≤ binomW m k p := by
  unfold binomW
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem binomW_sum (m : ℕ) (p : ℝ) : ∑ k ∈ range (m + 1), binomW m k p = 1 := by
  have := add_pow p (1 - p) m
  rw [show p + (1 - p) = 1 by ring, one_pow] at this
  rw [this]
  refine sum_congr rfl fun k _ => ?_
  unfold binomW; ring

/-- The binomial law on `{0, …, m}`. -/
noncomputable def binomPMF (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (m : ℕ) : PMF (Fin (m + 1)) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (binomW m i p)) (by
    rw [Fin.sum_univ_eq_sum_range (fun k => ENNReal.ofReal (binomW m k p)) (m + 1),
      ← ENNReal.ofReal_sum_of_nonneg (fun k _ => binomW_nonneg h0 h1 m k), binomW_sum]
    simp)

/-- The law of the answer of the test, for the marked fraction `ε` (clamped to `[0, 1]`) and `m` samples:
the test passes when `1000 k ≤ m`, `k` the number of marked samples. -/
noncomputable def testLaw (ε : ℝ) (m : ℕ) : PMF Bool :=
  (binomPMF (min 1 (max 0 ε)) (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _) m).map
    fun k : Fin (m + 1) => decide (1000 * (k : ℕ) ≤ m)

theorem testLaw_outer (ε : ℝ) (m : ℕ) (b : Bool) :
    (testLaw ε m).toOuterMeasure {b} = ENNReal.ofReal
      (∑ k ∈ (range (m + 1)).filter (fun k => decide (1000 * k ≤ m) = b), binomW m k (min 1 (max 0 ε))) := by
  classical
  unfold testLaw
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype]
  have h0 : 0 ≤ min 1 (max 0 ε) := le_min zero_le_one (le_max_left _ _)
  have h1 : min 1 (max 0 ε) ≤ 1 := min_le_left _ _
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => binomW_nonneg h0 h1 m k)]
  rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range (fun k : ℕ => if decide (1000 * k ≤ m) = b then
    ENNReal.ofReal (binomW m k (min 1 (max 0 ε))) else 0) (m + 1)]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : decide (1000 * (k : ℕ) ≤ m) = b
  · simp [Set.indicator, hk, binomPMF]
  · simp [Set.indicator, hk]

/-- Upper tail of the binomial law by the exponential moment. -/
theorem tail_upper (m a : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∑ k ∈ (range (m + 1)).filter (fun k => a ≤ k), binomW m k p ≤
      exp (-(t * a)) * exp (p * (exp t - 1)) ^ m := by
  have hexp : 1 + p * (exp t - 1) ≤ exp (p * (exp t - 1)) := by linarith [add_one_le_exp (p * (exp t - 1))]
  have hpos : 0 ≤ 1 + p * (exp t - 1) := by
    have : 1 ≤ exp t := one_le_exp ht
    nlinarith
  calc ∑ k ∈ (range (m + 1)).filter (fun k => a ≤ k), binomW m k p
      ≤ ∑ k ∈ (range (m + 1)).filter (fun k => a ≤ k), exp (-(t * a)) *
          ((m.choose k : ℝ) * (p * exp t) ^ k * (1 - p) ^ (m - k)) := by
        refine sum_le_sum fun k hk => ?_
        have hka : a ≤ k := (mem_filter.1 hk).2
        have hw := binomW_nonneg h0 h1 m k
        have h1k : 1 ≤ exp (t * (k - a)) := one_le_exp (mul_nonneg ht (by
          have : (a : ℝ) ≤ k := by exact_mod_cast hka
          linarith))
        have heq : exp (-(t * a)) * ((m.choose k : ℝ) * (p * exp t) ^ k * (1 - p) ^ (m - k)) =
            binomW m k p * exp (t * (k - a)) := by
          unfold binomW
          have : exp (t * (k - a)) = exp t ^ k * exp (-(t * a)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          rw [this, mul_pow]; ring
        rw [heq]
        nlinarith
    _ ≤ ∑ k ∈ range (m + 1), exp (-(t * a)) *
          ((m.choose k : ℝ) * (p * exp t) ^ k * (1 - p) ^ (m - k)) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => ?_
        have : 0 ≤ 1 - p := by linarith
        positivity
    _ = exp (-(t * a)) * (1 + p * (exp t - 1)) ^ m := by
        rw [← mul_sum]
        congr 1
        have := add_pow (p * exp t) (1 - p) m
        rw [show p * exp t + (1 - p) = 1 + p * (exp t - 1) by ring] at this
        rw [this]
        exact sum_congr rfl fun k _ => by ring
    _ ≤ _ := by gcongr


/-- Lower tail of the binomial law by the exponential moment. -/
theorem tail_lower (m a : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∑ k ∈ (range (m + 1)).filter (fun k => k ≤ a), binomW m k p ≤
      exp (t * a) * exp (-(p * (1 - exp (-t)))) ^ m := by
  have hexp : 1 - p * (1 - exp (-t)) ≤ exp (-(p * (1 - exp (-t)))) := by
    linarith [add_one_le_exp (-(p * (1 - exp (-t))))]
  have hpos : 0 ≤ 1 - p * (1 - exp (-t)) := by
    have : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have : 0 ≤ exp (-t) := (exp_pos _).le
    nlinarith
  calc ∑ k ∈ (range (m + 1)).filter (fun k => k ≤ a), binomW m k p
      ≤ ∑ k ∈ (range (m + 1)).filter (fun k => k ≤ a), exp (t * a) *
          ((m.choose k : ℝ) * (p * exp (-t)) ^ k * (1 - p) ^ (m - k)) := by
        refine sum_le_sum fun k hk => ?_
        have hka : k ≤ a := (mem_filter.1 hk).2
        have hw := binomW_nonneg h0 h1 m k
        have h1k : 1 ≤ exp (t * (a - k)) := one_le_exp (mul_nonneg ht (by
          have : (k : ℝ) ≤ a := by exact_mod_cast hka
          linarith))
        have heq : exp (t * a) * ((m.choose k : ℝ) * (p * exp (-t)) ^ k * (1 - p) ^ (m - k)) =
            binomW m k p * exp (t * (a - k)) := by
          unfold binomW
          have : exp (t * (a - k)) = exp (-t) ^ k * exp (t * a) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          rw [this, mul_pow]; ring
        rw [heq]
        nlinarith
    _ ≤ ∑ k ∈ range (m + 1), exp (t * a) *
          ((m.choose k : ℝ) * (p * exp (-t)) ^ k * (1 - p) ^ (m - k)) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => ?_
        have : 0 ≤ 1 - p := by linarith
        have := (exp_pos (-t)).le
        positivity
    _ = exp (t * a) * (1 - p * (1 - exp (-t))) ^ m := by
        rw [← mul_sum]
        congr 1
        have := add_pow (p * exp (-t)) (1 - p) m
        rw [show p * exp (-t) + (1 - p) = 1 - p * (1 - exp (-t)) by ring] at this
        rw [this]
        exact sum_congr rfl fun k _ => by ring
    _ ≤ _ := by gcongr

theorem exp_half_le : exp (1 / 2 : ℝ) ≤ 33 / 20 := by
  have h : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  nlinarith [exp_pos (1 / 2 : ℝ)]

theorem one_sub_exp_neg_quarter : 9 / 41 ≤ 1 - exp (-(1 / 4 : ℝ)) := by
  have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hpos := exp_pos (1 / 4 : ℝ)
  rw [Real.exp_neg]
  have : (41 / 32 : ℝ) ≤ exp (1 / 4) := by linarith
  rw [show (1 : ℝ) - (exp (1 / 4))⁻¹ = (exp (1 / 4) - 1) / exp (1 / 4) by field_simp]
  rw [div_le_div_iff₀ (by norm_num) hpos]
  nlinarith

/-- A marked fraction at most `1/1500` makes the test fail with probability at most `exp(-m/24000)`. -/
theorem test_fail_prob {ε : ℝ} (hε : ε ≤ 1 / 1500) (m : ℕ) :
    (testLaw ε m).toOuterMeasure {false} ≤ ENNReal.ofReal (exp (-(m : ℝ) / 24000)) := by
  rw [testLaw_outer]
  refine ENNReal.ofReal_le_ofReal ?_
  set p := min 1 (max 0 ε) with hp
  have hp0 : 0 ≤ p := le_min zero_le_one (le_max_left _ _)
  have hp1 : p ≤ 1 := min_le_left _ _
  have hp2 : p ≤ 1 / 1500 := (min_le_right _ _).trans (max_le (by norm_num) hε)
  have hsub : (range (m + 1)).filter (fun k => decide (1000 * k ≤ m) = false) ⊆
      (range (m + 1)).filter (fun k => m / 1000 + 1 ≤ k) := by
    intro k hk
    simp only [mem_filter, decide_eq_false_iff_not, not_le] at hk ⊢
    exact ⟨hk.1, by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => binomW_nonneg hp0 hp1 m k).trans ?_
  refine (tail_upper m (m / 1000 + 1) hp0 hp1 (t := 1 / 2) (by norm_num)).trans ?_
  have hmd : (m : ℝ) / 1000 ≤ ((m / 1000 + 1 : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := m) (b := 1000) (by norm_num)
    push_cast
    have h2 : (m : ℝ) < (m / 1000 : ℕ) * 1000 + 1000 := by exact_mod_cast (by omega : m < m / 1000 * 1000 + 1000)
    linarith
  have he := exp_half_le
  have e1 : (1 : ℝ) ≤ exp (1 / 2) := one_le_exp (by norm_num)
  calc exp (-((1 / 2 : ℝ) * ((m / 1000 + 1 : ℕ) : ℝ))) * exp (p * (exp (1 / 2) - 1)) ^ m
      ≤ exp (-((1 / 2 : ℝ) * ((m : ℝ) / 1000))) * exp ((1 / 1500) * (33 / 20 - 1)) ^ m := by
        gcongr
    _ ≤ exp (-(m : ℝ) / 24000) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith


/-- A marked fraction above `1/750` makes the test pass with probability at most `exp(-m/24000)`. -/
theorem test_pass_prob {ε : ℝ} (hε : 1 / 750 < ε) (m : ℕ) :
    (testLaw ε m).toOuterMeasure {true} ≤ ENNReal.ofReal (exp (-(m : ℝ) / 24000)) := by
  rw [testLaw_outer]
  refine ENNReal.ofReal_le_ofReal ?_
  set p := min 1 (max 0 ε) with hp
  have hp0 : 0 ≤ p := le_min zero_le_one (le_max_left _ _)
  have hp1 : p ≤ 1 := min_le_left _ _
  have hp2 : 1 / 750 ≤ p := le_min (by norm_num) (le_max_of_le_right hε.le)
  have hsub : (range (m + 1)).filter (fun k => decide (1000 * k ≤ m) = true) ⊆
      (range (m + 1)).filter (fun k => k ≤ m / 1000) := by
    intro k hk
    simp only [mem_filter, decide_eq_true_eq] at hk ⊢
    exact ⟨hk.1, by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => binomW_nonneg hp0 hp1 m k).trans ?_
  refine (tail_lower m (m / 1000) hp0 hp1 (t := 1 / 4) (by norm_num)).trans ?_
  have hmd : ((m / 1000 : ℕ) : ℝ) ≤ (m : ℝ) / 1000 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self m 1000
  have he := one_sub_exp_neg_quarter
  calc exp ((1 / 4 : ℝ) * ((m / 1000 : ℕ) : ℝ)) * exp (-(p * (1 - exp (-(1 / 4 : ℝ))))) ^ m
      ≤ exp ((1 / 4 : ℝ) * ((m : ℝ) / 1000)) * exp (-((1 / 750) * (9 / 41))) ^ m := by
        gcongr
    _ ≤ exp (-(m : ℝ) / 24000) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith

end CollListG
