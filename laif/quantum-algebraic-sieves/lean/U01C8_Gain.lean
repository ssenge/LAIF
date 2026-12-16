import Mathlib

/-!
# Gain factor 1.0146^n over the classical bases

The classical bases for undirected Hamiltonicity and k-path are `(4 (sqrt 2 - 1))^n`, and the
new bases are `((8/3)^(1/2))^n = (sqrt (8/3))^n`. The ratio of the classical base to the new base
is at least `1.0146`, so the gain is a factor `1.0146^n`.
-/

open Real

namespace U01C8

/-- The classical base `4 (sqrt 2 - 1)`. -/
noncomputable def classicalBase : ℝ := 4 * (Real.sqrt 2 - 1)

/-- The new base `(8/3)^(1/2)`. -/
noncomputable def newBase : ℝ := Real.sqrt (8 / 3)

lemma newBase_pos : 0 < newBase := Real.sqrt_pos.2 (by norm_num)

lemma newBase_le : newBase ≤ 1.633 := by
  unfold newBase
  apply Real.sqrt_le_iff.2
  constructor <;> norm_num

lemma sqrt_two_ge : (1.414213 : ℝ) ≤ Real.sqrt 2 := by
  apply Real.le_sqrt_of_sq_le
  norm_num

/-- The ratio of the bases is at least `1.0146`. -/
theorem ratio_ge : (1.0146 : ℝ) ≤ classicalBase / newBase := by
  rw [le_div_iff₀ newBase_pos]
  have h1 := newBase_le
  have h2 := sqrt_two_ge
  unfold classicalBase
  nlinarith

/-- Gain over the classical bases: `(4 (sqrt 2 - 1))^n / (sqrt (8/3))^n >= 1.0146^n`. -/
theorem gain_factor (n : ℕ) :
    (1.0146 : ℝ) ^ n ≤ classicalBase ^ n / newBase ^ n := by
  rw [← div_pow]
  exact pow_le_pow_left₀ (by norm_num) ratio_ge n

/-- The same in the form `classical <= 1.0146^-n`-free product: the new cost times the gain
is at most the classical cost. -/
theorem gain_factor_mul (n : ℕ) :
    (1.0146 : ℝ) ^ n * newBase ^ n ≤ classicalBase ^ n := by
  have h := gain_factor n
  rw [le_div_iff₀ (pow_pos newBase_pos n)] at h
  exact h

/-- Non-vacuity: the hypothesis-free statement holds for `n = 1000`, and the ratio is
strictly below `1.0147`, so the factor `1.0146` cannot be replaced by `1.0147`. -/
theorem gain_sharp : classicalBase / newBase < 1.0147 := by
  rw [div_lt_iff₀ newBase_pos]
  have h1 : (1.6329 : ℝ) ≤ newBase := by
    unfold newBase
    apply Real.le_sqrt_of_sq_le
    norm_num
  have h2 : Real.sqrt 2 ≤ 1.414214 := by
    apply Real.sqrt_le_iff.2
    constructor <;> norm_num
  unfold classicalBase
  nlinarith

/-- With `1.0147` the conclusion fails for large `n`. -/
theorem gain_fails_1_0147 : ∃ n : ℕ, ¬ ((1.0147 : ℝ) ^ n ≤ classicalBase ^ n / newBase ^ n) := by
  have hr := gain_sharp
  have hr0 : 0 ≤ classicalBase / newBase := div_nonneg (by
    unfold classicalBase
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith) newBase_pos.le
  refine ⟨1, ?_⟩
  rw [← div_pow]
  simpa using hr

end U01C8
