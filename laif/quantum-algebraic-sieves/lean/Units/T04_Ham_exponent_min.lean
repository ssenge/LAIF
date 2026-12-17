import Targets.Common

/-!
# T04: the minimizing parameter of the Hamiltonicity exponent

Let `H2 x = -x log2 x - (1-x) log2 (1-x)` and, for the run parameter `σ = s / n` (with `s = n/2 - m`
runs per vertex), the exponent per vertex of `2 ^ L / P ^ w`:
`hamExp σ w = 1 - σ + w (1 - H2 (2 σ))`.
For `w = 1/2` the minimum over `0 < σ ≤ 1/2` is attained at `σ = 1/3` and equals
`(3 - log2 3) / 2 = log2 √(8/3)`.  For `w = 1` the minimum is `log2 (4 (√2 - 1))`, attained at
`σ = 1 - √2/2`.  Proof: README, paragraph "Hamiltonicity"
("For w = 1 the minimum is at 2m/n = √2 - 1 ... For w = 1/2 it is at σ = 1/3"); the derivative
`-1 + 2 w log2 (2σ / (1 - 2σ))` vanishes where `2σ/(1-2σ) = 2^(1/w)`, and the function is convex.
-/

namespace Targets

open Real

/-- Binary entropy in bits. -/
noncomputable def H2 (x : ℝ) : ℝ := -(x * Real.logb 2 x) - (1 - x) * Real.logb 2 (1 - x)

/-- Exponent per vertex of `2 ^ L / P ^ w` for the balanced split. -/
noncomputable def hamExp (σ w : ℝ) : ℝ := 1 - σ + w * (1 - H2 (2 * σ))

/-- Gibbs inequality for binary entropy: for `0 < x ≤ 1` and `0 < q < 1`,
`H2 x ≤ -(x log2 q) - (1-x) log2 (1-q)`. -/
theorem H2_le_cross (x q : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    H2 x ≤ -(x * Real.logb 2 q) - (1 - x) * Real.logb 2 (1 - q) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : -(x * Real.log x) - (1 - x) * Real.log (1 - x)
      ≤ -(x * Real.log q) - (1 - x) * Real.log (1 - q) := by
    rcases eq_or_lt_of_le hx1 with h | h
    · subst h
      have : Real.log q ≤ 0 := Real.log_nonpos hq0.le hq1.le
      simp
      linarith
    · have h1 : Real.log (q / x) ≤ q / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log ((1 - q) / (1 - x)) ≤ (1 - q) / (1 - x) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
      rw [Real.log_div hq0.ne' hx0.ne'] at h1
      rw [Real.log_div (by linarith) (by linarith)] at h2
      have e1 : x * (q / x - 1) = q - x := by field_simp
      have e2 : (1 - x) * ((1 - q) / (1 - x) - 1) = x - q := by
        have : (1 - x) ≠ 0 := by linarith
        field_simp; ring
      have m1 := mul_le_mul_of_nonneg_left h1 hx0.le
      have m2 := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 1 - x)
      nlinarith [m1, m2, e1, e2]
  unfold H2 Real.logb
  have := div_le_div_of_nonneg_right key hl.le
  calc _ = (-(x * Real.log x) - (1 - x) * Real.log (1 - x)) / Real.log 2 := by ring
    _ ≤ _ := this
    _ = _ := by ring

theorem hamExp_min_half (σ : ℝ) (h0 : 0 < σ) (h1 : σ ≤ 1 / 2) :
    (3 - Real.logb 2 3) / 2 ≤ hamExp σ (1 / 2) := by
  have g := H2_le_cross (2 * σ) (2 / 3) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have a1 : Real.logb 2 (2 / 3) = 1 - Real.logb 2 3 := by
    rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  have a2 : Real.logb 2 (1 - 2 / 3) = - Real.logb 2 3 := by
    rw [show (1 : ℝ) - 2 / 3 = (3 : ℝ)⁻¹ by norm_num, Real.logb_inv]
  rw [a1, a2] at g
  unfold hamExp
  nlinarith [g]

theorem hamExp_at_third : hamExp (1 / 3) (1 / 2) = (3 - Real.logb 2 3) / 2 ∧
    (3 - Real.logb 2 3) / 2 = Real.logb 2 (Real.sqrt (8 / 3)) := by
  have a1 : Real.logb 2 (2 / 3) = 1 - Real.logb 2 3 := by
    rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  have a2 : Real.logb 2 (1 - 2 / 3) = - Real.logb 2 3 := by
    rw [show (1 : ℝ) - 2 / 3 = (3 : ℝ)⁻¹ by norm_num, Real.logb_inv]
  constructor
  · unfold hamExp H2
    rw [show 2 * (1 / 3 : ℝ) = 2 / 3 by norm_num, a1, a2]
    ring
  · have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have e : Real.logb 2 (Real.sqrt (8 / 3)) = Real.logb 2 (8 / 3) / 2 := by
      unfold Real.logb
      rw [Real.log_sqrt (by norm_num)]
      ring
    rw [e, Real.logb_div (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    push_cast
    ring

theorem hamExp_min_one (σ : ℝ) (h0 : 0 < σ) (h1 : σ ≤ 1 / 2) :
    Real.logb 2 (4 * (Real.sqrt 2 - 1)) ≤ hamExp σ 1 := by
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s1 : 1 < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s3 : Real.sqrt 2 < 2 := by nlinarith
  have hq : 2 - Real.sqrt 2 = Real.sqrt 2 * (Real.sqrt 2 - 1) := by nlinarith
  have hsq : Real.logb 2 (Real.sqrt 2) = 1 / 2 := by
    unfold Real.logb
    rw [Real.log_sqrt (by norm_num)]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    field_simp
  have b1 : Real.logb 2 (2 - Real.sqrt 2) = 1 / 2 + Real.logb 2 (Real.sqrt 2 - 1) := by
    rw [hq, Real.logb_mul (by linarith) (by linarith), hsq]
  have b2 : Real.logb 2 (1 - (2 - Real.sqrt 2)) = Real.logb 2 (Real.sqrt 2 - 1) := by
    congr 1; ring
  have b3 : Real.logb 2 (4 * (Real.sqrt 2 - 1)) = 2 + Real.logb 2 (Real.sqrt 2 - 1) := by
    rw [Real.logb_mul (by norm_num) (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    push_cast; ring
  have g := H2_le_cross (2 * σ) (2 - Real.sqrt 2) (by linarith) (by linarith) (by linarith)
    (by linarith)
  rw [b1, b2] at g
  rw [b3]
  unfold hamExp
  nlinarith [g]

theorem hamExp_at_classical :
    hamExp (1 - Real.sqrt 2 / 2) 1 = Real.logb 2 (4 * (Real.sqrt 2 - 1)) := by
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s1 : 1 < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq : 2 - Real.sqrt 2 = Real.sqrt 2 * (Real.sqrt 2 - 1) := by nlinarith
  have hsq : Real.logb 2 (Real.sqrt 2) = 1 / 2 := by
    unfold Real.logb
    rw [Real.log_sqrt (by norm_num)]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    field_simp
  have b1 : Real.logb 2 (2 - Real.sqrt 2) = 1 / 2 + Real.logb 2 (Real.sqrt 2 - 1) := by
    rw [hq, Real.logb_mul (by linarith) (by linarith), hsq]
  have b2 : Real.logb 2 (1 - (2 - Real.sqrt 2)) = Real.logb 2 (Real.sqrt 2 - 1) := by
    congr 1; ring
  have b3 : Real.logb 2 (4 * (Real.sqrt 2 - 1)) = 2 + Real.logb 2 (Real.sqrt 2 - 1) := by
    rw [Real.logb_mul (by norm_num) (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    push_cast; ring
  unfold hamExp H2
  rw [show 2 * (1 - Real.sqrt 2 / 2) = 2 - Real.sqrt 2 by ring, b1, b2, b3]
  ring

/-- Non-vacuity: the minimum is a strict improvement over other parameters, e.g.
`hamExp (1/4) (1/2) > (3 - log2 3) / 2`, and the value `2 ^ ((3 - log2 3) / 2)` is below `1.633`. -/
theorem hamExp_content :
    (3 - Real.logb 2 3) / 2 < hamExp (1 / 4) (1 / 2) ∧ (2 : ℝ) ^ ((3 - Real.logb 2 3) / 2) < 1.633 := by
  constructor
  · have hH : H2 (2 * (1 / 4)) = 1 := by
      unfold H2
      rw [show 2 * (1 / 4 : ℝ) = 2⁻¹ by norm_num, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num,
        Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
      ring
    have hL : (3 : ℝ) / 2 < Real.logb 2 3 := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
      have : (2 : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt 8 := by
        rw [Real.sqrt_eq_rpow, show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [this]
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    unfold hamExp
    rw [hH]
    linarith
  · obtain ⟨-, h⟩ := hamExp_at_third
    rw [h, Real.rpow_logb (by norm_num) (by norm_num) (Real.sqrt_pos.2 (by norm_num))]
    rw [Real.sqrt_lt' (by norm_num)]; norm_num

end Targets
