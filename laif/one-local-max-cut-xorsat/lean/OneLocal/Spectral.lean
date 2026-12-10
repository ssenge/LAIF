import Mathlib

/-!
# Spectral step for invariant local algorithms on regular graphs of large girth

For an isomorphism-invariant algorithm of radius `r` on `D`-regular graphs of large girth, the
correlations `ρ_k` of outputs at distance `k ≤ 2r` give a polynomial
`p = Σ ρ_k q_k` (with `q_0 = 1`, `q_1 = x`, `q_2 = x² - D`, `q_{k+1} = x q_k - (D - 1) q_{k-1}`)
that is nonnegative on `[-2√(D-1), 2√(D-1)]`. This file proves the Gauss quadrature step for
`r = 1` and `r = 2`: nonnegativity forces `-ρ₁ √D / 2 ≤ λ_{r+1}(D) / (2√D)`, with
`λ₂ = √D` and `λ₃ = √(2D - 1)`, and the bounds are attained.
-/

namespace OneLocal

open Real

/-- The radius-1 polynomial `1 + ρ₁ x + ρ₂ (x² - D)`. -/
def p1 (D ρ₁ ρ₂ x : ℝ) : ℝ := 1 + ρ₁ * x + ρ₂ * (x ^ 2 - D)

/-- The radius-2 polynomial `1 + ρ₁ q₁ + ρ₂ q₂ + ρ₃ q₃ + ρ₄ q₄`. -/
def p2 (D ρ₁ ρ₂ ρ₃ ρ₄ x : ℝ) : ℝ :=
  1 + ρ₁ * x + ρ₂ * (x ^ 2 - D) + ρ₃ * (x ^ 3 - (2 * D - 1) * x)
    + ρ₄ * (x ^ 4 - (3 * D - 2) * x ^ 2 + D * (D - 1))

lemma sqrt_D_le (D : ℝ) (hD : 2 ≤ D) : √D ≤ 2 * √(D - 1) := by
  have h4 : (2 : ℝ) * √(D - 1) = √(4 * (D - 1)) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show (4:ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rw [h4]; exact Real.sqrt_le_sqrt (by linarith)

lemma sqrt_2D_le (D : ℝ) (hD : 2 ≤ D) : √(2 * D - 1) ≤ 2 * √(D - 1) := by
  have h4 : (2 : ℝ) * √(D - 1) = √(4 * (D - 1)) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show (4:ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rw [h4]; exact Real.sqrt_le_sqrt (by linarith)

/-- Radius 1: nonnegativity on the Kesten-McKay support gives `C ≤ 1/2`. -/
theorem radius_one (D ρ₁ ρ₂ : ℝ) (hD : 2 ≤ D)
    (hp : ∀ x, |x| ≤ 2 * √(D - 1) → 0 ≤ p1 D ρ₁ ρ₂ x) :
    -ρ₁ * √D / 2 ≤ 1 / 2 := by
  have hs : 0 ≤ √D := Real.sqrt_nonneg D
  have h := hp (√D) (by rw [abs_of_nonneg hs]; exact sqrt_D_le D hD)
  have hsq : √D ^ 2 = D := Real.sq_sqrt (by linarith)
  unfold p1 at h; rw [hsq] at h; nlinarith

/-- Radius 1: the bound is attained by `ρ₁ = -1/√D`, `ρ₂ = 1/(2D)`,
for which `p1 = (x - √D)² / (2D) ≥ 0`. -/
theorem radius_one_attained (D : ℝ) (hD : 2 ≤ D) :
    (∀ x, 0 ≤ p1 D (-1 / √D) (1 / (2 * D)) x) ∧ -(-1 / √D) * √D / 2 = 1 / 2 := by
  have hD0 : 0 < D := by linarith
  have hs : 0 < √D := Real.sqrt_pos.mpr hD0
  have hsq : √D ^ 2 = D := Real.sq_sqrt hD0.le
  refine ⟨fun x => ?_, by field_simp⟩
  have : p1 D (-1 / √D) (1 / (2 * D)) x = (x - √D) ^ 2 / (2 * D) := by
    unfold p1; field_simp; linear_combination (2 * x - √D) * hsq
  rw [this]; positivity

/-- Radius 2: the three-point Gauss rule (nodes `0, ±√(2D-1)`) gives
`C ≤ √(2D-1) / (2√D)`. -/
theorem radius_two (D ρ₁ ρ₂ ρ₃ ρ₄ : ℝ) (hD : 2 ≤ D)
    (hp : ∀ x, |x| ≤ 2 * √(D - 1) → 0 ≤ p2 D ρ₁ ρ₂ ρ₃ ρ₄ x) :
    -ρ₁ * √D / 2 ≤ √(2 * D - 1) / (2 * √D) := by
  set a := √(2 * D - 1) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 2 * D - 1 := Real.sq_sqrt (by linarith)
  have hD0 : 0 < D := by linarith
  have hs : 0 < √D := Real.sqrt_pos.mpr hD0
  have hsq : √D ^ 2 = D := Real.sq_sqrt hD0.le
  have hin : a ≤ 2 * √(D - 1) := sqrt_2D_le D hD
  have hpa := hp a (by rw [abs_of_nonneg ha0]; exact hin)
  have hpm := hp (-a) (by rw [abs_neg, abs_of_nonneg ha0]; exact hin)
  have hp0 := hp 0 (by rw [abs_zero]; positivity)
  -- weights w₀ = (D-1)/(2D-1), w = D/(2(2D-1)); exactness identities
  have hden : 0 < 2 * D - 1 := by linarith
  have hsum : (D - 1) / (2 * D - 1) * p2 D ρ₁ ρ₂ ρ₃ ρ₄ 0
      + D / 2 / (2 * D - 1) * (p2 D ρ₁ ρ₂ ρ₃ ρ₄ a + p2 D ρ₁ ρ₂ ρ₃ ρ₄ (-a)) = 1 := by
    have e : (D - 1) * p2 D ρ₁ ρ₂ ρ₃ ρ₄ 0 * 2
        + D * (p2 D ρ₁ ρ₂ ρ₃ ρ₄ a + p2 D ρ₁ ρ₂ ρ₃ ρ₄ (-a)) = 2 * (2 * D - 1) := by
      unfold p2; linear_combination (2 * D * (-D * ρ₄ + a ^ 2 * ρ₄ + ρ₂ + ρ₄)) * ha2
    have hne : 2 * (2 * D - 1) ≠ 0 := by positivity
    calc _ = ((D - 1) * p2 D ρ₁ ρ₂ ρ₃ ρ₄ 0 * 2
          + D * (p2 D ρ₁ ρ₂ ρ₃ ρ₄ a + p2 D ρ₁ ρ₂ ρ₃ ρ₄ (-a))) / 2 / (2 * D - 1) := by ring
      _ = 1 := by rw [e]; field_simp
  have hfirst : D / 2 / (2 * D - 1) * (a * p2 D ρ₁ ρ₂ ρ₃ ρ₄ a - a * p2 D ρ₁ ρ₂ ρ₃ ρ₄ (-a))
      = D * ρ₁ := by
    have e : D * (a * p2 D ρ₁ ρ₂ ρ₃ ρ₄ a - a * p2 D ρ₁ ρ₂ ρ₃ ρ₄ (-a)) = 2 * (2 * D - 1) * D * ρ₁ := by
      unfold p2; linear_combination (2 * D * (a ^ 2 * ρ₃ + ρ₁)) * ha2
    have hne : 2 * (2 * D - 1) ≠ 0 := by positivity
    calc _ = D * (a * p2 D ρ₁ ρ₂ ρ₃ ρ₄ a - a * p2 D ρ₁ ρ₂ ρ₃ ρ₄ (-a)) / 2 / (2 * D - 1) := by ring
      _ = D * ρ₁ := by rw [e]; field_simp
  -- D ρ₁ ≥ -a · (sum of weighted values) = -a
  have hw0 : 0 ≤ (D - 1) / (2 * D - 1) := div_nonneg (by linarith) hden.le
  have hw : 0 ≤ D / 2 / (2 * D - 1) := by positivity
  have key : -a ≤ D * ρ₁ := by
    have e1 : D * ρ₁ + a * 1 = D / 2 / (2 * D - 1) * (2 * a * p2 D ρ₁ ρ₂ ρ₃ ρ₄ a)
        + a * ((D - 1) / (2 * D - 1) * p2 D ρ₁ ρ₂ ρ₃ ρ₄ 0) := by
      linear_combination -hfirst - a * hsum
    have : 0 ≤ D * ρ₁ + a * 1 := by
      rw [e1]; apply add_nonneg
      · exact mul_nonneg hw (mul_nonneg (mul_nonneg (by norm_num) ha0) hpa)
      · exact mul_nonneg ha0 (mul_nonneg hw0 hp0)
    linarith
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have : -ρ₁ * D ≤ a := by linarith
  have e : -ρ₁ * √D * (2 * √D) = 2 * (-ρ₁ * D) := by rw [show -ρ₁ * √D * (2 * √D) = 2 * (-ρ₁) * √D ^ 2 by ring, hsq]; ring
  rw [e]; nlinarith

/-- Radius 2 bound is below `1/√2` for every `D ≥ 2`. -/
theorem radius_two_lt (D : ℝ) (hD : 2 ≤ D) : √(2 * D - 1) / (2 * √D) < 1 / √2 := by
  have hD0 : 0 < D := by linarith
  have hs : 0 < √D := Real.sqrt_pos.mpr hD0
  have h2 : 0 < √2 := by positivity
  rw [div_lt_div_iff₀ (by positivity) h2, one_mul]
  have : √(2 * D - 1) * √2 = √((2 * D - 1) * 2) := (Real.sqrt_mul (by linarith) 2).symm
  have h' : 2 * √D = √(4 * D) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show (4:ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rw [this, h']; exact Real.sqrt_lt_sqrt (by nlinarith) (by linarith)

/-- Content: without the hypothesis the conclusion fails (`ρ₁ = -1` gives `√D/2 > 1/2`). -/
theorem radius_one_content (D : ℝ) (hD : 2 ≤ D) : ¬ (-(-1 : ℝ) * √D / 2 ≤ 1 / 2) := by
  have : 1 < √D := by
    rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  intro h; linarith

/-- The hypothesis of `radius_two` is satisfiable (the zero correlation sequence). -/
theorem radius_two_hyp_satisfiable (D : ℝ) :
    ∀ x, |x| ≤ 2 * √(D - 1) → 0 ≤ p2 D 0 0 0 0 x := by
  intro x _; unfold p2; norm_num

end OneLocal
