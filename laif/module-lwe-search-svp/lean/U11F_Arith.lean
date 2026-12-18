import Mathlib

/-!
Real arithmetic for the nearly orthogonal vector step: constants only, no vectors.
-/

namespace U11F

/-- The accuracy `ε₂ = θ₀ / (8000 n²)`. -/
noncomputable def eps2 (θ0 n : ℝ) : ℝ := θ0 / (8000 * n ^ 2)

/-- The main error term of the orthogonality estimate is at most `Θ' / (1000 n²)`, for
`s = n^{1/2} ≥ 4`, `C ≥ 10^5`, `ε' ≤ ϖ/(C n³ m' h)`, `e^h ≤ 3 s`, `Θ ≤ 1.01 Θ'`,
`Θ' ≥ ϖ²/(8h²)`. -/
theorem term_bound {s ϖ h m' ε' C Θ Θ' E : ℝ} (hs : 4 ≤ s) (hC : 100000 ≤ C) (hh : 1 ≤ h)
    (hϖ : 0 < ϖ) (hm : 0 < m') (hε0 : 0 ≤ ε') (hε : ε' ≤ ϖ / (C * (s ^ 2) ^ 3 * m' * h))
    (hE : E ≤ 3 * s) (hE0 : 0 ≤ E) (hΘ : Θ ≤ 1.01 * Θ') (hΘ0 : 0 ≤ Θ)
    (hΘ' : ϖ ^ 2 / (8 * h ^ 2) ≤ Θ') :
    30 * m' * ε' * E * Real.sqrt Θ ≤ Θ' / (1000 * s ^ 4) := by
  have hs0 : 0 < s := by linarith
  have hh0 : 0 < h := by linarith
  have hC0 : 0 < C := by linarith
  set r := Real.sqrt Θ' with hr
  have hΘ'0 : 0 ≤ Θ' := le_trans (by positivity) hΘ'
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = Θ' := Real.sq_sqrt hΘ'0
  -- ϖ / h ≤ 3 r
  have h1 : ϖ / h ≤ 3 * r := by
    have : (ϖ / h) ^ 2 ≤ (3 * r) ^ 2 := by
      have : (ϖ / h) ^ 2 = ϖ ^ 2 / h ^ 2 := by rw [div_pow]
      rw [this]
      have h8 : ϖ ^ 2 / h ^ 2 = 8 * (ϖ ^ 2 / (8 * h ^ 2)) := by field_simp
      rw [h8]; nlinarith [hΘ', hrr]
    exact le_of_sq_le_sq this (by positivity)
  have h2 : Real.sqrt Θ ≤ 1.01 * r := by
    have : Real.sqrt Θ ≤ Real.sqrt (1.01 * Θ') := Real.sqrt_le_sqrt hΘ
    refine this.trans ?_
    rw [Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 1.01 ≤ 1.01 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right this hr0
  have h3 : m' * ε' ≤ ϖ / (C * s ^ 6 * h) := by
    have : m' * ε' ≤ m' * (ϖ / (C * (s ^ 2) ^ 3 * m' * h)) := mul_le_mul_of_nonneg_left hε hm.le
    refine this.trans (le_of_eq ?_)
    have : (s ^ 2) ^ 3 = s ^ 6 := by ring
    rw [this]; field_simp
  have h4 : 30 * m' * ε' * E * Real.sqrt Θ ≤ 30 * (ϖ / (C * s ^ 6 * h)) * (3 * s) * (1.01 * r) := by
    have e1 : 30 * m' * ε' * E * Real.sqrt Θ = 30 * (m' * ε') * E * Real.sqrt Θ := by ring
    rw [e1]
    have hmε : 0 ≤ m' * ε' := by positivity
    gcongr
  have h5 : 30 * (ϖ / (C * s ^ 6 * h)) * (3 * s) * (1.01 * r)
      = 30 * (ϖ / h) * (3 * 1.01 * r) / (C * s ^ 5) := by field_simp
  have h6 : 30 * (ϖ / h) * (3 * 1.01 * r) / (C * s ^ 5) ≤ 30 * (3 * r) * (3 * 1.01 * r) / (C * s ^ 5) := by
    gcongr
  have h7 : 30 * (3 * r) * (3 * 1.01 * r) / (C * s ^ 5) ≤ Θ' / (1000 * s ^ 4) := by
    have : 30 * (3 * r) * (3 * 1.01 * r) = 272.7 * Θ' := by rw [← hrr]; ring
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 272.7 * Θ' * (1000 * s ^ 4) = 272700 * s ^ 4 * Θ' := by ring
    rw [this]
    have h8 : 272700 * s ^ 4 ≤ C * s ^ 5 := by
      have : 272700 ≤ C * s := by nlinarith
      nlinarith [pow_pos hs0 4]
    nlinarith
  linarith

end U11F
