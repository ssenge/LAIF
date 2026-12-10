import Mathlib

/-!
# Frequency splitting for the averaged SIGReg statistic

With `F = |f̂|²` the squared Fourier transform of the density difference, `W` the direction averaged weight and
`A = (1 + |ξ|²)^β` the Sobolev weight, the averaged statistic is `∫ F W` and the smoothness budget is `∫ F A`.
`split_bound` bounds `∫ F` (the squared `L²` distance up to the Plancherel constant) by `S / m + K² / a` whenever
`W ≥ m` on a set `B` and `A ≥ a` off it. `gauss_rate` specializes it to the Gaussian weight at the radius
`R = √(log (1 / S))`, which gives the logarithmic rate.
-/

open MeasureTheory

namespace SigregRate

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Splitting bound: `∫ F ≤ S / m + K² / a`. -/
theorem split_bound (F W A : α → ℝ) (B : Set α) (m a S K2 : ℝ) (hm : 0 < m) (ha : 0 < a)
    (hF : ∀ x, 0 ≤ F x) (hW0 : ∀ x, 0 ≤ W x) (hA0 : ∀ x, 0 ≤ A x)
    (hW : ∀ x ∈ B, m ≤ W x) (hA : ∀ x ∉ B, a ≤ A x)
    (hFi : Integrable F μ) (hFW : Integrable (fun x => F x * W x) μ) (hFA : Integrable (fun x => F x * A x) μ)
    (hS : ∫ x, F x * W x ∂μ ≤ S) (hK : ∫ x, F x * A x ∂μ ≤ K2) :
    ∫ x, F x ∂μ ≤ S / m + K2 / a := by
  have hpt : ∀ x, F x ≤ F x * W x / m + F x * A x / a := by
    intro x
    have h1 : 0 ≤ F x * W x / m := div_nonneg (mul_nonneg (hF x) (hW0 x)) hm.le
    have h2 : 0 ≤ F x * A x / a := div_nonneg (mul_nonneg (hF x) (hA0 x)) ha.le
    by_cases hx : x ∈ B
    · have : F x ≤ F x * W x / m := by
        rw [le_div_iff₀ hm]; exact mul_le_mul_of_nonneg_left (hW x hx) (hF x)
      linarith
    · have : F x ≤ F x * A x / a := by
        rw [le_div_iff₀ ha]; exact mul_le_mul_of_nonneg_left (hA x hx) (hF x)
      linarith
  calc ∫ x, F x ∂μ ≤ ∫ x, (F x * W x / m + F x * A x / a) ∂μ :=
        integral_mono hFi ((hFW.div_const m).add (hFA.div_const a)) hpt
    _ = (∫ x, F x * W x ∂μ) / m + (∫ x, F x * A x ∂μ) / a := by
        rw [integral_add (hFW.div_const m) (hFA.div_const a), integral_div, integral_div]
    _ ≤ S / m + K2 / a := by gcongr

/-- Gaussian weight: with `W ≥ e^{-R²/2} / (c R^k)` on the ball of radius `R = √(log (1/S))` (`k = d - 1`) and
`A x = (1 + ‖x‖²)^β`, the bound reads `∫ F ≤ c R^k √S + K² / (1 + log (1/S))^β`. -/
theorem gauss_rate {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {ν : Measure E}
    (F W : E → ℝ) (c S K2 β : ℝ) (k : ℕ) (hc : 0 < c) (hS0 : 0 < S) (hS1 : S < 1) (hβ : 0 ≤ β)
    (hF : ∀ x, 0 ≤ F x) (hW0 : ∀ x, 0 ≤ W x)
    (hW : ∀ x, ‖x‖ ≤ Real.sqrt (Real.log (1 / S)) →
      Real.exp (-(Real.sqrt (Real.log (1 / S)))^2 / 2) / (c * (Real.sqrt (Real.log (1 / S)))^k) ≤ W x)
    (hFi : Integrable F ν) (hFW : Integrable (fun x => F x * W x) ν)
    (hFA : Integrable (fun x => F x * (1 + ‖x‖^2) ^ β) ν)
    (hSb : ∫ x, F x * W x ∂ν ≤ S) (hK : ∫ x, F x * (1 + ‖x‖^2) ^ β ∂ν ≤ K2) :
    ∫ x, F x ∂ν ≤ c * (Real.sqrt (Real.log (1 / S)))^k * Real.sqrt S + K2 / (1 + Real.log (1 / S)) ^ β := by
  set R := Real.sqrt (Real.log (1 / S)) with hRdef
  have hL : 0 < Real.log (1 / S) := Real.log_pos (by rw [lt_div_iff₀ hS0]; linarith)
  have hR : 0 < R := Real.sqrt_pos.mpr hL
  have hR2 : R ^ 2 = Real.log (1 / S) := Real.sq_sqrt hL.le
  have hm : 0 < Real.exp (-R^2 / 2) / (c * R^k) := div_pos (Real.exp_pos _) (mul_pos hc (pow_pos hR k))
  have ha : 0 < (1 + R^2) ^ β := Real.rpow_pos_of_pos (by positivity) β
  have hsplit := split_bound (μ := ν) F W (fun x => (1 + ‖x‖^2) ^ β) {x | ‖x‖ ≤ R} _ _ S K2 hm ha hF hW0
    (fun x => (Real.rpow_pos_of_pos (by positivity) β).le) (fun x hx => hW x hx)
    (fun x hx => by
      simp only [Set.mem_ofPred_eq, not_le] at hx
      exact Real.rpow_le_rpow (by positivity) (by nlinarith) hβ) hFi hFW hFA hSb hK
  have hexp : Real.exp (R^2 / 2) * Real.sqrt S = 1 := by
    rw [hR2, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hS0, ← Real.exp_add, one_div, Real.log_inv,
      show -Real.log S / 2 + Real.log S * (1 / 2) = 0 by ring, Real.exp_zero]
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have key : S / (Real.exp (-R^2 / 2) / (c * R^k)) = c * R^k * Real.sqrt S := by
    rw [div_div_eq_mul_div, neg_div, Real.exp_neg, div_inv_eq_mul]
    linear_combination (c * R^k * Real.sqrt S) * hexp - (c * R^k * Real.exp (R^2 / 2)) * hsq
  rw [key, hR2] at hsplit
  exact hsplit

/-- The splitting bound is attained: two atoms, each paid by one of the two budgets. -/
theorem split_bound_content :
    ∃ (F W A : Bool → ℝ), (∀ x, 0 ≤ F x) ∧ (∀ x, 0 ≤ W x) ∧ (∀ x, 0 ≤ A x) ∧
      (∀ x ∈ ({true} : Set Bool), (1 : ℝ) ≤ W x) ∧ (∀ x ∉ ({true} : Set Bool), (1 : ℝ) ≤ A x) ∧
      ∫ x, F x * W x ∂(Measure.count) = 1 ∧ ∫ x, F x * A x ∂(Measure.count) = 1 ∧
      ∫ x, F x ∂(Measure.count) = 1 / 1 + 1 / 1 := by
  refine ⟨fun _ => 1, fun b => if b then 1 else 0, fun b => if b then 0 else 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; norm_num
  · intro x; cases x <;> norm_num
  · intro x; cases x <;> norm_num
  · intro x hx; simp at hx; simp [hx]
  · intro x hx; simp at hx; simp [hx]
  all_goals simp [integral_fintype]; try norm_num

/-- The hypotheses of `gauss_rate` hold with a nonzero `F` (unit mass at the origin, `S = e⁻¹`, `c = 2`, `k = 0`,
`β = 0`), so the theorem is not vacuous. -/
theorem gauss_rate_content :
    let S := Real.exp (-1)
    let R := Real.sqrt (Real.log (1 / S))
    (∀ x : ℝ, ‖x‖ ≤ R → Real.exp (-R^2 / 2) / (2 * R^0) ≤ S) ∧
      ∫ x, (1 : ℝ) * S ∂(Measure.dirac (0 : ℝ)) ≤ S ∧
      ∫ x, (1 : ℝ) * (1 + ‖x‖^2) ^ (0 : ℝ) ∂(Measure.dirac (0 : ℝ)) ≤ 1 ∧
      0 < S ∧ S < 1 ∧ 0 < ∫ _x, (1 : ℝ) ∂(Measure.dirac (0 : ℝ)) := by
  intro S R
  have hR : R = 1 := by
    simp only [R, S, one_div, Real.log_inv, Real.log_exp, neg_neg, Real.sqrt_one]
  refine ⟨fun x _ => ?_, by simp, by simp, Real.exp_pos _, ?_, by simp⟩
  · rw [hR]
    simp only [one_pow, pow_zero, mul_one, S]
    rw [div_le_iff₀ (by norm_num), show -1 / 2 = (-1 : ℝ) / 2 by ring]
    have h1 : Real.exp (-1) = Real.exp (-1 / 2) * Real.exp (-1 / 2) := by
      rw [← Real.exp_add]; norm_num
    have h2 : Real.exp (-1 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have h3 : 0 < Real.exp (-1 / 2) := Real.exp_pos _
    have h4 : (1 : ℝ) / 2 ≤ Real.exp (-1 / 2) := by
      have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
    nlinarith
  · exact Real.exp_lt_one_iff.mpr (by norm_num)

end SigregRate
