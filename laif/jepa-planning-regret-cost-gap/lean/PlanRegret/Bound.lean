import Mathlib

/-!
# Planning regret is quadratic in the cost-gap gradient at the true optimum

A planner minimizes a model cost `Ĵ` instead of the true cost `J`. Its plan `û` minimizes `Ĵ`, the true
optimum `u⋆` minimizes `J`. With `J` strongly convex and smooth around `u⋆`, and `Ĵ` with a strongly monotone,
Lipschitz gradient, the regret `J û - J u⋆` lies between two constant multiples of `‖∇Ĵ u⋆ - ∇J u⋆‖²`, the
squared gradient of the cost gap `Ĵ - J` at the true optimum. The hypotheses are the standard first-order
characterizations of strong convexity and smoothness, stated through gradient maps `gJ` and `gJh`.
-/

namespace PlanRegret

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two-sided regret bound. `d = gJh u⋆ - gJ u⋆` is the gradient of the cost gap at the true optimum. -/
theorem regret_bounds (J : E → ℝ) (gJ gJh : E → E) (us uh : E) {μ L μh Lh : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hμh : 0 < μh) (hLh : 0 < Lh)
    (hJlo : ∀ v, J us + inner ℝ (gJ us) (v - us) + μ / 2 * ‖v - us‖ ^ 2 ≤ J v)
    (hJhi : ∀ v, J v ≤ J us + inner ℝ (gJ us) (v - us) + L / 2 * ‖v - us‖ ^ 2)
    (hopt : gJ us = 0)
    (hmono : ∀ x y, μh * ‖x - y‖ ^ 2 ≤ inner ℝ (gJh x - gJh y) (x - y))
    (hlip : ∀ x y, ‖gJh x - gJh y‖ ≤ Lh * ‖x - y‖)
    (hopth : gJh uh = 0) :
    μ / (2 * Lh ^ 2) * ‖gJh us - gJ us‖ ^ 2 ≤ J uh - J us ∧
      J uh - J us ≤ L / (2 * μh ^ 2) * ‖gJh us - gJ us‖ ^ 2 := by
  set r := ‖uh - us‖ with hr
  have hd : gJh us - gJ us = gJh us - gJh uh := by rw [hopt, hopth]
  have hrs : ‖us - uh‖ = r := norm_sub_rev _ _
  set d := ‖gJh us - gJ us‖ with hdn
  have hr0 : 0 ≤ r := norm_nonneg _
  have hd0 : 0 ≤ d := norm_nonneg _
  have lo := hJlo uh
  have hi := hJhi uh
  rw [hopt, inner_zero_left] at lo hi
  -- `μh r² ≤ d r`, hence `μh r ≤ d`
  have h1 : μh * r ^ 2 ≤ d * r := by
    have := hmono us uh
    rw [hrs] at this
    calc μh * r ^ 2 ≤ inner ℝ (gJh us - gJh uh) (us - uh) := this
      _ ≤ ‖gJh us - gJh uh‖ * ‖us - uh‖ := real_inner_le_norm _ _
      _ = d * r := by rw [← hd, hrs]
  have h2 : μh * r ≤ d := by
    rcases hr0.eq_or_lt with h | h
    · rw [← h]; simpa using hd0
    · nlinarith
  -- `d ≤ Lh r`
  have h3 : d ≤ Lh * r := by
    have := hlip us uh
    rwa [← hd, hrs] at this
  constructor
  · have hsq : d ^ 2 ≤ Lh ^ 2 * r ^ 2 := by nlinarith
    have : μ / (2 * Lh ^ 2) * d ^ 2 ≤ μ / 2 * r ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · have hsq : μh ^ 2 * r ^ 2 ≤ d ^ 2 := by nlinarith
    have : L / 2 * r ^ 2 ≤ L / (2 * μh ^ 2) * d ^ 2 := by
      rw [div_mul_eq_mul_div L (2 * μh ^ 2), le_div_iff₀ (by positivity)]
      nlinarith
    linarith

/-- Non-vacuity: on `ℝ` with `J v = v² / 2`, `Ĵ v = (v - c)² / 2`, all hypotheses hold with constants 1,
the regret is `c² / 2 > 0` for `c ≠ 0`, and both bounds are attained. -/
theorem regret_bounds_content (c : ℝ) (hc : c ≠ 0) :
    let J : ℝ → ℝ := fun v => v ^ 2 / 2
    let gJ : ℝ → ℝ := fun v => v
    let gJh : ℝ → ℝ := fun v => v - c
    (∀ v, J 0 + inner ℝ (gJ 0) (v - 0) + 1 / 2 * ‖v - 0‖ ^ 2 ≤ J v) ∧
    (∀ v, J v ≤ J 0 + inner ℝ (gJ 0) (v - 0) + 1 / 2 * ‖v - 0‖ ^ 2) ∧ gJ 0 = 0 ∧
    (∀ x y, 1 * ‖x - y‖ ^ 2 ≤ inner ℝ (gJh x - gJh y) (x - y)) ∧
    (∀ x y, ‖gJh x - gJh y‖ ≤ 1 * ‖x - y‖) ∧ gJh c = 0 ∧
    0 < J c - J 0 ∧ J c - J 0 = 1 / (2 * 1 ^ 2) * ‖gJh 0 - gJ 0‖ ^ 2 := by
  intro J gJ gJh
  have sqn : ∀ x : ℝ, ‖x‖ ^ 2 = x ^ 2 := fun x => by rw [Real.norm_eq_abs, sq_abs]
  refine ⟨fun v => ?_, fun v => ?_, rfl, fun x y => ?_, fun x y => ?_, by simp [gJh], ?_, ?_⟩
  · simp only [J, gJ, sqn, RCLike.inner_apply, conj_trivial]; nlinarith
  · simp only [J, gJ, sqn, RCLike.inner_apply, conj_trivial]; nlinarith
  · simp only [gJh, sqn, RCLike.inner_apply, conj_trivial]; nlinarith
  · simp [gJh]
  · simp only [J]; have := sq_pos_of_ne_zero hc; linarith
  · simp only [J, gJh, gJ, sqn]; ring

end PlanRegret
