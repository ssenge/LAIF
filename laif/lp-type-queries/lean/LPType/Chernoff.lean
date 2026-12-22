import LPType.Theorem1
import Mathlib

/-!
# Tail bounds for inverse-probability sums

For a random subset `R` containing each `h` independently with probability `p h`, the sum
`∑_{h ∈ R} w h / p h` has mean `∑ w h`. If every term with `p h < 1` is at most `M`, both tails at a
factor two are at most `exp (-W / (8 M))`.
-/

open Finset

namespace LPType

variable {H : Type*} [DecidableEq H] [Fintype H]

/-- The exponential moment of a sum over the sample factorises. -/
theorem prodExp_exp_sum (p a : H → ℝ) :
    prodExp p (fun S => Real.exp (∑ h ∈ S, a h)) = ∏ h, (p h * Real.exp (a h) + (1 - p h)) := by
  rw [Finset.prod_add, powerset_univ, prodExp]
  refine sum_congr rfl fun S _ => ?_
  have h1 : prodWeight p S = (∏ h ∈ S, p h) * ∏ h ∈ univ \ S, (1 - p h) := by
    rw [prodWeight, ← prod_filter_mul_prod_filter_not univ (· ∈ S)]
    have e1 : univ.filter (· ∈ S) = S := by ext; simp
    have e2 : univ.filter (fun x => x ∉ S) = univ \ S := by ext; simp
    rw [e1, e2]
    exact congrArg₂ (· * ·) (prod_congr rfl fun x hx => by simp [hx])
      (prod_congr rfl fun x hx => by simp [(mem_sdiff.1 hx).2])
  rw [h1, Real.exp_sum, prod_mul_distrib]
  ring

/-- Exponential moment bound for the inverse-probability sum, for any real `t`. -/
theorem prodExp_exp_htSum_le {p w : H → ℝ} {M t : ℝ} (hp : IsProb p) (hp0 : ∀ h, 0 < p h)
    (hw : ∀ h, 0 ≤ w h) (hM : 0 < M) (hsmall : ∀ h, p h < 1 → w h / p h ≤ M) :
    prodExp p (fun S => Real.exp (t * (∑ h ∈ S, w h / p h) / M))
      ≤ Real.exp ((∑ h ∈ univ.filter (fun h => p h < 1), w h) / M * (Real.exp t - 1)
        + t * (∑ h ∈ univ.filter (fun h => ¬ p h < 1), w h) / M) := by
  have e : (fun S : Finset H => Real.exp (t * (∑ h ∈ S, w h / p h) / M))
      = fun S => Real.exp (∑ h ∈ S, t * (w h / p h) / M) := by
    funext S
    rw [mul_sum, sum_div]
  rw [e, prodExp_exp_sum]
  have hfac : ∀ h, p h * Real.exp (t * (w h / p h) / M) + (1 - p h)
      ≤ Real.exp (if p h < 1 then w h / M * (Real.exp t - 1) else t * w h / M) := by
    intro h
    split_ifs with h1
    · set θ := w h / p h / M with hθ
      have hθ0 : 0 ≤ θ := div_nonneg (div_nonneg (hw h) (hp0 h).le) hM.le
      have hθ1 : θ ≤ 1 := by
        rw [hθ, div_le_one hM]; exact hsmall h h1
      have hconv : Real.exp (θ * t) ≤ 1 + θ * (Real.exp t - 1) := by
        have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
          (sub_nonneg.2 hθ1) hθ0 (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
        linarith
      have e1 : t * (w h / p h) / M = θ * t := by rw [hθ]; ring
      have e2 : w h / M * (Real.exp t - 1) = p h * (θ * (Real.exp t - 1)) := by
        have := (hp0 h).ne'
        rw [hθ]; field_simp
      rw [e1, e2]
      have h2 := mul_le_mul_of_nonneg_left hconv (hp h).1
      have h3 := Real.add_one_le_exp (p h * (θ * (Real.exp t - 1)))
      nlinarith
    · have : p h = 1 := le_antisymm (hp h).2 (not_lt.1 h1)
      simp [this]
  refine le_trans (prod_le_prod₀ (fun h _ => ?_) (fun h _ => hfac h)) ?_
  · have := mul_nonneg (hp h).1 (Real.exp_pos (t * (w h / p h) / M)).le
    have := (hp h).2
    linarith
  · rw [← Real.exp_sum]
    apply Real.exp_le_exp.2
    rw [Finset.sum_ite]
    refine le_of_eq ?_
    rw [sum_div, sum_mul, mul_sum, sum_div]

open scoped Classical in
/-- Markov's inequality for an exponential moment under the product measure. -/
theorem prodExp_indicator_le {p : H → ℝ} (hp : IsProb p) (A : Finset H → Prop) (f : Finset H → ℝ)
    (a : ℝ) (hA : ∀ S, A S → a ≤ f S) :
    prodExp p (fun S => if A S then 1 else 0)
      ≤ prodExp p (fun S => Real.exp (f S)) * Real.exp (-a) := by
  rw [prodExp, prodExp, sum_mul]
  refine sum_le_sum fun S _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (prodWeight_nonneg hp S)
  rw [← Real.exp_add]
  split_ifs with h
  · exact Real.one_le_exp (by linarith [hA S h])
  · exact (Real.exp_pos _).le

theorem exp_half_le : Real.exp (1 / 2) ≤ 1.649 ∧ Real.exp (-(1 / 2)) ≤ 0.607 := by
  have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hlo := Real.exp_one_gt_d9
  have hhi := Real.exp_one_lt_d9
  have hpos := Real.exp_pos (1 / 2)
  constructor
  · nlinarith
  · have h3 : (1.648 : ℝ) ≤ Real.exp (1 / 2) := by nlinarith
    rw [Real.exp_neg]
    refine le_trans (inv_anti₀ (by norm_num) h3) (by norm_num)

open scoped Classical in
/-- **Both tails at a factor two** of the inverse-probability sum. -/
theorem prodExp_htSum_tails {p w : H → ℝ} {M : ℝ} (hp : IsProb p) (hp0 : ∀ h, 0 < p h)
    (hw : ∀ h, 0 ≤ w h) (hM : 0 < M) (hsmall : ∀ h, p h < 1 → w h / p h ≤ M) :
    prodExp p (fun S => if (∑ h ∈ S, w h / p h) < (∑ h, w h) / 2
        ∨ 2 * (∑ h, w h) < ∑ h ∈ S, w h / p h then 1 else 0)
      ≤ 2 * Real.exp (-((∑ h, w h) / (8 * M))) := by
  set W := ∑ h, w h with hW
  set A := ∑ h ∈ univ.filter (fun h => p h < 1), w h with hA
  set B := ∑ h ∈ univ.filter (fun h => ¬ p h < 1), w h with hB
  have hAB : A + B = W := by rw [hA, hB, hW, sum_filter_add_sum_filter_not]
  have hA0 : 0 ≤ A := sum_nonneg fun h _ => hw h
  have hB0 : 0 ≤ B := sum_nonneg fun h _ => hw h
  have hW0 : 0 ≤ W := by linarith
  obtain ⟨he1, he2⟩ := exp_half_le
  have low : prodExp p (fun S => if (∑ h ∈ S, w h / p h) < W / 2 then 1 else 0)
      ≤ Real.exp (-(W / (8 * M))) := by
    refine (prodExp_indicator_le hp _ (fun S => -(1 / 2) * (∑ h ∈ S, w h / p h) / M)
      (-(1 / 2) * (W / 2) / M) fun S hS => ?_).trans ?_
    · apply div_le_div_of_nonneg_right _ hM.le
      linarith
    · refine le_trans (mul_le_mul_of_nonneg_right
        (prodExp_exp_htSum_le hp hp0 hw hM hsmall) (Real.exp_pos _).le) ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      rw [← hA, ← hB]
      have h1 : A * (Real.exp (-(1 / 2)) - 1) + -(1 / 2) * B + (1 / 2) * (W / 2) ≤ -(W / 8) := by
        have := mul_le_mul_of_nonneg_left he2 hA0
        nlinarith
      have e1 : A / M * (Real.exp (-(1 / 2)) - 1) + -(1 / 2) * B / M + -(-(1 / 2) * (W / 2) / M)
          = (A * (Real.exp (-(1 / 2)) - 1) + -(1 / 2) * B + (1 / 2) * (W / 2)) / M := by ring
      have e2 : -(W / (8 * M)) = -(W / 8) / M := by ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right h1 hM.le
  have high : prodExp p (fun S => if 2 * W < (∑ h ∈ S, w h / p h) then 1 else 0)
      ≤ Real.exp (-(W / (8 * M))) := by
    refine (prodExp_indicator_le hp _ (fun S => (1 / 2) * (∑ h ∈ S, w h / p h) / M)
      ((1 / 2) * (2 * W) / M) fun S hS => ?_).trans ?_
    · apply div_le_div_of_nonneg_right _ hM.le
      linarith
    · refine le_trans (mul_le_mul_of_nonneg_right
        (prodExp_exp_htSum_le hp hp0 hw hM hsmall) (Real.exp_pos _).le) ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      rw [← hA, ← hB]
      have h1 : A * (Real.exp (1 / 2) - 1) + (1 / 2) * B - (1 / 2) * (2 * W) ≤ -(W / 8) := by
        have := mul_le_mul_of_nonneg_left he1 hA0
        nlinarith
      have e1 : A / M * (Real.exp (1 / 2) - 1) + (1 / 2) * B / M + -((1 / 2) * (2 * W) / M)
          = (A * (Real.exp (1 / 2) - 1) + (1 / 2) * B - (1 / 2) * (2 * W)) / M := by ring
      have e2 : -(W / (8 * M)) = -(W / 8) / M := by ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right h1 hM.le
  have hsum : prodExp p (fun S => if (∑ h ∈ S, w h / p h) < W / 2
        ∨ 2 * W < ∑ h ∈ S, w h / p h then 1 else 0)
      ≤ prodExp p (fun S => if (∑ h ∈ S, w h / p h) < W / 2 then 1 else 0)
        + prodExp p (fun S => if 2 * W < (∑ h ∈ S, w h / p h) then 1 else 0) := by
    simp only [prodExp]
    rw [← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (prodWeight_nonneg hp S)
    by_cases h1 : (∑ h ∈ S, w h / p h) < W / 2 <;>
      by_cases h2 : 2 * W < ∑ h ∈ S, w h / p h <;> simp [h1, h2]
  linarith

end LPType
