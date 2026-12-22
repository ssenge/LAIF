import PalinTest.Model

/-!
# Exponential moment bounds

The expectation of a nonnegative function under a discrete law, the Markov bound, and the elementary bounds on
`exp` used for the two concentration estimates.
-/

namespace PalinTest

open Finset QueryModel
open scoped ENNReal

/-- Expectation of a nonnegative function under a discrete law. -/
noncomputable def Ex {β : Type} (p : PMF β) (g : β → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * g a

lemma Ex_pure {β : Type} (a : β) (g : β → ℝ≥0∞) : Ex (PMF.pure a) g = g a := by
  unfold Ex
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

lemma Ex_bind {β γ : Type} (p : PMF β) (f : β → PMF γ) (g : γ → ℝ≥0∞) :
    Ex (p.bind f) g = Ex p fun a => Ex (f a) g := by
  unfold Ex
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun b => mul_assoc _ _ _

lemma Ex_const_mul {β : Type} (p : PMF β) (c : ℝ≥0∞) (g : β → ℝ≥0∞) :
    Ex p (fun a => c * g a) = c * Ex p g := by
  unfold Ex
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun b => mul_left_comm _ _ _

lemma Ex_const {β : Type} (p : PMF β) (c : ℝ≥0∞) : Ex p (fun _ => c) = c := by
  unfold Ex
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

lemma Ex_mono {β : Type} (p : PMF β) {g h : β → ℝ≥0∞} (hgh : ∀ a ∈ p.support, g a ≤ h a) :
    Ex p g ≤ Ex p h := by
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · exact mul_le_mul' le_rfl (hgh a ha)

/-- Markov bound. -/
lemma prob_le_Ex {β : Type} (p : PMF β) (S : Set β) (g : β → ℝ≥0∞) (h : ∀ a ∈ S, 1 ≤ g a) :
    p.toOuterMeasure S ≤ Ex p g := by
  rw [PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha]
    calc p a = p a * 1 := (mul_one _).symm
      _ ≤ p a * g a := mul_le_mul' le_rfl (h a ha)
  · simp [Set.indicator_of_notMem ha]

lemma Ex_fintype {β : Type} [Fintype β] (p : PMF β) (w g : β → ℝ) (hp : ∀ a, p a = ENNReal.ofReal (w a))
    (hw : ∀ a, 0 ≤ w a) (hg : ∀ a, 0 ≤ g a) :
    Ex p (fun a => ENNReal.ofReal (g a)) = ENNReal.ofReal (∑ a, w a * g a) := by
  unfold Ex
  rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (hw a) (hg a)]
  exact sum_congr rfl fun a _ => by rw [hp, ENNReal.ofReal_mul (hw a)]

/-- Third order bound of `exp` on `|u| ≤ 0.36`. -/
lemma exp_quad (u : ℝ) (hu : |u| ≤ 9 / 25) : Real.exp u ≤ 1 + u + 29 / 50 * u ^ 2 := by
  have h := Real.exp_bound (x := u) (by linarith) (n := 3) (by norm_num)
  have h' := (abs_le.1 h).2
  have e : ∑ m ∈ range 3, u ^ m / (m.factorial : ℝ) = 1 + u + u ^ 2 / 2 := by
    simp [sum_range_succ, Nat.factorial]
  rw [e] at h'
  have e2 : ((Nat.succ 3 : ℕ) : ℝ) / (((Nat.factorial 3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ)) = 2 / 9 := by
    norm_num [Nat.factorial]
  rw [e2] at h'
  have h3 : |u| ^ 3 ≤ 9 / 25 * u ^ 2 := by
    rw [pow_succ, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hu (sq_nonneg u)
  nlinarith

lemma exp_two_fifths : Real.exp (2 / 5) - 1 - 3 / 2 * (2 / 5) ≤ -(1 / 12) := by
  have h := exp_quad (9 / 25) (by rw [abs_of_nonneg] <;> norm_num)
  have h2 := exp_quad (1 / 25) (by rw [abs_of_nonneg] <;> norm_num)
  have e : Real.exp (2 / 5) = Real.exp (9 / 25) * Real.exp (1 / 25) := by
    rw [← Real.exp_add]; norm_num
  have : Real.exp (2 / 5) ≤ 3 / 2 := by
    rw [e]
    calc _ ≤ (1 + 9 / 25 + 29 / 50 * (9 / 25) ^ 2) * (1 + 1 / 25 + 29 / 50 * (1 / 25) ^ 2 : ℝ) :=
          mul_le_mul h h2 (Real.exp_pos _).le (by norm_num)
      _ ≤ 3 / 2 := by norm_num
  linarith

lemma exp_neg_quarter : 3 / 2 * (1 / 4) - 2 * (1 - Real.exp (-(1 / 4))) ≤ -(1 / 16 : ℝ) := by
  have h := exp_quad (-(1 / 16)) (by rw [abs_neg, abs_of_nonneg] <;> norm_num)
  have e : Real.exp (-(1 / 4)) = Real.exp (-(1 / 16)) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h4 := pow_le_pow_left₀ (Real.exp_pos _).le h 4
  have h5 : (1 + -(1 / 16) + 29 / 50 * (-(1 / 16)) ^ 2 : ℝ) ^ 4 ≤ 25 / 32 := by norm_num
  rw [e]
  linarith

end PalinTest
