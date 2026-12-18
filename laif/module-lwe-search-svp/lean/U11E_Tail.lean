import Mathlib
import U11E_Gauss

/-!
# Chernoff step for the chi-square variable

For `r` variables that are `s`-subgaussian under a law `p`, the squared Euclidean norm exceeds
`s^2 (r + t)` with probability at most `exp(-t)` for `t >= 0`.  The constant is `1` in
`||X||^2 <= C_2 s^2 (r + t)`, i.e. `C_2 = 1` (the proof gives `C_2 = 2/pi`).
-/

noncomputable section

open Real

namespace U11E

variable {Ω : Type} [Fintype Ω]

open Classical in
/-- Probability of an event under the weights `p` on a finite sample space. -/
def prob (p : Ω → ℝ) (A : Ω → Prop) : ℝ := ∑ ω, if A ω then p ω else 0

lemma prob_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (A : Ω → Prop) : 0 ≤ prob p A := by
  unfold prob
  exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [hp ω]

lemma prob_mono (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) :
    prob p A ≤ prob p B := by
  unfold prob
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases ha : A ω
  · simp [ha, h ω ha]
  · simp only [ha, if_false]; split_ifs <;> simp [hp ω]

lemma prob_exists_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) {J : Type} [Fintype J] (A : J → Ω → Prop) :
    prob p (fun ω => ∃ j, A j ω) ≤ ∑ j, prob p (A j) := by
  classical
  unfold prob
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ∃ j, A j ω
  · rw [if_pos h]
    obtain ⟨j0, hj0⟩ := h
    calc p ω = if A j0 ω then p ω else 0 := by simp [hj0]
      _ ≤ ∑ j, if A j ω then p ω else 0 :=
        Finset.single_le_sum (f := fun j => if A j ω then p ω else 0)
          (fun j _ => by split_ifs <;> simp [hp ω]) (Finset.mem_univ j0)
  · rw [if_neg h]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hp ω]

/-- Markov step: if `f >= a` on `A` and `f >= 0`, then `a * prob A <= sum p f`. -/
lemma markov (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) (a : ℝ)
    (A : Ω → Prop) (hA : ∀ ω, A ω → a ≤ f ω) :
    a * prob p A ≤ ∑ ω, p ω * f ω := by
  unfold prob
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : A ω
  · simp only [h, if_true]
    nlinarith [hA ω h, hp ω]
  · simp only [h, if_false, mul_zero]
    exact mul_nonneg (hp ω) (hf ω)

/-- **Chernoff bound for the chi-square variable.** -/
theorem chisq_tail (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) {r : ℕ} (X : Ω → Fin r → ℝ) {s : ℝ}
    (hs : 0 < s) (h : SubG p X s) {t : ℝ} (ht : 0 ≤ t) :
    prob p (fun ω => s ^ 2 * (r + t) < ∑ i, X ω i ^ 2) ≤ exp (-t) := by
  have hm := chisq_mgf p hp X hs h
  have hk := markov p hp (fun ω => exp (π / (2 * s ^ 2) * ∑ i, X ω i ^ 2))
    (fun ω => (exp_pos _).le) (exp (π * (r + t) / 2))
    (fun ω => s ^ 2 * (r + t) < ∑ i, X ω i ^ 2) (fun ω hω => by
      apply Real.exp_le_exp.mpr
      have h2 : 0 < 2 * s ^ 2 := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ h2]
      nlinarith [Real.pi_pos])
  have h1 : exp (π * (r + t) / 2) * prob p (fun ω => s ^ 2 * (r + t) < ∑ i, X ω i ^ 2)
      ≤ (√2) ^ r := hk.trans hm
  have hsq : √2 ≤ exp (π / 2) := by
    have : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h3 : (2 : ℝ) ≤ exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h4 : exp 1 ≤ exp (π / 2) := Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three])
    linarith
  have h5 : (√2) ^ r ≤ exp (π * r / 2) := by
    calc (√2) ^ r ≤ (exp (π / 2)) ^ r :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq r
      _ = exp (π * r / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hpos : 0 < exp (π * (r + t) / 2) := exp_pos _
  have h6 : prob p (fun ω => s ^ 2 * (r + t) < ∑ i, X ω i ^ 2) ≤ exp (π * r / 2) / exp (π * (r + t) / 2) := by
    rw [le_div_iff₀ hpos]; nlinarith
  refine h6.trans ?_
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  nlinarith [Real.pi_gt_three]

end U11E
