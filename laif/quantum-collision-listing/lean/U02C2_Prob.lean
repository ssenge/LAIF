import Mathlib

/-!
# Averages over a finite uniform space

Expectation and probability on a finite nonempty type with the uniform law, with the Markov, Chebyshev and
second-moment inequalities used for the number of colliding pairs of a uniform function.
-/

set_option linter.unusedSectionVars false

namespace U02C2

open Finset

section
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- Expectation under the uniform law. -/
noncomputable def E (X : Ω → ℝ) : ℝ := (∑ ω, X ω) / Fintype.card Ω

open Classical in
/-- Probability of an event under the uniform law. -/
noncomputable def Pr (A : Ω → Prop) : ℝ := E fun ω => if A ω then 1 else 0

theorem card_pos : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos

theorem E_const (c : ℝ) : E (fun _ : Ω => c) = c := by
  unfold E
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ card_pos.ne'

theorem E_add (X Y : Ω → ℝ) : E (fun ω => X ω + Y ω) = E X + E Y := by
  unfold E; rw [Finset.sum_add_distrib, add_div]

theorem E_sub (X Y : Ω → ℝ) : E (fun ω => X ω - Y ω) = E X - E Y := by
  unfold E; rw [Finset.sum_sub_distrib, sub_div]

theorem E_mul_left (c : ℝ) (X : Ω → ℝ) : E (fun ω => c * X ω) = c * E X := by
  unfold E; rw [← Finset.mul_sum]; ring

theorem E_sum {ι : Type*} (s : Finset ι) (X : ι → Ω → ℝ) :
    E (fun ω => ∑ i ∈ s, X i ω) = ∑ i ∈ s, E (X i) := by
  unfold E
  rw [Finset.sum_comm, Finset.sum_div]

theorem E_mono {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) : E X ≤ E Y := by
  unfold E
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) card_pos.le

theorem E_nonneg {X : Ω → ℝ} (h : ∀ ω, 0 ≤ X ω) : 0 ≤ E X := by
  have := E_mono (X := fun _ => 0) h
  rwa [E_const] at this

open Classical in
theorem Pr_nonneg (A : Ω → Prop) : 0 ≤ Pr A :=
  E_nonneg fun ω => by split_ifs <;> norm_num

open Classical in
theorem Pr_le_one (A : Ω → Prop) : Pr A ≤ 1 := by
  have := E_mono (X := fun ω => if A ω then (1:ℝ) else 0) (Y := fun _ => 1)
    fun ω => by split_ifs <;> norm_num
  rwa [E_const] at this

open Classical in
theorem Pr_mono {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : Pr A ≤ Pr B :=
  E_mono fun ω => by
    by_cases ha : A ω
    · simp [ha, h ω ha]
    · simp only [ha, ite_false]; split_ifs <;> norm_num

open Classical in
theorem Pr_union_le (A B : Ω → Prop) : Pr (fun ω => A ω ∨ B ω) ≤ Pr A + Pr B := by
  unfold Pr
  rw [← E_add]
  exact E_mono fun ω => by by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ha, hb]

open Classical in
theorem Pr_add_compl (A : Ω → Prop) : Pr A + Pr (fun ω => ¬ A ω) = 1 := by
  have key : ∀ ω, (if A ω then (1:ℝ) else 0) + (if ¬ A ω then 1 else 0) = 1 := fun ω => by
    by_cases h : A ω <;> simp [h]
  unfold Pr
  rw [← E_add]
  calc _ = E (fun _ : Ω => (1:ℝ)) := by
        congr 1; funext ω; by_cases h : A ω <;> simp [h]
    _ = 1 := E_const 1

open Classical in
/-- Probability of `A` and not `B` is at least `Pr A - Pr B`. -/
theorem Pr_and_not_ge (A B : Ω → Prop) : Pr A - Pr B ≤ Pr (fun ω => A ω ∧ ¬ B ω) := by
  have h := Pr_union_le (fun ω => A ω ∧ ¬ B ω) B
  have h2 : Pr A ≤ Pr (fun ω => (A ω ∧ ¬ B ω) ∨ B ω) := Pr_mono fun ω h => by
    by_cases hb : B ω <;> simp_all
  linarith

open Classical in
/-- Markov's inequality. -/
theorem markov {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) {a : ℝ} (ha : 0 < a) :
    Pr (fun ω => a ≤ X ω) ≤ E X / a := by
  rw [le_div_iff₀ ha]
  show E (fun ω => if a ≤ X ω then (1:ℝ) else 0) * a ≤ E X
  rw [mul_comm, ← E_mul_left]
  exact E_mono fun ω => by
    by_cases h : a ≤ X ω
    · simp [h]
    · simp [h]; exact hX ω

open Classical in
/-- Chebyshev's inequality. -/
theorem chebyshev (X : Ω → ℝ) (m : ℝ) {t : ℝ} (ht : 0 < t) :
    Pr (fun ω => t ≤ |X ω - m|) ≤ E (fun ω => (X ω - m)^2) / t^2 := by
  have h := markov (X := fun ω => (X ω - m)^2) (fun ω => sq_nonneg _) (pow_pos ht 2)
  refine le_trans (Pr_mono fun ω hω => ?_) h
  calc t^2 ≤ |X ω - m|^2 := pow_le_pow_left₀ ht.le hω 2
    _ = _ := sq_abs _

open Classical in
/-- Second moment bound: `(E X)^2 ≤ E (X^2) · P(X ≥ 1)` for a count variable. -/
theorem second_moment (X : Ω → ℕ) :
    (E fun ω => (X ω : ℝ))^2 ≤ (E fun ω => (X ω : ℝ)^2) * Pr (fun ω => 1 ≤ X ω) := by
  unfold E Pr E
  set n : ℝ := ((Fintype.card Ω : ℕ) : ℝ)
  have hn : 0 < n := card_pos
  have h1 : (∑ ω, (X ω : ℝ)) = ∑ ω, (X ω : ℝ) * (if 1 ≤ X ω then 1 else 0) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : 1 ≤ X ω
    · simp [h]
    · have : X ω = 0 := by omega
      simp [this]
  have h2 : (∑ ω, ((if 1 ≤ X ω then (1:ℝ) else 0)))^2 ≥ 0 := sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
    (fun ω => (X ω : ℝ)) (fun ω => if 1 ≤ X ω then (1:ℝ) else 0)
  have h3 : (∑ ω, (if 1 ≤ X ω then (1:ℝ) else 0)^2) = ∑ ω, (if 1 ≤ X ω then (1:ℝ) else 0) :=
    Finset.sum_congr rfl fun ω _ => by split_ifs <;> norm_num
  rw [h3] at hcs
  rw [← h1] at hcs
  have key : ((∑ ω, (X ω:ℝ))/n)^2 ≤ (∑ ω, (X ω:ℝ)^2)/n * ((∑ ω, if 1 ≤ X ω then (1:ℝ) else 0)/n) := by
    rw [div_mul_div_comm, ← sq, div_pow]
    exact div_le_div_of_nonneg_right hcs (by positivity)
  convert key

end

end U02C2
