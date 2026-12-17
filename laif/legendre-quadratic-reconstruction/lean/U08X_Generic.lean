import Mathlib

/-! # Finite probability laws and independent repetitions -/

open Finset
open scoped Classical
noncomputable section

namespace U08X

structure Law (α : Type) [Fintype α] where
  mass : α → ℝ
  nn : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace Law

variable {α β : Type} [Fintype α] [Fintype β]

def uniform (α : Type) [Fintype α] [Nonempty α] : Law α where
  mass _ := 1 / Fintype.card α
  nn _ := by positivity
  total := by
    have h : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-- Joint mass with conditional second coordinate. -/
def joint (μ : Law α) (K : α → Law β) : Law (α × β) where
  mass x := μ.mass x.1 * (K x.1).mass x.2
  nn x := mul_nonneg (μ.nn _) ((K x.1).nn _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Law.total, mul_one]

def prob (μ : Law α) (P : α → Prop) : ℝ :=
  ∑ x, if P x then μ.mass x else 0

variable (μ : Law α)

theorem nonneg (P : α → Prop) : 0 ≤ μ.prob P := by
  unfold prob
  apply sum_nonneg
  intro x _
  split <;> simp [μ.nn]

theorem mono {P Q : α → Prop} (h : ∀ a, P a → Q a) : μ.prob P ≤ μ.prob Q := by
  unfold prob
  apply sum_le_sum
  intro a _
  by_cases ha : P a
  · simp [ha, h a ha]
  · simp only [if_neg ha]
    split <;> simp [μ.nn]

theorem certain {P : α → Prop} (h : ∀ a, P a) : μ.prob P = 1 := by
  simp [prob, h, μ.total]

theorem impossible {P : α → Prop} (h : ∀ a, ¬ P a) : μ.prob P = 0 := by
  simp [prob, h]

theorem le_one (P : α → Prop) : μ.prob P ≤ 1 :=
  (μ.mono (P := P) (Q := fun _ => True) (fun _ _ => trivial)).trans_eq (μ.certain fun _ => trivial)

theorem point (a : α) : μ.prob (fun b => b = a) = μ.mass a := by
  simp [prob]

theorem partition (P Q : α → Prop) :
    μ.prob (fun a => P a ∧ Q a) + μ.prob (fun a => P a ∧ ¬ Q a) = μ.prob P := by
  unfold prob
  rw [← sum_add_distrib]
  exact sum_congr rfl fun a _ => by by_cases h : Q a <;> simp [h]

theorem uniform_prob [Nonempty α] (P : α → Prop) [DecidablePred P] :
    (uniform α).prob P = (1 / (Fintype.card α : ℝ)) * (univ.filter P).card := by
  calc
    _ = ∑ _x ∈ univ.filter P, 1 / (Fintype.card α : ℝ) := by
      rw [prob, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : P x <;> simp [hx, uniform]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem joint_prob (K : α → Law β) (P : α × β → Prop) :
    (μ.joint K).prob P = ∑ a, μ.mass a * (K a).prob (fun b => P (a,b)) := by
  unfold prob
  rw [Fintype.sum_prod_type]
  simp only [joint, mul_sum, mul_ite, mul_zero]

theorem joint_le (K : α → Law β) (P : α × β → Prop) {c : ℝ}
    (h : ∀ a, (K a).prob (fun b => P (a,b)) ≤ c) :
    (μ.joint K).prob P ≤ c := by
  rw [joint_prob]
  calc
    _ ≤ ∑ a, μ.mass a * c := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (μ.nn _)
    _ = c := by rw [← sum_mul, μ.total, one_mul]

theorem joint_ge (K : α → Law β) (P : α × β → Prop) (Q : α → Prop) (c : ℝ)
    (h : ∀ a, Q a → c ≤ (K a).prob (fun b => P (a,b))) :
    μ.prob Q * c ≤ (μ.joint K).prob P := by
  rw [joint_prob, prob, sum_mul]
  apply sum_le_sum
  intro a _
  by_cases ha : Q a
  · rw [if_pos ha]
    exact mul_le_mul_of_nonneg_left (h a ha) (μ.nn _)
  · rw [if_neg ha, zero_mul]
    exact mul_nonneg (μ.nn _) ((K a).nonneg _)

/-- Mass of the disjoint events of first acceptance after exactly n rejections. -/
def firstAccept (accept event : α → Prop) : ℝ :=
  ∑' n : ℕ, (1 - μ.prob accept) ^ n * μ.prob (fun a => accept a ∧ event a)

theorem first_eq (A E : α → Prop) (ha : 0 < μ.prob A) :
    μ.firstAccept A E = (1 / μ.prob A) * μ.prob (fun a => A a ∧ E a) := by
  rw [firstAccept, tsum_mul_right, tsum_geometric_of_lt_one (sub_nonneg.mpr (μ.le_one A))
    (by linarith : 1 - μ.prob A < 1)]
  simp

/-- The probability of a false acceptance is at most the sum over all possible
stopping rounds of the probability of reaching that round and falsely accepting. -/
theorem restart (A E : α → Prop) {p : ℝ} (hp : 0 < p)
    (hg : 1 / 16 ≤ μ.prob (fun a => A a ∧ E a))
    (hb : μ.prob (fun a => A a ∧ ¬ E a) ≤ 1 / (16 * p)) :
    μ.firstAccept A (fun _ => True) = 1 ∧
    μ.firstAccept A (fun a => ¬ E a) ≤ 1 / p ∧ 1 - 1 / p ≤ μ.firstAccept A E := by
  have hpart := μ.partition A E
  have ha : 1 / 16 ≤ μ.prob A := hg.trans (μ.mono fun _ h => h.1)
  have hpos : 0 < μ.prob A := by linarith
  have h16 : 1 / μ.prob A ≤ 16 := by rw [div_le_iff₀ hpos]; linarith
  have ht : 1 / μ.prob A * μ.prob A = 1 := by field_simp
  have hw : μ.firstAccept A (fun a => ¬ E a) ≤ 1 / p := by
    rw [first_eq _ _ _ hpos]
    refine (mul_le_mul h16 hb (μ.nonneg _) (by norm_num)).trans_eq ?_
    field_simp
  refine ⟨?_, hw, ?_⟩
  · rw [first_eq _ _ _ hpos]
    simpa only [and_true] using ht
  · rw [first_eq _ _ _ hpos] at hw ⊢
    have h := congrArg (fun r : ℝ => 1 / μ.prob A * r) hpart
    rw [mul_add, ht] at h
    linarith

end Law
end U08X
