import QueryModel

/-!
# Expectations of the output of a query program

`exp ans p g` is the expected value of `g` on the output of `p`, when the answer to each query `q` is drawn from
`ans q`, independently for every query made. It is defined by recursion on the program. The probability of an
event is the expectation of its indicator. `exp_bind` is the rule for sequential composition. It is the tool for
adding up errors and expected costs over the stages of a program.
-/

open scoped ENNReal

namespace QueryModel

namespace Prog

variable {Q : Type} {R : Q → Type} {α β : Type}

/-- The expected value of `g` on the output of `p`. -/
noncomputable def exp (ans : (q : Q) → PMF (R q)) : Prog Q R α → (α → ℝ≥0∞) → ℝ≥0∞
  | .pure a, g => g a
  | .query q k, g => ∑' r, ans q r * exp ans (k r) g

variable (ans : (q : Q) → PMF (R q))

@[simp] theorem exp_pure (a : α) (g : α → ℝ≥0∞) : exp ans (.pure a : Prog Q R α) g = g a := by
  simp [exp]

theorem exp_query (q : Q) (k : R q → Prog Q R α) (g : α → ℝ≥0∞) :
    exp ans (.query q k) g = ∑' r, ans q r * exp ans (k r) g := by
  simp [exp]

theorem exp_bind (p : Prog Q R α) (f : α → Prog Q R β) (g : β → ℝ≥0∞) :
    exp ans (p.bind f) g = exp ans p (fun a => exp ans (f a) g) := by
  induction p with
  | pure a => simp [bind]
  | query q k ih => simp only [bind, exp_query, ih]

theorem exp_mono (p : Prog Q R α) {g g' : α → ℝ≥0∞} (h : ∀ a, g a ≤ g' a) :
    exp ans p g ≤ exp ans p g' := by
  induction p with
  | pure a => simpa using h a
  | query q k ih =>
    simp only [exp_query]
    exact ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (ih r)

theorem exp_add (p : Prog Q R α) (g g' : α → ℝ≥0∞) :
    exp ans p (fun a => g a + g' a) = exp ans p g + exp ans p g' := by
  induction p with
  | pure a => simp
  | query q k ih =>
    simp only [exp_query, ih, mul_add]
    exact ENNReal.tsum_add

theorem exp_const_mul (p : Prog Q R α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) :
    exp ans p (fun a => c * g a) = c * exp ans p g := by
  induction p with
  | pure a => simp
  | query q k ih =>
    simp only [exp_query, ih]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun r => ?_
    ring

theorem exp_const (p : Prog Q R α) (c : ℝ≥0∞) : exp ans p (fun _ => c) = c := by
  induction p with
  | pure a => simp
  | query q k ih =>
    simp only [exp_query, ih]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem exp_le_of_le (p : Prog Q R α) {g : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, g a ≤ c) :
    exp ans p g ≤ c := by
  calc exp ans p g ≤ exp ans p (fun _ => c) := exp_mono ans p h
    _ = c := exp_const ans p c

/-- The expectation is the sum over the joint law of output and cost, whatever the costs are. -/
theorem exp_eq_tsum (cost : Q → ℕ) (p : Prog Q R α) (g : α → ℝ≥0∞) :
    exp ans p g = ∑' x, eval ans cost p x * g x.1 := by
  induction p with
  | pure a =>
    simp only [exp_pure, eval]
    rw [tsum_eq_single (a, 0)]
    · simp
    · intro x hx
      simp [PMF.pure_apply, hx]
  | query q k ih =>
    simp only [exp_query, eval, PMF.bind_apply]
    have : ∀ r, ∑' x, ((eval ans cost (k r)).map fun p => (p.1, p.2 + cost q)) x * g x.1
        = ∑' y, eval ans cost (k r) y * g y.1 := by
      intro r
      simp only [PMF.map_apply]
      simp only [← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun y => ?_
      rw [tsum_eq_single (y.1, y.2 + cost q)]
      · simp
      · intro x hx
        have : ¬ x = (y.1, y.2 + cost q) := hx
        simp [this, eq_comm]
    calc ∑' r, ans q r * exp ans (k r) g
        = ∑' r, ans q r * ∑' x, ((eval ans cost (k r)).map fun p => (p.1, p.2 + cost q)) x * g x.1 := by
          refine tsum_congr fun r => ?_
          rw [ih r, this r]
      _ = ∑' x, (∑' r, ans q r * ((eval ans cost (k r)).map fun p => (p.1, p.2 + cost q)) x) * g x.1 := by
          simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun x => tsum_congr fun r => ?_
          ring

/-- `a` is a possible output of `p`: it is reached for some choice of the answers. -/
inductive Outs : Prog Q R α → α → Prop
  | pure (a : α) : Outs (.pure a) a
  | query (q : Q) (k : R q → Prog Q R α) (r : R q) (a : α) : Outs (k r) a → Outs (.query q k) a

theorem outs_bind {p : Prog Q R α} {f : α → Prog Q R β} {b : β} :
    Outs (p.bind f) b ↔ ∃ a, Outs p a ∧ Outs (f a) b := by
  induction p with
  | pure a =>
    simp only [bind]
    exact ⟨fun h => ⟨a, Outs.pure a, h⟩, by rintro ⟨a', h, h'⟩; cases h; exact h'⟩
  | query q k ih =>
    simp only [bind]
    constructor
    · intro h
      cases h with
      | query _ _ r _ h =>
        obtain ⟨a, h1, h2⟩ := (ih r).1 h
        exact ⟨a, Outs.query q k r a h1, h2⟩
    · rintro ⟨a, h1, h2⟩
      cases h1 with
      | query _ _ r _ h => exact Outs.query _ _ r _ ((ih r).2 ⟨a, h, h2⟩)

theorem exp_eq_zero_of_outs (p : Prog Q R α) {g : α → ℝ≥0∞} (h : ∀ a, Outs p a → g a = 0) :
    exp ans p g = 0 := by
  induction p with
  | pure a => simpa using h a (Outs.pure a)
  | query q k ih =>
    simp only [exp_query]
    refine ENNReal.tsum_eq_zero.mpr fun r => ?_
    rw [ih r fun a ha => h a (Outs.query q k r a ha), mul_zero]

theorem exp_mono_outs (p : Prog Q R α) {g g' : α → ℝ≥0∞} (h : ∀ a, Outs p a → g a ≤ g' a) :
    exp ans p g ≤ exp ans p g' := by
  induction p with
  | pure a => simpa using h a (Outs.pure a)
  | query q k ih =>
    simp only [exp_query]
    exact ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (ih r fun a ha => h a (Outs.query q k r a ha))

open Classical in
/-- The probability that the output fails `P`, from the joint law of output and cost. -/
theorem toOuterMeasure_eval_eq (cost : Q → ℕ) (p : Prog Q R α) (P : α → Prop) :
    (eval ans cost p).toOuterMeasure {x | ¬ P x.1} = exp ans p (fun a => if P a then 0 else 1) := by
  rw [exp_eq_tsum ans cost, PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : P x.1 <;> simp [hx, Set.indicator]

end Prog

end QueryModel
