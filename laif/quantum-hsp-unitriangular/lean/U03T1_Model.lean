import Mathlib

/-!
# Expectation model for randomized procedures

A randomized procedure with outcomes in `α` is a normalized, monotone, linear expectation
functional on real functions of the outcome. Probabilities are expectations of indicators.
Worst-case resource bounds (queries, further gates) are carried as indices of the type
`Proc α q g`: every branch uses at most `q` queries and at most `g` further gates.
-/

namespace U03T1

/-- A finitely additive probability distribution on `α` (an expectation functional). -/
structure Law (α : Type) where
  avg : (α → ℝ) → ℝ
  const : ∀ c : ℝ, avg (fun _ => c) = c
  mono : ∀ {f g : α → ℝ}, (∀ x, f x ≤ g x) → avg f ≤ avg g
  scale : ∀ (c : ℝ) (f : α → ℝ), avg (fun x => c * f x) = c * avg f
  add : ∀ f g : α → ℝ, avg (fun x => f x + g x) = avg f + avg g

namespace Law
variable {α β γ : Type}

/-- The point mass. -/
def pure (x : α) : Law α where
  avg f := f x
  const _ := rfl
  mono h := h x
  scale _ _ := rfl
  add _ _ := rfl

/-- Sequential composition: draw `a`, then draw from `b a`. -/
def bind (a : Law α) (b : α → Law β) : Law β where
  avg f := a.avg fun x => (b x).avg f
  const c := by simp only [Law.const]
  mono h := a.mono fun x => (b x).mono h
  scale c f := by simp only [Law.scale]
  add f g := by simp only [Law.add]

/-- Push forward along a function. -/
def map (a : Law α) (φ : α → β) : Law β where
  avg g := a.avg fun x => g (φ x)
  const c := a.const c
  mono h := a.mono fun x => h (φ x)
  scale c g := a.scale c (fun x => g (φ x))
  add g h := a.add (fun x => g (φ x)) (fun x => h (φ x))

/-- Probability of an event. -/
noncomputable def pr (a : Law α) (P : α → Prop) : ℝ :=
  a.avg fun x => by classical exact if P x then 1 else 0

theorem pr_nonneg (a : Law α) (P : α → Prop) : 0 ≤ a.pr P := by
  classical
  refine (a.const 0).ge.trans (a.mono fun x => ?_)
  by_cases h : P x <;> simp [h]

theorem pr_le_one (a : Law α) (P : α → Prop) : a.pr P ≤ 1 := by
  classical
  refine (a.mono (g := fun _ => 1) fun x => ?_).trans (a.const 1).le
  by_cases h : P x <;> simp [h]

theorem pr_mono (a : Law α) {P Q : α → Prop} (h : ∀ x, P x → Q x) : a.pr P ≤ a.pr Q := by
  classical
  refine a.mono fun x => ?_
  by_cases hp : P x
  · simp [hp, h x hp]
  · by_cases hq : Q x <;> simp [hp, hq]

theorem pr_true (a : Law α) : a.pr (fun _ => True) = 1 := by
  simp [pr, a.const]

theorem pr_not (a : Law α) (P : α → Prop) : a.pr (fun x => ¬ P x) = 1 - a.pr P := by
  classical
  have e1 : a.pr (fun x => ¬ P x) = a.avg (fun x => 1 - (if P x then (1 : ℝ) else 0)) := by
    unfold pr; congr 1; funext x; by_cases hx : P x <;> simp [hx]
  have h := a.add (fun x => 1 - (if P x then (1 : ℝ) else 0)) (fun x => if P x then (1 : ℝ) else 0)
  simp only [sub_add_cancel, a.const] at h
  rw [e1]; unfold pr; linarith

/-- Union bound. -/
theorem pr_or_le (a : Law α) (P Q : α → Prop) : a.pr (fun x => P x ∨ Q x) ≤ a.pr P + a.pr Q := by
  classical
  unfold pr
  rw [← a.add]
  refine a.mono fun x => ?_
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

/-- Probability under a bind, as a conditional average. -/
theorem pr_bind (a : Law α) (b : α → Law β) (P : β → Prop) :
    (a.bind b).pr P = a.avg fun x => (b x).pr P := rfl

/-- Lower bound for a bind from pointwise lower bounds on the conditional probability. -/
theorem pr_bind_ge (a : Law α) (b : α → Law β) (E : α → Prop) (P : β → Prop) {c d : ℝ}
    (hc : 0 ≤ c) (ha : c ≤ a.pr E) (hb : ∀ x, E x → d ≤ (b x).pr P) (hd : 0 ≤ d) :
    c * d ≤ (a.bind b).pr P := by
  classical
  rw [pr_bind]
  have h : (fun x => (if E x then d else 0)) ≤ fun x => (b x).pr P := by
    intro x
    by_cases hx : E x
    · simpa [hx] using hb x hx
    · simpa [hx] using pr_nonneg (b x) P
  have h2 := a.mono h
  have h3 : a.avg (fun x => if E x then d else 0) = d * a.pr E := by
    have := a.scale d (fun x => if E x then (1 : ℝ) else 0)
    unfold pr
    rw [← this]; congr 1; funext x; by_cases hx : E x <;> simp [hx]
  rw [h3] at h2
  nlinarith

/-- Markov's inequality for a nonnegative random variable. -/
theorem markov (a : Law α) (N : α → ℝ) (hN : ∀ x, 0 ≤ N x) {c : ℝ} (hc : 0 < c) :
    a.pr (fun x => c ≤ N x) ≤ a.avg N / c := by
  classical
  have h : (fun x => if c ≤ N x then (1 : ℝ) else 0) ≤ fun x => (1 / c) * N x := by
    intro x
    by_cases hx : c ≤ N x
    · simp only [hx, if_true]; rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]; simpa using hx
    · simp only [hx, if_false]; exact mul_nonneg (by positivity) (hN x)
  have := a.mono h
  rw [a.scale] at this
  unfold pr
  calc _ ≤ _ := this
    _ = a.avg N / c := by ring

theorem pr_congr (a : Law α) {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) : a.pr P = a.pr Q := by
  have : P = Q := funext fun x => propext (h x)
  rw [this]

theorem pr_false (a : Law α) : a.pr (fun _ => False) = 0 := by
  simp [pr, a.const]

/-- Independent product: two draws, with a joint event that factors. -/
theorem pr_indep (a : Law α) (b : Law β) (P : α → Prop) (Q : β → Prop) :
    (a.bind fun x => b.map fun y => (x, y)).pr (fun z => P z.1 ∧ Q z.2) = a.pr P * b.pr Q := by
  classical
  rw [pr_bind]
  have key : ∀ x : α, ((b.map fun y => (x, y)).pr (fun z => P z.1 ∧ Q z.2)) =
      (if P x then (1 : ℝ) else 0) * b.pr Q := by
    intro x
    by_cases hx : P x
    · simp only [hx, if_true, one_mul]
      change b.pr (fun y => P x ∧ Q y) = b.pr Q
      exact pr_congr _ fun y => by simp [hx]
    · simp only [hx, if_false, zero_mul]
      change b.pr (fun y => P x ∧ Q y) = 0
      rw [← pr_false b]
      exact pr_congr _ fun y => by simp [hx]
  simp only [key]
  have h2 := a.scale (b.pr Q) (fun x => if P x then 1 else 0)
  have e : (fun x => (if P x then (1 : ℝ) else 0) * b.pr Q) = fun x => b.pr Q * (if P x then 1 else 0) :=
    funext fun x => mul_comm _ _
  rw [e]
  exact h2.trans (mul_comm _ _)

theorem pr_one_of_forall (a : Law α) (P : α → Prop) (h : ∀ x, P x) : a.pr P = 1 :=
  le_antisymm (pr_le_one a P) (by rw [← pr_true a]; exact pr_mono a fun x _ => h x)

theorem pr_map (a : Law α) (φ : α → β) (P : β → Prop) : (a.map φ).pr P = a.pr (fun x => P (φ x)) := rfl

theorem pr_pure_of {x : α} {P : α → Prop} (h : P x) : (pure x).pr P = 1 := by
  classical
  simp [pr, pure, h]

theorem pr_pure_not {x : α} {P : α → Prop} (h : ¬ P x) : (pure x).pr P = 0 := by
  classical
  simp [pr, pure, h]

theorem pr_bind_sure (a : Law α) (b : α → Law β) (E : α → Prop) (P : β → Prop) {d : ℝ}
    (ha : a.pr E = 1) (hb : ∀ x, E x → d ≤ (b x).pr P) (hd : 0 ≤ d) : d ≤ (a.bind b).pr P := by
  simpa using pr_bind_ge a b E P (c := 1) zero_le_one ha.ge hb hd

theorem pr_ge_of_sure (a : Law α) {P Q : α → Prop} (hP : a.pr P = 1) {d : ℝ} (hQ : d ≤ a.pr Q) :
    d ≤ a.pr (fun x => P x ∧ Q x) := by
  have h1 := pr_not a P
  have h2 : a.pr (fun x => ¬ (P x ∧ Q x)) ≤ a.pr (fun x => ¬ P x) + a.pr (fun x => ¬ Q x) := by
    refine (pr_mono a ?_).trans (pr_or_le a _ _)
    intro x hx
    by_cases hp : P x
    · exact Or.inr fun hq => hx ⟨hp, hq⟩
    · exact Or.inl hp
  have h3 := pr_not a (fun x => P x ∧ Q x)
  have h4 := pr_not a Q
  linarith

end Law
end U03T1
