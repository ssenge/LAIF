import Mathlib

/-!
# Finite Markov chains: staying and leaving

Expected values over the paths of a finite Markov chain with a finite horizon, and two bounds: for the event that a
value of the state does not change, and for the event that the path stays in a set.
-/

namespace OneAuxiliary

open Finset

variable {α β : Type*}

/-- The path that starts with `c` and continues with `ω`. -/
def cons (c : α) (ω : ℕ → α) : ℕ → α
  | 0 => c
  | k + 1 => ω k

variable [Fintype α]

/-- Expected value of `f` over the paths with `n` steps from `c`; the path is constant after step `n`. -/
noncomputable def E (K : α → α → ℝ) : ℕ → α → ((ℕ → α) → ℝ) → ℝ
  | 0, c, f => f fun _ => c
  | n + 1, c, f => ∑ c', K c c' * E K n c' fun ω => f (cons c ω)

open Classical in
/-- Indicator of an event. -/
noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_pos {P : Prop} (h : P) : ind P = 1 := if_pos h
theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := if_neg h
theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hP : P
  · rw [ind_pos hP, ind_pos (h hP)]
  · rw [ind_neg hP]; exact ind_nonneg _

variable {K : α → α → ℝ}

theorem E_mono (h0 : ∀ c c', 0 ≤ K c c') : ∀ (n : ℕ) (c : α) {f g : (ℕ → α) → ℝ},
    (∀ ω, ω 0 = c → f ω ≤ g ω) → E K n c f ≤ E K n c g := by
  intro n
  induction n with
  | zero => intro c f g h; exact h _ rfl
  | succ n ih =>
    intro c f g h
    exact sum_le_sum fun c' _ => mul_le_mul_of_nonneg_left (ih c' fun ω _ => h _ rfl) (h0 c c')

theorem E_const (h1 : ∀ c, ∑ c', K c c' = 1) (r : ℝ) : ∀ (n : ℕ) (c : α), E K n c (fun _ => r) = r := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih => intro c; simp only [E, ih]; rw [← sum_mul, h1, one_mul]

theorem E_add : ∀ (n : ℕ) (c : α) (f g : (ℕ → α) → ℝ), E K n c (fun ω => f ω + g ω) = E K n c f + E K n c g := by
  intro n
  induction n with
  | zero => intro c f g; rfl
  | succ n ih => intro c f g; simp only [E, ih, mul_add, sum_add_distrib]

theorem E_mul : ∀ (n : ℕ) (c : α) (r : ℝ) (f : (ℕ → α) → ℝ), E K n c (fun ω => r * f ω) = r * E K n c f := by
  intro n
  induction n with
  | zero => intro c r f; rfl
  | succ n ih =>
    intro c r f
    simp only [E, ih, mul_sum]
    exact sum_congr rfl fun c' _ => by ring

theorem E_sum (h1 : ∀ c, ∑ c', K c c' = 1) (n : ℕ) (c : α) (I : Finset ℕ) (f : ℕ → (ℕ → α) → ℝ) :
    E K n c (fun ω => ∑ t ∈ I, f t ω) = ∑ t ∈ I, E K n c (f t) := by
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact E_const h1 0 n c
  | insert t I ht ih => simp only [sum_insert ht]; rw [E_add, ih]

theorem E_ind_nonneg (h0 : ∀ c c', 0 ≤ K c c') (h1 : ∀ c, ∑ c', K c c' = 1) (n : ℕ) (c : α) (P : (ℕ → α) → Prop) :
    0 ≤ E K n c fun ω => ind (P ω) := by
  have h := E_mono h0 n c (f := fun _ => 0) (g := fun ω => ind (P ω)) fun ω _ => ind_nonneg _
  rwa [E_const h1] at h

/-- A bound from every state after `m` steps also holds for the path after `t` more steps. -/
theorem E_shift (h0 : ∀ c c', 0 ≤ K c c') (h1 : ∀ c, ∑ c', K c c' = 1) {m : ℕ} {f : (ℕ → α) → ℝ} {B : ℝ}
    (h : ∀ c, E K m c f ≤ B) : ∀ (t : ℕ) (c : α), E K (t + m) c (fun ω => f fun s => ω (t + s)) ≤ B := by
  intro t
  induction t with
  | zero => intro c; simpa only [zero_add] using h c
  | succ t ih =>
    intro c
    have e : t + 1 + m = (t + m) + 1 := by omega
    rw [e]
    have e2 : ∀ (ω : ℕ → α), (fun s => cons c ω (t + 1 + s)) = fun s => ω (t + s) := by
      intro ω; funext s
      have : t + 1 + s = (t + s) + 1 := by omega
      rw [this]; rfl
    simp only [E, e2]
    calc ∑ c', K c c' * E K (t + m) c' (fun ω => f fun s => ω (t + s)) ≤ ∑ c', K c c' * B :=
          sum_le_sum fun c' _ => mul_le_mul_of_nonneg_left (ih c') (h0 c c')
      _ = B := by rw [← sum_mul, h1, one_mul]

/-- If the value `g` of every good state changes in the next step with probability at least `ε`, then a good value is
kept for `S` steps with probability at most `(1 - ε) ^ S`. -/
theorem stay_le (h0 : ∀ c c', 0 ≤ K c c') (h1 : ∀ c, ∑ c', K c c' = 1) (g : α → β) (Good : β → Prop) {ε : ℝ}
    (hε : ε ≤ 1) (h : ∀ c, Good (g c) → ∑ c', K c c' * ind (g c' = g c) ≤ 1 - ε) :
    ∀ (S n : ℕ) (c : α), S ≤ n →
      E K n c (fun ω => ind (Good (g (ω 0)) ∧ ∀ s ≤ S, g (ω s) = g (ω 0))) ≤ (1 - ε) ^ S := by
  intro S
  induction S with
  | zero =>
    intro n c _
    rw [pow_zero]
    refine (E_mono h0 n c (g := fun _ => 1) fun ω _ => ind_le_one _).trans (E_const h1 1 n c).le
  | succ S ih =>
    intro n c hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hp : 0 ≤ (1 - ε) ^ S := pow_nonneg (by linarith) S
    by_cases hG : Good (g c)
    · have h2 : ∀ c', E K n c' (fun ω => ind (Good (g (cons c ω 0)) ∧ ∀ s ≤ S + 1, g (cons c ω s) = g (cons c ω 0))) ≤
          ind (g c' = g c) * (1 - ε) ^ S := by
        intro c'
        refine (E_mono h0 n c' (g := fun ω => ind (g c' = g c) *
          ind (Good (g (ω 0)) ∧ ∀ s ≤ S, g (ω s) = g (ω 0))) fun ω hω => ?_).trans ?_
        · by_cases hP : Good (g (cons c ω 0)) ∧ ∀ s ≤ S + 1, g (cons c ω s) = g (cons c ω 0)
          · obtain ⟨hP1, hP2⟩ := hP
            have h3 : ∀ s ≤ S, g (ω s) = g c := fun s hs => hP2 (s + 1) (by omega)
            have h4 : g (ω 0) = g c := h3 0 (Nat.zero_le _)
            rw [ind_pos (show g c' = g c by rw [← hω]; exact h4),
              ind_pos (show Good (g (ω 0)) ∧ ∀ s ≤ S, g (ω s) = g (ω 0) from
                ⟨by rw [h4]; exact hG, fun s hs => by rw [h3 s hs, h4]⟩), one_mul]
            exact ind_le_one _
          · rw [ind_neg hP]
            exact mul_nonneg (ind_nonneg _) (ind_nonneg _)
        · rw [E_mul]
          exact mul_le_mul_of_nonneg_left (ih n c' (by omega)) (ind_nonneg _)
      calc E K (n + 1) c (fun ω => ind (Good (g (ω 0)) ∧ ∀ s ≤ S + 1, g (ω s) = g (ω 0)))
          ≤ ∑ c', K c c' * (ind (g c' = g c) * (1 - ε) ^ S) :=
            sum_le_sum fun c' _ => mul_le_mul_of_nonneg_left (h2 c') (h0 c c')
        _ = (∑ c', K c c' * ind (g c' = g c)) * (1 - ε) ^ S := by
            rw [sum_mul]; exact sum_congr rfl fun c' _ => by ring
        _ ≤ (1 - ε) * (1 - ε) ^ S := mul_le_mul_of_nonneg_right (h c hG) hp
        _ = (1 - ε) ^ (S + 1) := by rw [pow_succ]; ring
    · refine (E_mono h0 (n + 1) c (g := fun _ => 0) fun ω hω => ?_).trans ?_
      · rw [ind_neg]
        rintro ⟨h2, -⟩
        rw [hω] at h2
        exact hG h2
      · rw [E_const h1]
        exact pow_nonneg (by linarith) _

/-- If every state of `G` is followed by a state of `G` with probability at least `1 - ε`, then a path from `G` stays
there for `T` steps with probability at least `1 - T ε`. -/
theorem persist (h0 : ∀ c c', 0 ≤ K c c') (h1 : ∀ c, ∑ c', K c c' = 1) (G : α → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ c, G c → 1 - ε ≤ ∑ c', K c c' * ind (G c')) :
    ∀ (T n : ℕ) (c : α), T ≤ n → G c → 1 - T * ε ≤ E K n c fun ω => ind (∀ t ≤ T, G (ω t)) := by
  intro T
  induction T with
  | zero =>
    intro n c _ hc
    have h2 := E_mono h0 n c (f := fun _ => 1) (g := fun ω => ind (∀ t ≤ 0, G (ω t))) fun ω hω => by
      rw [ind_pos]
      intro t ht
      rw [Nat.le_zero.1 ht, hω]
      exact hc
    rw [E_const h1] at h2
    simpa using h2
  | succ T ih =>
    intro n c hn hc
    by_cases hneg : 1 - (T : ℝ) * ε < 0
    · refine le_trans ?_ (E_ind_nonneg h0 h1 n c _)
      push_cast
      linarith
    · rw [not_lt] at hneg
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h2 : ∀ c', ind (G c') * (1 - T * ε) ≤ E K n c' fun ω => ind (∀ t ≤ T + 1, G (cons c ω t)) := by
        intro c'
        by_cases hG : G c'
        · rw [ind_pos hG, one_mul]
          refine (ih n c' (by omega) hG).trans (E_mono h0 n c' fun ω _ => ind_mono fun h3 t ht => ?_)
          rcases t with _ | t
          · exact hc
          · exact h3 t (by omega)
        · rw [ind_neg hG, zero_mul]
          exact E_ind_nonneg h0 h1 n c' _
      calc 1 - ((T + 1 : ℕ) : ℝ) * ε ≤ (1 - ε) * (1 - T * ε) := by
            push_cast
            have : 0 ≤ (T : ℝ) * ε * ε := by positivity
            nlinarith
        _ ≤ (∑ c', K c c' * ind (G c')) * (1 - T * ε) := mul_le_mul_of_nonneg_right (h c hc) hneg
        _ = ∑ c', K c c' * (ind (G c') * (1 - T * ε)) := by
            rw [sum_mul]; exact sum_congr rfl fun c' _ => by ring
        _ ≤ _ := sum_le_sum fun c' _ => mul_le_mul_of_nonneg_left (h2 c') (h0 c c')

/-- A lower bound that holds after every possible first step. -/
theorem le_E_succ (h0 : ∀ c c', 0 ≤ K c c') (h1 : ∀ c, ∑ c', K c c' = 1) {n : ℕ} {c : α} {f : (ℕ → α) → ℝ} {B : ℝ}
    (h : ∀ c', K c c' ≠ 0 → B ≤ E K n c' fun ω => f (cons c ω)) : B ≤ E K (n + 1) c f := by
  calc B = ∑ c', K c c' * B := by rw [← sum_mul, h1, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun c' _ => ?_
      by_cases hc : K c c' = 0
      · rw [hc, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h c' hc) (h0 c c')

/-- Two events that exclude each other. -/
theorem E_disjoint (h0 : ∀ c c', 0 ≤ K c c') (h1 : ∀ c, ∑ c', K c c' = 1) (n : ℕ) (c : α) (P Q : (ℕ → α) → Prop)
    (h : ∀ ω, P ω → ¬ Q ω) : E K n c (fun ω => ind (P ω)) + E K n c (fun ω => ind (Q ω)) ≤ 1 := by
  rw [← E_add]
  refine (E_mono h0 n c (g := fun _ => 1) fun ω _ => ?_).trans (E_const h1 1 n c).le
  by_cases hP : P ω
  · rw [ind_neg (h ω hP), add_zero]; exact ind_le_one _
  · rw [ind_neg hP, zero_add]; exact ind_le_one _

end OneAuxiliary
