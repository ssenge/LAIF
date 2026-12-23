import PatternClustering.Good

/-!
# Networks of spiking neurons

In every round each neuron that is not an input fires with probability `sigmoid (potential / lam)`,
independently of the others given the round before. If two inputs give every neuron almost the same
probability after every state, then the network cannot tell them apart within few rounds.
-/

namespace PatternClustering

open Finset

/-- Probability of the outcome `b` if `true` has probability `p`. -/
def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

theorem bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ bern p b := by
  cases b <;> simp [bern, h0, h1]

theorem sum_prod_bern {n : ℕ} (p : Fin n → ℝ) : ∑ s : Fin n → Bool, ∏ i, bern (p i) (s i) = 1 := by
  have h := prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) (fun i b => bern (p i) b)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact prod_eq_one fun i _ => by simp [bern]

theorem sum_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    ∑ s, g s = ∑ b : Bool, ∑ s : Fin n → Bool, g (Fin.cons b s) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp g, Fintype.sum_prod_type]
  rfl

/-- The distance of two product distributions is at most the sum of the distances of the factors. -/
theorem prod_bern_dist : ∀ {n : ℕ} (p q : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) → (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
    ∑ s : Fin n → Bool, |∏ i, bern (p i) (s i) - ∏ i, bern (q i) (s i)| ≤ 2 * ∑ i, |p i - q i| := by
  intro n
  induction n with
  | zero => intro p q _ _; simp
  | succ n ih =>
    intro p q hp hq
    have h1 := ih (fun i => p i.succ) (fun i => q i.succ) (fun i => hp i.succ) (fun i => hq i.succ)
    have hP := sum_prod_bern (fun i : Fin n => p i.succ)
    rw [sum_cons]
    have h2 : ∀ b : Bool, ∑ s : Fin n → Bool,
        |∏ i, bern (p i) ((Fin.cons b s : Fin (n + 1) → Bool) i) - ∏ i, bern (q i) ((Fin.cons b s : Fin (n + 1) → Bool) i)|
        ≤ |bern (p 0) b - bern (q 0) b| + bern (q 0) b * (2 * ∑ i : Fin n, |p i.succ - q i.succ|) := by
      intro b
      have hb := bern_nonneg (hq 0).1 (hq 0).2 b
      calc _ ≤ ∑ s : Fin n → Bool, (|bern (p 0) b - bern (q 0) b| * ∏ i : Fin n, bern (p i.succ) (s i) +
            bern (q 0) b * |∏ i : Fin n, bern (p i.succ) (s i) - ∏ i : Fin n, bern (q i.succ) (s i)|) := by
            refine sum_le_sum fun s _ => ?_
            rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            have hA : 0 ≤ ∏ i : Fin n, bern (p i.succ) (s i) :=
              prod_nonneg fun i _ => bern_nonneg (hp i.succ).1 (hp i.succ).2 _
            generalize ∏ i : Fin n, bern (p i.succ) (s i) = A at hA ⊢
            generalize ∏ i : Fin n, bern (q i.succ) (s i) = B
            have e : bern (p 0) b * A - bern (q 0) b * B =
                (bern (p 0) b - bern (q 0) b) * A + bern (q 0) b * (A - B) := by ring
            rw [e]
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hb]
        _ = |bern (p 0) b - bern (q 0) b| + bern (q 0) b *
            ∑ s : Fin n → Bool, |∏ i : Fin n, bern (p i.succ) (s i) - ∏ i : Fin n, bern (q i.succ) (s i)| := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum, hP, mul_one]
        _ ≤ _ := by gcongr
    refine (sum_le_sum fun b _ => h2 b).trans (le_of_eq ?_)
    rw [Fintype.sum_bool, Fin.sum_univ_succ]
    have e1 : bern (p 0) true - bern (q 0) true = p 0 - q 0 := by simp [bern]
    have e2 : bern (p 0) false - bern (q 0) false = -(p 0 - q 0) := by simp [bern]
    have e3 : bern (q 0) true = q 0 := by simp [bern]
    have e4 : bern (q 0) false = 1 - q 0 := by simp [bern]
    rw [e1, e2, e3, e4, abs_neg]
    ring

/-- A network with `n` inputs and `N` other neurons: temperature, weights from the inputs, weights between
the other neurons, and biases. -/
structure Net (N n : ℕ) where
  lam : ℝ
  lam_pos : 0 < lam
  inp : Fin N → Fin n → ℝ
  syn : Fin N → Fin N → ℝ
  bias : Fin N → ℝ

namespace Net

variable {N n : ℕ} (G : Net N n)

/-- Potential of `u` after a round in which the inputs `X` and the neurons `s` fired. -/
def pot (X : Finset (Fin n)) (s : Fin N → Bool) (u : Fin N) : ℝ :=
  ∑ j ∈ X, G.inp u j + (∑ v, if s v then G.syn u v else 0) - G.bias u

/-- Probability that `u` fires. -/
noncomputable def fire (X : Finset (Fin n)) (s : Fin N → Bool) (u : Fin N) : ℝ :=
  Real.sigmoid (G.pot X s u / G.lam)

/-- Probability of the next state `s'`. -/
noncomputable def step (X : Finset (Fin n)) (s s' : Fin N → Bool) : ℝ := ∏ u, bern (G.fire X s u) (s' u)

/-- Expected value of `f` after `t` rounds with the input `X`, from the state `s`. -/
noncomputable def run (X : Finset (Fin n)) : ℕ → ((Fin N → Bool) → ℝ) → (Fin N → Bool) → ℝ
  | 0, f, s => f s
  | t + 1, f, s => ∑ s', G.step X s s' * run X t f s'

variable {G}

theorem fire_mem (X : Finset (Fin n)) (s : Fin N → Bool) (u : Fin N) : 0 ≤ G.fire X s u ∧ G.fire X s u ≤ 1 :=
  ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩

theorem step_nonneg (X : Finset (Fin n)) (s s' : Fin N → Bool) : 0 ≤ G.step X s s' :=
  prod_nonneg fun u _ => bern_nonneg (fire_mem X s u).1 (fire_mem X s u).2 _

theorem sum_step (X : Finset (Fin n)) (s : Fin N → Bool) : ∑ s', G.step X s s' = 1 := sum_prod_bern _

theorem run_mono (X : Finset (Fin n)) {f g : (Fin N → Bool) → ℝ} (h : ∀ s, f s ≤ g s) :
    ∀ t s, G.run X t f s ≤ G.run X t g s := by
  intro t
  induction t with
  | zero => exact h
  | succ t ih => exact fun s => sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (ih s') (step_nonneg X s s')

theorem run_add (X : Finset (Fin n)) (f g : (Fin N → Bool) → ℝ) :
    ∀ t s, G.run X t (fun s => f s + g s) s = G.run X t f s + G.run X t g s := by
  intro t
  induction t with
  | zero => intro s; rfl
  | succ t ih =>
    intro s
    simp only [run, ih, mul_add, sum_add_distrib]

theorem run_const (X : Finset (Fin n)) (c : ℝ) : ∀ t s, G.run X t (fun _ => c) s = c := by
  intro t
  induction t with
  | zero => intro s; rfl
  | succ t ih => intro s; simp only [run, ih]; rw [← sum_mul, sum_step, one_mul]

theorem run_abs_le {f : (Fin N → Bool) → ℝ} (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) (X : Finset (Fin n)) (t : ℕ)
    (s : Fin N → Bool) : |G.run X t f s| ≤ 1 := by
  have h0 := run_mono (G := G) X (fun s => (hf s).1) t s
  have h1 := run_mono (G := G) X (fun s => (hf s).2) t s
  rw [run_const] at h0 h1
  rw [abs_of_nonneg h0]
  exact h1

/-- If the inputs `X` and `Y` give every neuron the same firing probability up to `ε`, then after `t` rounds
every event has the same probability up to `2 N ε t`. -/
theorem run_close {X Y : Finset (Fin n)} {ε : ℝ} (h : ∀ s u, |G.fire X s u - G.fire Y s u| ≤ ε)
    {f : (Fin N → Bool) → ℝ} (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) :
    ∀ (t : ℕ) (s : Fin N → Bool), |G.run X t f s - G.run Y t f s| ≤ 2 * N * ε * t := by
  intro t
  induction t with
  | zero => intro s; simp [run]
  | succ t ih =>
    intro s
    have e : G.run X (t + 1) f s - G.run Y (t + 1) f s =
        ∑ s', (G.step X s s' - G.step Y s s') * G.run X t f s' +
          ∑ s', G.step Y s s' * (G.run X t f s' - G.run Y t f s') := by
      simp only [run]
      rw [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun s' _ => by ring
    have h1 : |∑ s', (G.step X s s' - G.step Y s s') * G.run X t f s'| ≤ 2 * N * ε := by
      calc _ ≤ ∑ s', |(G.step X s s' - G.step Y s s') * G.run X t f s'| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ s', |G.step X s s' - G.step Y s s'| := by
            refine sum_le_sum fun s' _ => ?_
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (run_abs_le hf X t s')
        _ ≤ 2 * ∑ u, |G.fire X s u - G.fire Y s u| := prod_bern_dist _ _ (fire_mem X s) (fire_mem Y s)
        _ ≤ 2 * ∑ _u : Fin N, ε := by gcongr with u _; exact h s u
        _ = 2 * N * ε := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h2 : |∑ s', G.step Y s s' * (G.run X t f s' - G.run Y t f s')| ≤ 2 * N * ε * t := by
      calc _ ≤ ∑ s', |G.step Y s s' * (G.run X t f s' - G.run Y t f s')| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ s', G.step Y s s' * (2 * N * ε * t) := by
            refine sum_le_sum fun s' _ => ?_
            rw [abs_mul, abs_of_nonneg (step_nonneg Y s s')]
            exact mul_le_mul_of_nonneg_left (ih s') (step_nonneg Y s s')
        _ = 2 * N * ε * t := by rw [← sum_mul, sum_step, one_mul]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith

end Net

end PatternClustering
