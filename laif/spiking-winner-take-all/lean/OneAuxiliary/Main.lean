import OneAuxiliary.Markov

/-!
# Winner-take-all needs two auxiliary neurons

No network of the basic stochastic spiking model with a single auxiliary neuron solves winner-take-all on `n ≥ 3` inputs
with convergence time `T` and stability time `S > 5 T log (2 T)`. The wiring is arbitrary: weights from inputs and
outputs to outputs are nonnegative, and those from the auxiliary neuron have one sign.
-/

namespace OneAuxiliary

open Finset

/-- Probability of the outcome `b` if `true` has probability `p`. -/
def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

theorem bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ bern p b := by
  cases b <;> simp [bern, h0, h1]

theorem bern_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : bern p b ≤ 1 := by
  cases b <;> simp [bern, h0, h1]

theorem bool_eq : ∀ {s s' a : Bool}, s ≠ a → s' ≠ a → s' = s := by decide

theorem bool_or : ∀ {s a : Bool}, s ≠ a → ∀ b : Bool, b = s ∨ b = a := by decide

theorem sum_prod {n : ℕ} (g : Fin n → Bool → ℝ) : ∑ s : Fin n → Bool, ∏ i, g i (s i) = ∏ i, ∑ b, g i b := by
  have h := prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) g
  rw [Fintype.piFinset_univ] at h
  exact h.symm

/-- The firing outputs and the state of the auxiliary neuron. -/
abbrev Cfg (n : ℕ) := (Fin n → Bool) × Bool

/-- A network with inputs and outputs `Fin n` and one auxiliary neuron. The auxiliary neuron fires with an arbitrary
probability that depends on the input and the configuration. -/
structure Net (n : ℕ) where
  /-- firing probability as a function of the potential -/
  f : ℝ → ℝ
  f_mono : Monotone f
  f_nonneg : ∀ x, 0 ≤ f x
  f_le_one : ∀ x, f x ≤ 1
  /-- weight from input `j` to output `i` -/
  inp : Fin n → Fin n → ℝ
  inp_nonneg : ∀ j i, 0 ≤ inp j i
  /-- weight from output `j` to output `i` -/
  out : Fin n → Fin n → ℝ
  out_nonneg : ∀ j i, 0 ≤ out j i
  /-- weight from the auxiliary neuron to output `i` -/
  aux : Fin n → ℝ
  aux_sign : (∀ i, 0 ≤ aux i) ∨ ∀ i, aux i ≤ 0
  bias : Fin n → ℝ
  /-- firing probability of the auxiliary neuron -/
  rule : (Fin n → Bool) → Cfg n → ℝ
  rule_nonneg : ∀ X c, 0 ≤ rule X c
  rule_le_one : ∀ X c, rule X c ≤ 1

namespace Net

variable {n : ℕ} (G : Net n)

/-- Probability that output `i` fires after the inputs `X`, the outputs `Y` and the state `s` of the auxiliary neuron. -/
def p (X Y : Fin n → Bool) (s : Bool) (i : Fin n) : ℝ :=
  G.f ((∑ j, if X j then G.inp j i else 0) + (∑ j, if Y j then G.out j i else 0) + (if s then G.aux i else 0) - G.bias i)

/-- Transition probabilities for the input `X`. -/
def step (X : Fin n → Bool) (c c' : Cfg n) : ℝ := (∏ i, bern (G.p X c.1 c.2 i) (c'.1 i)) * bern (G.rule X c) c'.2

/-- Exactly one output fires, and its input fires; or no input and no output fires. -/
def Valid (X Y : Fin n → Bool) : Prop :=
  (∃ i, X i = true ∧ Y = fun k => decide (k = i)) ∨ ((∀ i, X i = false) ∧ Y = fun _ => false)

/-- `WTA(n, T, S, δ)`: for every input and every initial configuration, with probability at least `1 - δ` there is a time
`t ≤ T` at which the output configuration is valid, and it does not change in the next `S` steps. -/
def Solves (T S : ℕ) (δ : ℝ) : Prop := ∀ (X : Fin n → Bool) (c : Cfg n),
  1 - δ ≤ E (G.step X) (T + S) c fun ω => ind (∃ t ≤ T, Valid X (ω t).1 ∧ ∀ s ≤ S, (ω (t + s)).1 = (ω t).1)

variable {G}

theorem p_nonneg (X Y : Fin n → Bool) (s : Bool) (i : Fin n) : 0 ≤ G.p X Y s i := G.f_nonneg _
theorem p_le_one (X Y : Fin n → Bool) (s : Bool) (i : Fin n) : G.p X Y s i ≤ 1 := G.f_le_one _

theorem step_nonneg (X : Fin n → Bool) (c c' : Cfg n) : 0 ≤ G.step X c c' :=
  mul_nonneg (prod_nonneg fun i _ => bern_nonneg (p_nonneg _ _ _ i) (p_le_one _ _ _ i) _)
    (bern_nonneg (G.rule_nonneg X c) (G.rule_le_one X c) _)

/-- Expected value of a function of the outputs after one step. -/
theorem sum_step (X : Fin n → Bool) (c : Cfg n) (g : (Fin n → Bool) → ℝ) :
    ∑ c', G.step X c c' * g c'.1 = ∑ Y : Fin n → Bool, (∏ i, bern (G.p X c.1 c.2 i) (Y i)) * g Y := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun Y _ => ?_
  rw [Fintype.sum_bool]
  simp only [step, bern, if_true, Bool.false_eq_true, if_false]
  ring

theorem sum_step_one (X : Fin n → Bool) (c : Cfg n) : ∑ c', G.step X c c' = 1 := by
  have h := sum_step (G := G) X c fun _ => 1
  simp only [mul_one] at h
  rw [h, sum_prod fun i b => bern (G.p X c.1 c.2 i) b]
  exact prod_eq_one fun i _ => by simp [bern]

/-- Probability that the outputs `Y` fire in the next step. -/
theorem sum_step_eq (X : Fin n → Bool) (c : Cfg n) (Y : Fin n → Bool) :
    ∑ c', G.step X c c' * ind (c'.1 = Y) = ∏ i, bern (G.p X c.1 c.2 i) (Y i) := by
  rw [sum_step X c fun Z => ind (Z = Y), sum_eq_single_of_mem Y (mem_univ _)]
  · rw [ind_pos rfl, mul_one]
  · intro Z _ hZ
    rw [ind_neg hZ, mul_zero]

/-- Probability that output `k` is silent in the next step. -/
theorem sum_step_silent (X : Fin n → Bool) (c : Cfg n) (k : Fin n) :
    ∑ c', G.step X c c' * ind (c'.1 k = false) = 1 - G.p X c.1 c.2 k := by
  classical
  rw [sum_step X c fun Z => ind (Z k = false)]
  have h : ∀ Y : Fin n → Bool, (∏ i, bern (G.p X c.1 c.2 i) (Y i)) * ind (Y k = false) =
      ∏ i, (bern (G.p X c.1 c.2 i) (Y i) * if i = k then ind (Y i = false) else 1) := by
    intro Y
    rw [prod_mul_distrib, prod_ite_eq' univ k fun i => ind (Y i = false), if_pos (mem_univ k)]
  rw [sum_congr rfl fun Y _ => h Y,
    sum_prod fun i b => bern (G.p X c.1 c.2 i) b * if i = k then ind (b = false) else 1,
    prod_eq_single_of_mem k (mem_univ k)]
  · rw [Fintype.sum_bool, if_pos rfl, if_pos rfl, ind_neg (by simp), ind_pos rfl]
    simp [bern]
  · intro i _ hik
    rw [Fintype.sum_bool]
    simp [bern, hik]

/-- The adverse state of the auxiliary neuron. -/
theorem exists_adverse (G : Net n) : ∃ h : Bool, ∀ (X X' Y Y' : Fin n → Bool) (s s' : Bool) (i : Fin n),
    (∀ j, X j = true → X' j = true) → (∀ j, Y j = true → Y' j = true) → (s = s' ∨ s = h) →
    G.p X Y s i ≤ G.p X' Y' s' i := by
  have hsum : ∀ (w : Fin n → ℝ) (Z Z' : Fin n → Bool), (∀ j, 0 ≤ w j) → (∀ j, Z j = true → Z' j = true) →
      (∑ j, if Z j then w j else 0) ≤ ∑ j, if Z' j then w j else 0 := by
    intro w Z Z' hw hZ
    refine sum_le_sum fun j _ => ?_
    by_cases h1 : Z j = true
    · rw [if_pos h1, if_pos (hZ j h1)]
    · rw [if_neg h1]; split_ifs; exacts [hw j, le_rfl]
  have main : ∀ h : Bool, (∀ (s' : Bool) (i : Fin n), (if h then G.aux i else 0) ≤ if s' then G.aux i else 0) →
      ∀ (X X' Y Y' : Fin n → Bool) (s s' : Bool) (i : Fin n),
      (∀ j, X j = true → X' j = true) → (∀ j, Y j = true → Y' j = true) → (s = s' ∨ s = h) →
      G.p X Y s i ≤ G.p X' Y' s' i := by
    intro h hh X X' Y Y' s s' i hX hY hs
    refine G.f_mono ?_
    have h1 := hsum (fun j => G.inp j i) X X' (fun j => G.inp_nonneg j i) hX
    have h2 := hsum (fun j => G.out j i) Y Y' (fun j => G.out_nonneg j i) hY
    have h3 : (if s then G.aux i else 0) ≤ if s' then G.aux i else 0 := by
      rcases hs with rfl | rfl
      · exact le_rfl
      · exact hh s' i
    linarith
  rcases G.aux_sign with h | h
  · exact ⟨false, main false fun s' i => by cases s' <;> simp [h i]⟩
  · exact ⟨true, main true fun s' i => by cases s' <;> simp [h i]⟩

/-- Only output `i` fires. -/
def single (i : Fin n) : Fin n → Bool := fun k => decide (k = i)

/-- Probability that the outputs `{i}` are followed by `{i}`. -/
def keep (G : Net n) (X : Fin n → Bool) (s : Bool) (i : Fin n) : ℝ := ∏ k, bern (G.p X (single i) s k) (single i k)

/-- Every nonempty input has a stable winner. -/
theorem exists_winner {T S : ℕ} {δ : ℝ} (hT : 1 ≤ T) (hS : 5 * T * Real.log (2 * T) < S) (hδ : δ ≤ 1 / 2)
    (h : G.Solves T S δ) (X : Fin n → Bool) (hX : ∃ i, X i = true) :
    ∃ i, X i = true ∧ ∃ s, 1 - 1 / (5 * T : ℝ) < keep G X s i := by
  by_contra hno
  push_neg at hno
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h5 : (0 : ℝ) < 5 * T := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (5 * T : ℝ) := ⟨_, rfl⟩
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one h5]; linarith
  let c₀ : Cfg n := (fun _ => false, false)
  have hstay := stay_le (K := G.step X) (step_nonneg X) (sum_step_one X) (fun c : Cfg n => c.1)
    (fun Y => ∃ i, X i = true ∧ Y = single i) hε1 (by
      rintro c ⟨i, hi, hc⟩
      rw [sum_step_eq X c c.1]
      have h1 := hno i hi c.2
      rw [← hε] at h1
      unfold keep at h1
      rw [← hc] at h1
      exact h1)
  have hall : E (G.step X) (T + S) c₀
      (fun ω => ind (∃ t ≤ T, Valid X (ω t).1 ∧ ∀ s ≤ S, (ω (t + s)).1 = (ω t).1)) ≤ T * (1 - ε) ^ S := by
    refine (E_mono (step_nonneg X) _ _ (g := fun ω => ∑ t ∈ range T,
      ind ((∃ i, X i = true ∧ (ω (t + 1 + 0)).1 = single i) ∧ ∀ s ≤ S, (ω (t + 1 + s)).1 = (ω (t + 1 + 0)).1))
      fun ω hω => ?_).trans ?_
    · by_cases hP : ∃ t ≤ T, Valid X (ω t).1 ∧ ∀ s ≤ S, (ω (t + s)).1 = (ω t).1
      · obtain ⟨t, ht, hv, hs⟩ := hP
        have hgood : ∃ i, X i = true ∧ (ω t).1 = single i := by
          rcases hv with h1 | ⟨h1, -⟩
          · exact h1
          · obtain ⟨i, hi⟩ := hX
            rw [h1 i] at hi
            exact absurd hi (by simp)
        have ht0 : t ≠ 0 := by
          rintro rfl
          obtain ⟨i, -, h2⟩ := hgood
          rw [hω] at h2
          have h3 := congrFun h2 i
          simp [c₀, single] at h3
        obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        refine (ind_le_one _).trans ?_
        have h4 := single_le_sum (f := fun t => ind ((∃ i, X i = true ∧ (ω (t + 1 + 0)).1 = single i) ∧
          ∀ s ≤ S, (ω (t + 1 + s)).1 = (ω (t + 1 + 0)).1)) (fun t _ => ind_nonneg _) (mem_range.2 (by omega : u < T))
        refine le_trans (le_of_eq ?_) h4
        exact (ind_pos ⟨hgood, hs⟩).symm
      · rw [ind_neg hP]
        exact sum_nonneg fun t _ => ind_nonneg _
    · rw [E_sum (sum_step_one X)]
      refine (sum_le_sum fun t ht => ?_).trans (le_of_eq (by rw [sum_const, card_range, nsmul_eq_mul]))
      rw [mem_range] at ht
      have e : T + S = (t + 1) + (T - (t + 1) + S) := by omega
      rw [e]
      exact E_shift (step_nonneg X) (sum_step_one X)
        (f := fun ω => ind ((∃ i, X i = true ∧ (ω 0).1 = single i) ∧ ∀ s ≤ S, (ω s).1 = (ω 0).1))
        (fun c => hstay S _ c (by omega)) (t + 1) c₀
  have hlow := (h X c₀).trans hall
  have hexp : (1 - ε) ^ S < 1 / (2 * T) := by
    have h1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    calc (1 - ε) ^ S ≤ Real.exp (-ε) ^ S := pow_le_pow_left₀ (by linarith) h1 S
      _ = Real.exp (-(S / (5 * T))) := by rw [← Real.exp_nat_mul]; congr 1; rw [hε]; ring
      _ < Real.exp (-Real.log (2 * T)) := by
          refine Real.exp_lt_exp.2 (neg_lt_neg ?_)
          rw [lt_div_iff₀ h5]
          linarith
      _ = 1 / (2 * T) := by rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
  have h6 : (T : ℝ) * (1 - ε) ^ S < 1 / 2 := by
    calc (T : ℝ) * (1 - ε) ^ S < T * (1 / (2 * T)) := by gcongr
      _ = 1 / 2 := by field_simp
  linarith

/-- If a set of configurations without valid outputs is left in a step with probability at most `2 / (5 T)`, then the
network does not solve the problem. -/
theorem not_solves_of_persist {T S : ℕ} {δ : ℝ} (hT : 1 ≤ T) (hδ : δ ≤ 1 / 2) (X : Fin n → Bool) (P : Cfg n → Prop)
    (hP : ∀ c, P c → 1 - 2 * (1 / (5 * T : ℝ)) ≤ ∑ c', G.step X c c' * ind (P c'))
    (hV : ∀ c, P c → ¬ Valid X c.1) (c : Cfg n) (hc : P c) : ¬ G.Solves T S δ := by
  intro h
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h1 := persist (step_nonneg X) (sum_step_one X) P (by positivity) hP T (T + S) c (by omega) hc
  have h2 := E_disjoint (K := G.step X) (step_nonneg X) (sum_step_one X) (T + S) c
    (fun ω => ∃ t ≤ T, Valid X (ω t).1 ∧ ∀ s ≤ S, (ω (t + s)).1 = (ω t).1) (fun ω => ∀ t ≤ T, P (ω t))
    (by rintro ω ⟨t, ht, hv, -⟩ hall; exact hV _ (hall t ht) hv)
  have h3 := h X c
  have e : (T : ℝ) * (2 * (1 / (5 * T))) = 2 / 5 := by field_simp
  rw [e] at h1
  linarith

theorem keep_le_p (X : Fin n → Bool) (s : Bool) (i : Fin n) : keep G X s i ≤ G.p X (single i) s i := by
  classical
  unfold keep
  rw [← mul_prod_erase univ _ (mem_univ i)]
  have e : bern (G.p X (single i) s i) (single i i) = G.p X (single i) s i := by simp [bern, single]
  rw [e]
  exact mul_le_of_le_one_right (p_nonneg _ _ _ _)
    (prod_le_one₀ (fun k _ => bern_nonneg (p_nonneg _ _ _ _) (p_le_one _ _ _ _) _)
      fun k _ => bern_le_one (p_nonneg _ _ _ _) (p_le_one _ _ _ _) _)

theorem keep_le_prod (X : Fin n → Bool) (s : Bool) (i : Fin n) :
    keep G X s i ≤ ∏ k ∈ univ.erase i, (1 - G.p X (single i) s k) := by
  classical
  unfold keep
  rw [← mul_prod_erase univ _ (mem_univ i)]
  have e : ∏ k ∈ univ.erase i, bern (G.p X (single i) s k) (single i k) =
      ∏ k ∈ univ.erase i, (1 - G.p X (single i) s k) :=
    prod_congr rfl fun k hk => by simp [bern, single, ne_of_mem_erase hk]
  rw [e]
  exact mul_le_of_le_one_left (prod_nonneg fun k _ => by linarith [p_le_one (G := G) X (single i) s k])
    (bern_le_one (p_nonneg _ _ _ _) (p_le_one _ _ _ _) _)

theorem keep_le_silent (X : Fin n → Bool) (s : Bool) {i k : Fin n} (hki : k ≠ i) :
    keep G X s i ≤ 1 - G.p X (single i) s k := by
  classical
  refine (keep_le_prod X s i).trans ?_
  rw [← mul_prod_erase _ _ (mem_erase.2 ⟨hki, mem_univ k⟩)]
  exact mul_le_of_le_one_right (by linarith [p_le_one (G := G) X (single i) s k])
    (prod_le_one₀ (fun l _ => by linarith [p_le_one (G := G) X (single i) s l])
      fun l _ => by linarith [p_nonneg (G := G) X (single i) s l])

/-- **Theorem.** No network with one auxiliary neuron solves winner-take-all on `n ≥ 3` inputs with a stability time
`S > 5 T log (2 T)` and failure probability at most `1 / 2`. -/
theorem not_solves (G : Net n) (hn : 3 ≤ n) {T S : ℕ} {δ : ℝ} (hT : 1 ≤ T) (hS : 5 * T * Real.log (2 * T) < S)
    (hδ : δ ≤ 1 / 2) : ¬ G.Solves T S δ := by
  classical
  intro h
  obtain ⟨a, hM⟩ := exists_adverse G
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hwin := fun X hX => exists_winner hT hS hδ h X hX
  have hneg : ∀ (X : Fin n → Bool) (P : Cfg n → Prop),
      (∀ c, P c → 1 - 2 * (1 / (5 * T : ℝ)) ≤ ∑ c', G.step X c c' * ind (P c')) →
      (∀ c, P c → ¬ Valid X c.1) → ∀ c, P c → False :=
    fun X P h1 h2 c hc => not_solves_of_persist hT hδ X P h1 h2 c hc h
  have hε0 : (0 : ℝ) < 1 / (5 * T) := by positivity
  have hε1 : (1 : ℝ) / (5 * T) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  generalize (1 : ℝ) / (5 * T) = ε at hwin hneg hε0 hε1
  -- two winners that are stable in the adverse state are equal
  have hhard : ∀ (X X' : Fin n → Bool) (i i' : Fin n), X i = true → X' i' = true → 1 - ε < keep G X a i →
      1 - ε < keep G X' a i' → i = i' := by
    intro X X' i i' _ _ h1 h2
    by_contra hne
    refine hneg (fun k => X k || X' k) (fun c => c.1 i = true ∧ c.1 i' = true) ?_ ?_
      (fun _ => true, false) ⟨rfl, rfl⟩
    · rintro c ⟨hc1, hc2⟩
      have p1 : 1 - ε < G.p (fun k => X k || X' k) c.1 c.2 i := by
        refine (h1.trans_le (keep_le_p X a i)).trans_le (hM _ _ _ _ _ _ _ (fun j hj => by simp [hj]) ?_ (Or.inr rfl))
        intro j hj
        rw [show j = i from of_decide_eq_true hj]
        exact hc1
      have p2 : 1 - ε < G.p (fun k => X k || X' k) c.1 c.2 i' := by
        refine (h2.trans_le (keep_le_p X' a i')).trans_le (hM _ _ _ _ _ _ _ (fun j hj => by simp [hj]) ?_ (Or.inr rfl))
        intro j hj
        rw [show j = i' from of_decide_eq_true hj]
        exact hc2
      have s1 := sum_step_silent (G := G) (fun k => X k || X' k) c i
      have s2 := sum_step_silent (G := G) (fun k => X k || X' k) c i'
      have s3 := sum_step_one (G := G) (fun k => X k || X' k) c
      have s4 : ∑ c', G.step (fun k => X k || X' k) c c' ≤
          ∑ c', (G.step (fun k => X k || X' k) c c' * ind (c'.1 i = true ∧ c'.1 i' = true) +
            (G.step (fun k => X k || X' k) c c' * ind (c'.1 i = false) +
              G.step (fun k => X k || X' k) c c' * ind (c'.1 i' = false))) := by
        refine sum_le_sum fun c' _ => ?_
        have q0 := step_nonneg (G := G) (fun k => X k || X' k) c c'
        have q1 : 1 ≤ ind (c'.1 i = true ∧ c'.1 i' = true) + (ind (c'.1 i = false) + ind (c'.1 i' = false)) := by
          have r1 := ind_nonneg (c'.1 i = true ∧ c'.1 i' = true)
          have r2 := ind_nonneg (c'.1 i = false)
          have r3 := ind_nonneg (c'.1 i' = false)
          by_cases t1 : c'.1 i = true
          · by_cases t2 : c'.1 i' = true
            · rw [ind_pos (P := c'.1 i = true ∧ c'.1 i' = true) ⟨t1, t2⟩]; linarith
            · rw [ind_pos (P := c'.1 i' = false) (Bool.eq_false_iff.2 t2)]; linarith
          · rw [ind_pos (P := c'.1 i = false) (Bool.eq_false_iff.2 t1)]; linarith
        nlinarith [mul_le_mul_of_nonneg_left q1 q0]
      rw [sum_add_distrib, sum_add_distrib, s1, s2, s3] at s4
      linarith
    · rintro c ⟨hc1, hc2⟩ (⟨k, -, hk⟩ | ⟨-, hk⟩)
      · rw [hk] at hc1 hc2
        exact hne ((of_decide_eq_true hc1).trans (of_decide_eq_true hc2).symm)
      · rw [hk] at hc1
        exact absurd hc1 (by simp)
  -- two indices that are never such winners
  obtain ⟨j, k, hjk, hsoft⟩ : ∃ j k : Fin n, j ≠ k ∧ ∀ (X : Fin n → Bool) (i : Fin n), (i = j ∨ i = k) →
      X i = true → ¬ 1 - ε < keep G X a i := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, ∀ (X : Fin n → Bool) (i : Fin n), X i = true → 1 - ε < keep G X a i → i = i₀ := by
      by_cases hex : ∃ (X : Fin n → Bool) (i : Fin n), X i = true ∧ 1 - ε < keep G X a i
      · obtain ⟨X, i, h1, h2⟩ := hex
        exact ⟨i, fun X' i' h3 h4 => hhard X' X i' i h3 h1 h4 h2⟩
      · push_neg at hex
        exact ⟨⟨0, by omega⟩, fun X i h1 h2 => absurd h2 (not_lt.2 (hex X i h1))⟩
    have hcard : 1 < (univ.erase i₀).card := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
    obtain ⟨j, hj, k, hk, hjk⟩ := one_lt_card.1 hcard
    refine ⟨j, k, hjk, fun X i hi h1 h2 => ?_⟩
    have h3 := hi₀ X i h1 h2
    rcases hi with rfl | rfl
    · exact ne_of_mem_erase hj h3
    · exact ne_of_mem_erase hk h3
  -- a loser of the pair cannot start alone
  have final : ∀ j k : Fin n, j ≠ k → (∀ X : Fin n → Bool, X k = true → ¬ 1 - ε < keep G X a k) →
      ∀ s, s ≠ a → 1 - ε < keep G (fun i => decide (i = j ∨ i = k)) s j → False := by
    intro j k hjk hk s hs hj
    obtain ⟨i, hi, s', hw⟩ := hwin (single k) ⟨k, by simp [single]⟩
    obtain rfl : i = k := of_decide_eq_true hi
    have hs' : s' ≠ a := by rintro rfl; exact hk _ hi hw
    obtain rfl : s' = s := bool_eq hs hs'
    refine hneg (single i) (fun c => c.1 = fun _ => false) ?_ ?_ (fun _ => false, false) rfl
    · rintro ⟨Y, b⟩ hY
      obtain rfl : Y = fun _ => false := hY
      rw [sum_step_eq (G := G) (single i) (fun _ => false, b) fun _ => false]
      have hb : b = s' ∨ b = a := bool_or hs' b
      have e : ∏ l, bern (G.p (single i) (fun _ => false) b l) false =
          (1 - G.p (single i) (fun _ => false) b i) * ∏ l ∈ univ.erase i, (1 - G.p (single i) (fun _ => false) b l) := by
        rw [← mul_prod_erase univ _ (mem_univ i)]
        simp [bern]
      have q1 : 1 - ε ≤ 1 - G.p (single i) (fun _ => false) b i := by
        have r1 := keep_le_silent (G := G) (fun l => decide (l = j ∨ l = i)) s' hjk.symm
        have r2 := hM (single i) (fun l => decide (l = j ∨ l = i)) (fun _ => false) (single j) b s' i
          (fun l hl => by simp [show l = i from of_decide_eq_true hl]) (fun l hl => by simp at hl) hb
        linarith
      have q2 : 1 - ε ≤ ∏ l ∈ univ.erase i, (1 - G.p (single i) (fun _ => false) b l) := by
        refine (hw.le.trans (keep_le_prod (single i) s' i)).trans ?_
        refine prod_le_prod₀ (fun l _ => by linarith [p_le_one (G := G) (single i) (single i) s' l]) fun l _ => ?_
        have r2 := hM (single i) (single i) (fun _ => false) (single i) b s' l (fun _ hl => hl)
          (fun l hl => by simp at hl) hb
        linarith
      show 1 - 2 * ε ≤ ∏ l, bern (G.p (single i) (fun _ => false) b l) false
      rw [e]
      have q3 := mul_le_mul q1 q2 (by linarith) (by linarith)
      nlinarith [sq_nonneg ε]
    · rintro c hc (⟨l, -, hl⟩ | ⟨hl, -⟩)
      · rw [hc] at hl
        have := congrFun hl l
        simp at this
      · rw [hl i] at hi
        exact absurd hi (by simp)
  obtain ⟨i, hi, s, hw⟩ := hwin (fun i => decide (i = j ∨ i = k)) ⟨j, by simp⟩
  have hs : s ≠ a := by
    rintro rfl
    exact hsoft _ i (of_decide_eq_true hi) hi hw
  rcases of_decide_eq_true hi with rfl | rfl
  · exact final i k hjk (fun X hX => hsoft X k (Or.inr rfl) hX) s hs hw
  · refine final i j hjk.symm (fun X hX => hsoft X j (Or.inl rfl) hX) s hs ?_
    have e : (fun l => decide (l = i ∨ l = j)) = fun l => decide (l = j ∨ l = i) := by
      funext l; exact decide_eq_decide.2 or_comm
    rw [e]
    exact hw


end Net

end OneAuxiliary
