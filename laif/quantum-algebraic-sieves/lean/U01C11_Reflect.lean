import U01C11_Oracle

/-!
# The reflection about the uniform state

The reflection `W S_0 W` acts with `H` on every qubit, `X` on every qubit, a doubly controlled
chain computing the conjunction of the first `b - 1` qubits into the last one (conjugated by `H`
on the last qubit), `X` on every qubit and `H` on every qubit. The chain is the reversible circuit
of a conjunction of `b - 1` inputs and uses `b - 2` ancillas. The total is at most `6 b` gates.
-/

namespace U01C11

/-- Gates of the conjunction chain on `m` inputs: gate `i` computes `w_i ∧ x_{i+1}`. -/
def andG (m i : ℕ) : BGate := BGate.and (if i = 0 then 0 else m + i - 1) (i + 1)

/-- Conjunction of `m ≥ 2` inputs with `m - 1` gates. -/
def andChain (m : ℕ) (hm : 2 ≤ m) : BCircuit where
  u := m
  gates := (List.range (m - 1)).map (andG m)
  outs := [m + (m - 1) - 1]
  wf := by
    have key : ∀ (gs : List BGate) (k : ℕ), (∀ i (h : i < gs.length), (gs[i]).Below (k + i)) →
        WF gs k := by
      intro gs
      induction gs with
      | nil => intros; trivial
      | cons g gs ih =>
        intro k h
        refine ⟨by have := h 0 (by simp); exact this, ih (k + 1) (fun i hi => ?_)⟩
        have := h (i + 1) (by simp; omega)
        simpa [show k + (i + 1) = k + 1 + i by omega] using this
    apply key
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, andG, BGate.Below]
    split_ifs <;> omega
  outs_lt := by
    intro o ho; simp at ho; subst ho; simp; omega

theorem andChain_size (m : ℕ) (hm : 2 ≤ m) : (andChain m hm).size = m - 1 := by
  simp [andChain, BCircuit.size]

theorem andChain_width (m : ℕ) (hm : 2 ≤ m) : (andChain m hm).width = 1 := rfl

theorem compGates_and_length (u zb : ℕ) (gs : List BGate) (k : ℕ)
    (h : ∀ g ∈ gs, ∃ p q, g = BGate.and p q) : (compGates u zb k gs).length = gs.length := by
  induction gs generalizing k with
  | nil => simp [compGates]
  | cons g gs ih =>
    obtain ⟨p, q, rfl⟩ := h g (List.mem_cons_self ..)
    simp [compGates, compGate, ih (k + 1) (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]

theorem andChain_eval (m : ℕ) (hm : 2 ≤ m) (x : ℕ → Bool) :
    (andChain m hm).eval x = [decide (∀ j, j < m → x j = true)] := by
  set x0 : ℕ → Bool := fun j => if j < m then x j else false with hx0
  set W := run (andChain m hm).gates m x0 with hW
  have hwf : WF (andChain m hm).gates m := (andChain m hm).wf
  have hlen : (andChain m hm).gates.length = m - 1 := andChain_size m hm
  have hin : ∀ j, j < m → W j = x j := by
    intro j hj; rw [hW, run_lt _ _ _ _ hj]; simp [hx0, hj]
  have hW' : W = run (List.map (andG m) (List.range (m - 1))) m x0 := hW
  have hval : ∀ i, i < m - 1 → W (m + i) = decide (∀ j, j ≤ i + 1 → x j = true) := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [hW, run_wire _ _ _ hwf 0 (by omega)]
      simp only [andChain, List.getElem_map, List.getElem_range, andG, if_true, BGate.val]
      rw [← hW', hin 0 (by omega), hin 1 (by omega)]
      have hiff : (∀ j, j ≤ 0 + 1 → x j = true) ↔ x 0 = true ∧ x 1 = true :=
        ⟨fun h => ⟨h 0 (by omega), h 1 (by omega)⟩, fun ⟨a, b⟩ j hj => by
          interval_cases j <;> assumption⟩
      cases h0 : x 0 <;> cases h1 : x 1 <;> simp [hiff, h0, h1]
    | succ i ih =>
      intro hi
      rw [hW, run_wire _ _ _ hwf (i + 1) (by omega)]
      simp only [andChain, List.getElem_map, List.getElem_range, andG, Nat.succ_ne_zero, if_false,
        BGate.val]
      rw [← hW', show m + (i + 1) - 1 = m + i by omega, ih (by omega), hin (i + 1 + 1) (by omega)]
      have : (∀ j, j ≤ i + 1 + 1 → x j = true) ↔
          (∀ j, j ≤ i + 1 → x j = true) ∧ x (i + 1 + 1) = true :=
        ⟨fun h => ⟨fun j hj => h j (by omega), h _ le_rfl⟩, fun ⟨h1, h2⟩ j hj => by
          rcases Nat.lt_or_eq_of_le hj with h | h
          · exact h1 j (by omega)
          · rw [h]; exact h2⟩
      cases hx : x (i + 1 + 1) <;> simp [this, hx]
  show [W (m + (m - 1) - 1)] = _
  rw [show m + (m - 1) - 1 = m + (m - 2) by omega, hval (m - 2) (by omega)]
  congr 1
  apply decide_eq_decide.2
  constructor
  · intro h j hj; exact h j (by omega)
  · intro h j hj; exact h j (by omega)

/-- The multiply controlled NOT on `m` controls: exactly `2 m - 1` gates. -/
theorem mcx_length (m : ℕ) (hm : 2 ≤ m) : (andChain m hm).rev.length = 2 * m - 1 := by
  have h1 : ∀ g ∈ (andChain m hm).gates, ∃ p q, g = BGate.and p q := by
    intro g hg
    simp only [andChain, List.mem_map] at hg
    obtain ⟨i, _, rfl⟩ := hg
    exact ⟨_, _, rfl⟩
  have := compGates_and_length (andChain m hm).u ((andChain m hm).u + (andChain m hm).width)
    (andChain m hm).gates 0 h1
  unfold BCircuit.rev
  simp only [List.length_append, List.length_reverse, copyGates_length, this]
  simp [andChain, BCircuit.width]
  omega

/-- A gate of the reflection: a Hadamard gate or a reversible gate. -/
inductive QGate
  | h (t : ℕ)
  | r (g : RGate)

/-- The reflection `W S_0 W` on `b ≥ 3` qubits `0, ..., b-1` with ancillas from `b`. -/
def reflect (b : ℕ) (hb : 3 ≤ b) : List QGate :=
  (List.range b).map QGate.h ++ (List.range b).map (fun i => QGate.r (RGate.x i)) ++
  [QGate.h (b - 1)] ++
  (andChain (b - 1) (by omega)).rev.map (fun g => QGate.r (g.map (placeσ 0 b b))) ++
  [QGate.h (b - 1)] ++ (List.range b).map (fun i => QGate.r (RGate.x i)) ++
  (List.range b).map QGate.h

/-- The reflection uses at most `6 b` gates. -/
theorem reflect_length (b : ℕ) (hb : 3 ≤ b) : (reflect b hb).length ≤ 6 * b := by
  have := mcx_length (b - 1) (by omega)
  simp only [reflect, List.length_append, List.length_map, List.length_range, List.length_singleton,
    this]
  omega

/-- The chain flips the last qubit exactly when all `b - 1` controls are set, and restores the
ancillas. -/
theorem mcx_correct (b : ℕ) (hb : 3 ≤ b) (S : ℕ → Bool)
    (hanc : ∀ i, i < b - 2 → S (b + i) = false) :
    applyList ((andChain (b - 1) (by omega)).rev.map (RGate.map (placeσ 0 b b))) S =
      xorT (fun i => i = b - 1) (fun _ => decide (∀ j, j < b - 1 → S j = true)) S := by
  have hm : 2 ≤ b - 1 := by omega
  have := (andChain (b - 1) hm).rev_placed' (b - 1) 1 0 b rfl rfl S (by omega)
    (fun i hi => hanc i (by rw [andChain_size] at hi; omega))
  rw [show b - 1 + 1 = b by omega] at this
  rw [this]
  rw [xorT_pred _ (fun i => i = b - 1) (fun i => by omega)]
  apply xorT_congr
  intro i hi
  subst hi
  simp [andChain_eval]

end U01C11
