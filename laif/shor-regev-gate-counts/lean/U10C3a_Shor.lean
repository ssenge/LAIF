import U10C3a_Order

/-!
# The order-finding circuit with exact Fourier transform: output state

The circuit: NOT on qubit `m` (so that `y = 1`), Hadamard gates on the register `x`, controlled
multiplications by `a^(2^i)`, the circuit `W`, and the swaps reversing the order of the register `x`.
-/

open Complex Finset

namespace U10C3a

open Classical

/-- A swap of two qubits as three CNOT gates. -/
def swapGates (a b : ℕ) : List Gate := [Gate.cnot a b, Gate.cnot b a, Gate.cnot a b]

/-- The swaps reversing the order of the qubits `0, …, m-1`. -/
def swapList (m : ℕ) : List Gate := (List.range (m / 2)).flatMap fun j => swapGates j (m - 1 - j)

lemma swapGates_classical (a b : ℕ) : ∀ g ∈ swapGates a b, g.IsClassical := by
  intro g hg
  simp only [swapGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> trivial

lemma swapList_classical (m : ℕ) : ∀ g ∈ swapList m, g.IsClassical := by
  intro g hg
  simp only [swapList, List.mem_flatMap] at hg
  obtain ⟨j, -, hj⟩ := hg
  exact swapGates_classical _ _ g hj

lemma bwd_swapGates (a b : ℕ) (hab : a ≠ b) (z : ℕ → Bool) :
    bwd (swapGates a b) z = fun k => if k = a then z b else if k = b then z a else z k := by
  funext k
  simp only [swapGates, bwd, List.foldr_cons, List.foldr_nil, Gate.cls, hab, Ne.symm hab, ite_false]
  rcases eq_or_ne k a with rfl | h1
  · cases hz : z k <;> cases hw : z b <;> simp [Function.update_apply, hab, hz, hw]
  · rcases eq_or_ne k b with rfl | h2
    · cases hz : z k <;> cases hw : z a <;> simp [Function.update_apply, hab, hz, hw, h1]
    · simp [Function.update_apply, h1, h2]

/-- Reversal of the first `m` qubits. -/
def revBits (m : ℕ) (z : ℕ → Bool) : ℕ → Bool := fun k => if k < m then z (m - 1 - k) else z k

lemma bwd_swapAux (m : ℕ) (z : ℕ → Bool) (r : ℕ) (hr : 2 * r ≤ m) :
    bwd ((List.range r).flatMap fun j => swapGates j (m - 1 - j)) z =
      fun k => if k < r ∨ (m - r ≤ k ∧ k < m) then z (m - 1 - k) else z k := by
  induction r generalizing z with
  | zero => funext k; simp [bwd]
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h1 : bwd ((List.range r).flatMap (fun j => swapGates j (m - 1 - j)) ++ swapGates r (m - 1 - r)) z =
        bwd ((List.range r).flatMap (fun j => swapGates j (m - 1 - j))) (bwd (swapGates r (m - 1 - r)) z) := by
      simp [bwd, List.foldr_append]
    rw [h1, ih _ (by omega), bwd_swapGates _ _ (by omega)]
    funext k
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

lemma bwd_swapList (m : ℕ) (z : ℕ → Bool) : bwd (swapList m) z = revBits m z := by
  rw [swapList, bwd_swapAux m z (m / 2) (by omega)]
  funext k
  simp only [revBits]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- The exact output state of the circuit of the order-finding algorithm: the state
`2^(-m) ∑_{x<2^m} ∑_c e^{2πi x c / 2^m} |c⟩ |a^x mod N⟩`, with all other qubits zero. -/
noncomputable def idealState (N a n m : ℕ) : State := fun z =>
  if (∀ k, m + n ≤ k → z k = false) then
    ((2 : ℂ) ^ m)⁻¹ * ∑ x ∈ range (2 ^ m), if num z m n = a ^ x % N then
      Complex.exp (2 * Real.pi * I * (((x * num z 0 m : ℕ) : ℂ) / 2 ^ m)) else 0
  else 0

lemma crev_revBits (z : ℕ → Bool) (m : ℕ) : crev (revBits m z) m = num z 0 m := by
  rw [crev, num]
  rw [← Finset.sum_range_reflect (fun k => if z (0 + k) = true then 2 ^ k else 0) m]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < m := by simpa using hj
  simp [revBits, hj']


/-- The order-finding circuit: set `y = 1`, Hadamard gates on `x`, controlled multiplications `ls i`
(control qubit `i`), the circuit `W`, and the output swaps. -/
noncomputable def orderCircuit (ls : ℕ → List Gate) (m : ℕ) : List Gate :=
  [Gate.not m] ++ hadList m ++ multList ls m ++ wList m ++ swapList m

lemma sc_pow_mul (m : ℕ) : sc ^ m * sc ^ m = ((2 : ℂ) ^ m)⁻¹ := by
  rw [← mul_pow, ← pow_two, sc_sq, one_div, inv_pow]

/-- Exactness: the circuit prepares exactly the state of the order-finding algorithm before
the measurement. -/
theorem order_state (N a n m : ℕ) (s : ℕ → ℕ) (hN : 1 < N) (hNn : N < 2 ^ n) (hn : 1 ≤ n) (ls : ℕ → List Gate)
    (hcl : ∀ i < m, ∀ g ∈ ls i, g.IsClassical) (hs : ∀ i < m, MultSpec N (a ^ 2 ^ i) n m i (s i) (ls i)) :
    run (orderCircuit ls m) (delta (fun _ => false)) = idealState N a n m := by
  have hN0 : 0 < N := by omega
  have h0 := init_state N a n m hn hN
  rw [run_append] at h0
  simp only [orderCircuit, run_append]
  rw [h0, multList_run N a n m s hN0 hNn ls hcl hs m le_rfl]
  funext z
  rw [run_classical (swapList_classical m), bwd_swapList, w_phi N a n m hN0 hNn, idealState]
  have hlt : ∀ x, a ^ x % N < 2 ^ n := fun x => lt_trans (Nat.mod_lt _ hN0) hNn
  have hcond : ∀ x, (∀ k, m ≤ k → revBits m z k = cfg m n x (a ^ x % N) k) ↔
      ((∀ k, m + n ≤ k → z k = false) ∧ num z m n = a ^ x % N) := by
    intro x
    rw [← agree_iff m n _ (hlt x) z]
    refine forall_congr' fun k => forall_congr' fun hk => ?_
    rw [cfg_of_ge hk]; simp [revBits, show ¬ k < m by omega]
  simp only [hcond, crev_revBits]
  by_cases hP : ∀ k, m + n ≤ k → z k = false
  · rw [if_pos hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : num z m n = a ^ x % N
    · rw [if_pos (And.intro hP h), if_pos h, ← mul_assoc, sc_pow_mul]
    · simp [h]
  · rw [if_neg hP]
    exact Finset.sum_eq_zero fun x _ => by simp [hP]

end U10C3a
