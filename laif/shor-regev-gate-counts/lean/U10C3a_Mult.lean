import U10C3a_Blocks

/-!
# Initial state, Hadamards and the controlled multiplications

The state `Φ_i` after the first `i` controlled multiplications is the uniform superposition over `x`
of `|x⟩ |a^(x mod 2^i) mod N⟩`, with all other qubits zero.
-/

open Complex Finset

namespace U10C3a

open Classical

/-- `1/√2` as a complex number. -/
noncomputable def sc : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- The state after `i` multiplications. -/
noncomputable def phi (N a n m i : ℕ) : State := fun z =>
  if (∀ k, m + n ≤ k → z k = false) ∧ num z m n = a ^ (num z 0 i) % N then sc ^ m else 0

/-- The classical behaviour demanded of a controlled multiplication circuit with control qubit `p`,
register `y` on the qubits `m, …, m+n-1`, and an ancilla block of `s` qubits behind it:
it maps `(c, y, 0)` to `(c, b^c · y mod N, 0)` and leaves all other qubits unchanged. -/
def MultSpec (N b n m p s : ℕ) (l : List Gate) : Prop :=
  ∀ w : ℕ → Bool, (∀ k, m + n ≤ k → k < m + n + s → w k = false) → num w m n < N →
    fwd l w = setNum w m n ((b ^ (if w p then 1 else 0) * num w m n) % N)

/-- Hadamard gates on qubits `0, …, r-1`. -/
noncomputable def hadList (r : ℕ) : List Gate := (List.range r).map Gate.had

lemma run_not_delta (m : ℕ) : run [Gate.not m] (delta (fun _ => false)) =
    delta (Function.update (fun _ => false) m true) := by
  funext z
  simp only [run, List.foldl_cons, List.foldl_nil, Gate.sem, delta]
  have : Function.update z m (!z m) = (fun _ => false) ↔ z = Function.update (fun _ => false) m true := by
    constructor
    · intro h; funext k
      by_cases hk : k = m
      · subst hk; have := congrFun h k; simp at this; simp [this]
      · have := congrFun h k; simpa [Function.update_of_ne hk] using this
    · rintro rfl; funext k
      by_cases hk : k = m
      · subst hk; simp
      · simp [Function.update_of_ne hk]
  simp only [this]

lemma hadList_run (m : ℕ) (u : ℕ → Bool) (hu : ∀ k, k < m → u k = false) (r : ℕ) (hr : r ≤ m)
    (z : ℕ → Bool) :
    run (hadList r) (delta u) z = sc ^ r * if ∀ k, r ≤ k → z k = u k then 1 else 0 := by
  induction r generalizing z with
  | zero => simp [hadList, run, delta, funext_iff]
  | succ r ih =>
    have ih' := fun z => ih (by omega) z
    rw [hadList, List.range_succ, List.map_append, run_append]
    simp only [List.map_cons, List.map_nil]
    have h1 : run (List.map Gate.had (List.range r)) (delta u) = fun z => sc ^ r * if ∀ k, r ≤ k → z k = u k then 1 else 0 :=
      funext ih'
    rw [h1]
    simp only [run, List.foldl_cons, List.foldl_nil, Gate.sem]
    have hur : u r = false := hu r (by omega)
    have e1 : (∀ k, r ≤ k → Function.update z r true k = u k) ↔ False := by
      constructor
      · intro h; have := h r le_rfl; simp [hur] at this
      · intro h; exact h.elim
    have e2 : (∀ k, r ≤ k → Function.update z r false k = u k) ↔ ∀ k, r + 1 ≤ k → z k = u k := by
      constructor
      · intro h k hk; have := h k (by omega); rwa [Function.update_of_ne (by omega)] at this
      · intro h k hk
        by_cases hkr : k = r
        · subst hkr; simp [hur]
        · rw [Function.update_of_ne hkr]; exact h k (by omega)
    simp only [e1, e2, if_false, mul_zero, add_zero]
    unfold sc; rw [pow_succ]; ring

/-- The state after the NOT gate and the Hadamard gates is the superposition with `y = 1`. -/
lemma init_state (N a n m : ℕ) (hn : 1 ≤ n) (hN : 1 < N) :
    run ([Gate.not m] ++ hadList m) (delta (fun _ => false)) = phi N a n m 0 := by
  rw [run_append, run_not_delta]
  funext z
  rw [hadList_run m _ (fun k hk => by simp [Function.update_of_ne (show k ≠ m by omega)]) m le_rfl]
  have hu : (Function.update (fun _ => false) m true : ℕ → Bool) = blk m n 1 := by
    funext k
    by_cases hk : k = m
    · subst hk; simp [blk, setNum]; omega
    · by_cases hk2 : m ≤ k ∧ k < m + n
      · rw [blk, setNum_of_mem _ hk2, Function.update_of_ne hk]
        have h0 : k - m ≠ 0 := by omega
        have := Nat.testBit_one_eq_true_iff_self_eq_zero (i := k - m)
        simp [h0] at this
        simp [this]
      · simp [blk, setNum, Function.update_of_ne hk, hk2]
  have h1 : (∀ k, m ≤ k → z k = (Function.update (fun _ => false) m true : ℕ → Bool) k) ↔
      ((∀ k, m + n ≤ k → z k = false) ∧ num z m n = a ^ (num z 0 0) % N) := by
    rw [hu]
    have : a ^ (num z 0 0) % N = 1 := by simp [num, Nat.mod_eq_of_lt hN]
    rw [this]
    exact agree_iff m n 1 (by calc 1 < 2 ^ 1 := by norm_num
                                  _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn) z
  simp only [phi, h1]
  split_ifs <;> simp


lemma mult_val (N a X i : ℕ) (c : Bool) :
    (a ^ 2 ^ i) ^ (if c then 1 else 0) * (a ^ X % N) % N = a ^ (X + if c then 2 ^ i else 0) % N := by
  cases c
  · simp [Nat.mod_mod]
  · simp only [if_true, pow_one]
    rw [Nat.mul_mod_mod, ← pow_add, add_comm]

lemma setNum_setNum (z : ℕ → Bool) (off len v v' : ℕ) :
    setNum (setNum z off len v) off len v' = setNum z off len v' := by
  funext k
  by_cases hk : off ≤ k ∧ k < off + len
  · rw [setNum_of_mem _ hk, setNum_of_mem _ hk]
  · rw [setNum_of_not_mem _ hk, setNum_of_not_mem _ hk, setNum_of_not_mem _ hk]

lemma num_succ_low (z : ℕ → Bool) (i : ℕ) :
    num z 0 (i + 1) = num z 0 i + if z i then 2 ^ i else 0 := by
  rw [num_succ, zero_add]

/-- One controlled multiplication step. -/
theorem mult_step (N a n m i s : ℕ) (hN : 0 < N) (hNn : N < 2 ^ n) (him : i < m) (l : List Gate)
    (hl : ∀ g ∈ l, g.IsClassical) (hs : MultSpec N (a ^ 2 ^ i) n m i s l) :
    run l (phi N a n m i) = phi N a n m (i + 1) := by
  funext z
  rw [run_classical hl]
  by_cases hA : (∀ k, m + n ≤ k → z k = false) ∧ num z m n = a ^ (num z 0 (i + 1)) % N
  · obtain ⟨hP, hnum⟩ := hA
    have hy0 : a ^ (num z 0 i) % N < 2 ^ n := lt_trans (Nat.mod_lt _ hN) hNn
    set u := setNum z m n (a ^ (num z 0 i) % N) with hu
    have hu_out : ∀ k, ¬ (m ≤ k ∧ k < m + n) → u k = z k := fun k hk => setNum_of_not_mem z hk
    have hunum : num u m n = a ^ (num z 0 i) % N := num_setNum_of_lt z m n hy0
    have hui : u i = z i := hu_out i (by omega)
    have hu0 : num u 0 i = num z 0 i := num_setNum_outside z (Or.inl (by omega))
    have hfwd : fwd l u = z := by
      rw [hs u (fun k hk1 hk2 => by rw [hu_out k (by omega)]; exact hP k (by omega))
        (by rw [hunum]; exact Nat.mod_lt _ hN), hui, hunum, mult_val, ← num_succ_low, ← hnum, hu,
        setNum_setNum, setNum_num]
    have hb : bwd l z = u := by rw [← hfwd, bwd_fwd]
    rw [hb]
    have hphi1 : phi N a n m (i + 1) z = sc ^ m := by
      unfold phi; rw [if_pos ⟨hP, hnum⟩]
    have hphi0 : phi N a n m i u = sc ^ m := by
      unfold phi; rw [if_pos ⟨fun k hk => by rw [hu_out k (by omega)]; exact hP k hk, by rw [hunum, hu0]⟩]
    rw [hphi1, hphi0]
  · have hz : phi N a n m (i + 1) z = 0 := by unfold phi; rw [if_neg hA]
    rw [hz]
    by_contra hne
    unfold phi at hne
    by_cases hc : (∀ k, m + n ≤ k → bwd l z k = false) ∧
        num (bwd l z) m n = a ^ (num (bwd l z) 0 i) % N
    swap
    · rw [if_neg hc] at hne; exact hne rfl
    obtain ⟨hP', hn'⟩ := hc
    set u' := bwd l z with hu'
    have hlt : num u' m n < N := by rw [hn']; exact Nat.mod_lt _ hN
    have hz_eq : z = setNum u' m n ((a ^ 2 ^ i) ^ (if u' i then 1 else 0) * num u' m n % N) := by
      rw [← hs u' (fun k hk1 hk2 => hP' k (by omega)) hlt, hu', fwd_bwd]
    apply hA
    set V := (a ^ 2 ^ i) ^ (if u' i then 1 else 0) * num u' m n % N with hV
    have hVlt : V < 2 ^ n := lt_trans (Nat.mod_lt _ hN) hNn
    have hz_out : ∀ k, ¬ (m ≤ k ∧ k < m + n) → z k = u' k := fun k hk => by
      rw [hz_eq]; exact setNum_of_not_mem u' hk
    refine ⟨fun k hk => by rw [hz_out k (by omega)]; exact hP' k hk, ?_⟩
    have e1 : num z m n = V := by rw [hz_eq]; exact num_setNum_of_lt u' m n hVlt
    have e2 : num z 0 (i + 1) = num u' 0 (i + 1) :=
      num_congr fun k hk1 hk2 => hz_out k (by omega)
    rw [e1, e2, hV, hn', mult_val, ← num_succ_low]

end U10C3a
