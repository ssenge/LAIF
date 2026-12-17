import U10C3a_Mult

/-!
# The order-finding state before the swaps

All controlled multiplications, then the Fourier circuit `W`; the amplitude is computed in closed form.
-/

open Complex Finset

namespace U10C3a

open Classical

lemma sc_sq : sc ^ 2 = 1 / 2 := by
  unfold sc
  rw [inv_pow]
  have : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
  rw [this]; simp

/-- All controlled multiplications, one block of gates per control qubit. -/
noncomputable def multList (ls : ℕ → List Gate) (r : ℕ) : List Gate := (List.range r).flatMap ls

theorem multList_run (N a n m : ℕ) (s : ℕ → ℕ) (hN : 0 < N) (hNn : N < 2 ^ n) (ls : ℕ → List Gate)
    (hcl : ∀ i < m, ∀ g ∈ ls i, g.IsClassical) (hs : ∀ i < m, MultSpec N (a ^ 2 ^ i) n m i (s i) (ls i))
    (r : ℕ) (hr : r ≤ m) : run (multList ls r) (phi N a n m 0) = phi N a n m r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [multList, List.range_succ, List.flatMap_append, run_append, ← multList, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact mult_step N a n m r (s r) hN hNn (by omega) (ls r) (hcl r (by omega)) (hs r (by omega))

lemma eq_cfg_iff (m n x v : ℕ) (hx : x < 2 ^ m) (hv : v < 2 ^ n) (z : ℕ → Bool) :
    z = cfg m n x v ↔
      (num z 0 m = x ∧ (∀ k, m + n ≤ k → z k = false) ∧ num z m n = v) := by
  constructor
  · rintro rfl
    refine ⟨by rw [num_cfg_low, Nat.mod_eq_of_lt hx], fun k hk => ?_, by
      rw [num_cfg_blk, Nat.mod_eq_of_lt hv]⟩
    rw [cfg_of_ge (by omega), blk_of_ge hk]
  · rintro ⟨h1, h2, h3⟩
    funext k
    by_cases hk : k < m
    · rw [cfg, setNum_of_mem _ (by omega), ← h1, Nat.sub_zero, testBit_num z 0 m k hk]; simp
    · rw [cfg_of_ge (by omega)]
      exact (agree_iff m n v hv z).mpr ⟨h2, h3⟩ k (by omega)

/-- The state after all multiplications as a sum of basis states. -/
lemma phi_sum (N a n m : ℕ) (hN : 0 < N) (hNn : N < 2 ^ n) (z : ℕ → Bool) :
    phi N a n m m z = ∑ x ∈ range (2 ^ m), sc ^ m * delta (cfg m n x (a ^ x % N)) z := by
  have hlt : ∀ x, a ^ x % N < 2 ^ n := fun x => lt_trans (Nat.mod_lt _ hN) hNn
  by_cases hc : (∀ k, m + n ≤ k → z k = false) ∧ num z m n = a ^ (num z 0 m) % N
  · rw [phi, if_pos hc]
    rw [Finset.sum_eq_single (num z 0 m)]
    · have : z = cfg m n (num z 0 m) (a ^ (num z 0 m) % N) :=
        (eq_cfg_iff m n _ _ (num_lt _ _ _) (hlt _) z).mpr ⟨rfl, hc.1, hc.2⟩
      simp [delta, ← this]
    · intro x hx hne
      have : ¬ z = cfg m n x (a ^ x % N) := by
        rw [eq_cfg_iff m n _ _ (by simpa using hx) (hlt _) z]
        rintro ⟨h, -⟩; exact hne h.symm
      simp [delta, this]
    · intro h; exact absurd (Finset.mem_range.mpr (num_lt _ _ _)) h
  · rw [phi, if_neg hc]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    have : ¬ z = cfg m n x (a ^ x % N) := by
      rw [eq_cfg_iff m n _ _ (by simpa using hx) (hlt _) z]
      rintro ⟨h1, h2, h3⟩
      exact hc ⟨h2, by rw [h1]; exact h3⟩
    simp [delta, this]

/-- The bit-reversed value of the first `m` qubits. -/
def crev (z : ℕ → Bool) (m : ℕ) : ℕ := ∑ j ∈ range m, if z j then 2 ^ (m - 1 - j) else 0

lemma exp_mod (x j : ℕ) :
    Complex.exp (2 * Real.pi * I * (((x % 2 ^ (j + 1) : ℕ) : ℂ) / 2 ^ (j + 1))) =
      Complex.exp (2 * Real.pi * I * ((x : ℂ) / 2 ^ (j + 1))) := by
  have hx : (x : ℂ) = (x / 2 ^ (j + 1) : ℕ) * 2 ^ (j + 1) + ((x % 2 ^ (j + 1) : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod' x (2 ^ (j + 1))).symm
  have h2 : (2 : ℂ) ^ (j + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have : 2 * (Real.pi : ℂ) * I * ((x : ℂ) / 2 ^ (j + 1)) =
      2 * Real.pi * I * (((x % 2 ^ (j + 1) : ℕ) : ℂ) / 2 ^ (j + 1)) + ((x / 2 ^ (j + 1) : ℕ) : ℂ) * (2 * Real.pi * I) := by
    rw [hx]; field_simp; ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]


lemma gamp_prod (x m : ℕ) (z : ℕ → Bool) :
    ∏ j ∈ range m, gAmp x j (z j) =
      sc ^ m * Complex.exp (2 * Real.pi * I * (((x * crev z m : ℕ) : ℂ) / 2 ^ m)) := by
  have h1 : ∀ j ∈ range m, gAmp x j (z j) =
      sc * Complex.exp (if z j then 2 * Real.pi * I * (((x * 2 ^ (m - 1 - j) : ℕ) : ℂ) / 2 ^ m) else 0) := by
    intro j hj
    have hj' : j < m := by simpa using hj
    unfold gAmp sc
    congr 1
    split_ifs
    · rw [exp_mod]
      congr 1
      have : (2 : ℂ) ^ m = 2 ^ (j + 1) * 2 ^ (m - 1 - j) := by
        rw [← pow_add]; congr 1; omega
      have h2 : (2 : ℂ) ^ (m - 1 - j) ≠ 0 := pow_ne_zero _ two_ne_zero
      push_cast
      rw [this]; field_simp
    · simp
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← Complex.exp_sum]
  congr 2
  rw [crev, Finset.mul_sum, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- The Fourier circuit applied to the state after all multiplications. -/
theorem w_phi (N a n m : ℕ) (hN : 0 < N) (hNn : N < 2 ^ n) (z : ℕ → Bool) :
    run (wList m) (phi N a n m m) z =
      ∑ x ∈ range (2 ^ m), sc ^ m * if (∀ k, m ≤ k → z k = cfg m n x (a ^ x % N) k) then
        sc ^ m * Complex.exp (2 * Real.pi * I * (((x * crev z m : ℕ) : ℂ) / 2 ^ m)) else 0 := by
  have : phi N a n m m = fun z => ∑ x ∈ range (2 ^ m), sc ^ m * delta (cfg m n x (a ^ x % N)) z :=
    funext (phi_sum N a n m hN hNn)
  rw [this, run_sum]
  simp only [run_smul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hmod : x % 2 ^ m = x := Nat.mod_eq_of_lt (by simpa using hx)
  rw [wList_delta, num_cfg_low, hmod, gamp_prod]
  
end U10C3a
