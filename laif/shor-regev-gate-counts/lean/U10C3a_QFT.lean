import U10C3a_Model

/-!
# The exact Fourier transform on `m` qubits as a circuit of Hadamard and controlled phase gates

For `j = m-1, …, 0`: a Hadamard gate on qubit `j`, then the controlled phase gates `R_{j,k}`, `k < j`,
with angle `2π / 2^(j-k+1)`.  On the basis state `|x⟩` this prepares the product state whose factor on
qubit `j` is `(|0⟩ + e^{2πi (x mod 2^(j+1)) / 2^(j+1)} |1⟩) / √2`.
-/

open Complex Finset

namespace U10C3a

open Classical

/-- The controlled phase gates of step `j` (they commute). -/
noncomputable def phaseGates (j : ℕ) : List Gate :=
  (List.range j).map fun k => Gate.cphase j k (2 * Real.pi / 2 ^ (j - k + 1))

/-- Step `j`: Hadamard on qubit `j`, then the phase gates. -/
noncomputable def stepList (j : ℕ) : List Gate := Gate.had j :: phaseGates j

/-- The first `r` steps (`j = m-1, …, m-r`). -/
noncomputable def wAux (m : ℕ) : ℕ → List Gate
  | 0 => []
  | r + 1 => wAux m r ++ stepList (m - r - 1)

/-- The circuit `W` of all `m` steps. -/
noncomputable def wList (m : ℕ) : List Gate := wAux m m

lemma length_phaseGates (j : ℕ) : (phaseGates j).length = j := by simp [phaseGates]

lemma length_stepList (j : ℕ) : (stepList j).length = j + 1 := by simp [stepList, length_phaseGates]

lemma length_wAux (m r : ℕ) (hr : r ≤ m) : (wAux m r).length = ∑ i ∈ range r, (m - i) := by
  induction r with
  | zero => simp [wAux]
  | succ r ih =>
    rw [wAux, List.length_append, ih (by omega), length_stepList, Finset.sum_range_succ]
    congr 1; omega

lemma length_wList (m : ℕ) : 2 * (wList m).length = m * (m + 1) := by
  have key : ∀ r ≤ m, 2 * (wAux m r).length + r * r = r * (2 * m + 1) := by
    intro r hr
    induction r with
    | zero => simp [wAux]
    | succ r ih =>
      rw [wAux, List.length_append, length_stepList]
      have ih' := ih (by omega)
      have : m - r - 1 + 1 = m - r := by omega
      rw [this]
      obtain ⟨d, rfl⟩ : ∃ d, m = r + 1 + d := ⟨m - (r+1), by omega⟩
      have e3 : r + 1 + d - r = d + 1 := by omega
      rw [e3]
      nlinarith
  have := key m le_rfl
  rw [wList]
  nlinarith

/-- The amplitude of the product state on qubit `j`. -/
noncomputable def gAmp (x j : ℕ) (b : Bool) : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
    (if b then Complex.exp (2 * Real.pi * I * (((x % 2 ^ (j + 1) : ℕ) : ℂ) / 2 ^ (j + 1))) else 1)

lemma listprod_range {α : Type*} [CommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).prod = ∏ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

/-- Running controlled phase gates multiplies by the product of their phases. -/
lemma run_cphases (j : ℕ) (θ : ℕ → ℝ) (L : List ℕ) (ψ : State) (z : ℕ → Bool) :
    run (L.map fun k => Gate.cphase j k (θ k)) ψ z =
      ψ z * (L.map fun k => if z j && z k then Complex.exp ((θ k : ℂ) * I) else 1).prod := by
  induction L generalizing ψ with
  | nil => simp [run]
  | cons k L ih =>
    simp only [List.map_cons, run_cons, ih, List.prod_cons, Gate.sem]
    split_ifs <;> ring

lemma run_phaseGates (j : ℕ) (ψ : State) (z : ℕ → Bool) :
    run (phaseGates j) ψ z =
      ψ z * ∏ k ∈ range j, (if z j && z k then
        Complex.exp (((2 * Real.pi / 2 ^ (j - k + 1) : ℝ) : ℂ) * I) else 1) := by
  rw [phaseGates, run_cphases, listprod_range]

/-- The key phase identity. -/
lemma phase_identity (w : ℕ → Bool) (j : ℕ) (b : Bool) :
    (if w j then (if b then (-1 : ℂ) else 1) else 1) *
      ∏ k ∈ range j, (if b && w k then
        Complex.exp (((2 * Real.pi / 2 ^ (j - k + 1) : ℝ) : ℂ) * I) else 1) =
    if b then Complex.exp (2 * Real.pi * I * (((num w 0 (j + 1) : ℕ) : ℂ) / 2 ^ (j + 1))) else 1 := by
  cases b
  · simp
  · simp only [Bool.true_and, ite_true]
    have h1 : ∀ k ∈ range j, (if w k then
        Complex.exp (((2 * Real.pi / 2 ^ (j - k + 1) : ℝ) : ℂ) * I) else 1) =
        Complex.exp (if w k then 2 * Real.pi * I * (2 ^ k / 2 ^ (j + 1)) else 0) := by
      intro k hk
      have hk' : k ≤ j := by simp at hk; omega
      split_ifs
      · congr 1
        have : (2 : ℂ) ^ (j + 1) = 2 ^ (j - k + 1) * 2 ^ k := by
          rw [← pow_add]; congr 1; omega
        push_cast
        rw [this]
        field_simp
      · simp
    rw [Finset.prod_congr rfl h1, ← Complex.exp_sum]
    have h2 : (if w j then (-1 : ℂ) else 1) = Complex.exp (if w j then 2 * Real.pi * I * (2 ^ j / 2 ^ (j + 1)) else 0) := by
      split_ifs
      · rw [pow_succ]
        have : (2 : ℂ) ^ j / (2 ^ j * 2) = 1 / 2 := by field_simp
        rw [this]
        have : 2 * (Real.pi : ℂ) * I * (1 / 2) = Real.pi * I := by ring
        rw [this, Complex.exp_pi_mul_I]
      · simp
    rw [h2, ← Complex.exp_add]
    congr 1
    have hn : ((num w 0 (j + 1) : ℕ) : ℂ) =
        (∑ x ∈ range j, if w x then (2 : ℂ) ^ x else 0) + (if w j then 2 ^ j else 0) := by
      simp only [num, Finset.sum_range_succ, zero_add]
      push_cast
      rfl
    have hs : ∑ x ∈ range j, (if w x then 2 * (Real.pi : ℂ) * I * (2 ^ x / 2 ^ (j + 1)) else 0) =
        2 * Real.pi * I * ((∑ x ∈ range j, if w x then (2 : ℂ) ^ x else 0) / 2 ^ (j + 1)) := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp [mul_div_assoc]
    rw [hs, hn]
    have : (if w j then 2 * (Real.pi : ℂ) * I * (2 ^ j / 2 ^ (j + 1)) else 0) =
        2 * Real.pi * I * ((if w j then (2 : ℂ) ^ j else 0) / 2 ^ (j + 1)) := by
      split_ifs <;> simp [mul_div_assoc]
    rw [this]; ring


/-- The state after the first `r` steps, started from the basis state `w`. -/
noncomputable def stg (w : ℕ → Bool) (m r : ℕ) : State := fun z =>
  if (∀ k, m ≤ k → z k = w k) ∧ (∀ k, k < m - r → z k = w k) then
    ∏ j ∈ Ico (m - r) m, gAmp (num w 0 m) j (z j) else 0

lemma num_mod (w : ℕ → Bool) (m j : ℕ) (hj : j + 1 ≤ m) :
    num w 0 m % 2 ^ (j + 1) = num w 0 (j + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = j + 1 + d := ⟨m - (j + 1), by omega⟩
  induction d with
  | zero => exact Nat.mod_eq_of_lt (num_lt _ _ _)
  | succ d ih =>
    rw [← add_assoc, num_succ]
    have h1 := ih (by omega)
    have h2 : (if w (0 + (j + 1 + d)) then 2 ^ (j + 1 + d) else 0) =
        2 ^ (j + 1) * (if w (0 + (j + 1 + d)) then 2 ^ d else 0) := by
      split_ifs
      · rw [pow_add]
      · simp
    rw [h2, Nat.add_mul_mod_self_left]; exact h1

lemma stg_zero (w : ℕ → Bool) (m : ℕ) : stg w m 0 = delta w := by
  funext z
  simp only [stg, delta, Nat.sub_zero, Finset.Ico_self, Finset.prod_empty]
  by_cases h : z = w
  · subst h; simp
  · have : ¬ ((∀ k, m ≤ k → z k = w k) ∧ (∀ k, k < m → z k = w k)) := by
      rintro ⟨h1, h2⟩; apply h; funext k
      by_cases hk : k < m
      · exact h2 k hk
      · exact h1 k (by omega)
    simp [h, this]


lemma stg_upd (w : ℕ → Bool) (m r j : ℕ) (hj : j + 1 = m - r) (hjm : j < m) (z : ℕ → Bool) (b : Bool) :
    stg w m r (Function.update z j b) =
      if ((∀ k, m ≤ k → z k = w k) ∧ b = w j ∧ ∀ k, k < j → z k = w k) then
        ∏ k ∈ Ico (j + 1) m, gAmp (num w 0 m) k (z k) else 0 := by
  unfold stg
  rw [← hj]
  have e1 : (∀ k, m ≤ k → Function.update z j b k = w k) ↔ ∀ k, m ≤ k → z k = w k := by
    refine forall_congr' fun k => forall_congr' fun hk => ?_
    rw [Function.update_of_ne (by omega)]
  have e2 : (∀ k, k < j + 1 → Function.update z j b k = w k) ↔ (b = w j ∧ ∀ k, k < j → z k = w k) := by
    constructor
    · intro h
      refine ⟨by simpa using h j (by omega), fun k hk => ?_⟩
      simpa [Function.update_of_ne (show k ≠ j by omega)] using h k (by omega)
    · rintro ⟨h1, h2⟩ k hk
      by_cases hkj : k = j
      · subst hkj; simpa using h1
      · rw [Function.update_of_ne hkj]; exact h2 k (by omega)
  have e3 : ∏ k ∈ Ico (j + 1) m, gAmp (num w 0 m) k (Function.update z j b k) =
      ∏ k ∈ Ico (j + 1) m, gAmp (num w 0 m) k (z k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (by simp at hk; omega)]
  rw [e3]
  simp only [e1, e2, and_assoc]

lemma stg_step (w : ℕ → Bool) (m r : ℕ) (hr : r < m) :
    run (stepList (m - r - 1)) (stg w m r) = stg w m (r + 1) := by
  obtain ⟨j, hj⟩ : ∃ j, j = m - r - 1 := ⟨_, rfl⟩
  rw [← hj]
  have hmr : j + 1 = m - r := by omega
  have hmr1 : m - (r + 1) = j := by omega
  have hjm : j < m := by omega
  rw [stepList, run_cons]
  funext z
  rw [run_phaseGates]
  simp only [Gate.sem]
  rw [stg_upd w m r j hmr hjm, stg_upd w m r j hmr hjm]
  unfold stg
  rw [hmr1]
  by_cases hAC : (∀ k, m ≤ k → z k = w k) ∧ ∀ k, k < j → z k = w k
  · obtain ⟨hA, hC⟩ := hAC
    have hcond : (∀ k, m ≤ k → z k = w k) ∧ ∀ k, k < j → z k = w k := ⟨hA, hC⟩
    rw [if_pos hcond]
    have hprod := Finset.prod_eq_prod_Ico_succ_bot hjm (fun k => gAmp (num w 0 m) k (z k))
    rw [hprod]
    have hph : ∏ k ∈ range j, (if z j && z k then
        Complex.exp (((2 * Real.pi / 2 ^ (j - k + 1) : ℝ) : ℂ) * I) else 1) =
        ∏ k ∈ range j, (if z j && w k then
        Complex.exp (((2 * Real.pi / 2 ^ (j - k + 1) : ℝ) : ℂ) * I) else 1) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [hC k (by simpa using hk)]
    rw [hph]
    have hid := phase_identity w j (z j)
    simp only [gAmp]
    rw [num_mod w m j (by omega)]
    rw [← hid]
    have e' : ∀ b : Bool, ((∀ k, m ≤ k → z k = w k) ∧ b = w j ∧ ∀ k, k < j → z k = w k) ↔ b = w j :=
      fun b => ⟨fun h => h.2.1, fun h => ⟨hA, h, hC⟩⟩
    simp only [e']
    cases hw : w j <;> cases hz : z j <;> simp [hw, hz] <;> ring
  · have e0 : ∀ b : Bool, ¬ ((∀ k, m ≤ k → z k = w k) ∧ b = w j ∧ ∀ k, k < j → z k = w k) :=
      fun b h => hAC ⟨h.1, h.2.2⟩
    simp only [e0, if_false]
    rw [if_neg hAC]
    simp

lemma wAux_run (w : ℕ → Bool) (m r : ℕ) (hr : r ≤ m) :
    run (wAux m r) (delta w) = stg w m r := by
  induction r with
  | zero => rw [wAux, stg_zero]; rfl
  | succ r ih =>
    rw [wAux, run_append, ih (by omega), stg_step w m r (by omega)]

/-- Closed form of the circuit `W` on a basis state. -/
theorem wList_delta (w : ℕ → Bool) (m : ℕ) (z : ℕ → Bool) :
    run (wList m) (delta w) z =
      if ∀ k, m ≤ k → z k = w k then ∏ j ∈ range m, gAmp (num w 0 m) j (z j) else 0 := by
  rw [wList, wAux_run w m m le_rfl]
  simp [stg]

end U10C3a
