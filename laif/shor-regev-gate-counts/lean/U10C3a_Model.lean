import Mathlib

/-!
# Gate-level model of quantum circuits on a register of qubits indexed by `ℕ`

A basis configuration is a function `ℕ → Bool`, a state is a function from configurations to `ℂ`.
Gates are NOT, CNOT, Toffoli, Hadamard and the two-qubit controlled phase gate; each counts as one gate.
Reversible gates also have a classical action on configurations.
-/

open Complex

namespace U10C3a

open Classical

/-- A state: an amplitude for every basis configuration. -/
abbrev State := (ℕ → Bool) → ℂ

/-- Gates: NOT, CNOT, Toffoli, Hadamard, two-qubit controlled phase `diag(1,1,1,e^{iθ})`. -/
inductive Gate
  | not (t : ℕ)
  | cnot (c t : ℕ)
  | toff (c₁ c₂ t : ℕ)
  | had (j : ℕ)
  | cphase (j k : ℕ) (θ : ℝ)

/-- The gates acting as permutations of basis configurations. -/
def Gate.IsClassical : Gate → Prop
  | .not _ => True
  | .cnot _ _ => True
  | .toff _ _ _ => True
  | .had _ => False
  | .cphase _ _ _ => False

/-- Classical action of a reversible gate (a degenerate gate with a repeated qubit acts as identity). -/
noncomputable def Gate.cls : Gate → (ℕ → Bool) → (ℕ → Bool)
  | .not t, z => Function.update z t (!z t)
  | .cnot c t, z => if c = t then z else Function.update z t (xor (z t) (z c))
  | .toff c₁ c₂ t, z =>
      if c₁ = t ∨ c₂ = t then z else Function.update z t (xor (z t) (z c₁ && z c₂))
  | .had _, z => z
  | .cphase _ _ _, z => z

/-- Action of a gate on a state. -/
noncomputable def Gate.sem : Gate → State → State
  | .not t, ψ => fun z => ψ (Function.update z t (!z t))
  | .cnot c t, ψ => fun z => ψ (Gate.cls (.cnot c t) z)
  | .toff c₁ c₂ t, ψ => fun z => ψ (Gate.cls (.toff c₁ c₂ t) z)
  | .had j, ψ => fun z =>
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ (Function.update z j false) +
        (if z j then -1 else 1) * ψ (Function.update z j true))
  | .cphase j k θ, ψ => fun z =>
      if z j && z k then Complex.exp ((θ : ℂ) * I) * ψ z else ψ z

/-- Run a circuit (first gate first). -/
noncomputable def run (l : List Gate) (ψ : State) : State :=
  l.foldl (fun ψ g => g.sem ψ) ψ

/-- Classical forward evaluation of a list of gates. -/
noncomputable def fwd (l : List Gate) (w : ℕ → Bool) : ℕ → Bool :=
  l.foldl (fun w g => g.cls w) w

/-- Classical backward evaluation. -/
noncomputable def bwd (l : List Gate) (z : ℕ → Bool) : ℕ → Bool :=
  l.foldr (fun g z => g.cls z) z

/-- The basis state of a configuration. -/
noncomputable def delta (w : ℕ → Bool) : State := fun z => if z = w then 1 else 0

lemma cls_cls (g : Gate) (z : ℕ → Bool) : g.cls (g.cls z) = z := by
  cases g with
  | not t => funext k; by_cases h : k = t <;> simp [Gate.cls, h]
  | cnot c t =>
    by_cases h : c = t
    · simp [Gate.cls, h]
    · funext k
      by_cases hk : k = t
      · subst hk; simp [Gate.cls, h]
      · simp [Gate.cls, h, hk]
  | toff c₁ c₂ t =>
    by_cases h : c₁ = t ∨ c₂ = t
    · simp [Gate.cls, h]
    · push_neg at h
      funext k
      by_cases hk : k = t
      · subst hk; simp [Gate.cls, h.1, h.2]
      · simp [Gate.cls, h.1, h.2, hk]
  | had j => rfl
  | cphase j k θ => rfl

lemma bwd_fwd (l : List Gate) (w : ℕ → Bool) : bwd l (fwd l w) = w := by
  induction l generalizing w with
  | nil => rfl
  | cons g l ih => simp only [fwd, bwd, List.foldl_cons, List.foldr_cons] at *; rw [ih, cls_cls]

lemma fwd_bwd (l : List Gate) (z : ℕ → Bool) : fwd l (bwd l z) = z := by
  induction l generalizing z with
  | nil => rfl
  | cons g l ih =>
    simp only [fwd, bwd, List.foldl_cons, List.foldr_cons] at *
    rw [cls_cls]; exact ih z

lemma run_classical {l : List Gate} (hl : ∀ g ∈ l, g.IsClassical) (ψ : State) (z : ℕ → Bool) :
    run l ψ z = ψ (bwd l z) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    have hg := hl g (by simp)
    have h1 := ih (fun g' hg' => hl g' (by simp [hg'])) (g.sem ψ)
    simp only [run, List.foldl_cons] at h1 ⊢
    rw [h1]; simp only [bwd, List.foldr_cons]
    clear h1 hl ih
    cases g <;> simp_all [Gate.IsClassical, Gate.sem, Gate.cls]

lemma run_append (l₁ l₂ : List Gate) (ψ : State) : run (l₁ ++ l₂) ψ = run l₂ (run l₁ ψ) := by
  simp [run, List.foldl_append]

lemma run_cons (g : Gate) (l : List Gate) (ψ : State) : run (g :: l) ψ = run l (g.sem ψ) := rfl

/-! ### Linearity -/

lemma sem_sum (g : Gate) {ι : Type*} (s : Finset ι) (f : ι → State) :
    g.sem (fun z => ∑ i ∈ s, f i z) = fun z => ∑ i ∈ s, g.sem (f i) z := by
  cases g <;> funext z <;> simp only [Gate.sem] <;> (try rfl)
  · simp [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  · rename_i j k θ
    by_cases hc : (z j && z k) = true <;> simp [hc, Finset.mul_sum]

lemma sem_smul (g : Gate) (c : ℂ) (ψ : State) :
    g.sem (fun z => c * ψ z) = fun z => c * g.sem ψ z := by
  cases g <;> funext z <;> simp only [Gate.sem] <;> (try rfl)
  · ring
  · rename_i j k θ
    by_cases hc : (z j && z k) = true <;> simp [hc] <;> ring

lemma run_sum (l : List Gate) {ι : Type*} (s : Finset ι) (f : ι → State) :
    run l (fun z => ∑ i ∈ s, f i z) = fun z => ∑ i ∈ s, run l (f i) z := by
  induction l generalizing f with
  | nil => rfl
  | cons g l ih => rw [run_cons, sem_sum, ih]; rfl

lemma run_smul (l : List Gate) (c : ℂ) (ψ : State) :
    run l (fun z => c * ψ z) = fun z => c * run l ψ z := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih => rw [run_cons, sem_smul, ih]; rfl

/-! ### Numbers stored in blocks of qubits (least significant bit first) -/

/-- The number stored in qubits `off, …, off+len-1`. -/
def num (z : ℕ → Bool) (off len : ℕ) : ℕ :=
  ∑ k ∈ Finset.range len, if z (off + k) then 2 ^ k else 0

/-- Replace the block `off, …, off+len-1` by the binary digits of `v`. -/
def setNum (z : ℕ → Bool) (off len v : ℕ) : ℕ → Bool :=
  fun k => if off ≤ k ∧ k < off + len then v.testBit (k - off) else z k

lemma num_succ (z : ℕ → Bool) (off len : ℕ) :
    num z off (len + 1) = num z off len + if z (off + len) then 2 ^ len else 0 := by
  simp [num, Finset.sum_range_succ]

lemma num_succ' (z : ℕ → Bool) (off len : ℕ) :
    num z off (len + 1) = (if z off then 1 else 0) + 2 * num z (off + 1) len := by
  simp only [num, Finset.sum_range_succ' _ len, Finset.mul_sum]
  rw [add_comm]; congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show off + (k + 1) = off + 1 + k by ring]; split_ifs <;> simp [pow_succ]; ring

lemma num_lt (z : ℕ → Bool) (off len : ℕ) : num z off len < 2 ^ len := by
  induction len with
  | zero => simp [num]
  | succ len ih => rw [num_succ]; split_ifs <;> rw [pow_succ] <;> omega

lemma num_congr {z z' : ℕ → Bool} {off len : ℕ} (h : ∀ k, off ≤ k → k < off + len → z k = z' k) :
    num z off len = num z' off len := by
  unfold num
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h (off + k) (by omega) (by simp at hk; omega)]

lemma testBit_num (z : ℕ → Bool) (off len k : ℕ) (hk : k < len) :
    (num z off len).testBit k = z (off + k) := by
  induction len generalizing off k with
  | zero => omega
  | succ len ih =>
    rw [num_succ']
    cases k with
    | zero =>
      cases h : z off <;> simp [h, Nat.testBit_zero]
    | succ k =>
      have := ih (off + 1) k (by omega)
      rw [show off + (k + 1) = off + 1 + k by ring, ← this]
      rw [Nat.testBit_succ]
      have : ((if z off then 1 else 0) + 2 * num z (off + 1) len) / 2 = num z (off + 1) len := by
        split_ifs <;> omega
      rw [this]

lemma num_setNum (z : ℕ → Bool) (off len v : ℕ) : num (setNum z off len v) off len = v % 2 ^ len := by
  induction len generalizing off v with
  | zero => simp [num, Nat.mod_one]
  | succ len ih =>
    rw [num_succ']
    have h1 : num (setNum z off (len + 1) v) (off + 1) len
        = num (setNum z (off + 1) len (v / 2)) (off + 1) len := by
      refine num_congr fun k hk1 hk2 => ?_
      simp only [setNum]
      rw [if_pos (And.intro (by omega) (by omega)), if_pos (And.intro (by omega) (by omega))]
      rw [show k - off = (k - (off + 1)) + 1 by omega, Nat.testBit_succ, Nat.testBit_div_two]
    have h0 : setNum z off (len + 1) v off = v.testBit 0 := by simp [setNum]
    rw [h1, ih, h0, pow_succ, mul_comm (2 ^ len) 2, Nat.mod_mul]
    cases hb : v.testBit 0 <;> simp [Nat.testBit_zero] at hb <;> simp [hb] <;> omega

end U10C3a
