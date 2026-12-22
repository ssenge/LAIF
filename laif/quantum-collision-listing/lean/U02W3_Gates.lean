import Mathlib

/-!
# Gate-level model of phase estimation: instructions, semantics, call accounting

A state of `i` counter qubits and a system register of finite type `σ` is a function on
`(Fin i → Bool) × σ`. Instructions: Hadamard, controlled phase, controlled power of a system
matrix, and swap. Counter basis states are identified with numbers below `2^i` in little-endian
bit order: qubit `t` carries weight `2^t`.
-/

namespace U02W3

open Complex

/-- State space: `i` counter qubits and a system register of type `σ`. -/
abbrev St (i : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] := (Fin i → Bool) × σ → ℂ

/-- Instructions on `i` counter qubits. -/
inductive Instr (i : ℕ) : Type
  | H (t : Fin i) : Instr i
  | CPhase (s t : Fin i) (φ : ℝ) : Instr i
  | CallPow (t : Fin i) : Instr i
  | Swap (s t : Fin i) : Instr i

variable {i : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The sign `(-1)^(a b)` of two bits. -/
def hsign (a b : Bool) : ℂ := if a && b then -1 else 1

/-- The real number `1 / sqrt 2` as a complex number. -/
noncomputable def rt : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

/-- Action of one instruction; `V` is the system matrix, `CallPow t` applies `V^(2^t)` on the
system when counter qubit `t` is one. -/
noncomputable def stepFn (V : Matrix σ σ ℂ) : Instr i → St i σ → St i σ
  | .H t, ψ => fun cs =>
      rt * ∑ b : Bool, hsign (cs.1 t) b * ψ (Function.update cs.1 t b, cs.2)
  | .CPhase s t φ, ψ => fun cs =>
      (if cs.1 s && cs.1 t then Complex.exp ((φ : ℂ) * Complex.I) else 1) * ψ cs
  | .CallPow t, ψ => fun cs =>
      if cs.1 t then ∑ s', (V ^ (2 ^ t.val)) cs.2 s' * ψ (cs.1, s') else ψ cs
  | .Swap s t, ψ => fun cs => ψ (cs.1 ∘ Equiv.swap s t, cs.2)

/-- Run an instruction list on a state. -/
noncomputable def run (V : Matrix σ σ ℂ) (l : List (Instr i)) (ψ : St i σ) : St i σ :=
  l.foldl (fun φ ins => stepFn V ins φ) ψ

/-- Number of calls to the system operator, weighted by the power: `CallPow t` costs `2^t`. -/
def callsI : Instr i → ℕ
  | .CallPow t => 2 ^ t.val
  | _ => 0

/-- Total number of calls of an instruction list. -/
def calls (l : List (Instr i)) : ℕ := (l.map callsI).sum

/-- Counter qubits `0..k-1` receive a Hadamard. -/
def hLayer (i : ℕ) : ℕ → List (Instr i)
  | 0 => []
  | k + 1 => hLayer i k ++ (if h : k < i then [Instr.H ⟨k, h⟩] else [])

/-- Counter qubit `t < k` controls the power `V^(2^t)`. -/
def powLayer (i : ℕ) : ℕ → List (Instr i)
  | 0 => []
  | k + 1 => powLayer i k ++ (if h : k < i then [Instr.CallPow ⟨k, h⟩] else [])

/-- Swaps `p <-> i-1-p` for `p < k`. -/
def swapLayer (i : ℕ) : ℕ → List (Instr i)
  | 0 => []
  | k + 1 => swapLayer i k ++
      (if h : k < i then [Instr.Swap ⟨k, h⟩ ⟨i - 1 - k, by omega⟩] else [])

/-- Controlled phases from qubit `u` to the qubits `u+1, ..., u+k`, with angle `-pi / 2^d` at
distance `d`. -/
noncomputable def phaseLayer (i : ℕ) (u : Fin i) : ℕ → List (Instr i)
  | 0 => []
  | k + 1 => phaseLayer i u k ++
      (if h : u.val + 1 + k < i then
        [Instr.CPhase u ⟨u.val + 1 + k, h⟩ (-Real.pi / 2 ^ (k + 1))] else [])

/-- One stage of the inverse quantum Fourier transform: Hadamard on `u`, then the controlled
phases to the later qubits. -/
noncomputable def stage (i : ℕ) (u : Fin i) : List (Instr i) :=
  Instr.H u :: phaseLayer i u i

/-- The stages for qubits `0, ..., k-1`. -/
noncomputable def stages (i : ℕ) : ℕ → List (Instr i)
  | 0 => []
  | k + 1 => stages i k ++ (if h : k < i then stage i ⟨k, h⟩ else [])

/-- The inverse quantum Fourier transform: reversal of the counter qubits by swaps, then the
stages. -/
noncomputable def invQft (i : ℕ) : List (Instr i) := swapLayer i (i / 2) ++ stages i i

/-- The phase estimation circuit: Hadamards, controlled powers, inverse quantum Fourier
transform. -/
noncomputable def qpe (i : ℕ) : List (Instr i) := hLayer i i ++ powLayer i i ++ invQft i

lemma run_nil (V : Matrix σ σ ℂ) (ψ : St i σ) : run V [] ψ = ψ := rfl

lemma run_append (V : Matrix σ σ ℂ) (l₁ l₂ : List (Instr i)) (ψ : St i σ) :
    run V (l₁ ++ l₂) ψ = run V l₂ (run V l₁ ψ) := by
  simp [run, List.foldl_append]

lemma run_cons (V : Matrix σ σ ℂ) (a : Instr i) (l : List (Instr i)) (ψ : St i σ) :
    run V (a :: l) ψ = run V l (stepFn V a ψ) := rfl

lemma run_single (V : Matrix σ σ ℂ) (a : Instr i) (ψ : St i σ) :
    run V [a] ψ = stepFn V a ψ := rfl

lemma stepFn_add (V : Matrix σ σ ℂ) (a : Instr i) (ψ φ : St i σ) :
    stepFn V a (ψ + φ) = stepFn V a ψ + stepFn V a φ := by
  cases a <;> funext cs <;> simp [stepFn, mul_add, Finset.sum_add_distrib]
  all_goals split_ifs <;> simp

lemma stepFn_smul (V : Matrix σ σ ℂ) (a : Instr i) (z : ℂ) (ψ : St i σ) :
    stepFn V a (z • ψ) = z • stepFn V a ψ := by
  cases a <;> funext cs <;> simp [stepFn, Fintype.sum_bool, Finset.mul_sum]
  · ring
  · ring
  · split_ifs <;> simp [Finset.mul_sum, mul_left_comm]

lemma stepFn_zero (V : Matrix σ σ ℂ) (a : Instr i) : stepFn V a (0 : St i σ) = 0 := by
  have := stepFn_smul V a 0 (0 : St i σ)
  simpa using this

lemma run_add (V : Matrix σ σ ℂ) (l : List (Instr i)) (ψ φ : St i σ) :
    run V l (ψ + φ) = run V l ψ + run V l φ := by
  induction l generalizing ψ φ with
  | nil => rfl
  | cons a l ih => rw [run_cons, run_cons, run_cons, stepFn_add, ih]

lemma run_smul (V : Matrix σ σ ℂ) (l : List (Instr i)) (z : ℂ) (ψ : St i σ) :
    run V l (z • ψ) = z • run V l ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons a l ih => rw [run_cons, run_cons, stepFn_smul, ih]

lemma run_zero (V : Matrix σ σ ℂ) (l : List (Instr i)) : run V l (0 : St i σ) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [run_cons, stepFn_zero, ih]

lemma run_sum {ι : Type*} (V : Matrix σ σ ℂ) (l : List (Instr i)) (s : Finset ι)
    (f : ι → St i σ) : run V l (∑ k ∈ s, f k) = ∑ k ∈ s, run V l (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using run_zero V l
  | insert a s ha ih => rw [Finset.sum_insert ha, run_add, ih, Finset.sum_insert ha]

/-! ### Counting -/

lemma length_hLayer (k : ℕ) : (hLayer i k).length ≤ k := by
  induction k with
  | zero => simp [hLayer]
  | succ k ih => unfold hLayer; split_ifs <;> simp <;> omega

lemma length_powLayer (k : ℕ) : (powLayer i k).length ≤ k := by
  induction k with
  | zero => simp [powLayer]
  | succ k ih => unfold powLayer; split_ifs <;> simp <;> omega

lemma length_swapLayer (k : ℕ) : (swapLayer i k).length ≤ k := by
  induction k with
  | zero => simp [swapLayer]
  | succ k ih => unfold swapLayer; split_ifs <;> simp <;> omega

lemma length_phaseLayer (u : Fin i) (k : ℕ) : (phaseLayer i u k).length ≤ k := by
  induction k with
  | zero => simp [phaseLayer]
  | succ k ih => unfold phaseLayer; split_ifs <;> simp <;> omega

lemma length_stages (k : ℕ) : (stages i k).length ≤ k * (i + 1) := by
  induction k with
  | zero => simp [stages]
  | succ k ih =>
    unfold stages
    split_ifs with h
    · have := length_phaseLayer (i := i) ⟨k, h⟩ i
      simp only [stage, List.length_append, List.length_cons]
      nlinarith
    · simp; nlinarith

/-- Gate count of the circuit: quadratic beside the linear number of counter qubits. -/
theorem length_qpe (i : ℕ) : (qpe i).length ≤ 3 * i ^ 2 + 2 * i := by
  have h1 := length_hLayer (i := i) i
  have h2 := length_powLayer (i := i) i
  have h3 := length_swapLayer (i := i) (i / 2)
  have h4 := length_stages (i := i) i
  simp only [qpe, invQft, List.length_append]
  have : i / 2 ≤ i := Nat.div_le_self _ _
  nlinarith [Nat.zero_le i, Nat.zero_le (i * i)]

lemma calls_append (l₁ l₂ : List (Instr i)) : calls (l₁ ++ l₂) = calls l₁ + calls l₂ := by
  simp [calls]

lemma calls_hLayer (k : ℕ) : calls (hLayer i k) = 0 := by
  induction k with
  | zero => simp [hLayer, calls]
  | succ k ih => unfold hLayer; split_ifs <;> simp only [calls_append, ih, List.append_nil] <;> simp [calls, callsI]

lemma calls_swapLayer (k : ℕ) : calls (swapLayer i k) = 0 := by
  induction k with
  | zero => simp [swapLayer, calls]
  | succ k ih => unfold swapLayer; split_ifs <;> simp only [calls_append, ih, List.append_nil] <;> simp [calls, callsI]

lemma calls_phaseLayer (u : Fin i) (k : ℕ) : calls (phaseLayer i u k) = 0 := by
  induction k with
  | zero => simp [phaseLayer, calls]
  | succ k ih => unfold phaseLayer; split_ifs <;> simp only [calls_append, ih, List.append_nil] <;> simp [calls, callsI]

lemma calls_stages (k : ℕ) : calls (stages i k) = 0 := by
  induction k with
  | zero => simp [stages, calls]
  | succ k ih =>
    unfold stages
    split_ifs with h
    · have hp := calls_phaseLayer (i := i) ⟨k, h⟩ i
      rw [calls_append, ih]
      simp only [stage, calls, List.map_cons, List.sum_cons, callsI] at hp ⊢
      simp [hp]
    · simp only [List.append_nil, calls_append]; exact ih

lemma calls_powLayer (k : ℕ) (hk : k ≤ i) : calls (powLayer i k) = 2 ^ k - 1 := by
  induction k with
  | zero => simp [powLayer, calls]
  | succ k ih =>
    have hk' : k < i := hk
    have := ih (by omega)
    unfold powLayer
    rw [dif_pos hk', calls_append, this]
    simp [calls, callsI]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega

/-- One phase estimation with `i` counter qubits costs `2^i - 1` calls to the system operator. -/
theorem calls_qpe (i : ℕ) : calls (qpe i) = 2 ^ i - 1 := by
  simp only [qpe, invQft, calls_append, calls_hLayer, calls_swapLayer, calls_stages,
    calls_powLayer i le_rfl]
  simp

/-! ### Counter basis states and numbers -/

/-- The counter bit string `c` as a number below `2^i`, little-endian (qubit `t` has weight
`2^t`). -/
def cEquiv (i : ℕ) : (Fin i → Bool) ≃ Fin (2 ^ i) :=
  (Equiv.arrowCongr (Equiv.refl (Fin i)) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- The number of a counter bit string. -/
def cval (c : Fin i → Bool) : ℕ := (cEquiv i c : ℕ)

/-- Bit `n` of a counter bit string as a real number, zero beyond the register. -/
def bn (c : Fin i → Bool) (n : ℕ) : ℝ :=
  if h : n < i then (if c ⟨n, h⟩ then 1 else 0) else 0

lemma cval_eq (c : Fin i → Bool) : (cval c : ℝ) = ∑ t ∈ Finset.range i, bn c t * 2 ^ t := by
  have h : cval c = ∑ t : Fin i, (finTwoEquiv.symm (c t)).val * 2 ^ t.val := by
    simp [cval, cEquiv, finFunctionFinEquiv_apply]
  rw [h]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun t => bn c t * 2 ^ t) i]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [bn, t.2]
  cases c t <;> first | rfl | (simp; done) | (simp; rfl)

end U02W3
