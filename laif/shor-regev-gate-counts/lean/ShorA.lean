import Mathlib
/-! Oblivious multitape machine model and tableau lemma.

Statements:
* `ObliviousMachine`, `ObliviousMachine.run`, `ObliviousMachine.compute`: k-tape machine whose head
  position function `pos : ℕ → Fin k → ℤ` does not depend on the input.
* `Circuit`, `Circuit.eval`, `Circuit.size`: fan-in 2 Boolean straight-line circuits.
* `ObliviousSimulation` (hypothesis, classic, Pippenger-Fischer 1979 / [8] of the README):
  an oblivious machine running T steps is computed by a circuit of size at most
  `C * (T + n + m + 1) * (|Q| + |Γ|)^d * (k+1)`.
* `oblivious_circuit_family_size` (main, parametrised by T(n)): from the hypothesis, a machine family
  with running time T(n) gives a circuit family of size `≤ C' * (T n + n + m n + 1)` for fixed
  state and alphabet sizes.
* `fanout_two_size` (copy-gate step: fan-out reduction at most doubles size, arithmetic part).
* `ObliviousSimulation_content`: instance of the conclusion for a concrete machine, and failure of the
  conclusion with constant `0`.
-/
namespace ShorA

/-- Multitape machine with input-independent head positions. The head position at time `t` of tape
`i` is `pos t i`; heads move by at most one cell per step. -/
structure ObliviousMachine (k : ℕ) (Q Γ : Type) where
  q0 : Q
  blank : Γ
  enc : Bool → Γ
  dec : Γ → Bool
  δ : Q → (Fin k → Γ) → Q × (Fin k → Γ)
  pos : ℕ → Fin k → ℤ
  pos_zero : ∀ i, pos 0 i = 0
  pos_step : ∀ t i, |pos (t + 1) i - pos t i| ≤ 1

variable {k : ℕ} {Q Γ : Type}

/-- Configuration: control state and the contents of every tape. -/
abbrev Cfg (k : ℕ) (Q Γ : Type) := Q × (Fin k → ℤ → Γ)

/-- One step at time `t`: read under the heads, apply `δ`, write back at the heads. -/
def ObliviousMachine.step (M : ObliviousMachine k Q Γ) (t : ℕ) (c : Cfg k Q Γ) : Cfg k Q Γ :=
  let r : Fin k → Γ := fun i => c.2 i (M.pos t i)
  let o := M.δ c.1 r
  (o.1, fun i z => if z = M.pos t i then o.2 i else c.2 i z)

/-- Initial configuration on input `x : Fin n → Bool`, written on tape `i0` from cell `0`. -/
def ObliviousMachine.init (M : ObliviousMachine k Q Γ) (i0 : Fin k) {n : ℕ} (x : Fin n → Bool) :
    Cfg k Q Γ :=
  (M.q0, fun i z =>
    if i = i0 then
      (if h : 0 ≤ z ∧ z < n then M.enc (x ⟨z.toNat, by omega⟩) else M.blank)
    else M.blank)

/-- Configuration after `T` steps. -/
def ObliviousMachine.run (M : ObliviousMachine k Q Γ) (T : ℕ) (c : Cfg k Q Γ) : Cfg k Q Γ :=
  (List.range T).foldl (fun c t => M.step t c) c

/-- Output: the first `m` cells of tape `i0` after `T` steps, decoded. -/
def ObliviousMachine.compute (M : ObliviousMachine k Q Γ) (i0 : Fin k) (T : ℕ) {n m : ℕ}
    (x : Fin n → Bool) : Fin m → Bool :=
  fun j => M.dec ((M.run T (M.init i0 x)).2 i0 j)

/-- A gate: a binary Boolean function applied to two earlier wires (inputs are wires `0..n-1`,
gate `g` is wire `n+g`; a missing wire reads as `false`). -/
structure Gate where
  f : Bool → Bool → Bool
  a : ℕ
  b : ℕ

/-- Fan-in 2 Boolean circuit with `n` inputs and `m` outputs. -/
structure Circuit (n m : ℕ) where
  gates : List Gate
  out : Fin m → ℕ

/-- Number of gates. -/
def Circuit.size {n m : ℕ} (C : Circuit n m) : ℕ := C.gates.length

/-- Wire values: inputs followed by gate values. -/
def Circuit.wires {n m : ℕ} (C : Circuit n m) (x : Fin n → Bool) : List Bool :=
  C.gates.foldl (fun w g => w ++ [g.f (w.getD g.a false) (w.getD g.b false)])
    (List.ofFn x)

/-- Output of the circuit. -/
def Circuit.eval {n m : ℕ} (C : Circuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.wires x).getD (C.out j) false

/-- HYPOTHESIS (classic). Pippenger and Fischer 1979 (relations among complexity measures; the
oblivious machine to circuit simulation, cited as [8] in the README, 'Proof of Theorem 1'): there are
constants `C, d` such that every `k`-tape oblivious machine running `T` steps on `n` input bits with
`m` output bits is computed by a fan-in 2 circuit of size at most
`C * (k+1) * (T + n + m + 1) * (|Q| + |Γ|)^d`. -/
def ObliviousSimulation : Prop :=
  ∃ C d : ℕ, ∀ (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] (M : ObliviousMachine k Q Γ)
    (i0 : Fin k) (T n m : ℕ), ∃ D : Circuit n m,
      (∀ x : Fin n → Bool, D.eval x = M.compute i0 T x) ∧
      D.size ≤ C * (k + 1) * (T + n + m + 1) * (Fintype.card Q + Fintype.card Γ) ^ d

/-- Size of the simulating circuit for a machine family with running time `T n`
(state and alphabet sizes fixed). -/
theorem oblivious_circuit_family_size (h : ObliviousSimulation) :
    ∃ A : ℕ, ∀ (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] (M : ObliviousMachine k Q Γ)
      (i0 : Fin k) (T n m : ℕ), ∃ D : Circuit n m,
      (∀ x : Fin n → Bool, D.eval x = M.compute i0 T x) ∧
      D.size ≤ A * (k + 1) * (Fintype.card Q + Fintype.card Γ + 1) ^ A * (T + n + m + 1) := by
  obtain ⟨C, d, hC⟩ := h
  refine ⟨C + d, fun k Q Γ _ _ M i0 T n m => ?_⟩
  obtain ⟨D, hD, hs⟩ := hC k Q Γ M i0 T n m
  refine ⟨D, hD, hs.trans ?_⟩
  set s := Fintype.card Q + Fintype.card Γ
  have h1 : s ^ d ≤ (s + 1) ^ (C + d) :=
    (Nat.pow_le_pow_left (Nat.le_succ s) d).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc C * (k + 1) * (T + n + m + 1) * s ^ d
      ≤ (C + d) * (k + 1) * (T + n + m + 1) * (s + 1) ^ (C + d) := by
        gcongr; omega
    _ = (C + d) * (k + 1) * (s + 1) ^ (C + d) * (T + n + m + 1) := by ring

/-- Running time as a function of the input length: `T(n) ≤ n * g n` gives size `≤ A' * n * g n`
once `m n ≤ n` and `1 ≤ n`, `1 ≤ g n`. -/
theorem size_from_running_time (A s n g T m : ℕ) (hT : T ≤ n * g) (hn : 1 ≤ n) (hg : 1 ≤ g)
    (hm : m ≤ n) : A * s * (T + n + m + 1) ≤ 4 * A * s * (n * g) := by
  have : T + n + m + 1 ≤ 4 * (n * g) := by nlinarith
  calc A * s * (T + n + m + 1) ≤ A * s * (4 * (n * g)) := Nat.mul_le_mul_left _ this
    _ = 4 * A * s * (n * g) := by ring

/-- Copy-gate step, arithmetic part: a circuit of size `s` plus at most `s` copy gates has size
at most `2 * s`. -/
theorem fanout_two_size (s copies : ℕ) (h : copies ≤ s) : s + copies ≤ 2 * s := by omega

/-- Content instance: a one-tape machine (state `Unit`, alphabet `Bool`, head fixed at cell 0)
that negates the cell under the head. -/
def negMachine : ObliviousMachine 1 Unit Bool where
  q0 := ()
  blank := false
  enc := id
  dec := id
  δ := fun q r => (q, fun i => !(r i))
  pos := fun _ _ => 0
  pos_zero := fun _ => rfl
  pos_step := fun _ _ => by simp

/-- One gate computes the negation of input 0, matching `negMachine` after one step with
`n = m = 1`. -/
def negCircuit : Circuit 1 1 := ⟨[⟨fun a _ => !a, 0, 0⟩], fun _ => 1⟩

theorem negCircuit_correct (x : Fin 1 → Bool) :
    negCircuit.eval x = negMachine.compute 0 1 x := by
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  simp [negCircuit, Circuit.eval, Circuit.wires, negMachine, ObliviousMachine.compute,
    ObliviousMachine.run, ObliviousMachine.step, ObliviousMachine.init, List.ofFn, Fin.foldr_succ, Fin.foldr_zero]

theorem ObliviousSimulation_content :
    negCircuit.size ≤ 1 * (1 + 1) * (1 + 1 + 1 + 1) * (1 + 2) ^ 1 ∧
    ¬ negCircuit.size ≤ 0 * (1 + 1) * (1 + 1 + 1 + 1) * (1 + 2) ^ 1 := by
  refine ⟨?_, ?_⟩ <;> simp [negCircuit, Circuit.size]

end ShorA

#print axioms ShorA.oblivious_circuit_family_size
#print axioms ShorA.size_from_running_time
#print axioms ShorA.fanout_two_size
#print axioms ShorA.negCircuit_correct
#print axioms ShorA.ObliviousSimulation_content
