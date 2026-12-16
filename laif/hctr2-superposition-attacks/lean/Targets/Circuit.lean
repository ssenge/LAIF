import Mathlib
import SimonHCTR.Simon

/-!
# Gate-level model of Simon's circuit

A state of a register of `D` input qubits and `m` output qubits is a function
`Vec D × Vec m → ℂ` of the computational basis states. The gates are the Hadamard gate on an input
qubit, the controlled-not gate from an input qubit to an output qubit, and the oracle unitary
`|x, z⟩ ↦ |x, z + f x⟩`. A circuit is a list of gates, applied from the head of the list.
-/

namespace Targets.Circuit

open SimonHCTR.Simon

variable {D m : ℕ}

/-- A state of `D` input and `m` output qubits, as amplitudes of basis states. -/
abbrev St (D m : ℕ) := Vec D × Vec m → ℂ

/-- The Hadamard gate on input qubit `i`: `H |b⟩ = (|0⟩ + (-1)^b |1⟩) / √2`. -/
noncomputable def hadOp (i : Fin D) (ψ : St D m) : St D m := fun p =>
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (ψ (Function.update p.1 i 0, p.2) +
    (if p.1 i = 0 then 1 else -1) * ψ (Function.update p.1 i 1, p.2))

/-- The controlled-not gate with control input qubit `i` and target output qubit `j`. -/
def cnotOp (i : Fin D) (j : Fin m) (ψ : St D m) : St D m := fun p =>
  ψ (p.1, p.2 + Pi.single j (p.1 i))

/-- The oracle unitary `|x, z⟩ ↦ |x, z + f x⟩`. -/
def oracleOp (f : Vec D → Vec m) (ψ : St D m) : St D m := fun p => ψ (p.1, p.2 + f p.1)

/-- The gates. -/
inductive Gate (D m : ℕ)
  | had : Fin D → Gate D m
  | cnot : Fin D → Fin m → Gate D m
  | oracle : (Vec D → Vec m) → Gate D m

/-- The action of a gate on states. -/
noncomputable def Gate.apply : Gate D m → St D m → St D m
  | .had i => hadOp i
  | .cnot i j => cnotOp i j
  | .oracle f => oracleOp f

/-- A circuit is a list of gates. -/
abbrev Circ (D m : ℕ) := List (Gate D m)

/-- Running a circuit: the gates act in the order of the list. -/
noncomputable def run (c : Circ D m) (ψ : St D m) : St D m :=
  c.foldl (fun s g => g.apply s) ψ

/-- The number of oracle gates of a circuit. -/
def oracleCount (c : Circ D m) : ℕ :=
  (c.filter (fun g => match g with | .oracle _ => true | _ => false)).length

/-- One Hadamard gate on each input qubit. -/
def hadLayer (D m : ℕ) : Circ D m := (List.finRange D).map Gate.had

/-- One controlled-not gate from input qubit `i` to output qubit `i`, for all `i`. -/
def cnotLayer (D : ℕ) : Circ D D := (List.finRange D).map (fun i => Gate.cnot i i)

/-- Simon's circuit: Hadamard layer, one query to the oracle `f`, Hadamard layer. -/
def simonCircuit (f : Vec D → Vec m) : Circ D m :=
  hadLayer D m ++ [Gate.oracle f] ++ hadLayer D m

/-- The initial state `|0⟩|0⟩`. -/
noncomputable def ket0 : St D m := fun p => if p = (0, 0) then 1 else 0

/-- The probability of measuring `y` on the input register after running `c` from `ψ0`. -/
noncomputable def gateProb (ψ0 : St D m) (c : Circ D m) (y : Vec D) : ℝ :=
  ∑ z : Vec m, ‖run c ψ0 (y, z)‖ ^ 2

end Targets.Circuit
