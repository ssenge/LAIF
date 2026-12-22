import Mathlib

/-!
# Gate-level model of quantum query algorithms

A circuit on `n` qubits is a list of instructions: the gates X, H, T, CNOT, Toffoli, (controlled) Y-rotations by a classically given angle, and an oracle
instruction that xors the value of a bit-string function into an output register. States are
amplitude vectors `Bits n → ℂ`; a run starts in the all-zero basis state and ends with a measurement of
a register in the computational basis. Size is the length of the list and the number of queries is the
number of oracle instructions. A reversible classical subroutine is a circuit whose action on basis
states with clean ancillas is a given function (`Computes`).
-/

namespace U08W1
open scoped Classical

/-- Basis states of `n` qubits. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- Instructions on `n` qubits with an oracle from `m` bits to `l` bits. -/
inductive Instr (n m l : ℕ)
  | x (i : Fin n)
  | h (i : Fin n)
  | t (i : Fin n)
  | cnot (i j : Fin n)
  | ccx (i j k : Fin n)
  | ry (i : Fin n) (θ : ℝ)
  | cry (c i : Fin n) (θ : ℝ)
  | query (inp : Fin m → Fin n) (out : Fin l → Fin n)

abbrev Circ (n m l : ℕ) := List (Instr n m l)

/-- Exclusive or of a value into a register. -/
noncomputable def xorInto {n l : ℕ} (out : Fin l → Fin n) (v : Bits l) (b : Bits n) : Bits n :=
  fun q => xor (b q) (decide (∃ j, out j = q ∧ v j = true))

variable {n m l : ℕ}

/-- Action of one instruction on an amplitude vector (the oracle is the bit function `O`). -/
noncomputable def Instr.apply (O : Bits m → Bits l) : Instr n m l → (Bits n → ℂ) → (Bits n → ℂ)
  | .x i, ψ => fun b => ψ (Function.update b i (!b i))
  | .h i, ψ => fun b => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (ψ (Function.update b i false) + (if b i then -1 else 1) * ψ (Function.update b i true))
  | .t i, ψ => fun b => (if b i then Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) else 1) * ψ b
  | .cnot i j, ψ => fun b => ψ (Function.update b j (xor (b j) (b i)))
  | .ccx i j k, ψ => fun b => ψ (Function.update b k (xor (b k) (b i && b j)))
  | .ry i θ, ψ => fun b =>
      if b i then (-(Real.sin θ : ℝ) : ℂ) * ψ (Function.update b i false) + (Real.cos θ : ℂ) * ψ (Function.update b i true)
      else (Real.cos θ : ℂ) * ψ (Function.update b i false) + (Real.sin θ : ℂ) * ψ (Function.update b i true)
  | .cry c i θ, ψ => fun b =>
      if b c then
        (if b i then (-(Real.sin θ : ℝ) : ℂ) * ψ (Function.update b i false) + (Real.cos θ : ℂ) * ψ (Function.update b i true)
        else (Real.cos θ : ℂ) * ψ (Function.update b i false) + (Real.sin θ : ℂ) * ψ (Function.update b i true))
      else ψ b
  | .query inp out, ψ => fun b => ψ (xorInto out (O (fun a => b (inp a))) b)

/-- Wellformedness: registers of an oracle instruction are injective and disjoint. -/
def Instr.WF : Instr n m l → Prop
  | .cnot i j => i ≠ j
  | .ccx i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k
  | .cry c i _ => c ≠ i
  | .query inp out => Function.Injective inp ∧ Function.Injective out ∧ ∀ a j, inp a ≠ out j
  | _ => True

/-- Run of a circuit on an amplitude vector. -/
noncomputable def run (O : Bits m → Bits l) (C : Circ n m l) (ψ : Bits n → ℂ) : Bits n → ℂ :=
  C.foldl (fun s i => i.apply O s) ψ

/-- The basis state `b`. -/
def basis (b : Bits n) : Bits n → ℂ := fun c => if c = b then 1 else 0

/-- Squared norm of an amplitude vector. -/
noncomputable def normSq (ψ : Bits n → ℂ) : ℝ := ∑ b, ‖ψ b‖ ^ 2

/-- Probability that measuring the register `out` after running `C` from the zero state gives `w`. -/
noncomputable def outProb {k : ℕ} (O : Bits m → Bits l) (C : Circ n m l) (out : Fin k → Fin n)
    (w : Bits k) : ℝ :=
  ∑ b : Bits n, if ∀ j, b (out j) = w j then ‖run O C (basis (fun _ => false)) b‖ ^ 2 else 0

/-- Number of oracle instructions. -/
def Instr.isQuery : Instr n m l → Bool
  | .query _ _ => true
  | _ => false

def queries (C : Circ n m l) : ℕ := C.countP Instr.isQuery

/-- Gate count excluding oracle instructions. -/
def gates (C : Circ n m l) : ℕ := C.length - queries C

/-- The empty oracle. -/
def noOracle : Bits 0 → Bits 0 := fun x => x

/-- Natural number with binary digits `x` (least significant digit first). -/
def natOfBits {w : ℕ} (x : Bits w) : ℕ := ∑ i, if x i then 2 ^ (i : ℕ) else 0

end U08W1
