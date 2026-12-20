import Mathlib
import U04W1_Product

/-!
# Main statements and non-vacuity

The AND circuit is converted by one Toffoli gate, one copy gate and the Toffoli gate undone;
a reversible circuit cannot erase a bit.
-/

namespace U04W1

open U04T1

/-- One Toffoli, one copy CNOT, the Toffoli again, on the wires input 0, input 1, output, ancilla. -/
def andRev : RCirc (2 + 1 + 1) :=
  [RGate.toff 0 1 3 (by decide) (by decide) (by decide),
   RGate.cnot 3 2 (by decide),
   RGate.toff 0 1 3 (by decide) (by decide) (by decide)]

/-- Non-vacuity of the conversion: the AND circuit has a three-gate reversible circuit with the
clean semantics, checked on all inputs. -/
theorem and_reversible : andRev.size = 3 ∧ ∀ (x : Fin 2 → Bool) (y : Fin 1 → Bool),
    andRev.run (Fin.append (Fin.append x y) (fun _ => false)) =
      Fin.append (Fin.append x (fun j => xor (y j) ((Circ.gate2 (· && ·)).eval x j)))
        (fun _ => false) := by
  refine ⟨rfl, ?_⟩
  decide

/-- The AND circuit has one wire, so the conversion bound applies with `W = 1`. -/
theorem and_wires : (Circ.gate2 (· && ·)).wires = 1 := rfl

/-- Non-vacuity of the existence statement: `bennett` applied to the AND circuit. -/
theorem bennett_and : ∃ (a : ℕ) (R : RCirc (2 + 1 + a)), a ≤ 1 ∧ R.size ≤ 12 ∧
    ∀ (x : Fin 2 → Bool) (y : Fin 1 → Bool),
      R.run (Fin.append (Fin.append x y) (fun _ => false)) =
        Fin.append (Fin.append x (fun j => xor (y j) ((Circ.gate2 (· && ·)).eval x j)))
          (fun _ => false) := bennett (Circ.gate2 (· && ·))

/-- A concrete reversible circuit and the permutation it induces: a NOT gate on one wire. -/
theorem toPerm_not : (RCirc.toPerm ([RGate.x 0] : RCirc 1)) (fun _ => false) = fun _ => true := by
  decide

/-- Failing case: without an output register and clean ancillas no reversible circuit erases a bit. -/
theorem no_erasure : ¬ ∃ R : RCirc 1, ∀ x, R.run x = fun _ => false := not_realizes_const

end U04W1
