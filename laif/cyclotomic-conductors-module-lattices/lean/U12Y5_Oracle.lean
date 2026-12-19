import Mathlib
import U12A1_Defs
import U12Y5_Inst

/-!
# The filtration oracle

A filtration oracle for conductor `c` answers every module lattice instance with a chain and a
number of charged steps. The specification asks for the canonical filtration and a step bound
depending on the rank and the bit length.
-/

open CycA U12A1

namespace U12Y5

/-- A filtration oracle for conductor `c`: for each instance, a chain of its Euclidean lattice and the
number of steps charged. -/
def FiltOracle (c : ℕ) : Type := (x : FiltInst c) → Chain x.toEuc × ℕ

namespace FiltOracle

variable {c : ℕ}

/-- An algorithm with a filtration oracle is a deterministic classical algorithm that may ask queries:
a query is a module lattice X, and the answer is the canonical filtration of X; a query counts as one
step. Here: every answer on an instance of bit length at most `β` is the canonical filtration and is
charged at most `T r β` steps. -/
def Spec (O : FiltOracle c) (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ (x : FiltInst c) (β : ℕ), x.bits ≤ β → IsCanonChain x.toEuc (O x).1 ∧ (O x).2 ≤ T x.r β

/-- One step per query. -/
def Def910 (O : FiltOracle c) : Prop := O.Spec (fun _ _ => 1)

end FiltOracle
end U12Y5
