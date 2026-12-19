import Mathlib
import CycA
import U12A1_Defs

/-!
# Named hypotheses from the theory of canonical filtrations

Each fragment is a statement about every Euclidean lattice, in the vocabulary of `U12A1_Defs`;
they enter the main theorems only as explicit hypotheses.
-/

open CycA U12A1

namespace U12Y2

/-- Uniqueness in the canonical filtration theorem: "Every Euclidean lattice `X` has exactly one
chain `0 = X0 ⊊ X1 ⊊ ⋯ ⊊ Xs = X` of primitive sublattices whose successive quotients `Xi/Xi-1` are
semistable, with `nd(X1/X0) < ⋯ < nd(Xs/Xs-1)`." Two canonical chains of a lattice agree. -/
def CanonUnique : Prop :=
  ∀ (L : EucLat) (C C' : Chain L), IsCanonChain L C → IsCanonChain L C' →
    C.s = C'.s ∧ ∀ i, i ≤ C.s → C.X i = C'.X i

/-- Corollary 11.2(a): "`X^{≤λ}` contains all `x ∈ X` with `‖x‖ ≤ λ` and all semistable
sublattices `Y` with `nd(Y) ≤ λ`", here for `X^{≤λ}` read off the canonical chain; first the
vectors. -/
def Cor112a : Prop :=
  ∀ (L : EucLat) (C : Chain L), IsCanonChain L C → ∀ lam : ℝ, 0 < lam →
    ∀ x : L.Λ, ((L.B x x : ℚ) : ℝ) ≤ lam ^ 2 → x ∈ Xle L C lam

/-- Corollary 11.2(a), the semistable nonzero sublattices `Y` with `nd(Y) ≤ λ`. -/
def Cor112aSemi : Prop :=
  ∀ (L : EucLat) (C : Chain L), IsCanonChain L C → ∀ lam : ℝ, 0 < lam →
    ∀ Y : Submodule ℤ L.Λ, Y ≠ ⊥ → SemistableQ L ⊥ Y → nd L Y ≤ lam → Y ≤ Xle L C lam

/-- Lemma 10.5, (Index): "`deg X = deg M − (1/N) ln [M : X]` for every sublattice `X` of finite
index in `M`", that is `nd(W') ≤ nd(W)` for sublattices `W ≤ W'` of the same rank. -/
def L105Idx : Prop :=
  ∀ (L : EucLat) (W W' : Submodule ℤ L.Λ), W ≤ W' → rkL L W = rkL L W' → nd L W' ≤ nd L W

end U12Y2
