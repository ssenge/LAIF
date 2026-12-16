import Mathlib
import CycA
import U12T1_Gram
import U12T1_Hn
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
/-! Outputs of the algorithms of Theorems A and B, as correctness predicates on the Euclidean lattice.

An output consists of a filtration, a vector for SVP, a family of vectors for SIVP and, for every
rational target `x / N` with `x` in the lattice and `N ≥ 1`, a lattice vector for CVP.
Correctness depends on the Euclidean lattice `(Λ, B)` only, not on the isometry `ζ`.
-/
open CycA

namespace U12T1

/-- The output of an algorithm on a Euclidean lattice. -/
structure Out (L : EucLat) where
  F : ℕ → Submodule ℤ L.Λ
  svp : L.Λ
  sivp : Fin (Module.finrank ℤ L.Λ) → L.Λ
  cvp : L.Λ → ℕ → L.Λ

/-- Squared length as a real number. -/
noncomputable def nrm (L : EucLat) (x : L.Λ) : ℝ := ((L.B x x : ℚ) : ℝ)

/-- The vector `x` solves SVP within the factor `γ`. -/
def SvpOk (L : EucLat) (γ : ℝ) (x : L.Λ) : Prop :=
  (Nontrivial L.Λ → x ≠ 0) ∧ ∀ v : L.Λ, v ≠ 0 → nrm L x ≤ γ ^ 2 * nrm L v

/-- The family `u` solves SIVP within the factor `γ`: it is linearly independent and the longest
vector of `u` is at most `γ` times the longest vector of any linearly independent family of the same
size (each `u i` is at most `γ` times some vector of `w`, equivalently times the longest one). -/
def SivpOk (L : EucLat) (γ : ℝ) (u : Fin (Module.finrank ℤ L.Λ) → L.Λ) : Prop :=
  LinearIndependent ℤ u ∧
    ∀ w : Fin (Module.finrank ℤ L.Λ) → L.Λ, LinearIndependent ℤ w →
      ∀ i, ∃ j, nrm L (u i) ≤ γ ^ 2 * nrm L (w j)

/-- The map `c` solves CVP within the factor `γ` for all rational targets `x / N`. -/
def CvpOk (L : EucLat) (γ : ℝ) (c : L.Λ → ℕ → L.Λ) : Prop :=
  ∀ (x : L.Λ) (N : ℕ), 0 < N → ∀ y : L.Λ,
    nrm L ((N : ℤ) • c x N - x) ≤ γ ^ 2 * nrm L ((N : ℤ) • y - x)

/-- The output `o` is correct on `L` with approximation factor `γ`: `o.F` is the canonical
filtration and SVP, SIVP and CVP are solved within `γ`. -/
def Correct (L : EucLat) (γ : ℝ) (o : Out L) : Prop :=
  IsHN L o.F ∧ SvpOk L γ o.svp ∧ SivpOk L γ o.sivp ∧ CvpOk L γ o.cvp

/-- A solver: for every Euclidean lattice, conductor `2^a` and rank `k'`, and every module lattice
structure on it, an output and a number of steps. -/
def Solver : Type 1 :=
  (L : EucLat) → (a k' : ℕ) → ModLat L (2 ^ a) k' → Out L × ℕ

/-- [1, Theorems A and B] for the lattice `L`, at the ring degree `n' = 2^(a-1)` and rank `k'` with
`a ≥ 2`: the solver `S` returns the canonical filtration, solves SVP, SIVP, CVP within `γ n' k'` and
uses at most `T n' k'` steps, on every module lattice structure of conductor `2^a` on `L`. -/
def ThmAB (γ : ℕ → ℕ → ℝ) (T : ℕ → ℕ → ℕ) (S : Solver) (L : EucLat) : Prop :=
  ∀ (a k' : ℕ), 2 ≤ a → ∀ M : ModLat L (2 ^ a) k',
    Correct L (γ (2 ^ (a - 1)) k') (S L a k' M).1 ∧ (S L a k' M).2 ≤ T (2 ^ (a - 1)) k'

/-- Uniqueness of the canonical filtration of a Euclidean lattice (slope filtration of
a lattice, with the degree minus the log covolume): two canonical filtrations of `L` agree.
This is the classical uniqueness of the slope filtration of a Euclidean lattice, [1, Section 9.2]. -/
def HNUnique (L : EucLat) : Prop :=
  ∀ F F' : ℕ → Submodule ℤ L.Λ, IsHN L F → IsHN L F' → F = F'

end U12T1
