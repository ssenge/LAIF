import Mathlib
import CycB
open CycB

/-!
# Slope interface for Lemmas 5 and 6

A lattice system packages degrees, ranks, semistability and the existence of nonzero maps of bounded
mean logarithmic norm between lattices built from a rank-two lattice `M` over `O` inside an
`F`-vector space `V`. The two cited slope results of [1] (Lemma 10.6, Theorem 10.7) are the named
hypotheses `Slope106` and `Thm107`. Everything else used by Lemmas 5 and 6 is derived.
-/


section
variable {O V : Type*} (F : Type*) [CommRing O] [Field F] [Algebra O F] [AddCommGroup V]
  [Module O V] [Module F V] [IsScalarTower O F V]

/-- Lattices attached to a rank-two lattice `M`: submodules, quotients, the base change of a subgroup,
with degree, rank, semistability and the relation "there is a nonzero `O`-linear map `A → B` with
mean logarithmic norm at most `ν`". -/
structure LatSystem (O V : Type*) [CommRing O] [AddCommGroup V] [Module O V] where
  L : Type
  deg : L → ℝ
  rank : L → ℕ
  semistable : L → Prop
  sub : Submodule O V → L
  quot : Submodule O V → Submodule O V → L
  base : AddSubgroup V → L
  Mapped : L → L → ℝ → Prop

namespace LatSystem
variable {O V : Type*} [CommRing O] [AddCommGroup V] [Module O V] (S : LatSystem O V)

/-- slope `deg / rank`. -/
noncomputable def mu (A : S.L) : ℝ := S.deg A / (S.rank A : ℝ)

/-- maximal slope of a saturated nonzero submodule of `M`. -/
noncomputable def muMax (F : Type*) [Field F] [Algebra O F] [Module F V] [IsScalarTower O F V]
    (M : Submodule O V) : ℝ :=
  sSup {x | ∃ N : Submodule O V, N ≤ M ∧ CycB.Saturated F M N ∧ N ≠ ⊥ ∧ x = S.mu (S.sub N)}

end LatSystem

/-- [1, Lemma 10.6]: for a nonzero map `f : A → B` of mean log norm at most `ν` with `A` semistable,
`μmax(B) ≥ μ(A) - ν`, and `μ(B) ≥ μ(A) - ν` if `B` has rank one. -/
def Slope106 (S : LatSystem O V) (M : Submodule O V) : Prop :=
  (∀ (A : S.L) (ν : ℝ), S.Mapped A (S.sub M) ν → S.semistable A →
      S.mu A - ν ≤ S.muMax F M) ∧
  (∀ (A B : S.L) (ν : ℝ), S.Mapped A B ν → S.semistable A → S.rank B = 1 →
      S.mu A - ν ≤ S.mu B)

/-- Degree additivity in the exact sequence `0 → ℓ → M → M/ℓ → 0` ([1, Lemma 10.5]). -/
def DegAdd (S : LatSystem O V) : Prop :=
  ∀ M ℓ : Submodule O V, ℓ ≤ M → S.deg (S.quot M ℓ) = S.deg (S.sub M) - S.deg (S.sub ℓ)

end
