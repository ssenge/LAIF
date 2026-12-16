import Mathlib
import CycB

/-!
# Cyclotomic row, Lemma 6 (the rank-one branch)

Setting. `F' ⊆ F` are fields with `r' = [F : F']`, `V` is an `F`-vector space (also an `F'`-vector
space, compatibly), `M` is an `O`-lattice of `F`-rank two in `V`, and `Res M` is the same additive group
viewed over `O'`. Degrees are real functions: `dO` on `O`-submodules and `dR` on additive subgroups
(degrees of `Res`). The rank over `O'` of a subgroup `Y` is `rk' Y = dim_{F'} (F'·Y)`.

Slope bounds are stated without suprema: `MuMaxLE d M Z c` says every subobject of `M/Z` has slope at
most `c`, and `MuMinGE d Y c` says every quotient of `Y` has slope at least `c`.

The canonical filtration of `Res M` is a strictly increasing chain of subgroups whose successive
quotients are semistable with strictly decreasing slopes.

Results of the cited paper [1] enter as named hypotheses: `Thm107` ([1, Theorem 10.7]),
`Lemma4c`, `Lemma4d` (the slope bounds of Lemma 4 of the proof, in the form used below),
`FirstTermIneq` (the slope inequality [1, Lemma 10.6] applied to the map `X1 ⊗ O → M`, with the
norm bound of Lemma 4(c)), and the chain property of the output of Approx ([1, Theorem 14.1(a)]).
-/

open Module

namespace U12L6

section Setup
variable {O F' F V : Type*} [CommRing O] [Field F'] [Field F] [Algebra F' F] [Algebra O F]
  [AddCommGroup V] [Module O V] [Module F V] [Module F' V] [IsScalarTower O F V]
  [IsScalarTower F' F V]

/-- Rank over `O'` of the additive subgroup `Y`: the dimension of its `F'`-span. -/
noncomputable def rk' (Y : AddSubgroup V) : ℕ := finrank F' (Submodule.span F' (Y : Set V))

/-- Every subobject of `M/Z` (a subgroup `T` with `Z ≤ T ≤ M` of larger rank) has slope at most `c`,
for the degree function `d`. -/
def MuMaxLE (d : AddSubgroup V → ℝ) (M Z : AddSubgroup V) (c : ℝ) : Prop :=
  ∀ T : AddSubgroup V, Z ≤ T → T ≤ M → rk' (F' := F') Z < rk' (F' := F') T →
    d T - d Z ≤ c * ((rk' (F' := F') T : ℝ) - rk' (F' := F') Z)

/-- Every quotient `Y/T` of `Y` of positive rank has slope at least `c`. -/
def MuMinGE (d : AddSubgroup V → ℝ) (Y : AddSubgroup V) (c : ℝ) : Prop :=
  ∀ T : AddSubgroup V, T ≤ Y → rk' (F' := F') T < rk' (F' := F') Y →
    c * ((rk' (F' := F') Y : ℝ) - rk' (F' := F') T) ≤ d Y - d T

variable (F') in
/-- A canonical filtration of `Res M`: a strictly increasing chain `X 0 = ⊥ < ... < X k = M` with
strictly increasing rank, strictly decreasing slopes `slope i` of `X (i+1) / X i`, and each quotient
semistable (all its subobjects have slope at most `slope i`). -/
structure CanFilt (d : AddSubgroup V → ℝ) (M : AddSubgroup V) where
  k : ℕ
  X : ℕ → AddSubgroup V
  X_zero : X 0 = ⊥
  X_top : X k = M
  strict : ∀ i, i < k → X i < X (i + 1)
  rank_strict : ∀ i, i < k → rk' (F' := F') (X i) < rk' (F' := F') (X (i + 1))
  slope : ℕ → ℝ
  slope_eq : ∀ i, i < k →
    slope i = (d (X (i + 1)) - d (X i)) / ((rk' (F' := F') (X (i + 1)) : ℝ) - rk' (F' := F') (X i))
  slope_dec : ∀ i, i + 1 < k → slope (i + 1) < slope i
  semistable : ∀ i, i < k → MuMaxLE (F' := F') d (X (i + 1)) (X i) (slope i)

/-- [1, Theorem 10.7] for the canonical filtration `CF` of `Res M`: a saturated `O`-submodule `ℓ` of `M`
whose minimal slope `a` exceeds the maximal slope `b` of the quotient is a term of `CF`. -/
def Thm107 (F : Type*) [Field F] [Algebra O F] [Module F V] [IsScalarTower O F V]
    (dR : AddSubgroup V → ℝ) (M : Submodule O V) (CF : CanFilt F' dR M.toAddSubgroup) : Prop :=
  ∀ ℓ : Submodule O V, ℓ ≤ M → CycB.Saturated F M ℓ → ∀ a b : ℝ, b < a →
    MuMinGE (F' := F') dR ℓ.toAddSubgroup a → MuMaxLE (F' := F') dR M.toAddSubgroup ℓ.toAddSubgroup b →
    ∃ i, i ≤ CF.k ∧ CF.X i = ℓ.toAddSubgroup

/-- Lemma 4(c) in the form used for the rank-one quotient `M/Z` of a saturated `Z ≤ M`:
`μmax(Res(M/Z)) ≤ deg(M/Z) + ½ ln r'`, with `deg(M/Z) = deg M - deg Z`. -/
def Lemma4c (dO : Submodule O V → ℝ) (dR : AddSubgroup V → ℝ) (r' : ℕ) : Prop :=
  ∀ M Z : Submodule O V, Z ≤ M → CycB.Saturated F M Z →
    finrank F (Submodule.span F (M : Set V)) = finrank F (Submodule.span F (Z : Set V)) + 1 →
    MuMaxLE (F' := F') dR M.toAddSubgroup Z.toAddSubgroup (dO M - dO Z + Real.log r' / 2)

/-- Lemma 4(d) for a rank-one lattice `L`: `μmin(Res L) ≥ deg L - ln n`. -/
def Lemma4d (dO : Submodule O V → ℝ) (dR : AddSubgroup V → ℝ) (n : ℕ) : Prop :=
  ∀ L : Submodule O V, CycB.IsLine F (L : Set V) →
    MuMinGE (F' := F') dR L.toAddSubgroup (dO L - Real.log n)

/-- The slope inequality [1, Lemma 10.6] for the map `X1 ⊗ O → M`, `y ⊗ a ↦ a y`, whose norms are at
most `√r'` by Lemma 4(c), where `X1` is the first term of the canonical filtration and `μ1 = μ(X1)`,
`ρ = ½ ln r'`: if `μ1 > ρ` then `M` has a saturated line of positive degree, a saturated line not
containing `X1` has `μ1 - ρ ≤ -deg`, and one containing `X1` has `μ1 - ρ ≤ deg`. -/
def FirstTermIneq (F : Type*) [Field F] [Algebra O F] [Module F V] [IsScalarTower O F V]
    (dO : Submodule O V → ℝ) (M : Submodule O V) (X1 : AddSubgroup V) (μ1 ρ : ℝ) : Prop :=
  (ρ < μ1 → ∃ ℓ0 : Submodule O V, ℓ0 ≤ M ∧ CycB.Saturated F M ℓ0 ∧ CycB.IsLine F (ℓ0 : Set V) ∧
      0 < dO ℓ0) ∧
  (∀ ℓ : Submodule O V, ℓ ≤ M → CycB.Saturated F M ℓ → CycB.IsLine F (ℓ : Set V) →
      ¬ (X1 : Set V) ⊆ ℓ → μ1 - ρ ≤ -dO ℓ) ∧
  (∀ ℓ : Submodule O V, ℓ ≤ M → CycB.Saturated F M ℓ → CycB.IsLine F (ℓ : Set V) →
      (X1 : Set V) ⊆ ℓ → μ1 - ρ ≤ dO ℓ)

end Setup
end U12L6
