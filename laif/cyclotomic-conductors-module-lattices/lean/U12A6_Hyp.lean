import Mathlib
import CycA
import U12A1_Defs

/-!
# Named hypotheses for the one-query decoder over `ℤ[ζ_c]`

Fragments of the classical statements of [1] about canonical filtrations and sublattice
determinants, stated pointwise in the Euclidean lattice `CycA.EucLat` and globally by universal
quantification. Each fragment is an explicit proposition parameter of the theorems that use it.

* `Cor112a`, `Cor112b`, `Cor112c`, `Cor112p`: the properties of `X^{≤λ}` from
  [1, Corollary 11.2 (a), (b), (c)] and [1, Lemma 11.5 (a)] via [1, Theorem 10.1].
* `L105Img`, `L105Add`, `L105Idx`: [1, Lemma 10.5] (Images, Additivity, Index) for `O = ℤ`.
* `CanonExists`, `CanonUnique`: existence and uniqueness of the canonical filtration
  [1, Theorem 10.1], used only to construct an oracle in the non-vacuity instance.
-/

open CycA U12A1

namespace U12A6

/-- Pointwise form of [1, Corollary 11.2 (a)] for vectors: `X^{≤λ}` contains every `x ∈ X` with
`‖x‖ ≤ λ`. -/
def Cor112aAt (L : EucLat) (C : Chain L) (lam : ℝ) : Prop :=
  ∀ x : L.Λ, ((L.B x x : ℚ) : ℝ) ≤ lam ^ 2 → x ∈ Xle L C lam

/-- [1, Corollary 11.2 (a)]. Source: "Let X be a Euclidean lattice and λ > 0. (a) X^{≤λ} contains
all x ∈ X with ‖x‖ ≤ λ and all semistable sublattices Y with nd(Y) ≤ λ."
Formalized here for vectors `x ∈ X` with squared norm `B(x, x) ≤ λ^2`, where `X^{≤λ}` is `Xle`
read off the canonical chain `C` of `L` ([1, Corollary 11.4 (a)]). -/
def Cor112a : Prop :=
  ∀ (L : EucLat) (C : Chain L), IsCanonChain L C → ∀ lam : ℝ, 0 < lam → Cor112aAt L C lam

/-- Pointwise form of [1, Corollary 11.2 (b)]: `det(X^{≤λ})^2 ≤ λ^(2 rk X^{≤λ})`. -/
def Cor112bAt (L : EucLat) (C : Chain L) (lam : ℝ) : Prop :=
  detSq L (Xle L C lam) ≤ lam ^ (2 * rkL L (Xle L C lam))

/-- [1, Corollary 11.2 (b)]. Source: "Let X be a Euclidean lattice and λ > 0. (b) det X^{≤λ} ≤
λ^{rk X^{≤λ}}."
Formalized in squared covolume form `detSq L (Xle L C lam) ≤ lam ^ (2 * rkL L (Xle L C lam))`. -/
def Cor112b : Prop :=
  ∀ (L : EucLat) (C : Chain L), IsCanonChain L C → ∀ lam : ℝ, 0 < lam → Cor112bAt L C lam

/-- Pointwise form of [1, Corollary 11.2 (c)]: every isometry of `L` onto itself maps `X^{≤λ}`
onto itself. -/
def Cor112cAt (L : EucLat) (C : Chain L) (lam : ℝ) : Prop :=
  ∀ g : L.Λ ≃ₗ[ℤ] L.Λ, (∀ x y, L.B (g x) (g y) = L.B x y) →
    (Xle L C lam).map (g : L.Λ →ₗ[ℤ] L.Λ) = Xle L C lam

/-- [1, Corollary 11.2 (c)]. Source: "Let X be a Euclidean lattice and λ > 0. (c) X^{≤λ} ⊆ X^{≤λ'}
for λ ≤ λ', and every isometry of X onto itself maps X^{≤λ} onto itself."
Formalized for the isometry invariance of `Xle L C lam`. -/
def Cor112c : Prop :=
  ∀ (L : EucLat) (C : Chain L), IsCanonChain L C → ∀ lam : ℝ, 0 < lam → Cor112cAt L C lam

/-- Pointwise form of primitivity of `X^{≤λ}` ([1, Definition 11.1, Theorem 10.1, Lemma 11.5 (a)]). -/
def Cor112pAt (L : EucLat) (C : Chain L) (lam : ℝ) : Prop :=
  IsPrim (Xle L C lam)

/-- [1, Definition 11.1] and [1, Lemma 11.5 (a)] via [1, Theorem 10.1]. Source (Definition 11.1):
"Let X^{≤λ} = X^{≥ -ln λ}; this is the only primitive sublattice W of X with ηdet(W) ≤ λ and
ndmin(X/W) > λ." Source (Theorem 10.1): "Every Euclidean lattice X has exactly one chain
0 = X_0 ⊊ X_1 ⊊ ... ⊊ X_s = X of primitive sublattices whose successive quotients X_i/X_{i-1}
are semistable, with nd(X_1/X_0) < ... < nd(X_s/X_{s-1})."
Formalized: `Xle L C lam` is primitive. -/
def Cor112p : Prop :=
  ∀ (L : EucLat) (C : Chain L), IsCanonChain L C → ∀ lam : ℝ, 0 < lam → Cor112pAt L C lam

/-- Pointwise form of [1, Lemma 10.5] (Images and Additivity) for `O = ℤ`: every contraction
`f : L → L'` satisfies `detSq L' (range f) ≤ detSq L ⊤ / detSq L (ker f)`. -/
def L105ImgAt (L L' : EucLat) : Prop :=
  ∀ (f : L.Λ →ₗ[ℤ] L'.Λ), (∀ x, L'.B (f x) (f x) ≤ L.B x x) →
    detSq L' (LinearMap.range f) ≤ detSq L ⊤ / detSq L (LinearMap.ker f)

/-- [1, Lemma 10.5 (Images)] combined with (Additivity) for `O = ℤ`.
Source: "(Additivity) deg M = deg W + deg(M/W) for every saturated submodule W of M.
(Images) Let f : M → M' be an O-linear map with kernel Z ≠ M. Then Z is a saturated submodule,
and the sublattice f(M) of M' satisfies μ(M/Z) ≤ μ(f(M)) + mean_v ln ‖f‖_v."
For `O = ℤ` and a contraction (`‖f x‖ ≤ ‖x‖`), `det(f(M))^2 ≤ det(M)^2 / det(ker f)^2`. -/
def L105Img : Prop := ∀ L L' : EucLat, L105ImgAt L L'

/-- Pointwise form of the kernel primitivity clause of [1, Lemma 10.5 (Images, Additivity)] for
`O = ℤ`: the kernel of every contraction `f : L → L'` is primitive. -/
def L105AddAt (L L' : EucLat) : Prop :=
  ∀ (f : L.Λ →ₗ[ℤ] L'.Λ), (∀ x, L'.B (f x) (f x) ≤ L.B x x) → IsPrim (LinearMap.ker f)

/-- [1, Lemma 10.5 (Additivity, Images)] for `O = ℤ`: the kernel of a contraction `f : M → M'` is
a primitive (saturated) submodule, so additivity of covolumes applies to `ker f`.
Source: "(Additivity) deg M = deg W + deg(M/W) for every saturated submodule W of M.
(Images) Let f : M → M' be an O-linear map with kernel Z ≠ M. Then Z is a saturated submodule." -/
def L105Add : Prop := ∀ L L' : EucLat, L105AddAt L L'

/-- Pointwise form of [1, Lemma 10.5 (Index)] for `O = ℤ`: a sublattice `W ≤ W'` of finite index
(same rank) satisfies `detSq L W' ≤ detSq L W`. -/
def L105IdxAt (L : EucLat) : Prop :=
  ∀ (W W' : Submodule ℤ L.Λ), W ≤ W' → rkL L W = rkL L W' → detSq L W' ≤ detSq L W

/-- [1, Lemma 10.5 (Index)] for `O = ℤ`.
Source: "(Index) deg X = deg M - N_1 ln [M : X] for every sublattice X of finite index in M."
For `O = ℤ`, `det(W') ≤ det(W)` for sublattices `W ≤ W'` of the same `ℤ`-rank. -/
def L105Idx : Prop := ∀ L : EucLat, L105IdxAt L

/-- Pointwise existence of a canonical filtration ([1, Theorem 10.1]). -/
def CanonExistsAt (L : EucLat) : Prop := ∃ C : Chain L, IsCanonChain L C

/-- [1, Theorem 10.1], existence. Source: "Every Euclidean lattice X has exactly one chain
0 = X_0 ⊊ X_1 ⊊ ... ⊊ X_s = X of primitive sublattices whose successive quotients X_i/X_{i-1}
are semistable, with nd(X_1/X_0) < ... < nd(X_s/X_{s-1})." -/
def CanonExists : Prop := ∀ L : EucLat, CanonExistsAt L

/-- Pointwise uniqueness of the canonical filtration ([1, Theorem 10.1]). -/
def CanonUniqueAt (L : EucLat) : Prop :=
  ∀ C C' : Chain L, IsCanonChain L C → IsCanonChain L C' →
    C.s = C'.s ∧ ∀ i ≤ C.s, C.X i = C'.X i

/-- [1, Theorem 10.1], uniqueness. Source: "Every Euclidean lattice X has exactly one chain
0 = X_0 ⊊ X_1 ⊊ ... ⊊ X_s = X of primitive sublattices whose successive quotients X_i/X_{i-1}
are semistable, with nd(X_1/X_0) < ... < nd(X_s/X_{s-1})." -/
def CanonUnique : Prop := ∀ L : EucLat, CanonUniqueAt L

end U12A6
