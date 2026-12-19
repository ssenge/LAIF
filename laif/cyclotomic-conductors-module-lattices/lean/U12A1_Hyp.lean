import U12A1_Basic

/-!
# Named statements about Euclidean lattices

Five classical statements, each stated for every lattice of the model `CycA.EucLat`
(a Euclidean lattice with rational inner products).  They are definitions of propositions, not
assumptions of the theory: a theorem that needs one takes it as a hypothesis.  Every statement is a special case of the
source statement, which holds for all Euclidean lattices.

* `PoissonFacts`: Poisson summation for the Gaussian mass, the lower bound, monotonicity.
* `ReverseMinkowski`: the reverse Minkowski bound for lattices with large `ndmin`.
* `CanonSpec`: existence, uniqueness and invariance of the canonical filtration.
* `Cor112`: the properties of `X^{≤λ}`.
* `Lemma105`: the determinant inequality for contractions and for finite index sublattices.
-/

namespace U12A1

open CycA

/-- Statement of `PoissonFacts` for one lattice `L`. -/
def PoissonAt (L : EucLat) : Prop :=
  ∀ s : ℝ, 0 < s →
    rho L s Set.univ =
        ENNReal.ofReal (s ^ rkL L ⊤ / Real.sqrt (detSq L ⊤)) * rho (dualLat L) (1 / s) Set.univ ∧
    ENNReal.ofReal (s ^ rkL L ⊤ / Real.sqrt (detSq L ⊤)) ≤ rho L s Set.univ ∧
    ∀ s' : ℝ, s ≤ s' →
      rho L s Set.univ ≤ rho L s' Set.univ ∧
      ENNReal.ofReal ((s' ^ rkL L ⊤)⁻¹) * rho L s' Set.univ ≤
        ENNReal.ofReal ((s ^ rkL L ⊤)⁻¹) * rho L s Set.univ

/-- [1, Lemma A.2 (a), (c)].  Source: "Let s > 0, c ∈ L_R, and δ = ρ_{1/s}(L* \ 0).
(a) We have ρ_s(L + c) = s^m det(L)^{-1} ∑_{y ∈ L*} ρ_{1/s}(y) e^{2πi⟨y,c⟩}. (Poisson)
Moreover, (1-δ)/(1+δ) ρ_s(L) ≤ ρ_s(L + c) ≤ ρ_s(L), and ρ_s(L) ≥ s^m det(L)^{-1}.
(c) The function s ↦ ρ_s(L) is nondecreasing, and s ↦ s^{-m} ρ_s(L) is nonincreasing."
Formalized: the case `c = 0` of (Poisson), the lower bound of (a), and (c); here `m = rkL L ⊤`,
`det L = sqrt (detSq L ⊤)`, and `L*` is `dualLat L`, the lattice `Hom(Λ, ℤ)` with the inverse of the
Gram form.  The coset statements for `c ≠ 0` are not used. -/
def PoissonFacts : Prop := ∀ L : EucLat, PoissonAt L

/-- Statement of `ReverseMinkowski` for one lattice `L`. -/
def ReverseMinkowskiAt (L : EucLat) : Prop :=
  (⊥ : Submodule ℤ L.Λ) ≠ ⊤ → ∀ lam : ℝ, 0 < lam → lam ≤ ndmin L →
    rho L (lam / (10 * (Real.log (rkL L ⊤) + 2))) Set.univ ≤ ENNReal.ofReal (3 / 2)

/-- [1, Fact 12.3] (reverse Minkowski theorem).  Source: "Let X ≠ 0 be a Euclidean lattice, and
λ > 0. Then ndmin(X) ≥ λ ⟹ ρ_{λ/t}(X) ≤ 3/2 for t = 10 (ln rk X + 2)."  The constant is `3/2`.
Here `ndmin` is the minimum of the normalized determinants of the nonzero sublattices and
`ρ_s(X) = ∑_{x ∈ X} exp(-π ‖x‖² / s²)`. -/
def ReverseMinkowski : Prop := ∀ L : EucLat, ReverseMinkowskiAt L

/-- Statement of `CanonSpec` for one lattice `L`: the canonical chain exists, is unique, is
fixed termwise by every isometry, and its first quotient has the minimal normalized determinant. -/
def CanonSpecAt (L : EucLat) : Prop :=
  (∃ C : Chain L, IsCanonChain L C) ∧
  (∀ C C' : Chain L, IsCanonChain L C → IsCanonChain L C' →
      C.s = C'.s ∧ ∀ i ≤ C.s, C.X i = C'.X i) ∧
  (∀ C : Chain L, IsCanonChain L C → ∀ g : L.Λ ≃ₗ[ℤ] L.Λ, (∀ x y, L.B (g x) (g y) = L.B x y) →
      ∀ i ≤ C.s, (C.X i).map (g : L.Λ →ₗ[ℤ] L.Λ) = C.X i) ∧
  (∀ C : Chain L, IsCanonChain L C → 0 < C.s → ndmin L = ndQ L ⊥ (C.X 1))

/-- [1, Theorem 10.1] with [1, Definition 9.3] and (10.3).  Source: "Every Euclidean lattice X has
exactly one chain 0 = X_0 ⊊ X_1 ⊊ ... ⊊ X_s = X of primitive sublattices whose successive
quotients X_i / X_{i-1} are semistable, with nd(X_1/X_0) < ... < nd(X_s/X_{s-1}). Every isometry of
X onto itself maps each X_i to itself."  Definition 9.3: "The lattice X is semistable if
ndmin(X) = nd(X)"; "Among the sublattices W ≠ 0 with nd(W) = ndmin(X) there is one that contains
all the others; it is the destabilizing sublattice of X"; "The canonical filtration of X is the chain
0 = X_0 ⊊ X_1 ⊊ ... ⊊ X_s = X in which X_i/X_{i-1} is the destabilizing sublattice of X/X_{i-1}".
By (10.3), `ndmin(X) = nd(X_1/X_0)`.  Formalized for lattices with rational inner products, a
special case of the source.  The chain is `IsCanonChain`; for a lattice of rank `0` it is
`X_0 = 0 = X`, `s = 0`.  The quotient `X_i / X_{i-1}` of primitive sublattices has
`det = det X_i / det X_{i-1}`, which defines `ndQ`. -/
def CanonSpec : Prop := ∀ L : EucLat, CanonSpecAt L

/-- Statement of `Cor112` for one lattice `L`, canonical chain `C` and `lam > 0`. -/
def Cor112At (L : EucLat) (C : Chain L) (lam : ℝ) : Prop :=
  IsPrim (Xle L C lam) ∧
  (∀ x : L.Λ, ((L.B x x : ℚ) : ℝ) ≤ lam ^ 2 → x ∈ Xle L C lam) ∧
  (∀ Y : Submodule ℤ L.Λ, Y ≠ ⊥ → SemistableQ L ⊥ Y → nd L Y ≤ lam → Y ≤ Xle L C lam) ∧
  detSq L (Xle L C lam) ≤ lam ^ (2 * rkL L (Xle L C lam)) ∧
  (∀ lam' : ℝ, lam ≤ lam' → Xle L C lam ≤ Xle L C lam') ∧
  (∀ g : L.Λ ≃ₗ[ℤ] L.Λ, (∀ x y, L.B (g x) (g y) = L.B x y) →
      (Xle L C lam).map (g : L.Λ →ₗ[ℤ] L.Λ) = Xle L C lam)

/-- [1, Definition 11.1, Corollary 11.2 (a), (b), (c)] with [1, Corollary 11.4 (a)].
Source (Definition 11.1): "Let X be a Euclidean lattice and λ > 0 ... Let X^{≤λ} = X^{≥ -ln λ};
this is the only primitive sublattice W of X with ηdet(W) ≤ λ and ndmin(X/W) > λ."
Source (Corollary 11.4 (a)): "We have X^{≤λ} = X_i for 0 ≤ i ≤ s and λ > 0 with α_i ≤ λ < α_{i+1}",
where `α_0 = 0`, `α_i = nd(X_i/X_{i-1})`, `α_{s+1} = ∞`; this is `Xle`.
Source (Corollary 11.2): "(a) X^{≤λ} contains all x ∈ X with ‖x‖ ≤ λ and all semistable
sublattices Y with nd(Y) ≤ λ. (b) det X^{≤λ} ≤ λ^{rk X^{≤λ}}. (c) X^{≤λ} ⊆ X^{≤λ'} for λ ≤ λ',
and every isometry of X onto itself maps X^{≤λ} onto itself."  Formalized: primitivity and
(a), (b), (c) for the canonical chain `C` of `L`; `det` is squared in (b). -/
def Cor112 : Prop :=
  ∀ (L : EucLat) (C : Chain L), IsCanonChain L C → ∀ lam : ℝ, 0 < lam → Cor112At L C lam

/-- [1, Lemma 10.5] for the ring `O = ℤ`, in terms of determinants.  Source: "(Additivity)
deg M = deg W + deg(M/W) for every saturated submodule W of M. (Index) deg X = deg M - N_1 ln [M : X]
for every sublattice X of finite index in M. (Images) Let f : M → M' be an O-linear map with kernel
Z ≠ M. Then Z is a saturated submodule, and the sublattice f(M) of M' satisfies
μ(M/Z) ≤ μ(f(M)) + mean_v ln ‖f‖_v."  For `O = ℤ` the degree is `deg X = -ln det X`.
Formalized: for a map `f` of lattices with `‖f x‖ ≤ ‖x‖` the kernel is primitive and
`det f(M) ≤ det(M) / det(ker f)` (the quotient determinant is `det M / det Z` by (Additivity));
and a sublattice `W ≤ W'` of finite index, that is of the same rank, has `det W' ≤ det W` (Index). -/
def Lemma105 : Prop :=
  (∀ (L L' : EucLat) (f : L.Λ →ₗ[ℤ] L'.Λ), (∀ x, L'.B (f x) (f x) ≤ L.B x x) →
      detSq L' (LinearMap.range f) ≤ detSq L ⊤ / detSq L (LinearMap.ker f) ∧
      IsPrim (LinearMap.ker f)) ∧
  (∀ (L : EucLat) (W W' : Submodule ℤ L.Λ), W ≤ W' → rkL L W = rkL L W' →
      detSq L W' ≤ detSq L W)

/-- The (Index) part of `Lemma105` holds. -/
theorem lemma105_index : ∀ (L : EucLat) (W W' : Submodule ℤ L.Λ), W ≤ W' → rkL L W = rkL L W' →
    detSq L W' ≤ detSq L W := fun L _ _ h hr => detSq_le_of_le L h hr

end U12A1
