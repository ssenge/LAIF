import Mathlib
import MlweI
import MlweJ
import MlweC
import MlweB
import MlweD
import Targets.CycDefs
/-! Definitions shared by the unit statements: the real algebra of the instance, module lattices,
the output predicate with the filtration condition, and classical hypotheses as named propositions. -/
open MlweTargets NumberField MeasureTheory MlweJ

noncomputable section
namespace MlweTargets

/-- The algebra `A c q` of Lemma 8 is the one of the number field `Q(ζ_c)`: residue field `Z/q`,
slot group `(Z/cZ)^*`, torus the grid `(1/(q 2^{p c q})) R^⋆/R^⋆`, `ι` the map `x ↦ x/q` through
the Chinese remainder isomorphism, `ν α` the discrete Gaussian, and the action `σ` the Galois action. -/
def RealAlg (p : ℕ → ℕ → ℕ) (A : ∀ c q : ℕ, MlweI.Alg8 c q) : Prop :=
  ∀ (c q : ℕ) [NeZero c], 3 ≤ c → q.Prime → q ≡ 1 [MOD c] →
    ∃ (eF : (A c q).F ≃+* ZMod q) (eU : (A c q).U ≃* (ZMod c)ˣ)
      (eT : (A c q).T ≃+ gridTorus c (q * 2 ^ p c q)),
      (∀ (P : (ZMod c)ˣ → Ideal (R c)) (ρ : (ZMod c)ˣ → R c →+* ZMod q)
        (Φ : (↥(dualStar c) ⧸ qMod c q) ≃+ ((ZMod c)ˣ → ZMod q))
        (ψ : (↥(dualStar c) ⧸ qMod c q) →+ Tor c),
        IsCrtIso c q P ρ Φ → IsDivQ c q ψ → ∀ x : (A c q).U → (A c q).F,
          ((eT ((A c q).ι x)) : Tor c) = ψ (Φ.symm fun u => eF (x (eU.symm u)))) ∧
      (∀ (α : ℝ) (x : (A c q).T), 0 < α → (A c q).ν α x = discGauss c (q * 2 ^ p c q) α (eT x)) ∧
      (∀ (t : (A c q).U) (τ : K c ≃ₐ[ℚ] K c), GalAct c (eU t) τ → ∀ (x : (A c q).T) (y : K c),
        (eT x : Tor c) = QuotientAddGroup.mk y →
          (eT ((A c q).σ t x) : Tor c) = QuotientAddGroup.mk (τ y))

/-- The dual of a subgroup `L` of an inner product space: `{w : ⟨w, x⟩ ∈ Z for all x ∈ L}`. -/
def dualIn (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (L : Submodule ℤ V) : Set V :=
  {w | ∀ x ∈ L, ∃ z : ℤ, inner ℝ w x = (z : ℝ)}

/-- The Gaussian density `s^{-dim} exp(-π ‖x‖²/s²)`. -/
def gaussDens (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : ℝ) (x : V) : ℝ :=
  s ^ (-(Module.finrank ℝ V : ℤ)) * Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2)

/-- **Smoothing lemma for lattices** (classical; Poisson summation for lattices together with the
Fourier transform of the Gaussian; source [MR07], Lemma 2.8 and Lemma 4.1, see `Targets/UNITS.md`): if
`Σ_{w ∈ L^* \ 0} exp(-π s² ‖w‖²) ≤ ε`, then the Gaussian of width `s` reduced modulo `L` has
statistical distance at most `ε/2` from the uniform law on a fundamental domain. -/
def GaussSmoothingGen : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (s ε : ℝ), 0 < s → 0 < ε → ε < 1 →
    (∑' w : {w : V // w ∈ dualIn V L ∧ w ≠ 0}, Real.exp (-Real.pi * s ^ 2 * ‖w.1‖ ^ 2) ≤ ε) →
    ∀ F : Set V, IsAddFundamentalDomain L F volume →
      (1 / 2) * ∫ x in F, |(∑' l : L, gaussDens V s (x + l)) - 1 / (volume F).toReal| ≤ ε / 2

/-- Number of coordinates `n = φ(c) d`. -/
abbrev nn (c d : ℕ) : ℕ := Nat.totient c * d

/-- A module lattice of conductor `c` and rank `d`: a lattice of rank `n = φ(c) d` in `Q^n` with a
rational orthogonal `ζ` satisfying `Φ_c(ζ) = 0` and `ζ L = L`. -/
structure ModLat (c d : ℕ) where
  b : Fin (nn c d) → E (nn c d)
  indep : LinearIndependent ℝ b
  rat : ∀ i j, ∃ r : ℚ, b i j = r
  ζ : E (nn c d) →ₗᵢ[ℝ] E (nn c d)
  cyc : Polynomial.aeval (ζ.toLinearMap) (Polynomial.cyclotomic c ℝ) = 0
  ratζ : ∀ i j, ∃ r : ℚ, ζ (EuclideanSpace.single j 1) i = r
  pres : ∀ x ∈ lat b, ζ x ∈ lat b

/-- Bit length at most `ℓ` for the entries of the basis and of `ζ`. -/
def ModLat.BitLen {c d : ℕ} (L : ModLat c d) (ℓ : ℕ) : Prop :=
  (∀ i j, ∃ a b : ℤ, b ≠ 0 ∧ |a| < 2 ^ ℓ ∧ |b| < 2 ^ ℓ ∧ L.b i j = (a : ℝ) / b) ∧
  (∀ i j, ∃ a b : ℤ, b ≠ 0 ∧ |a| < 2 ^ ℓ ∧ |b| < 2 ^ ℓ ∧
    L.ζ (EuclideanSpace.single j 1) i = (a : ℝ) / b)

/-- The output of the algorithms: linearly independent `v_i ∈ L` with
`L' ⊆ span{v_i : ‖v_i‖ ≤ f η_ε(L')}` for every sublattice `L' ≠ 0` of `L`. -/
def OutFilt {n : ℕ} (L : Submodule ℤ (E n)) (ε f : ℝ) : Prop :=
  ∃ v : Fin n → E n, LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧
    ∀ L' : Submodule ℤ (E n), L' ≤ L → L' ≠ ⊥ →
      (L' : Set (E n)) ⊆ Submodule.span ℝ {w | ∃ i, w = v i ∧
        ENNReal.ofReal ‖v i‖ ≤ ENNReal.ofReal f * eta L' ε}

/-- `OutFilt` for the module lattice `L`. -/
def OutLat {c d : ℕ} (L : ModLat c d) (ε f : ℝ) : Prop := OutFilt (lat L.b) ε f

/-- The `Prop22` hypothesis ([1, Proposition 22.2], one round of the iteration) for module
lattices, with the radius update of step 8 of the proof of Theorem 1: given a `δ`-solver
(`Solv c P`) and vectors within the factor `r`, the round returns vectors within the factor
`1/s = √2 C₁ n^{1/2} κ r/(α q)`, provided `1/s ≤ r/√2`. -/
def Prop22L (C1 Ce : ℝ) (Solv : ℕ → MlweC.Par → Prop) : Prop :=
  ∀ (c : ℕ) (P : MlweC.Par), MlweC.Cond c P → Solv c P → ∀ (L : ModLat c P.d), L.BitLen P.ℓ →
    ∀ r : ℝ, 0 < r →
      MlweB.invS C1 P.n (MlweC.kappa Ce P) P.α (r / P.q) ≤ r / √2 →
      OutLat L (MlweC.eps Ce P) r →
      OutLat L (MlweC.eps Ce P) (MlweB.invS C1 P.n (MlweC.kappa Ce P) P.α (r / P.q))

end MlweTargets
end
