import Mathlib
/-! Definitions shared by the unit statements: the cyclotomic field `K = Q(ζ_c)`, its ring of
integers `R`, the dual `R^⋆` of `R` for the norm `‖y‖² = (1/N) Σ_σ |σ(y)|²`, the slot embeddings
`σ_g`, and the canonical norm.  Here `N = φ(c)`. -/
open NumberField
noncomputable section
namespace MlweTargets

/-- The cyclotomic field `Q(ζ_c)`. -/
abbrev K (c : ℕ) [NeZero c] : Type := CyclotomicField c ℚ

instance (c : ℕ) [NeZero c] : IsCyclotomicExtension {c} ℚ (K c) :=
  CyclotomicField.isCyclotomicExtension c ℚ

/-- The ring of integers `R = Z[ζ_c]`. -/
abbrev R (c : ℕ) [NeZero c] : Type := 𝓞 (K c)

/-- `R^⋆ = {y ∈ K : (1/N) Tr(x y) ∈ Z for all x ∈ R}`, the dual of `R` for the norm of the
canonical embedding; an `R`-submodule of `K`. -/
def dualStar (c : ℕ) [NeZero c] : Submodule (R c) (K c) where
  carrier := {y | ∀ x : R c, ∃ z : ℤ, Algebra.trace ℚ (K c) ((x : K c) * y) = (Nat.totient c) * z}
  zero_mem' := fun x => ⟨0, by simp⟩
  add_mem' := by
    rintro y y' hy hy' x
    obtain ⟨z, hz⟩ := hy x
    obtain ⟨z', hz'⟩ := hy' x
    exact ⟨z + z', by rw [mul_add, map_add, hz, hz']; push_cast; ring⟩
  smul_mem' := by
    rintro r y hy x
    obtain ⟨z, hz⟩ := hy (x * r)
    exact ⟨z, by rw [Algebra.smul_def]; simpa [mul_assoc, mul_left_comm] using hz⟩

/-- The squared norm `‖y‖² = (1/N) Σ_σ |σ(y)|²` over the `N` complex embeddings of `K`. -/
def canNormSq (c : ℕ) [NeZero c] (y : K c) : ℝ :=
  (1 / (Nat.totient c : ℝ)) * ∑ σ : K c →+* ℂ, ‖σ y‖ ^ 2

/-- The slots: the indices `g` coprime to `c` with `0 < g < c/2`; slot `g` is the pair of
conjugate embeddings `ζ_c ↦ e^{±2πi g/c}`. -/
def slotSet (c : ℕ) : Finset ℕ :=
  (Finset.range c).filter fun g => 0 < g ∧ 2 * g < c ∧ Nat.Coprime g c

/-- The type of slots. -/
abbrev Slot (c : ℕ) : Type := {g : ℕ // g ∈ slotSet c}

/-- The primitive root `ζ_c` of `K`. -/
def zetaK (c : ℕ) [NeZero c] : K c := IsCyclotomicExtension.zeta c ℚ (K c)

/-- `τ` is the Galois automorphism `ζ_c ↦ ζ_c^t`. -/
def GalAct (c : ℕ) [NeZero c] (t : (ZMod c)ˣ) (τ : K c ≃ₐ[ℚ] K c) : Prop :=
  τ (zetaK c) = zetaK c ^ (t : ZMod c).val

/-- `σ g` is the embedding with `ζ_c ↦ e^{2πi g/c}`, for every slot `g`. -/
def SlotEmb (c : ℕ) [NeZero c] (σ : Slot c → (K c →+* ℂ)) : Prop :=
  ∀ g : Slot c, σ g (zetaK c) = Complex.exp (2 * Real.pi * Complex.I * (g.1 : ℂ) / c)

/-- The coordinate `⟨e, ζ_c^a⟩ = (2/N) Re Σ_g z_g e^{-2πi g a/c}` of an element of `K_R` given by
its slot values `z_g = σ_g(e)`. -/
def coordB (c : ℕ) [NeZero c] (a : ℕ) (z : Slot c → ℂ) : ℝ :=
  (2 / (Nat.totient c : ℝ)) *
    (∑ g : Slot c, z g * Complex.exp (-(2 * Real.pi * Complex.I * (g.1 : ℂ) * a / c))).re

/-- Density of `ν_r` in the slot values: proportional to `exp(-π Σ_g ‖P_g e‖²/r_g²)` with
`‖P_g e‖² = (2/N) |z_g|²`. -/
def nuDensity (c : ℕ) [NeZero c] (r : Slot c → ℝ) (z : Slot c → ℂ) : ℝ :=
  ∏ g : Slot c, (2 / (Nat.totient c * r g ^ 2)) *
    Real.exp (-Real.pi * (2 / (Nat.totient c : ℝ)) * ‖z g‖ ^ 2 / r g ^ 2)

/-- The elliptical Gaussian `ν_r` on `K_R`, written in the slot values (Lebesgue measure on
`C^{N/2}`). -/
def nu (c : ℕ) [NeZero c] (r : Slot c → ℝ) : MeasureTheory.Measure (Slot c → ℂ) :=
  MeasureTheory.volume.withDensity fun z => ENNReal.ofReal (nuDensity c r z)

/-- `qR^⋆` inside `R^⋆`, as an `R`-submodule. -/
def qMod (c q : ℕ) [NeZero c] : Submodule (R c) ↥(dualStar c) :=
  LinearMap.range ((q : R c) • (LinearMap.id : ↥(dualStar c) →ₗ[R c] ↥(dualStar c)))

/-- The torus `K_R / R^⋆` restricted to the field `K` (cosets of `R^⋆` in `K`). -/
abbrev Tor (c : ℕ) [NeZero c] : Type := K c ⧸ (dualStar c).toAddSubgroup

/-- The finite grid torus `(1/M) R^⋆ / R^⋆`. -/
def gridTorus (c M : ℕ) [NeZero c] : AddSubgroup (Tor c) :=
  (zsmulAddGroupHom (M : ℤ) : Tor c →+ Tor c).ker

/-- Gaussian mass of the coset `x` of `R^⋆`: `Σ_{y ∈ x} exp(-π ‖y‖²/α²)`. -/
def wrapW (c : ℕ) [NeZero c] (α : ℝ) (x : Tor c) : ℝ :=
  ∑' y : {y : K c // (QuotientAddGroup.mk y : Tor c) = x}, Real.exp (-Real.pi * canNormSq c y.1 / α ^ 2)

/-- The discrete Gaussian of width `α` on the grid torus `(1/M) R^⋆ / R^⋆`, wrapped modulo `R^⋆`. -/
def discGauss (c M : ℕ) [NeZero c] (α : ℝ) (x : gridTorus c M) : ℝ :=
  wrapW c α x.1 / ∑' x' : gridTorus c M, wrapW c α x'.1

/-- The `p`-digit truncation `⌊x⌋_p = 2^{-p} ⌊2^p x⌋` and the centre of its cell. -/
def digitFloor (p : ℕ) (x : ℝ) : ℝ := (⌊(2 : ℝ) ^ p * x⌋ : ℝ) / 2 ^ p

/-- Centre of the cell `[⌊x⌋_p, ⌊x⌋_p + 2^{-p})`. -/
def cellCentre (p : ℕ) (x : ℝ) : ℝ := digitFloor p x + 1 / 2 ^ (p + 1)

/-- `ℓ_1` norm of the coordinates of `ζ_c^j` in the power basis. -/
def l1Pow (c : ℕ) [NeZero c] (j : ℕ) : ℚ :=
  ∑ i, |((IsPrimitiveRoot.powerBasis ℚ (IsCyclotomicExtension.zeta_spec c ℚ (K c))).basis.repr
    (zetaK c ^ j)) i|

/-- `A`: the largest `ℓ_1` norm of the coordinates of `ζ_c^j`, `0 ≤ j < c`, in the power basis. -/
def AA (c : ℕ) [NeZero c] : ℚ :=
  ((Finset.range c).sup fun j => (l1Pow c j).toNNRat : NNRat)

/-- The prime ideals above `q` (`q ≡ 1 mod c`): `q R = Π_u P u`, `N` distinct primes of norm `q`,
permuted simply transitively by the Galois group, `τ_t (P u) = P (t u)`. -/
def IsSplit (c q : ℕ) [NeZero c] (P : (ZMod c)ˣ → Ideal (R c)) : Prop :=
  (∀ u, (P u).IsPrime) ∧ Function.Injective P ∧ Ideal.span {(q : R c)} = ∏ u, P u ∧
  (∀ u, Nat.card (R c ⧸ P u) = q) ∧
  ∀ (t : (ZMod c)ˣ) (τ : K c ≃ₐ[ℚ] K c), GalAct c t τ → ∀ (u : (ZMod c)ˣ) (x y : R c),
    τ (y : K c) = (x : K c) → (y ∈ P u ↔ x ∈ P (t * u))

/-- The Chinese remainder isomorphism `R^⋆/qR^⋆ ≃ Π_u F_q`, `R`-linear for the residue maps `ρ_u`
and equivariant for the Galois action (`(σ_t x)(t u) = x(u)`). -/
def IsCrtIso (c q : ℕ) [NeZero c] (P : (ZMod c)ˣ → Ideal (R c))
    (ρ : (ZMod c)ˣ → R c →+* ZMod q) (Φ : (↥(dualStar c) ⧸ qMod c q) ≃+ ((ZMod c)ˣ → ZMod q)) :
    Prop :=
  (∀ u, RingHom.ker (ρ u) = P u) ∧ (∀ u, Function.Surjective (ρ u)) ∧
  (∀ (r : R c) (x : ↥(dualStar c) ⧸ qMod c q), Φ (r • x) = fun u => ρ u r * Φ x u) ∧
  ∀ (t : (ZMod c)ˣ) (τ : K c ≃ₐ[ℚ] K c), GalAct c t τ → ∀ (y y' : ↥(dualStar c)),
    τ (y : K c) = (y' : K c) → ∀ u : (ZMod c)ˣ,
    Φ (Submodule.Quotient.mk y') (t * u) = Φ (Submodule.Quotient.mk y) u

/-- The map `x ↦ x/q` from `R^⋆/qR^⋆` to the torus. -/
def IsDivQ (c q : ℕ) [NeZero c] (ψ : (↥(dualStar c) ⧸ qMod c q) →+ Tor c) : Prop :=
  ∀ y : ↥(dualStar c), ψ (Submodule.Quotient.mk y) = QuotientAddGroup.mk ((1 / (q : ℚ)) • (y : K c))

end MlweTargets
