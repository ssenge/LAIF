import Mathlib
import U12L13_Window
import U12L13_Split
import CycA

/-!
# The probability space of the module learning with errors sample over `Z[ζ_c]`

The sample is `(A, s, e)`: a uniform matrix over `R/qR`, and the coefficient vectors of `s` and `e` in the power
basis `1, ζ, …, ζ^{n-1}`, with independent coefficients.
-/

open MeasureTheory NumberField RingOfIntegers U12L13

namespace U12A8

variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K]
variable (q : ℕ) [NeZero q]

/-- The number of coefficients of an element of `R = Z[ζ_c]`, `n = φ(c)`. -/
noncomputable abbrev nn : ℕ := (pbZ c K).dim

theorem nn_eq : nn c K = c.totient := pbZ_dim c K

/-- The ring `R / qR` is finite. -/
noncomputable instance finQ : Fintype (𝓞 K ⧸ qI K q) :=
  haveI : Finite (𝓞 K ⧸ qI K q) := Ideal.finiteQuotientOfFreeOfNeBot _ (qI_ne_bot K (NeZero.ne q))
  Fintype.ofFinite _

/-- The discrete `σ`-algebra on `R / qR`. -/
instance msQ : MeasurableSpace (𝓞 K ⧸ qI K q) := ⊤

instance mscQ : MeasurableSingletonClass (𝓞 K ⧸ qI K q) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance mscMat {d m : ℕ} : MeasurableSingletonClass (Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q)) :=
  inferInstanceAs (MeasurableSingletonClass (Fin m → Fin d → 𝓞 K ⧸ qI K q))

/-- The probability space `Ω = (R/qR)^{m×d} × (coefficients of s) × (coefficients of e)`. -/
abbrev Omega (d m : ℕ) : Type _ :=
  Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q) × (Fin d → Fin (nn c K) → ℤ) × (Fin m → Fin (nn c K) → ℤ)

/-- The uniform measure on the matrices over `R / qR`. -/
noncomputable def μA (d m : ℕ) : Measure (Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q)) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q)))

/-- The law of the sample: uniform matrix, independent coefficients of `s` and of `e` with the given laws. -/
noncomputable def mu (d m : ℕ) (laws_s : Fin d → Fin (nn c K) → Measure ℤ)
    (laws_e : Fin m → Fin (nn c K) → Measure ℤ) : Measure (Omega c K q d m) :=
  (μA K q d m).prod ((Measure.pi fun i => Measure.pi fun j => laws_s i j).prod
    (Measure.pi fun i => Measure.pi fun j => laws_e i j))

theorem mu_prob (d m : ℕ) (laws_s : Fin d → Fin (nn c K) → Measure ℤ)
    (laws_e : Fin m → Fin (nn c K) → Measure ℤ) [∀ i j, IsProbabilityMeasure (laws_s i j)]
    [∀ i j, IsProbabilityMeasure (laws_e i j)] : IsProbabilityMeasure (mu c K q d m laws_s laws_e) := by
  unfold mu
  haveI : IsProbabilityMeasure (μA K q d m) := by
    refine ⟨?_⟩
    unfold μA
    classical
    rw [Measure.uniformOfFinset_apply]
    simp only [Finset.mem_univ, Set.mem_univ, Finset.filter_true]
    have : (Finset.univ : Finset (Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q))).card ≠ 0 :=
      Finset.card_ne_zero.2 Finset.univ_nonempty
    exact ENNReal.div_self (by exact_mod_cast this) (by simp)
  infer_instance

/-- The element `∑_j z_j ζ^j` of `R` with the integer coefficient vector `z`. -/
noncomputable def ofCoef (z : Fin (nn c K) → ℤ) : 𝓞 K := ∑ j, z j • (pbZ c K).basis j

theorem ofCoef_repr (z : Fin (nn c K) → ℤ) (j : Fin (nn c K)) : (pbZ c K).basis.repr (ofCoef c K z) j = z j := by
  unfold ofCoef
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  simp

/-- The secret `s ∈ R^d` of a sample. -/
noncomputable def sOf {d m : ℕ} (x : Omega c K q d m) : Fin d → 𝓞 K := fun i => ofCoef c K (x.2.1 i)

/-- The error `e ∈ R^m` of a sample. -/
noncomputable def eOf {d m : ℕ} (x : Omega c K q d m) : Fin m → 𝓞 K := fun i => ofCoef c K (x.2.2 i)

/-- The right hand side `A s + e` in `(R/qR)^m`. -/
noncomputable def uQ {d m : ℕ} (x : Omega c K q d m) : Fin m → 𝓞 K ⧸ qI K q :=
  x.1.mulVec (fun i => Ideal.Quotient.mk (qI K q) (sOf c K q x i)) + fun i => Ideal.Quotient.mk (qI K q) (eOf c K q x i)

/-- The target: the right hand side lifted by the fixed section `Quotient.out`. -/
noncomputable def uOf {d m : ℕ} (x : Omega c K q d m) : Fin m → 𝓞 K := fun i => Quotient.out (uQ c K q x i)

theorem mk_uOf {d m : ℕ} (x : Omega c K q d m) (i : Fin m) :
    Ideal.Quotient.mk (qI K q) (uOf c K q x i) = uQ c K q x i := by
  unfold uOf
  exact Quotient.out_eq' _

/-- Every set of samples is measurable: the space is countable with the discrete structure. -/
instance mscΩ {d m : ℕ} : MeasurableSingletonClass (Omega c K q d m) := by
  unfold Omega; infer_instance

theorem measurableSet_all {d m : ℕ} (S : Set (Omega c K q d m)) : MeasurableSet S := by
  haveI : Countable (Omega c K q d m) := by infer_instance
  exact S.to_countable.measurableSet

/-- The Hermitian norm `N(x) = (1/n) ∑_σ |σ x|²` of an element of `R`. -/
noncomputable def Nrm (x : 𝓞 K) : ℝ := (∑ φ : K →+* ℂ, ‖φ x‖ ^ 2) / Fintype.card (K →+* ℂ)

/-- The weighted squared norm `ω² N(x) + N(y)` of `(x, y) ∈ R^d × R^m`. -/
noncomputable def NrmW {d m : ℕ} (ω : ℝ) (x : Fin d → 𝓞 K) (y : Fin m → 𝓞 K) : ℝ :=
  ω ^ 2 * ∑ i, Nrm K (x i) + ∑ i, Nrm K (y i)

/-- The points of the lattice `Λ_A = {(x, y) ∈ R^d × R^m : y ≡ A x mod q}`. -/
def LamSet {d m : ℕ} (A : Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q)) : Set ((Fin d → 𝓞 K) × (Fin m → 𝓞 K)) :=
  {p | ∀ i, Ideal.Quotient.mk (qI K q) (p.2 i) = (A.mulVec fun j => Ideal.Quotient.mk (qI K q) (p.1 j)) i}

/-- The output of a list decoder: a list of lattice points, or a nonzero sublattice. -/
inductive DecOut (L : CycA.EucLat) : Type
  | list (l : List L.Λ) : DecOut L
  | sub (D : Submodule ℤ L.Λ) : DecOut L

/-- The Euclidean lattice `Λ_A^ω` given abstractly: the map from the points of `Λ_A` to its points,
the normalized determinant of a sublattice, and the minimum normalized determinant. -/
structure LatIface (d m : ℕ) where
  LatA : Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q) → CycA.EucLat
  pt : ∀ A, LamSet K q A → (LatA A).Λ
  nd : ∀ A, Submodule ℤ (LatA A).Λ → ℝ
  ndmin : Matrix (Fin m) (Fin d) (𝓞 K ⧸ qI K q) → ℝ

/-- The point `(s, u - e)` of `Λ_A` determined by a sample. -/
noncomputable def pointOf {d m : ℕ} (x : Omega c K q d m) : LamSet K q x.1 :=
  ⟨(sOf c K q x, uOf c K q x - eOf c K q x), fun i => by
    have h := mk_uOf c K q x i
    simp only [uQ] at h
    simp only [Pi.sub_apply, map_sub, h, Pi.add_apply]
    ring⟩

/-- The failure event for the radius `ρ`: the decoder does not return a list containing the point of the sample. -/
def Fail {d m : ℕ} (I : LatIface K q d m) (dec : ∀ A, (Fin m → 𝓞 K) → ℝ → DecOut (I.LatA A)) (ρ : ℝ) :
    Set (Omega c K q d m) :=
  {x | ¬ ∃ L, dec x.1 (uOf c K q x) ρ = DecOut.list L ∧ I.pt x.1 (pointOf c K q x) ∈ L}

end U12A8
