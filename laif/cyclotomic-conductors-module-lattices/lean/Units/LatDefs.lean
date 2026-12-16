import Mathlib
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

/-!
# Hermitian lattices over rings of integers of totally real fields: definitions

Objects of Part 3 of the proof (lattices over `O_F`, metrics at the real places, degree, slope,
`mu_max`, `mu_min`, saturation, canonical filtration, restriction of scalars `Res_{F/F'}`).

Model.  `F` is a totally real number field and `V` a finite-dimensional `F`-vector space.  A metric on `V`
(`Herm F V`) is a family, indexed by the real places `sigma : F ->+* R`, of real vector spaces `P sigma`
(the completion `V` tensor `R` at `sigma`) with a `sigma`-semilinear map `iota sigma : V -> P sigma` and a real
bilinear form `h sigma`.  A lattice is an additive subgroup `M` of `V` that is stable under `O_F` and finitely
generated.  Everything is a definition; the properties (`Herm.Valid`) are separate predicates.

Degree.  For a lattice `M` of `F`-rank `s` with `Z`-basis `b`, with `N = [F:Q]`,
`deg M = -(1/N) ( (1/2) ln |det (sum_sigma h_sigma(iota b_i, iota b_j))| - (s/2) ln |Delta_F| )`.
For a rank one lattice `a e` with weights `w_sigma = h_sigma(e,e)` this is
`-(1/N) ln Nm(a) - (1/2) mean_sigma ln w_sigma`, and `deg O_F = 0` for the trivial metric.
Slope is `deg / rank`.

Restriction of scalars.  For `F' <= F` the lattice `Res M` is `M` itself; at a place `sigma'` of `F'` the space is
`prod_{sigma | sigma'} P sigma` with the form `(1/[F:F']) sum_sigma h_sigma`.
-/

open scoped BigOperators
open NumberField Module

namespace Targets

noncomputable section
open Classical

/-- A metric on the `F`-vector space `V` at the real places of `F`. -/
structure Herm (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V] where
  P : (F →+* ℝ) → Type
  [acg : ∀ σ, AddCommGroup (P σ)]
  [mod : ∀ σ, Module ℝ (P σ)]
  ι : ∀ σ, V →ₗ[ℤ] P σ
  ι_smul : ∀ σ (a : F) (x : V), ι σ (a • x) = σ a • ι σ x
  h : ∀ σ, P σ →ₗ[ℝ] P σ →ₗ[ℝ] ℝ

attribute [instance] Herm.acg Herm.mod

instance instFintypeEmb (F : Type*) [Field F] [NumberField F] : Fintype (F →+* ℝ) := Fintype.ofFinite _

section Basic
variable {F : Type*} [Field F] [NumberField F] {V : Type*} [AddCommGroup V] [Module F V]

/-- The metric is symmetric and positive definite at every place, the maps `iota sigma` span `P sigma`
over `R`, have the dimension of `V`, and jointly separate the points of `V`. -/
def Herm.Valid (H : Herm F V) : Prop :=
  (∀ σ x y, H.h σ x y = H.h σ y x) ∧ (∀ σ x, x ≠ 0 → 0 < H.h σ x x) ∧
  (∀ σ, Submodule.span ℝ (Set.range (H.ι σ)) = ⊤) ∧
  (∀ σ, Module.finrank ℝ (H.P σ) = Module.finrank F V) ∧
  (∀ x : V, (∀ σ, H.ι σ x = 0) → x = 0)

/-- An additive subgroup of `V` stable under multiplication by `O_F`. -/
def IsOStable (F : Type*) [Field F] [NumberField F] {V : Type*} [AddCommGroup V] [Module F V]
    (M : Submodule ℤ V) : Prop :=
  ∀ (a : 𝓞 F) (x : V), x ∈ M → (a : F) • x ∈ M

/-- A lattice: a finitely generated `O_F`-stable subgroup. -/
def IsLattice (F : Type*) [Field F] [NumberField F] {V : Type*} [AddCommGroup V] [Module F V]
    (M : Submodule ℤ V) : Prop := IsOStable F M ∧ M.FG

/-- The `F`-rank of a subgroup: the dimension of its `F`-span. -/
def rk (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V] (M : Submodule ℤ V) : ℕ :=
  Module.finrank F (Submodule.span F (M : Set V))

/-- `b` is a `Z`-basis of `M`. -/
def IsZBasisOf {V : Type*} [AddCommGroup V] (M : Submodule ℤ V) {n : ℕ} (b : Fin n → V) : Prop :=
  LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = M

/-- Gram determinant of `b` for the form `sum_sigma h_sigma`. -/
def Herm.gramDet (H : Herm F V) {n : ℕ} (b : Fin n → V) : ℝ :=
  (Matrix.of fun i j : Fin n => ∑ σ : F →+* ℝ, H.h σ (H.ι σ (b i)) (H.ι σ (b j))).det

/-- Degree of a lattice (normalised by `N = [F:Q]`), see the module docstring. Zero if `M` has no
finite `Z`-basis. -/
def Herm.deg (H : Herm F V) (M : Submodule ℤ V) : ℝ :=
  if hb : ∃ (n : ℕ) (b : Fin n → V), IsZBasisOf M b then
    -(1 / (Module.finrank ℚ F : ℝ)) *
      (1 / 2 * Real.log |H.gramDet hb.choose_spec.choose| -
        (rk F M : ℝ) / 2 * Real.log |(NumberField.discr F : ℝ)|)
  else 0

/-- Slope `deg / rank`. -/
def Herm.slope (H : Herm F V) (M : Submodule ℤ V) : ℝ := H.deg M / (rk F M : ℝ)

/-- `S` is a saturated subgroup of `M`: `S <= M` and `M ∩ F S = S`. -/
def IsSaturatedIn (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (M S : Submodule ℤ V) : Prop :=
  S ≤ M ∧ ∀ x ∈ M, x ∈ Submodule.span F (S : Set V) → x ∈ S

/-- Slope of the quotient `T / S` for `S < T`: `(deg T - deg S) / (rk T - rk S)`. -/
def Herm.relSlope (H : Herm F V) (S T : Submodule ℤ V) : ℝ :=
  (H.deg T - H.deg S) / ((rk F T : ℝ) - rk F S)

/-- `mu_max`: the supremum of the slopes of the nonzero `O_F`-stable subgroups of `M`. -/
def Herm.muMax (H : Herm F V) (M : Submodule ℤ V) : ℝ :=
  sSup {μ | ∃ S : Submodule ℤ V, IsOStable F S ∧ S ≤ M ∧ 0 < rk F S ∧ μ = H.slope S}

/-- `mu_min`: the infimum of the slopes of the nonzero quotients `M / S`, `S` saturated, `S < M` in rank. -/
def Herm.muMin (H : Herm F V) (M : Submodule ℤ V) : ℝ :=
  sInf {μ | ∃ S : Submodule ℤ V, IsSaturatedIn F M S ∧ IsOStable F S ∧ rk F S < rk F M ∧
    μ = H.relSlope S M}

/-- `mu_max` of the quotient `M / S`: the supremum of `relSlope S T` over `O_F`-stable `T` with
`S <= T <= M` and `rk S < rk T`. -/
def Herm.muMaxQuot (H : Herm F V) (M S : Submodule ℤ V) : ℝ :=
  sSup {μ | ∃ T : Submodule ℤ V, IsOStable F T ∧ S ≤ T ∧ T ≤ M ∧ rk F S < rk F T ∧ μ = H.relSlope S T}

/-- A lattice is semistable if no nonzero `O_F`-stable subgroup has larger slope. -/
def Herm.Semistable (H : Herm F V) (M : Submodule ℤ V) : Prop :=
  ∀ S : Submodule ℤ V, IsOStable F S → S ≤ M → 0 < rk F S → H.slope S ≤ H.slope M

/-- `W 0, ..., W k` is the canonical (Harder-Narasimhan) filtration of the lattice `M`: `W 0 = 0`, `W k = M`,
and each `W (i+1)` is the largest saturated `O_F`-stable subgroup above `W i` whose quotient slope
`relSlope (W i) (W (i+1))` is maximal among all `O_F`-stable `T` with `W i < T <= M`. -/
def Herm.IsCanFilt (H : Herm F V) (M : Submodule ℤ V) (W : ℕ → Submodule ℤ V) (k : ℕ) : Prop :=
  W 0 = ⊥ ∧ W k = M ∧ ∀ i < k,
    IsOStable F (W (i + 1)) ∧ IsSaturatedIn F M (W (i + 1)) ∧ W i ≤ W (i + 1) ∧ rk F (W i) < rk F (W (i + 1)) ∧
    (∀ T : Submodule ℤ V, IsOStable F T → W i ≤ T → T ≤ M → rk F (W i) < rk F T →
      H.relSlope (W i) T ≤ H.relSlope (W i) (W (i + 1))) ∧
    (∀ T : Submodule ℤ V, IsOStable F T → W i ≤ T → T ≤ M → rk F (W i) < rk F T →
      H.relSlope (W i) T = H.relSlope (W i) (W (i + 1)) → T ≤ W (i + 1))

end Basic

/-! ### Restriction of scalars -/

section Res
variable {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F] [Algebra F' F]
  {V : Type*} [AddCommGroup V] [Module F V]

/-- `V` regarded as an `F'`-vector space (same underlying group). -/
def ResV (_F' _F : Type) (V : Type*) : Type _ := V

instance : AddCommGroup (ResV F' F V) := ‹AddCommGroup V›

instance : Module F' (ResV F' F V) :=
  Module.compHom V (algebraMap F' F)

/-- The real places of `F` above the real place `σ'` of `F'`. -/
abbrev Above (F' F : Type) [Field F'] [Field F] [Algebra F' F] (σ' : F' →+* ℝ) : Type :=
  {σ : F →+* ℝ // σ.comp (algebraMap F' F) = σ'}

instance (σ' : F' →+* ℝ) : Fintype (Above F' F σ') := Fintype.ofFinite _

/-- `Res_{F/F'}`: `V` as an `F'`-vector space with the metric `(1/[F:F']) sum_{σ | σ'} h_σ` on
`prod_{σ | σ'} P σ`. -/
def Herm.res (H : Herm F V) : Herm F' (ResV F' F V) where
  P σ' := ∀ σ : Above F' F σ', H.P σ.1
  ι σ' := { toFun := fun x σ => H.ι σ.1 (show V from x)
            map_add' := fun x y => by funext σ; exact map_add (H.ι σ.1) (show V from x) (show V from y)
            map_smul' := fun a x => by funext σ; exact (H.ι σ.1).map_smul a (show V from x) }
  ι_smul σ' a x := by
    funext σ
    have e : σ.1 (algebraMap F' F a) = σ' a := RingHom.congr_fun σ.2 a
    have := H.ι_smul σ.1 (algebraMap F' F a) (show V from x)
    rw [e] at this
    exact this
  h σ' :=
    { toFun := fun x =>
        { toFun := fun y => (1 / (Module.finrank F' F : ℝ)) * ∑ σ : Above F' F σ', H.h σ.1 (x σ) (y σ)
          map_add' := fun y z => by simp [Finset.sum_add_distrib, mul_add]
          map_smul' := fun c y => by simp [Finset.mul_sum, mul_left_comm] }
      map_add' := fun x y => by
        ext z; simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c x => by
        ext z; simp [Finset.mul_sum, mul_left_comm] }

/-- The same subgroup, read in `Res V`. -/
def resSub (M : Submodule ℤ V) : Submodule ℤ (ResV F' F V) :=
  { carrier := (M : Set V)
    add_mem' := M.add_mem
    zero_mem' := M.zero_mem
    smul_mem' := fun c _ hx => M.smul_mem c hx }

/-- The `F`-span of a subgroup of `Res V`, as an `F`-subspace of `V`. -/
def spanF (X : Submodule ℤ (ResV F' F V)) : Submodule F V := Submodule.span F (show Set V from (X : Set (ResV F' F V)))

/-- `M ∩ F · X`: the saturation of `X` in `M`. -/
def satIn (M : Submodule ℤ V) (X : Submodule ℤ (ResV F' F V)) : Submodule ℤ V :=
  M ⊓ (spanF (F' := F') X).restrictScalars ℤ

/-- The descended form `T(x, y) = d^2 Σ_{j,l} T'(θ^j x, θ^l y) b_j b_l` of Lemma 7. -/
def descentForm (d : ℕ) {r : ℕ} (θ : F) (b : Fin r → F)
    (T' : ResV F' F V →ₗ[F'] ResV F' F V →ₗ[F'] F') (x y : V) : F :=
  (d : F) ^ 2 * ∑ j : Fin r, ∑ l : Fin r,
    algebraMap F' F (T' (show ResV F' F V from (θ ^ (j : ℕ)) • x) (show ResV F' F V from (θ ^ (l : ℕ)) • y)) *
      (b j * b l)

end Res

/-! ### Cyclotomic chain fields -/

/-- `ζ_d = exp(2 π i / d)`. -/
def zetaC (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

/-- `E_d = Q(ζ_d + ζ_d^{-1}) = Q(ζ_d)^+` as a subfield of `C`. -/
def Eplus (d : ℕ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {zetaC d + (zetaC d)⁻¹}

/-- The constant `c_F = (|Delta_F| / N^N)^(1/(2N))`. -/
def cF (F : Type*) [Field F] [NumberField F] : ℝ :=
  (|(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ^ (Module.finrank ℚ F)) ^
    (1 / (2 * (Module.finrank ℚ F : ℝ)))

/-- Root discriminant `rd_F = |Delta_F|^(1/N)`. -/
def rdF (F : Type*) [Field F] [NumberField F] : ℝ :=
  |(NumberField.discr F : ℝ)| ^ (1 / (Module.finrank ℚ F : ℝ))


/-- `O_F` inside `F`, as a subgroup. -/
def intRing (F : Type*) [Field F] [NumberField F] : Submodule ℤ F :=
  (Subring.toAddSubgroup (algebraMap (𝓞 F) F).range).toIntSubmodule

/-! ### Euclidean lattices over `Z` (the case `F = Q`), module lattices -/

section Euclid
variable {N : ℕ}

/-- The metric on `Q^N` given by a real Gram matrix `G`: one place, `P = R^N`, `h = x^T G y`. -/
def euclid (G : Matrix (Fin N) (Fin N) ℝ) : Herm ℚ (Fin N → ℚ) where
  P _ := Fin N → ℝ
  ι σ :=
    { toFun := fun x i => σ (x i)
      map_add' := fun x y => by funext i; simp
      map_smul' := fun a x => by funext i; simp }
  ι_smul σ a x := by funext i; simp
  h _ := Matrix.toLinearMap₂' ℝ G

/-- The standard lattice `Z^N` inside `Q^N`. -/
def intLat (N : ℕ) : Submodule ℤ (Fin N → ℚ) :=
  Submodule.span ℤ (Set.range fun i : Fin N => Pi.single i (1 : ℚ))

/-- `(G, Z)` is a module lattice of conductor `c` and rank `k`: `G` is a positive definite Gram matrix with
rational entries (the Euclidean lattice `Z^N`), `Z` is an integer matrix with `Z^T G Z = G` (an isometry) and
`Phi_c(Z) = 0`, and `N = k phi(c)`. -/
def IsModLat (G : Matrix (Fin N) (Fin N) ℝ) (Z : Matrix (Fin N) (Fin N) ℤ) (c k : ℕ) : Prop :=
  G.PosDef ∧ (∀ i j, ∃ q : ℚ, G i j = q) ∧
  (Z.map (Int.cast : ℤ → ℝ)).transpose * G * Z.map (Int.cast : ℤ → ℝ) = G ∧
  Polynomial.aeval Z (Polynomial.cyclotomic c ℤ) = 0 ∧ N = k * Nat.totient c

end Euclid

/-! ### Weighted trivial metrics -/

/-- The rank one metric on `F` with weights `w_σ`: `P σ = R`, `ι σ x = σ x`, `h σ (a, b) = w_σ a b`. -/
def weightHerm (F : Type*) [Field F] (w : (F →+* ℝ) → ℝ) : Herm F F where
  P _ := ℝ
  ι σ :=
    { toFun := fun x => σ x
      map_add' := fun x y => by simp
      map_smul' := fun a x => by simp }
  ι_smul σ a x := by simp
  h σ := (w σ) • LinearMap.mul ℝ ℝ

/-! ### Base change `F ⊗_{F'} V'` -/

section Tensor
variable {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F] [Algebra F' F]
  {V' : Type*} [AddCommGroup V'] [Module F' V']

/-- The `σ`-component of the base change map: `b ⊗ y ↦ σ(b) • ι'_{σ|F'}(y)`. -/
def baseIota (H' : Herm F' V') (σ : F →+* ℝ) :
    TensorProduct F' F V' →ₗ[ℤ] H'.P (σ.comp (algebraMap F' F)) :=
  (TensorProduct.liftAddHom
      { toFun := fun a =>
          { toFun := fun y => σ a • H'.ι (σ.comp (algebraMap F' F)) y
            map_zero' := by simp
            map_add' := fun y z => by simp [smul_add] }
        map_zero' := by ext; simp
        map_add' := fun a b => by ext; simp [add_smul] }
      (fun r m n => by
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have := H'.ι_smul (σ.comp (algebraMap F' F)) r n
        simp only [RingHom.comp_apply] at this
        simp [Algebra.smul_def, this, mul_smul, smul_comm (σ ((algebraMap F' F) r))])).toIntLinearMap

theorem baseIota_tmul (H' : Herm F' V') (σ : F →+* ℝ) (b : F) (y : V') :
    baseIota H' σ (b ⊗ₜ[F'] y) = σ b • H'.ι (σ.comp (algebraMap F' F)) y := by
  simp [baseIota, TensorProduct.liftAddHom_tmul]

theorem baseIota_smul (H' : Herm F' V') (σ : F →+* ℝ) (a : F) (x : TensorProduct F' F V') :
    baseIota H' σ (a • x) = σ a • baseIota H' σ x := by
  induction x using TensorProduct.inductionOn with
  | tmul b y =>
    rw [TensorProduct.smul_tmul', baseIota_tmul, baseIota_tmul, smul_eq_mul, map_mul, mul_smul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- The metric on `F ⊗_{F'} V'` that has the form `h'_{σ|F'}` at every place `σ` of `F`. -/
def Herm.base (H' : Herm F' V') : Herm F (TensorProduct F' F V') where
  P σ := H'.P (σ.comp (algebraMap F' F))
  ι σ := baseIota H' σ
  ι_smul σ a x := baseIota_smul H' σ a x
  h σ := H'.h (σ.comp (algebraMap F' F))

/-- The `O_F`-lattice generated by `Y ⊗ 1`. -/
def tensorLat (Y : Submodule ℤ V') : Submodule ℤ (TensorProduct F' F V') :=
  Submodule.span ℤ {z | ∃ (a : 𝓞 F) (y : V'), y ∈ Y ∧ z = (a : F) ⊗ₜ[F'] y}

/-- The action of `g ∈ Gal(F/F')` on `F ⊗_{F'} V'` by `g ⊗ id`. -/
def galAct (g : F ≃ₐ[F'] F) : TensorProduct F' F V' →ₗ[ℤ] TensorProduct F' F V' :=
  (TensorProduct.map g.toLinearMap (LinearMap.id : V' →ₗ[F'] V')).toAddMonoidHom.toIntLinearMap

end Tensor

/-! ### Cited results used as hypotheses (named `Prop`s, never axioms) -/

/-- The generator `ζ_d + ζ_d^{-1}` of `E_d`, as an element of `E_d`. -/
def thetaE (d : ℕ) : Eplus d :=
  ⟨zetaC d + (zetaC d)⁻¹, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

/-- **Cited (classical).** Conductor-discriminant formula for cyclotomic fields:
`|Δ_{Q(ζ_c)}| = c^φ(c) / ∏_{p | c} p^(φ(c)/(p-1))`. Source: [5, Prop. 2.7]. -/
def DiscrCyc : Prop :=
  ∀ (c : ℕ) (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K], 0 < c →
    |(NumberField.discr K : ℝ)| =
      (c : ℝ) ^ Nat.totient c / ∏ p ∈ c.primeFactors, (p : ℝ) ^ (Nat.totient c / (p - 1))

/-- **Cited (classical).** `O_{Q(ζ_c)} = Z[ζ_c]`. Source: [5, Thm. 4.2]. -/
def RingIntCyc : Prop :=
  ∀ (c : ℕ) (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {c} ℚ K] (ζ : K),
    IsPrimitiveRoot ζ c → ∀ x : K, IsIntegral ℤ x → x ∈ Algebra.adjoin ℤ {ζ}

/-- **Cited (classical).** `O_{Q(ζ_d)^+} = Z[ζ_d + ζ_d^{-1}]`. Source: [5, Prop. 2.16]. -/
def RingIntReal : Prop :=
  ∀ d : ℕ, ∀ x : Eplus d, IsIntegral ℤ x → x ∈ Algebra.adjoin ℤ {thetaE d}

/-- **Cited ([1, Section 10]).** Every lattice has a canonical filtration. -/
def CanFiltExists : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (V : Type) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (H : Herm F V), H.Valid → ∀ M : Submodule ℤ V, IsLattice F M →
      ∃ (W : ℕ → Submodule ℤ V) (k : ℕ), H.IsCanFilt M W k

/-- **Cited ([1, Theorem 10.7], as used in the proof of Lemma 6(b)).** A saturated `O_F`-stable subgroup `S`
of a lattice `M` with `mu_min S > mu_max (M/S)` is a term of the canonical filtration of `M`. -/
def Thm107 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (V : Type) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (H : Herm F V), H.Valid → ∀ M S : Submodule ℤ V, IsLattice F M →
      IsSaturatedIn F M S → IsOStable F S → 0 < rk F S → rk F S < rk F M →
      H.muMaxQuot M S < H.muMin S → ∃ (W : ℕ → Submodule ℤ V) (k i : ℕ), H.IsCanFilt M W k ∧ W i = S

/-- **Cited ([1, Lemma 10.6], slope inequality, in the form used in the proofs of Lemmas 4(c) and 5).**
Let `f : X -> M` be an `F`-linear map of metrized spaces with extensions `f_σ` to the places and bounds
`h_M(f_σ p, f_σ p) <= B_σ^2 h_X(p, p)`, `X` a semistable lattice and `f(X) ⊆ M` with `f ≠ 0` on `X`.
Then `mu(X) <= mu_max(M) + mean_σ ln B_σ`. -/
def SlopeIneq : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (VX VM : Type) [AddCommGroup VX] [Module F VX]
    [FiniteDimensional F VX] [AddCommGroup VM] [Module F VM] [FiniteDimensional F VM]
    (HX : Herm F VX) (HM : Herm F VM), HX.Valid → HM.Valid →
    ∀ (X : Submodule ℤ VX) (M : Submodule ℤ VM), IsLattice F X → IsLattice F M → HX.Semistable X → 0 < rk F X →
    ∀ (f : VX →ₗ[F] VM) (fσ : ∀ σ, HX.P σ →ₗ[ℝ] HM.P σ),
      (∀ σ x, fσ σ (HX.ι σ x) = HM.ι σ (f x)) → (∀ x ∈ X, f x ∈ M) → (∃ x ∈ X, f x ≠ 0) →
      ∀ B : (F →+* ℝ) → ℝ, (∀ σ, 0 < B σ) →
        (∀ σ p, HM.h σ (fσ σ p) (fσ σ p) ≤ B σ ^ 2 * HX.h σ p p) →
        HX.slope X ≤ HM.muMax M + (1 / (Module.finrank ℚ F : ℝ)) * ∑ σ, Real.log (B σ)


/-- `F' ⊆ F` is a step of the chain of fields `E_d = Q(ζ_d + ζ_d^{-1})`: `F' ≅ E_{d'}`, `F ≅ E_d`, `d' ∣ d`, the
isomorphisms being compatible with the inclusion. -/
def ChainPair (F' F : Type) [Field F'] [NumberField F'] [Field F] [NumberField F] [Algebra F' F] : Prop :=
  ∃ (d' d : ℕ) (e' : F' ≃ₐ[ℚ] Eplus d') (e : F ≃ₐ[ℚ] Eplus d), d' ∣ d ∧
    ∀ x, ((e (algebraMap F' F x) : Eplus d) : ℂ) = ((e' x : Eplus d') : ℂ)

/-- The bounds `1/N ≤ c_F² ≤ 2` of Lemma 4(a) for the field `F`. -/
def CBounds (F : Type) [Field F] [NumberField F] : Prop :=
  1 / (Module.finrank ℚ F : ℝ) ≤ cF F ^ 2 ∧ cF F ^ 2 ≤ 2

end

end Targets

namespace Targets
open Classical in
/-- Non-vacuity: the standard lattice `Z^N` is `O_Q`-stable and finitely generated. -/
theorem intLat_isLattice (N : ℕ) : IsLattice ℚ (intLat N) := by
  refine ⟨fun a x hx => ?_, ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, ((z : ℚ)) = (a : ℚ) := ⟨Rat.ringOfIntegersEquiv a, by simp⟩
    rw [← hz, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ hx
  · exact Submodule.fg_span (Set.finite_range _)

end Targets
