import Mathlib
import Targets.LatDefs
import Units.L5Val

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

/-!
# Bases, ranks, Gram determinants, and sublattice bounds for Hermitian lattices

For a totally real number field `F`, a valid Hermitian metric `H` on a finite-dimensional
`F`-vector space `V`, and a lattice `M : Submodule ℤ V`:

* Every finitely generated `ℤ`-submodule of `V` has a finite `ℤ`-basis.
* If `M` is `O_F`-stable, its `ℤ`-rank equals `[F : ℚ] * rk F M`.
* The Gram matrix of a `ℤ`-basis of `M` is positive definite, and its determinant is independent
  of the choice of `ℤ`-basis.
* The Gram determinants of all sublattices `S ≤ M` are bounded below by a positive constant
  depending only on `H` and `M`, so degrees of sublattices are uniformly bounded above.
-/

open scoped BigOperators Matrix
open NumberField Module

namespace Targets

noncomputable section
open Classical

/-- Every element of a number field has a nonzero integer multiple in the ring of integers. -/
theorem exists_int_mul_mem_ringOfIntegers {F : Type*} [Field F] [NumberField F] (a : F) :
    ∃ (d : ℤ) (y : 𝓞 F), d ≠ 0 ∧ (d : F) * a = (y : F) := by
  obtain ⟨⟨_, d, hd, rfl⟩, ⟨y, hy⟩⟩ :=
    IsLocalization.exists_integer_multiple
      (Algebra.algebraMapSubmonoid (𝓞 F) (nonZeroDivisors ℤ)) a
  refine ⟨d, y, mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
  have hy' : (y : F) = (algebraMap (𝓞 F) F (algebraMap ℤ (𝓞 F) d)) * a := by
    simpa [Algebra.smul_def] using hy
  rw [hy', eq_intCast (algebraMap ℤ (𝓞 F)), map_intCast]

/-- Any `ℤ`-submodule of a finitely generated `ℤ`-submodule is finitely generated. -/
theorem fg_of_le_fg {V : Type*} [AddCommGroup V] {M S : Submodule ℤ V}
    (hM : M.FG) (hSM : S ≤ M) : S.FG := by
  have : Module.Finite ℤ M := Module.Finite.iff_fg.mpr hM
  have h1 : (S.comap M.subtype).FG := IsNoetherian.noetherian _
  have h2 := h1.map M.subtype
  rwa [Submodule.map_comap_subtype, inf_eq_right.mpr hSM] at h2

/-- A finitely generated `ℤ`-submodule of a vector space over a field of characteristic zero
admits a finite `ℤ`-basis. -/
theorem exists_isZBasisOf_of_fg {F : Type*} [Field F] [CharZero F]
    {V : Type*} [AddCommGroup V] [Module F V] {M : Submodule ℤ V} (hM : M.FG) :
    ∃ (n : ℕ) (b : Fin n → V), IsZBasisOf M b := by
  have : Module.IsTorsionFree ℤ V :=
    Module.IsTorsionFree.comap (Int.cast : ℤ → F)
      (fun z hz => by
        rw [isRegular_iff_ne_zero'] at hz ⊢
        exact_mod_cast hz)
      (fun z v => Int.cast_smul_eq_zsmul F z v)
  have : Module.IsTorsionFree ℤ M :=
    Function.Injective.moduleIsTorsionFree Subtype.val Subtype.val_injective (fun _ _ => rfl)
  have : Module.Finite ℤ M := Module.Finite.iff_fg.mpr hM
  let bs := Module.finBasis ℤ M
  refine ⟨_, fun i => (bs i : V), ?_, ?_⟩
  · exact bs.linearIndependent.map' M.subtype (by simp)
  · apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (bs i).2
    · intro x hx
      have h1 := bs.mem_span ⟨x, hx⟩
      have h2 := Submodule.apply_mem_span_image_of_mem_span M.subtype h1
      have e : (M.subtype '' Set.range bs) = Set.range fun i => (bs i : V) := by
        ext y; simp
      rwa [e] at h2

/-- Construct a `Module.Basis` of `M` from `IsZBasisOf M b`. -/
def IsZBasisOf.toBasis {V : Type*} [AddCommGroup V] {M : Submodule ℤ V}
    {n : ℕ} {b : Fin n → V} (hb : IsZBasisOf M b) : Module.Basis (Fin n) ℤ M :=
  Module.Basis.mk
    (v := fun i => ⟨b i, hb.2 ▸ Submodule.subset_span ⟨i, rfl⟩⟩)
    (LinearIndependent.of_comp M.subtype hb.1)
    (by
      have hmem : ∀ y ∈ Submodule.span ℤ (Set.range b), ∀ (hy : y ∈ M),
          (⟨y, hy⟩ : M) ∈
            Submodule.span ℤ (Set.range fun i => (⟨b i, hb.2 ▸ Submodule.subset_span ⟨i, rfl⟩⟩ : M)) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          intro _
          exact Submodule.subset_span ⟨i, rfl⟩
        | zero => intro _; exact Submodule.zero_mem _
        | add x y hx hy ihx ihy =>
          intro _
          exact Submodule.add_mem _ (ihx (hb.2 ▸ hx)) (ihy (hb.2 ▸ hy))
        | smul r x hx ih =>
          intro _
          exact Submodule.smul_mem _ r (ih (hb.2 ▸ hx))
      intro x _
      exact hmem x.1 (hb.2.symm ▸ x.2) x.2)

@[simp]
theorem IsZBasisOf.toBasis_apply {V : Type*} [AddCommGroup V] {M : Submodule ℤ V}
    {n : ℕ} {b : Fin n → V} (hb : IsZBasisOf M b) (i : Fin n) :
    (hb.toBasis i : V) = b i := by
  simp [IsZBasisOf.toBasis, Module.Basis.mk_apply]

/-- Two `ℤ`-bases of the same `ℤ`-submodule have the same cardinality. -/
theorem IsZBasisOf.card_eq {V : Type*} [AddCommGroup V] {M : Submodule ℤ V}
    {n m : ℕ} {b : Fin n → V} {b' : Fin m → V}
    (hb : IsZBasisOf M b) (hb' : IsZBasisOf M b') : n = m := by
  have h1 := Module.finrank_eq_card_basis hb.toBasis
  have h2 := Module.finrank_eq_card_basis hb'.toBasis
  simp only [Fintype.card_fin] at h1 h2
  exact h1.symm.trans h2

/-- For an `O_F`-stable subgroup `M`, the `ℚ`-span of `M` equals its `F`-span as sets. -/
theorem span_rat_eq_span_F {F : Type*} [Field F] [NumberField F]
    {V : Type*} [AddCommGroup V] [Module F V] [Module ℚ V] [IsScalarTower ℚ F V]
    (M : Submodule ℤ V) (hM : IsOStable F M) :
    (Submodule.span ℚ (M : Set V) : Set V) = (Submodule.span F (M : Set V) : Set V) := by
  ext x
  constructor
  · intro hx
    exact (Submodule.span_le_restrictScalars ℚ F (M : Set V)) hx
  · intro hx
    change x ∈ Submodule.span F (M : Set V) at hx
    change x ∈ Submodule.span ℚ (M : Set V)
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ ihy ihz => exact Submodule.add_mem _ ihy ihz
    | smul a y _ ihy =>
      obtain ⟨d, r, hd, hdr⟩ := exists_int_mul_mem_ringOfIntegers a
      have ha : a = algebraMap ℚ F (d : ℚ)⁻¹ * (r : F) := by
        have hdF : (d : F) ≠ 0 := by exact_mod_cast hd
        apply mul_left_cancel₀ hdF
        rw [hdr, ← mul_assoc, map_inv₀, map_intCast, mul_inv_cancel₀ hdF, one_mul]
      have hrmem : ∀ z ∈ Submodule.span ℚ (M : Set V), (r : F) • z ∈ Submodule.span ℚ (M : Set V) := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem u hu => exact Submodule.subset_span (hM r u hu)
        | zero => simp
        | add u v _ _ ihu ihv => rw [smul_add]; exact Submodule.add_mem _ ihu ihv
        | smul q u _ ihu =>
          have hcomm : (r : F) • (q • u) = q • ((r : F) • u) := by
            rw [← algebraMap_smul F q u, ← algebraMap_smul F q ((r : F) • u),
              smul_smul, smul_smul, mul_comm]
          rw [hcomm]
          exact Submodule.smul_mem _ q ihu
      have hsm : a • y = (d : ℚ)⁻¹ • ((r : F) • y) := by
        rw [ha, mul_smul, algebraMap_smul]
      rw [hsm]
      exact Submodule.smul_mem _ (d : ℚ)⁻¹ (hrmem y ihy)

/-- For an `O_F`-stable subgroup `M` with a `ℤ`-basis of length `n`, `n = [F : ℚ] * rk F M`. -/
theorem zbasis_card_eq_finrank_mul_rk {F : Type*} [Field F] [NumberField F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {M : Submodule ℤ V} (hM : IsOStable F M) {n : ℕ} {b : Fin n → V} (hb : IsZBasisOf M b) :
    n = Module.finrank ℚ F * rk F M := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ F)
  have : IsScalarTower ℚ F V := IsScalarTower.rat
  have : IsScalarTower ℤ ℚ V := ⟨fun z q x => by
    show algebraMap ℚ F (z • q) • x = z • (algebraMap ℚ F q • x)
    rw [zsmul_eq_mul, map_mul, map_intCast, mul_smul, Int.cast_smul_eq_zsmul]⟩
  have hliQ : LinearIndependent ℚ b := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hb.1
  have hspQ : Submodule.span ℚ (M : Set V) = Submodule.span ℚ (Set.range b) := by
    rw [← hb.2, Submodule.span_span_of_tower ℤ ℚ]
  have hdimQ : Module.finrank ℚ (Submodule.span ℚ (M : Set V)) = n := by
    rw [hspQ, finrank_span_eq_card hliQ, Fintype.card_fin]
  have hspEq : Submodule.span ℚ (M : Set V) = (Submodule.span F (M : Set V)).restrictScalars ℚ := by
    ext x
    exact Set.ext_iff.mp (span_rat_eq_span_F M hM) x
  have hmul := Module.finrank_mul_finrank ℚ F (Submodule.span F (M : Set V))
  rw [← hdimQ, hspEq]
  exact hmul.symm

/-- The zero subgroup has rank zero. -/
theorem rk_bot {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] :
    rk F (⊥ : Submodule ℤ V) = 0 := by
  unfold rk
  have h : Submodule.span F ((⊥ : Submodule ℤ V) : Set V) = ⊥ := by
    apply le_antisymm
    · rw [Submodule.span_le]; intro x hx; simpa using hx
    · exact bot_le
  rw [h, finrank_bot]

/-- The Gram matrix of a family of vectors for the form `∑ σ, H.h σ`. -/
def Herm.gramMat {F : Type*} [Field F] [NumberField F] {V : Type*} [AddCommGroup V] [Module F V]
    (H : Herm F V) {n : ℕ} (b : Fin n → V) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n => ∑ σ : F →+* ℝ, H.h σ (H.ι σ (b i)) (H.ι σ (b j))

theorem Herm.gramDet_eq_det_gramMat {F : Type*} [Field F] [NumberField F] {V : Type*}
    [AddCommGroup V] [Module F V] (H : Herm F V) {n : ℕ} (b : Fin n → V) :
    H.gramDet b = (H.gramMat b).det :=
  rfl

/-- Change-of-basis formula for the Gram matrix under an integer matrix transformation. -/
theorem Herm.gramMat_change {F : Type*} [Field F] [NumberField F] {V : Type*}
    [AddCommGroup V] [Module F V] (H : Herm F V) {k n : ℕ}
    (b : Fin n → V) (c : Fin k → V) (A : Matrix (Fin k) (Fin n) ℤ)
    (hc : ∀ i, c i = ∑ j, A i j • b j) :
    H.gramMat c = A.map (Int.cast : ℤ → ℝ) * H.gramMat b * (A.map (Int.cast : ℤ → ℝ)).transpose := by
  ext i j
  simp only [Herm.gramMat, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.transpose_apply]
  have hι : ∀ (σ : F →+* ℝ) (p : Fin k), H.ι σ (c p) = ∑ r, (A p r : ℝ) • H.ι σ (b r) := by
    intro σ p
    rw [hc p, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_zsmul, Int.cast_smul_eq_zsmul ℝ]
  calc ∑ σ : F →+* ℝ, H.h σ (H.ι σ (c i)) (H.ι σ (c j))
      = ∑ σ : F →+* ℝ, ∑ r : Fin n, ∑ s : Fin n,
          (A i r : ℝ) * (A j s : ℝ) * H.h σ (H.ι σ (b r)) (H.ι σ (b s)) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [hι σ i, hι σ j]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ s : Fin n,
          (∑ r : Fin n, (A i r : ℝ) * ∑ σ : F →+* ℝ, H.h σ (H.ι σ (b r)) (H.ι σ (b s))) *
            (A j s : ℝ) := by
        rw [Finset.sum_comm]
        trans ∑ r : Fin n, ∑ s : Fin n, ∑ σ : F →+* ℝ,
            (A i r : ℝ) * (A j s : ℝ) * H.h σ (H.ι σ (b r)) (H.ι σ (b s))
        · exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => by ring

/-- The Gram determinant of a `ℤ`-submodule is independent of the choice of `ℤ`-basis. -/
theorem Herm.gramDet_eq_of_isZBasisOf {F : Type*} [Field F] [NumberField F] {V : Type*}
    [AddCommGroup V] [Module F V] (H : Herm F V) {M : Submodule ℤ V}
    {n m : ℕ} {b : Fin n → V} {b' : Fin m → V}
    (hb : IsZBasisOf M b) (hb' : IsZBasisOf M b') :
    H.gramDet b = H.gramDet b' := by
  have hnm : n = m := hb.card_eq hb'
  subst hnm
  let B := hb.toBasis
  let B' := hb'.toBasis
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i k => B.repr (B' i) k
  let W : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i k => B'.repr (B i) k
  have hc : ∀ i, b' i = ∑ k, U i k • b k := by
    intro i
    have hsum : B' i = ∑ k, B.repr (B' i) k • B k := (B.sum_repr (B' i)).symm
    have hval := congrArg M.subtype hsum
    rw [map_sum] at hval
    simpa only [U, B, B', Matrix.of_apply, map_zsmul, Submodule.coe_subtype,
      IsZBasisOf.toBasis_apply] using hval
  have hUW : U * W = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, U, W, Matrix.of_apply]
    have h1 : B'.repr (∑ k, B.repr (B' i) k • B k) j = B'.repr (B' i) j := by
      rw [B.sum_repr]
    rw [map_sum, Finset.sum_apply'] at h1
    simp only [map_zsmul, Finsupp.smul_apply, smul_eq_mul] at h1
    rw [h1, B'.repr_self, Finsupp.single_apply]
  have hdet : U.det * W.det = 1 := by
    rw [← Matrix.det_mul, hUW, Matrix.det_one]
  have hdet_sq : (U.det : ℝ) ^ 2 = 1 := by
    have h1 : U.det.natAbs * W.det.natAbs = 1 := by
      rw [← Int.natAbs_mul, hdet]; rfl
    have h2 : U.det.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right h1
    have h3 : (U.det : ℤ) ^ 2 = 1 := by
      rw [← Int.natAbs_sq, h2]; norm_num
    exact_mod_cast h3
  rw [Herm.gramDet_eq_det_gramMat, Herm.gramDet_eq_det_gramMat, H.gramMat_change b b' U hc,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← Int.cast_det]
  rw [show (U.det : ℝ) * (H.gramMat b).det * (U.det : ℝ) = (U.det : ℝ) ^ 2 * (H.gramMat b).det by ring,
    hdet_sq, one_mul]

/-- Formula for `Herm.deg` evaluated on any `ℤ`-basis of `M`. -/
theorem Herm.deg_eq_of_isZBasisOf {F : Type*} [Field F] [NumberField F] {V : Type*}
    [AddCommGroup V] [Module F V] (H : Herm F V) {M : Submodule ℤ V}
    {n : ℕ} {b : Fin n → V} (hb : IsZBasisOf M b) :
    H.deg M = -(1 / (Module.finrank ℚ F : ℝ)) *
      (1 / 2 * Real.log |H.gramDet b| -
        (rk F M : ℝ) / 2 * Real.log |(NumberField.discr F : ℝ)|) := by
  have hex : ∃ (k : ℕ) (c : Fin k → V), IsZBasisOf M c := ⟨n, b, hb⟩
  unfold Herm.deg
  rw [dite_eq_left hex]
  have heq : H.gramDet hex.choose_spec.choose = H.gramDet b :=
    H.gramDet_eq_of_isZBasisOf hex.choose_spec.choose_spec hb
  rw [heq]

/-- The degree of the zero subgroup is zero. -/
theorem Herm.deg_bot {F : Type*} [Field F] [NumberField F] {V : Type*}
    [AddCommGroup V] [Module F V] (H : Herm F V) : H.deg ⊥ = 0 := by
  have hb : IsZBasisOf (⊥ : Submodule ℤ V) (Fin.elim0 : Fin 0 → V) := by
    refine ⟨linearIndependent_empty_type, ?_⟩
    simp
  rw [H.deg_eq_of_isZBasisOf hb, rk_bot]
  have hg : H.gramDet (Fin.elim0 : Fin 0 → V) = 1 := by
    simp [Herm.gramDet]
  rw [hg]
  simp

/-- Evaluation of `realEquivComplex` on a real embedding. -/
theorem realEquivComplex_apply {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (σ : F →+* ℝ) (x : F) : (realEquivComplex F σ) x = (σ x : ℂ) := by
  change (Complex.ofRealHom.comp σ) x = (σ x : ℂ)
  simp

/-- For a totally real number field `F`, the real embeddings matrix of a `ℚ`-basis is
invertible, so no nontrivial `ℝ`-linear combination of its rows vanishes at all real places. -/
theorem real_embeddings_linearIndependent {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {N : ℕ} (eF : Module.Basis (Fin N) ℚ F) (r : Fin N → ℝ)
    (hr : ∀ σ : F →+* ℝ, ∑ k : Fin N, r k * σ (eF k) = 0) : r = 0 := by
  have hN : N = Module.finrank ℚ F := by
    have := Module.finrank_eq_card_basis eF
    simpa using this.symm
  have hcard : Fintype.card (Fin N) = Fintype.card (F →+* ℝ) := by
    rw [Fintype.card_fin, card_places_real, hN]
  let eR : Fin N ≃ (F →+* ℝ) := Fintype.equivOfCardEq hcard
  let eC : Fin N ≃ (F →ₐ[ℚ] ℂ) := (eR.trans (realEquivComplex F)).trans (RingHom.equivRatAlgHom F ℂ)
  let E : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun k j => eR j (eF k)
  have hmap : E.map Complex.ofRealHom = Algebra.embeddingsMatrixReindex ℚ ℂ eF eC := by
    ext k j
    simp [E, eC, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, realEquivComplex_apply]
  have hsq := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ eF eC
  have hdiscr_ne : algebraMap ℚ ℂ (Algebra.discr ℚ eF) ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℚ ℂ) (RingHom.injective _)).mpr
      (Algebra.discr_not_zero_of_basis ℚ eF)
  have hdetC : (Algebra.embeddingsMatrixReindex ℚ ℂ eF eC).det ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hsq
    exact hdiscr_ne hsq
  have hdetR : E.det ≠ 0 := by
    intro h0
    apply hdetC
    rw [← hmap, ← RingHom.mapMatrix_apply, ← Complex.ofRealHom.map_det, h0, map_zero]
  have hu : IsUnit E := (Matrix.isUnit_iff_isUnit_det E).mpr (isUnit_iff_ne_zero.mpr hdetR)
  obtain ⟨Einv, hEinv⟩ := hu.exists_right_inv
  have hvec : r ᵥ* E = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, E, Matrix.of_apply, Pi.zero_apply]
    exact hr (eR j)
  calc r = r ᵥ* 1 := (Matrix.vecMul_one r).symm
    _ = r ᵥ* (E * Einv) := by rw [hEinv]
    _ = (r ᵥ* E) ᵥ* Einv := (Matrix.vecMul_vecMul r E Einv).symm
    _ = 0 ᵥ* Einv := by rw [hvec]
    _ = 0 := Matrix.zero_vecMul Einv

/-- For a valid Hermitian metric `H` over a totally real number field `F`, any `ℤ`-linearly
independent finite family in `V` maps to an `ℝ`-linearly independent family in `∏ σ, H.P σ`. -/
theorem Herm.iota_linearIndependent_real {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) {n : ℕ} {b : Fin n → V} (hb : LinearIndependent ℤ b)
    (c : Fin n → ℝ) (hc : ∀ σ : F →+* ℝ, ∑ i : Fin n, c i • H.ι σ (b i) = 0) : c = 0 := by
  obtain ⟨-, -, hspan, hdim, -⟩ := hH
  let : Module ℚ V := Module.compHom V (algebraMap ℚ F)
  have : IsScalarTower ℚ F V := IsScalarTower.rat
  have : IsScalarTower ℤ ℚ V := ⟨fun z q x => by
    show algebraMap ℚ F (z • q) • x = z • (algebraMap ℚ F q • x)
    rw [zsmul_eq_mul, map_mul, map_intCast, mul_smul, Int.cast_smul_eq_zsmul]⟩
  let eV := Module.finBasis F V
  let eF := Module.finBasis ℚ F
  have hι_rat : ∀ (σ : F →+* ℝ) (q : ℚ) (v : V), H.ι σ (q • v) = (q : ℝ) • H.ι σ v := by
    intro σ q v
    change H.ι σ (algebraMap ℚ F q • v) = (q : ℝ) • H.ι σ v
    rw [H.ι_smul, eq_ratCast (algebraMap ℚ F), map_ratCast]
  have hli_place : ∀ σ : F →+* ℝ, LinearIndependent ℝ (fun l => H.ι σ (eV l)) := by
    intro σ
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · refine le_of_eq_of_le (hspan σ).symm ?_
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨y, rfl⟩
      rw [← eV.sum_repr y, map_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [H.ι_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · rw [hdim σ]; simp
  have hli_prod : ∀ R : Fin (Module.finrank ℚ F) × Fin (Module.finrank F V) → ℝ,
      (∀ σ : F →+* ℝ, ∑ p, R p • H.ι σ (eF p.1 • eV p.2) = 0) → R = 0 := by
    intro R hR
    have hcoeff : ∀ (l : Fin (Module.finrank F V)) (σ : F →+* ℝ),
        ∑ k, R (k, l) * σ (eF k) = 0 := by
      intro l σ
      have h0 : ∑ l', (∑ k, R (k, l') * σ (eF k)) • H.ι σ (eV l') = 0 := by
        have h1 := hR σ
        rw [Fintype.sum_prod_type_right] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [H.ι_smul, smul_smul]
      exact Fintype.linearIndependent_iff.mp (hli_place σ) _ h0 l
    funext ⟨k, l⟩
    have := real_embeddings_linearIndependent eF (fun k' => R (k', l)) (hcoeff l)
    exact congrFun this k
  let q : Fin n → Fin (Module.finrank ℚ F) × Fin (Module.finrank F V) → ℚ :=
    fun i p => eF.repr (eV.repr (b i) p.2) p.1
  have hb_exp : ∀ i : Fin n, b i = ∑ p, q i p • (eF p.1 • eV p.2) := by
    intro i
    rw [Fintype.sum_prod_type_right]
    conv_lhs => rw [← eV.sum_repr (b i)]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_lhs => rw [← eF.sum_repr (eV.repr (b i) l)]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_assoc]
  have hR0 : ∀ p, ∑ i : Fin n, c i * (q i p : ℝ) = 0 := by
    have := hli_prod (fun p => ∑ i : Fin n, c i * (q i p : ℝ)) (fun σ => by
      have h0 := hc σ
      rw [← h0]
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [hb_exp i, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hι_rat, smul_smul])
    intro p
    exact congrFun this p
  have hliQ : LinearIndependent ℚ b := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hb
  let T : (Fin n → ℚ) →ₗ[ℚ] V :=
    { toFun := fun f => ∑ i, f i • b i
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by simp [Finset.smul_sum, smul_smul] }
  have hker : LinearMap.ker T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    funext i
    exact Fintype.linearIndependent_iff.mp hliQ f hf i
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective hker
  have hSb : ∀ i j : Fin n, S (b i) j = if i = j then 1 else 0 := by
    intro i j
    have h1 := LinearMap.congr_fun hS (Pi.single i (1 : ℚ))
    simp only [LinearMap.comp_apply, LinearMap.id_apply, T, LinearMap.coe_mk, AddHom.coe_mk] at h1
    have hsum : ∑ k : Fin n, (Pi.single i (1 : ℚ) : Fin n → ℚ) k • b k = b i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum] at h1
    have h2 := congrFun h1 j
    by_cases hij : i = j
    · subst hij; simpa using h2
    · simpa [hij, Pi.single_eq_of_ne (Ne.symm hij)] using h2
  funext j
  have hsum_zero : ∑ p, (∑ i : Fin n, c i * (q i p : ℝ)) * (S (eF p.1 • eV p.2) j : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [hR0 p, zero_mul]
  have hswap : ∑ p, (∑ i : Fin n, c i * (q i p : ℝ)) * (S (eF p.1 • eV p.2) j : ℝ) =
      ∑ i : Fin n, c i * ((∑ p, q i p * S (eF p.1 • eV p.2) j : ℚ) : ℝ) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hswap] at hsum_zero
  have hinner : ∀ i : Fin n, ∑ p, q i p * S (eF p.1 • eV p.2) j = if i = j then 1 else 0 := by
    intro i
    rw [← hSb i j]
    conv_rhs => rw [hb_exp i, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hinner] at hsum_zero
  have hcollapse : ∑ i : Fin n, c i * (((if i = j then (1 : ℚ) else 0 : ℚ)) : ℝ) = c j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rwa [hcollapse] at hsum_zero

/-- For a valid Hermitian metric `H` over a totally real number field `F`, the Gram matrix of
any `ℤ`-linearly independent finite family is positive definite. -/
theorem Herm.gramMat_posDef {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) {n : ℕ} {b : Fin n → V} (hb : LinearIndependent ℤ b) :
    (H.gramMat b).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Herm.gramMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun σ _ => hH.1 σ _ _
  · intro c hc
    have hquad : star c ⬝ᵥ (H.gramMat b *ᵥ c) =
        ∑ σ : F →+* ℝ, H.h σ (∑ i, c i • H.ι σ (b i)) (∑ j, c j • H.ι σ (b j)) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Herm.gramMat, Matrix.of_apply]
      calc ∑ i : Fin n, c i * ∑ j : Fin n, (∑ σ : F →+* ℝ, H.h σ (H.ι σ (b i)) (H.ι σ (b j))) * c j
          = ∑ i : Fin n, ∑ j : Fin n, ∑ σ : F →+* ℝ,
              c i * c j * H.h σ (H.ι σ (b i)) (H.ι σ (b j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => by ring
        _ = ∑ σ : F →+* ℝ, ∑ i : Fin n, ∑ j : Fin n,
              c i * c j * H.h σ (H.ι σ (b i)) (H.ι σ (b j)) := by
            trans ∑ i : Fin n, ∑ σ : F →+* ℝ, ∑ j : Fin n,
                c i * c j * H.h σ (H.ι σ (b i)) (H.ι σ (b j))
            · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ σ : F →+* ℝ, H.h σ (∑ i, c i • H.ι σ (b i)) (∑ j, c j • H.ι σ (b j)) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hquad]
    have hex : ∃ σ : F →+* ℝ, ∑ i, c i • H.ι σ (b i) ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (H.iota_linearIndependent_real hH hb c h)
    obtain ⟨σ0, hσ0⟩ := hex
    refine Finset.sum_pos' (fun σ _ => ?_) ⟨σ0, Finset.mem_univ _, hH.2.1 σ0 _ hσ0⟩
    by_cases h0 : ∑ i, c i • H.ι σ (b i) = 0
    · simp [h0]
    · exact (hH.2.1 σ _ h0).le

/-- The Gram determinant of any `ℤ`-linearly independent finite family is strictly positive. -/
theorem Herm.gramDet_pos {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) {n : ℕ} {b : Fin n → V} (hb : LinearIndependent ℤ b) :
    0 < H.gramDet b :=
  (H.gramMat_posDef hH hb).det_pos

/-- Monotonicity of the determinant in the positive semidefinite order for positive definite real matrices. -/
theorem det_le_of_posDef_sub_posSemidef {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (hB : B.PosDef) (hAB : (A - B).PosSemidef) : B.det ≤ A.det := by
  let U : Matrix (Fin k) (Fin k) ℝ := hB.isHermitian.eigenvectorUnitary
  let μ : Fin k → ℝ := hB.isHermitian.eigenvalues
  have hμ : ∀ i, 0 < μ i := fun i => hB.eigenvalues_pos i
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun i => (Real.sqrt (μ i))⁻¹)
  let S : Matrix (Fin k) (Fin k) ℝ := U * D
  have hUD : Uᴴ * B * U = Matrix.diagonal μ := by
    have h1 := hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_star_apply, U, μ, Matrix.star_eq_conjTranspose] using h1
  have hD_herm : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hSBS : Sᴴ * B * S = 1 := by
    have hS_conj : Sᴴ = D * Uᴴ := by
      rw [show S = U * D from rfl, Matrix.conjTranspose_mul, hD_herm]
    calc Sᴴ * B * S = D * (Uᴴ * B * U) * D := by
          rw [hS_conj, show S = U * D from rfl]
          simp only [Matrix.mul_assoc]
      _ = D * Matrix.diagonal μ * D := by rw [hUD]
      _ = Matrix.diagonal (fun i => (Real.sqrt (μ i))⁻¹ * μ i * (Real.sqrt (μ i))⁻¹) := by
          simp [D, Matrix.diagonal_mul_diagonal, mul_assoc]
      _ = 1 := by
          rw [← Matrix.diagonal_one]
          congr 1
          funext i
          have hs : Real.sqrt (μ i) ≠ 0 := (Real.sqrt_pos.mpr (hμ i)).ne'
          have hsq : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt (hμ i).le
          field_simp [hs]
          linarith
  let C : Matrix (Fin k) (Fin k) ℝ := Sᴴ * A * S
  have hC1 : (C - 1).PosSemidef := by
    have hsub : C - 1 = Sᴴ * (A - B) * S := by
      rw [← hSBS]
      simp [C, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    exact hAB.conjTranspose_mul_mul_same S
  have hC_herm : C.IsHermitian := by
    have h1 : C = 1 + (C - 1) := by abel
    rw [h1]
    exact Matrix.isHermitian_one.add hC1.isHermitian
  have heig : ∀ i : Fin k, 1 ≤ hC_herm.eigenvalues i := by
    intro i
    have heq := hC_herm.eigenvalues_eq i
    simp only [RCLike.re_to_real] at heq
    rw [heq]
    set v : Fin k → ℝ := ⇑(hC_herm.eigenvectorBasis i)
    have hCv : C *ᵥ v = v + (C - 1) *ᵥ v := by
      have h1 : C = 1 + (C - 1) := by abel
      conv_lhs => rw [h1, Matrix.add_mulVec, Matrix.one_mulVec]
    rw [hCv, dotProduct_add]
    have hv1 : star v ⬝ᵥ v = 1 := by
      have hinner : inner ℝ (hC_herm.eigenvectorBasis i) (hC_herm.eigenvectorBasis i) = 1 := by
        rw [real_inner_self_eq_norm_sq, hC_herm.eigenvectorBasis.orthonormal.1 i, one_pow]
      have h2 := EuclideanSpace.inner_eq_star_dotProduct
        (hC_herm.eigenvectorBasis i) (hC_herm.eigenvectorBasis i)
      rw [hinner, dotProduct_comm] at h2
      exact h2.symm
    have hv2 : 0 ≤ star v ⬝ᵥ ((C - 1) *ᵥ v) := hC1.dotProduct_mulVec_nonneg v
    linarith
  have hC_det : 1 ≤ C.det := by
    rw [hC_herm.det_eq_prod_eigenvalues]
    exact Finset.one_le_prod₀ fun i _ => heig i
  have hSdetB : S.det ^ 2 * B.det = 1 := by
    have h1 := congrArg Matrix.det hSBS
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, Matrix.det_one] at h1
    nlinarith
  have hSdetA : S.det ^ 2 * A.det = C.det := by
    simp only [C, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial]
    ring
  have hSpos : 0 < S.det ^ 2 := by
    have hBpos : 0 < B.det := hB.det_pos
    nlinarith
  have hmul : S.det ^ 2 * B.det ≤ S.det ^ 2 * A.det := by linarith
  exact le_of_mul_le_mul_left hmul hSpos

/-- Every positive definite real matrix dominates a positive scalar multiple of the identity. -/
theorem exists_pos_smul_one_le_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ r : ℝ, 0 < r ∧ (G - r • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, one_pos, ?_⟩
    exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i; exact i.elim0)
      (fun x => by simp [dotProduct])
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      exact ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let μ : Fin n → ℝ := hG.isHermitian.eigenvalues
    let r : ℝ := Finset.univ.inf' hne μ
    have hr_pos : 0 < r := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hG.eigenvalues_pos i
    have hr_le : ∀ i, r ≤ μ i := fun i => Finset.inf'_le μ (Finset.mem_univ i)
    refine ⟨r, hr_pos, ?_⟩
    let U : Matrix (Fin n) (Fin n) ℝ := hG.isHermitian.eigenvectorUnitary
    have hspec : G = U * Matrix.diagonal μ * Uᴴ := by
      have h1 := hG.isHermitian.spectral_theorem
      simpa [Unitary.conjStarAlgAut_apply, U, μ, Matrix.star_eq_conjTranspose] using h1
    have hUU : U * Uᴴ = 1 := by
      have := Unitary.coe_mul_star_self hG.isHermitian.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose] using this
    have hsub : G - r • (1 : Matrix (Fin n) (Fin n) ℝ) =
        U * Matrix.diagonal (fun i => μ i - r) * Uᴴ := by
      have hr1 : r • (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ => r) * Uᴴ := by
        rw [Matrix.mul_assoc, ← Matrix.smul_eq_diagonal_mul, Matrix.mul_smul, hUU]
      rw [hspec, hr1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hsub]
    have hdiag : (Matrix.diagonal (fun i => μ i - r)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact sub_nonneg.mpr (hr_le i)
    exact hdiag.mul_mul_conjTranspose_same U

/-- Uniform positive lower bound on the Gram determinants of all `ℤ`-submodules `S ≤ M`. -/
theorem Herm.exists_gramDet_lower_bound {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) (M : Submodule ℤ V) (hM : M.FG) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : Submodule ℤ V), S ≤ M →
      ∀ (k : ℕ) (c : Fin k → V), IsZBasisOf S c → δ ≤ H.gramDet c := by
  obtain ⟨n, b, hb⟩ := exists_isZBasisOf_of_fg (F := F) hM
  obtain ⟨r, hr_pos, hr_psd⟩ := exists_pos_smul_one_le_posDef (H.gramMat_posDef hH hb.1)
  let r0 : ℝ := min 1 r
  have hr0_pos : 0 < r0 := lt_min one_pos hr_pos
  have hr0_le1 : r0 ≤ 1 := min_le_left _ _
  have hr0_ler : r0 ≤ r := min_le_right _ _
  refine ⟨r0 ^ n, pow_pos hr0_pos n, ?_⟩
  intro S hSM k c hc
  let B := hb.toBasis
  let A : Matrix (Fin k) (Fin n) ℤ := Matrix.of fun i j => B.repr ⟨c i, hSM (hc.2 ▸ Submodule.subset_span ⟨i, rfl⟩)⟩ j
  have hc_exp : ∀ i, c i = ∑ j, A i j • b j := by
    intro i
    have hsum := (B.sum_repr ⟨c i, hSM (hc.2 ▸ Submodule.subset_span ⟨i, rfl⟩)⟩).symm
    have hval := congrArg M.subtype hsum
    rw [map_sum] at hval
    simpa only [A, B, Matrix.of_apply, map_zsmul, Submodule.coe_subtype,
      IsZBasisOf.toBasis_apply] using hval
  let AR : Matrix (Fin k) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let AQ : Matrix (Fin k) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  have hAQ_inj : Function.Injective AQ.vecMul := by
    intro f g hfg
    dsimp only at hfg
    have hdiff : (f - g) ᵥ* AQ = 0 := by
      rw [Matrix.sub_vecMul, hfg, sub_self]
    have hfg0 : f - g = 0 := by
      let : Module ℚ V := Module.compHom V (algebraMap ℚ F)
      have : IsScalarTower ℤ ℚ V := ⟨fun z q x => by
        show algebraMap ℚ F (z • q) • x = z • (algebraMap ℚ F q • x)
        rw [zsmul_eq_mul, map_mul, map_intCast, mul_smul, Int.cast_smul_eq_zsmul]⟩
      have hliQ : LinearIndependent ℚ c := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hc.1
      have hsum0 : ∑ i, (f - g) i • c i = 0 := by
        calc ∑ i, (f - g) i • c i
            = ∑ i, (f - g) i • ∑ j, A i j • b j := by
              refine Finset.sum_congr rfl fun i _ => by rw [hc_exp i]
          _ = ∑ j, (∑ i, (f - g) i * (A i j : ℚ)) • b j := by
              simp_rw [Finset.smul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]
          _ = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              have hj := congrFun hdiff j
              simp only [Matrix.vecMul, dotProduct, AQ, Matrix.map_apply, Pi.zero_apply] at hj
              rw [hj, zero_smul]
      funext i
      exact Fintype.linearIndependent_iff.mp hliQ (f - g) hsum0 i
    exact sub_eq_zero.mp hfg0
  let TQ : (Fin k → ℚ) →ₗ[ℚ] (Fin n → ℚ) := Matrix.vecMulLinear AQ
  have hkerQ : LinearMap.ker TQ = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact hAQ_inj
  obtain ⟨LQ, hLQ⟩ := TQ.exists_leftInverse_of_injective hkerQ
  let PQ : Matrix (Fin n) (Fin k) ℚ := Matrix.of fun j l => LQ (Pi.single j 1) l
  have hAQPQ : AQ * PQ = 1 := by
    ext i l
    have h1 := congrFun (LinearMap.congr_fun hLQ (Pi.single i (1 : ℚ))) l
    simp only [LinearMap.comp_apply, LinearMap.id_apply, TQ, Matrix.vecMulLinear_apply] at h1
    have hv : Pi.single i (1 : ℚ) ᵥ* AQ = ∑ j : Fin n, AQ i j • Pi.single j (1 : ℚ) := by
      ext j
      simp [Matrix.vecMul, dotProduct, Pi.single_apply, Finset.sum_apply]
    rw [hv, map_sum] at h1
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [PQ, Pi.single_apply, eq_comm] using h1
  have hAR_inj : Function.Injective AR.vecMul := by
    let PR : Matrix (Fin n) (Fin k) ℝ := PQ.map (Rat.cast : ℚ → ℝ)
    have hARPR : AR * PR = 1 := by
      have h1 : AQ.map (Rat.cast : ℚ → ℝ) = AR := by
        ext i j; simp [AQ, AR]
      have h2 := congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) hAQPQ
      rw [← h1]
      have hmul : (AQ * PQ).map (Rat.cast : ℚ → ℝ) =
          AQ.map (Rat.cast : ℚ → ℝ) * PQ.map (Rat.cast : ℚ → ℝ) := by
        ext i l; simp [Matrix.mul_apply]
      rw [← hmul, h2]
      ext i l; by_cases hil : i = l <;> simp [Matrix.one_apply, hil]
    intro v w hvw
    dsimp only at hvw
    calc v = v ᵥ* 1 := (Matrix.vecMul_one v).symm
      _ = v ᵥ* (AR * PR) := by rw [hARPR]
      _ = (v ᵥ* AR) ᵥ* PR := (Matrix.vecMul_vecMul v AR PR).symm
      _ = (w ᵥ* AR) ᵥ* PR := by rw [hvw]
      _ = w ᵥ* (AR * PR) := Matrix.vecMul_vecMul w AR PR
      _ = w ᵥ* 1 := by rw [hARPR]
      _ = w := Matrix.vecMul_one w
  have hkn : k ≤ n := by
    have hle := LinearMap.finrank_le_finrank_of_injective (f := TQ) hAQ_inj
    simpa using hle
  have hAA_pd : (AR * ARᴴ).PosDef := Matrix.PosDef.mul_conjTranspose_self AR hAR_inj
  have hrAA_pd : (r • (AR * ARᴴ)).PosDef := hAA_pd.smul hr_pos
  have hsub_psd : (H.gramMat c - r • (AR * ARᴴ)).PosSemidef := by
    have heq : H.gramMat c - r • (AR * ARᴴ) =
        AR * (H.gramMat b - r • (1 : Matrix (Fin n) (Fin n) ℝ)) * ARᴴ := by
      rw [H.gramMat_change b c A hc_exp]
      have htr : AR.transpose = ARᴴ := by
        ext i j; simp [Matrix.conjTranspose_apply]
      rw [htr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [heq]
    exact hr_psd.mul_mul_conjTranspose_same AR
  have hdet_le := det_le_of_posDef_sub_posSemidef hrAA_pd hsub_psd
  rw [Matrix.det_smul, Fintype.card_fin] at hdet_le
  have hAA_int : ((A * A.transpose).det : ℝ) = (AR * ARᴴ).det := by
    rw [Int.cast_det]
    congr 1
    ext i j
    simp [AR, Matrix.mul_apply]
  have hAA_ge1 : (1 : ℝ) ≤ (AR * ARᴴ).det := by
    have hpos : (0 : ℝ) < ((A * A.transpose).det : ℝ) := hAA_int.symm ▸ hAA_pd.det_pos
    have hint : (0 : ℤ) < (A * A.transpose).det := by exact_mod_cast hpos
    have h1 : (1 : ℤ) ≤ (A * A.transpose).det := by omega
    rw [← hAA_int]
    exact_mod_cast h1
  have hrk_le : r ^ k ≤ H.gramDet c := by
    rw [Herm.gramDet_eq_det_gramMat]
    calc r ^ k = r ^ k * 1 := (mul_one _).symm
      _ ≤ r ^ k * (AR * ARᴴ).det := mul_le_mul_of_nonneg_left hAA_ge1 (pow_nonneg hr_pos.le k)
      _ ≤ (H.gramMat c).det := hdet_le
  calc r0 ^ n ≤ r0 ^ k := pow_le_pow_of_le_one hr0_pos.le hr0_le1 hkn
    _ ≤ r ^ k := pow_le_pow_left₀ hr0_pos.le hr0_ler k
    _ ≤ H.gramDet c := hrk_le

/-- Uniform upper bound on the degrees of all `ℤ`-submodules of a finitely generated lattice `M`. -/
theorem Herm.exists_deg_upper_bound {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) (M : Submodule ℤ V) (hM : M.FG) :
    ∃ C : ℝ, ∀ S : Submodule ℤ V, S ≤ M → H.deg S ≤ C := by
  obtain ⟨δ, hδ_pos, hδ⟩ := H.exists_gramDet_lower_bound hH M hM
  have hN_pos : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ F)
  have hD_ge1 : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
    have hne : NumberField.discr F ≠ 0 := NumberField.discr_ne_zero F
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs hne
    exact_mod_cast h1
  have hlogD_nonneg : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := Real.log_nonneg hD_ge1
  refine ⟨-(1 / (Module.finrank ℚ F : ℝ)) * (1 / 2 * Real.log δ) +
      (Module.finrank F V : ℝ) / (2 * (Module.finrank ℚ F : ℝ)) *
        Real.log |(NumberField.discr F : ℝ)|, ?_⟩
  intro S hSM
  obtain ⟨k, c, hc⟩ := exists_isZBasisOf_of_fg (F := F) (fg_of_le_fg hM hSM)
  rw [H.deg_eq_of_isZBasisOf hc]
  have hgc_ge : δ ≤ |H.gramDet c| := by
    have hpos := H.gramDet_pos hH hc.1
    rw [abs_of_pos hpos]
    exact hδ S hSM k c hc
  have hlog_le : Real.log δ ≤ Real.log |H.gramDet c| := Real.log_le_log hδ_pos hgc_ge
  have hrk_le : (rk F S : ℝ) ≤ Module.finrank F V := by
    exact_mod_cast Submodule.finrank_le (Submodule.span F (S : Set V))
  have h1 : -(1 / (Module.finrank ℚ F : ℝ)) * (1 / 2 * Real.log |H.gramDet c|) ≤
      -(1 / (Module.finrank ℚ F : ℝ)) * (1 / 2 * Real.log δ) := by
    have hinv : 0 ≤ 1 / (Module.finrank ℚ F : ℝ) := by positivity
    nlinarith
  have h2 : (1 / (Module.finrank ℚ F : ℝ)) * ((rk F S : ℝ) / 2 * Real.log |(NumberField.discr F : ℝ)|) ≤
      (Module.finrank F V : ℝ) / (2 * (Module.finrank ℚ F : ℝ)) * Real.log |(NumberField.discr F : ℝ)| := by
    have hmul : (1 / (Module.finrank ℚ F : ℝ)) * ((rk F S : ℝ) / 2) ≤
        (Module.finrank F V : ℝ) / (2 * (Module.finrank ℚ F : ℝ)) := by
      rw [show (1 / (Module.finrank ℚ F : ℝ)) * ((rk F S : ℝ) / 2) =
        (rk F S : ℝ) / (2 * (Module.finrank ℚ F : ℝ)) by ring]
      exact div_le_div_of_nonneg_right hrk_le (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmul hlogD_nonneg
  linarith

end

end Targets
