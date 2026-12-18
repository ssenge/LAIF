import Mathlib
import Targets.LatDefs
import U12H4_Basis

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

/-!
# Rank-one Hermitian lattices over totally real number fields

Degree formula and model reduction for rank-one lattices:
* `fracIdealSub`: a fractional ideal `a` of `F` regarded as a `ℤ`-submodule of `F`;
* `weightHerm_valid`: validity of `weightHerm F w` for positive weights `w`;
* `gramDet_weightHerm`: `gramDet(weightHerm F w, b) = discr_ℚ(b) * ∏_σ w_σ`;
* `deg_weightHerm_fracIdeal`: `deg(a, w) = -(1/N) ln Nm(a) - (1/(2N)) ∑_σ ln w_σ`;
* `rankOne_exists_model`: every rank-one lattice `L` in a valid Hermitian space `(V, H)` is
  isometric (preserving `deg`, `Res_{F/ℚ}` quotient slopes, and `μmin`) to `(fracIdealSub a, weightHerm F w)`
  for a nonzero fractional ideal `a` and positive weights `w`.
-/

open scoped BigOperators Matrix nonZeroDivisors
open Targets NumberField Module

namespace U12H4

noncomputable section
open Classical

/-! ### Fractional ideals as `ℤ`-lattices in `F` -/

/-- A fractional ideal of `F` regarded as a `ℤ`-submodule of `F`. -/
def fracIdealSub {F : Type*} [Field F] [NumberField F]
    (a : FractionalIdeal (𝓞 F)⁰ F) : Submodule ℤ F :=
  (a : Submodule (𝓞 F) F).restrictScalars ℤ

@[simp]
theorem mem_fracIdealSub {F : Type*} [Field F] [NumberField F]
    {a : FractionalIdeal (𝓞 F)⁰ F} {x : F} :
    x ∈ fracIdealSub a ↔ x ∈ a := Iff.rfl

/-- Every fractional ideal is a lattice (`IsOStable F` and finitely generated over `ℤ`). -/
theorem fracIdealSub_isLattice {F : Type*} [Field F] [NumberField F]
    (a : FractionalIdeal (𝓞 F)⁰ F) : IsLattice F (fracIdealSub a) := by
  refine ⟨fun c x hx => ?_, ?_⟩
  · have h := (a : Submodule (𝓞 F) F).smul_mem c hx
    rw [Algebra.smul_def] at h
    simpa [smul_eq_mul] using h
  · let e : a ≃ₗ[ℤ] fracIdealSub a :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have : Module.Finite ℤ (fracIdealSub a) := Module.Finite.equiv e
    exact Module.Finite.iff_fg.mp this

/-- Every nonzero fractional ideal has `F`-rank `1`. -/
theorem fracIdealSub_rk {F : Type*} [Field F] [NumberField F]
    {a : FractionalIdeal (𝓞 F)⁰ F} (ha : a ≠ 0) :
    rk F (fracIdealSub a) = 1 := by
  have hex : ∃ x ∈ a, x ≠ 0 := by
    by_contra h
    push Not at h
    apply ha
    apply FractionalIdeal.coeToSubmodule_injective
    ext x
    simp only [FractionalIdeal.coe_zero, Submodule.mem_bot]
    exact ⟨fun hx => h x hx, fun hx => hx ▸ a.zero_mem⟩
  obtain ⟨x, hx, hx0⟩ := hex
  have htop : Submodule.span F (fracIdealSub a : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y = (y * x⁻¹) • x := by
      simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0]
    rw [hy]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
  unfold rk
  rw [htop, finrank_top, Module.finrank_self]

/-! ### Validity and Gram determinant of `weightHerm` -/

/-- `weightHerm F w` is valid whenever all weights `w σ` are strictly positive. -/
theorem weightHerm_valid {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (w : (F →+* ℝ) → ℝ) (hw : ∀ σ, 0 < w σ) :
    (weightHerm F w).Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ (x : ℝ) (y : ℝ)
    change w σ * (x * y) = w σ * (y * x)
    ring
  · intro σ (x : ℝ) hx
    change 0 < w σ * (x * x)
    exact mul_pos (hw σ) (mul_self_pos.mpr hx)
  · intro σ
    rw [eq_top_iff]
    intro r _
    let rR : ℝ := r
    let oneP : (weightHerm F w).P σ := (1 : ℝ)
    have h1 : (weightHerm F w).ι σ (1 : F) = oneP := map_one σ
    have hmem : oneP ∈ Submodule.span ℝ (Set.range ((weightHerm F w).ι σ)) := by
      rw [← h1]
      exact Submodule.subset_span ⟨(1 : F), rfl⟩
    have hr : rR • oneP = r := by
      change rR * (1 : ℝ) = rR
      ring
    rw [← hr]
    exact Submodule.smul_mem _ rR hmem
  · intro σ
    change Module.finrank ℝ ℝ = Module.finrank F F
    simp
  · intro x hx
    have hne : Nonempty (F →+* ℝ) := by
      rw [← Fintype.card_pos_iff, Targets.card_places_real]
      exact Module.finrank_pos
    obtain ⟨σ₀⟩ := hne
    have h0 : σ₀ x = 0 := hx σ₀
    exact (map_eq_zero σ₀).mp h0

/-- For a totally real field `F`, any bijection `e : Fin N ≃ (F →+* ℝ)`, and any family
`b : Fin N → F`, the squared determinant of the real embedding matrix `(e k (b i))` equals
`Algebra.discr ℚ b`. -/
theorem det_realEmbeddingsMatrix_sq {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (e : Fin (Module.finrank ℚ F) ≃ (F →+* ℝ)) (b : Fin (Module.finrank ℚ F) → F) :
    (Matrix.of fun i k : Fin (Module.finrank ℚ F) => e k (b i)).det ^ 2 =
      (Algebra.discr ℚ b : ℝ) := by
  let E : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ :=
    Matrix.of fun i k => e k (b i)
  apply Complex.ofReal_injective
  have hmap : ((E.det : ℝ) : ℂ) = (E.map Complex.ofRealHom).det := by
    have := Complex.ofRealHom.map_det E
    rw [RingHom.mapMatrix_apply] at this
    exact this
  let eC : Fin (Module.finrank ℚ F) ≃ (F →ₐ[ℚ] ℂ) :=
    (e.trans (Targets.realEquivComplex F)).trans (RingHom.equivRatAlgHom F ℂ)
  have hEmap : E.map Complex.ofRealHom = Algebra.embeddingsMatrixReindex ℚ ℂ b eC := by
    ext i k
    simp [E, eC, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix,
      Targets.realEquivComplex]
    rfl
  have hdiscr := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b eC
  rw [Complex.ofReal_pow, hmap, hEmap, ← hdiscr]
  simp

/-- For a totally real field `F`, the Gram determinant of `b : Fin N → F` under `weightHerm F w`
is `Algebra.discr ℚ b * ∏ σ, w σ`. -/
theorem gramDet_weightHerm {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (w : (F →+* ℝ) → ℝ) (b : Fin (Module.finrank ℚ F) → F) :
    (weightHerm F w).gramDet b =
      (Algebra.discr ℚ b : ℝ) * ∏ σ : F →+* ℝ, w σ := by
  let e : Fin (Module.finrank ℚ F) ≃ (F →+* ℝ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Targets.card_places_real])
  let E : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ :=
    Matrix.of fun i k => e k (b i)
  let W : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℝ :=
    Matrix.diagonal fun k => w (e k)
  have hmat :
      (Matrix.of fun i j : Fin (Module.finrank ℚ F) =>
          ∑ σ : F →+* ℝ, (weightHerm F w).h σ ((weightHerm F w).ι σ (b i))
            ((weightHerm F w).ι σ (b j))) = E * W * Eᵀ := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_equiv e _ _ fun k => ?_
    simp only [E, W, Matrix.mul_diagonal, Matrix.of_apply, Matrix.transpose_apply]
    change e k (b i) * w (e k) * e k (b j) = w (e k) * (e k (b i) * e k (b j))
    ring
  have hdetE : E.det ^ 2 = (Algebra.discr ℚ b : ℝ) := det_realEmbeddingsMatrix_sq e b
  unfold Herm.gramDet
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  rw [show E.det * (∏ k : Fin (Module.finrank ℚ F), w (e k)) * E.det =
      E.det ^ 2 * ∏ k : Fin (Module.finrank ℚ F), w (e k) by ring]
  rw [hdetE, Fintype.prod_equiv e (fun k => w (e k)) w (fun _ => rfl)]

/-! ### Discriminant and degree of a fractional ideal -/

/-- Every nonzero fractional ideal `a` admits a `ℤ`-basis `b : Fin N → F` whose rational
discriminant equals `Nm(a)^2 * Δ_F`. -/
theorem discr_fracIdealBasis {F : Type} [Field F] [NumberField F]
    {a : FractionalIdeal (𝓞 F)⁰ F} (ha : a ≠ 0) :
    ∃ b : Fin (Module.finrank ℚ F) → F,
      IsZBasisOf (fracIdealSub a) b ∧
      Algebra.discr ℚ b = (FractionalIdeal.absNorm a : ℚ) ^ 2 * (NumberField.discr F : ℚ) := by
  let u : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 a ha
  let bI := NumberField.basisOfFractionalIdeal F u
  have hcardO : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = Module.finrank ℚ F := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank]
  have hcardI : Fintype.card (Free.ChooseBasisIndex ℤ u.1) = Module.finrank ℚ F := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.fractionalIdeal_rank F u,
      NumberField.RingOfIntegers.rank]
  let eO : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin (Module.finrank ℚ F) :=
    Fintype.equivOfCardEq (by rw [hcardO, Fintype.card_fin])
  let eI : Free.ChooseBasisIndex ℤ u.1 ≃ Fin (Module.finrank ℚ F) :=
    Fintype.equivOfCardEq (by rw [hcardI, Fintype.card_fin])
  let eOI : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Free.ChooseBasisIndex ℤ u.1 := eO.trans eI.symm
  let b : Fin (Module.finrank ℚ F) → F := bI.reindex eI
  refine ⟨b, ?_, ?_⟩
  · refine ⟨(LinearIndependent.iff_fractionRing ℤ ℚ).mpr (bI.reindex eI).linearIndependent, ?_⟩
    ext x
    have hrange : Set.range b = Set.range bI := by
      have hb_eq : b = bI ∘ eI.symm := bI.coe_reindex eI
      rw [hb_eq, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    rw [hrange]
    simpa [bI, u] using NumberField.mem_span_basisOfFractionalIdeal F (I := u) (x := x)
  · let b0 := NumberField.integralBasis F
    let b' := bI.reindex eOI.symm
    have hreidx : Algebra.discr ℚ b = Algebra.discr ℚ b' := by
      have hcomp : (b : Fin (Module.finrank ℚ F) → F) = b' ∘ eO.symm := by
        ext i
        simp [b, b', eOI]
      rw [hcomp]
      exact Algebra.discr_reindex ℚ b' eO
    rw [hreidx]
    let P : Matrix (Free.ChooseBasisIndex ℤ (𝓞 F)) (Free.ChooseBasisIndex ℤ (𝓞 F)) ℚ :=
      b0.toMatrix b'
    have hvec : (b' : Free.ChooseBasisIndex ℤ (𝓞 F) → F) = b0 ᵥ* P.map (algebraMap ℚ F) := by
      ext i
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, P, Basis.toMatrix_apply]
      conv_lhs => rw [← b0.sum_repr (b' i)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, mul_comm]
    rw [hvec, Algebra.discr_of_matrix_vecMul]
    have hdet : P.det ^ 2 = (FractionalIdeal.absNorm a : ℚ) ^ 2 := by
      rw [← sq_abs]
      have h1 : |P.det| = |b0.det b'| := by rw [Basis.det_apply]
      rw [h1]
      have h2 := NumberField.det_basisOfFractionalIdeal_eq_absNorm F u eOI
      exact congrArg (· ^ 2) h2
    rw [hdet]
    change (FractionalIdeal.absNorm a : ℚ) ^ 2 * Algebra.discr ℚ (NumberField.integralBasis F) = _
    rw [← NumberField.coe_discr F]

/-- Degree formula for a rank-one lattice `(a, w)` over a totally real field `F`:
`deg(a, w) = -(1/N) ln Nm(a) - (1/(2N)) ∑_σ ln w_σ`. -/
theorem deg_weightHerm_fracIdeal {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : FractionalIdeal (𝓞 F)⁰ F} (ha : a ≠ 0)
    (w : (F →+* ℝ) → ℝ) (hw : ∀ σ, 0 < w σ) :
    (weightHerm F w).deg (fracIdealSub a) =
      -(1 / (Module.finrank ℚ F : ℝ)) * Real.log (FractionalIdeal.absNorm a : ℝ) -
        (1 / (2 * (Module.finrank ℚ F : ℝ))) * ∑ σ : F →+* ℝ, Real.log (w σ) := by
  obtain ⟨b, hb, hdiscr⟩ := discr_fracIdealBasis ha
  rw [deg_eq_of_isZBasisOf (weightHerm F w) hb, fracIdealSub_rk ha, gramDet_weightHerm w b, hdiscr]
  have hnorm_pos : (0 : ℝ) < (FractionalIdeal.absNorm a : ℝ) := by
    have hne : FractionalIdeal.absNorm a ≠ 0 :=
      (FractionalIdeal.absNorm_eq_zero_iff).not.mpr ha
    have hnn : 0 ≤ FractionalIdeal.absNorm a := FractionalIdeal.absNorm_nonneg a
    exact_mod_cast lt_of_le_of_ne hnn hne.symm
  have hD_pos : (0 : ℝ) < |(NumberField.discr F : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero F)
  have hprod_pos : 0 < ∏ σ : F →+* ℝ, w σ :=
    Finset.prod_pos fun σ _ => hw σ
  have habs : |(((FractionalIdeal.absNorm a : ℚ) ^ 2 * (NumberField.discr F : ℚ) : ℚ) : ℝ) *
      ∏ σ : F →+* ℝ, w σ| =
      (FractionalIdeal.absNorm a : ℝ) ^ 2 * |(NumberField.discr F : ℝ)| *
        ∏ σ : F →+* ℝ, w σ := by
    push_cast
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hnorm_pos 2), abs_of_pos hprod_pos]
  rw [habs, Real.log_mul (mul_pos (pow_pos hnorm_pos 2) hD_pos).ne' hprod_pos.ne',
    Real.log_mul (pow_pos hnorm_pos 2).ne' hD_pos.ne', Real.log_pow,
    Real.log_prod (fun σ _ => (hw σ).ne')]
  have hN : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  push_cast
  field_simp
  ring

/-! ### Reduction from an arbitrary rank-one lattice in `(V, H)` to `(fracIdealSub a, weightHerm F w)` -/

/-- For a valid metric `H`, `H.ι σ e ≠ 0` at every place `σ` whenever `e ≠ 0`. -/
theorem iota_ne_zero_of_valid {F : Type} [Field F] [NumberField F]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) {e : V} (he : e ≠ 0) (σ : F →+* ℝ) :
    H.ι σ e ≠ 0 := by
  obtain ⟨_, _, hspan, hdim, _⟩ := hH
  intro h0
  let W : Submodule F V := Submodule.span F {e}
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl W
  have hfinW : Module.finrank F W = 1 := finrank_span_singleton he
  have hsum : Module.finrank F W + Module.finrank F K = Module.finrank F V :=
    Submodule.finrank_add_eq_of_isCompl hK
  have hlt : Module.finrank F K < Module.finrank F V := by omega
  let bK := Module.finBasis F K
  have hspanK : Submodule.span ℝ (Set.range fun i => H.ι σ (bK i : V)) = ⊤ := by
    refine eq_top_iff.mpr (le_of_eq_of_le (hspan σ).symm (Submodule.span_le.mpr ?_))
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ W ⊔ K := by rw [hK.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨w, hw, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_add, H.ι_smul, h0, smul_zero, zero_add]
    have hkrepr := bK.sum_repr ⟨k, hk⟩
    have hkval := congrArg K.subtype hkrepr
    simp only [map_sum, map_smul, Submodule.coe_subtype] at hkval
    rw [← hkval, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [H.ι_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hle := finrank_span_le_card (R := ℝ) (Set.range fun i => H.ι σ (bK i : V))
  have hcard : (Set.range fun i => H.ι σ (bK i : V)).toFinset.card ≤ Module.finrank F K := by
    have hto : (Set.range fun i => H.ι σ (bK i : V)).toFinset =
        Finset.univ.image (fun i => H.ι σ (bK i : V)) := by
      ext y; simp
    rw [hto]
    calc (Finset.univ.image (fun i => H.ι σ (bK i : V))).card
        ≤ (Finset.univ : Finset (Fin (Module.finrank F K))).card := Finset.card_image_le
      _ = Module.finrank F K := Finset.card_fin _
  have htop_dim : Module.finrank ℝ (H.P σ) ≤ Module.finrank F K := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => H.ι σ (bK i : V))) =
        Module.finrank ℝ (H.P σ) := by
      rw [hspanK, finrank_top]
    rw [← h1]
    exact hle.trans hcard
  rw [hdim σ] at htop_dim
  omega

/-- Every rank-one lattice `L` in a valid Hermitian space `(V, H)` is modeled by a nonzero
fractional ideal `a` and positive weights `w`, with the same degree, the same `Res_{F/ℚ}`
minimal slope, and identical boundedness below of `ℚ`-quotient slopes. -/
theorem rankOne_exists_model {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) {L : Submodule ℤ V}
    (hL : IsLattice F L) (hrk : rk F L = 1) :
    ∃ (a : FractionalIdeal (𝓞 F)⁰ F) (_ : a ≠ 0) (w : (F →+* ℝ) → ℝ) (_ : ∀ σ, 0 < w σ),
      H.deg L = (weightHerm F w).deg (fracIdealSub a) ∧
      (H.res (F' := ℚ)).muMin (resSub (F' := ℚ) (F := F) L) =
        ((weightHerm F w).res (F' := ℚ)).muMin (resSub (F' := ℚ) (F := F) (fracIdealSub a)) ∧
      (BddBelow {μ | ∃ S : Submodule ℤ (ResV ℚ F F),
          IsSaturatedIn ℚ (resSub (F' := ℚ) (F := F) (fracIdealSub a)) S ∧ IsOStable ℚ S ∧
          rk ℚ S < rk ℚ (resSub (F' := ℚ) (F := F) (fracIdealSub a)) ∧
          μ = ((weightHerm F w).res (F' := ℚ)).relSlope S
            (resSub (F' := ℚ) (F := F) (fracIdealSub a))} →
        BddBelow {μ | ∃ S : Submodule ℤ (ResV ℚ F V),
          IsSaturatedIn ℚ (resSub (F' := ℚ) (F := F) L) S ∧ IsOStable ℚ S ∧
          rk ℚ S < rk ℚ (resSub (F' := ℚ) (F := F) L) ∧
          μ = (H.res (F' := ℚ)).relSlope S (resSub (F' := ℚ) (F := F) L)}) := by
  -- Pick a nonzero element `e ∈ L`.
  have he_ex : ∃ e ∈ L, e ≠ 0 := by
    by_contra h
    push Not at h
    have hbot : L = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      exact ⟨h x, fun hx => hx ▸ L.zero_mem⟩
    have : rk F L = 0 := by rw [hbot, rk_bot]
    omega
  obtain ⟨e, heL, he0⟩ := he_ex
  have hspan_eq : Submodule.span F (L : Set V) = Submodule.span F {e} := by
    have hle : Submodule.span F ({e} : Set V) ≤ Submodule.span F (L : Set V) :=
      Submodule.span_mono (Set.singleton_subset_iff.mpr heL)
    have hfin : Module.finrank F (Submodule.span F ({e} : Set V)) =
        Module.finrank F (Submodule.span F (L : Set V)) := by
      rw [finrank_span_singleton he0]
      exact hrk.symm
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm
  let f : F →ₗ[F] V := LinearMap.toSpanSingleton F V e
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hsub : (x - y) • e = 0 := by
      simpa [f, sub_smul] using sub_eq_zero.mpr hxy
    rcases smul_eq_zero.mp hsub with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h he0
  -- Build the fractional ideal `a = {c : F | c • e ∈ L}`.
  let aSub : Submodule (𝓞 F) F :=
    { carrier := {c : F | c • e ∈ L}
      add_mem' := fun {x y} hx hy => by
        show (x + y) • e ∈ L
        rw [add_smul]; exact L.add_mem hx hy
      zero_mem' := by show (0 : F) • e ∈ L; rw [zero_smul]; exact L.zero_mem
      smul_mem' := fun r x hx => by
        change (r • x) • e ∈ L
        rw [Algebra.smul_def, mul_smul]
        exact hL.1 r (x • e) hx }
  have hden : ∃ d ∈ (𝓞 F)⁰, ∀ c ∈ aSub, IsLocalization.IsInteger (𝓞 F) ((d : 𝓞 F) • c) := by
    obtain ⟨s, hs⟩ := hL.2
    have hcoeff : ∀ v : s, ∃ c : F, c • e = v.1 := fun v => by
      have hvL : v.1 ∈ L := hs ▸ Submodule.subset_span v.2
      have hvS : v.1 ∈ Submodule.span F ({e} : Set V) :=
        hspan_eq ▸ Submodule.subset_span hvL
      exact Submodule.mem_span_singleton.mp hvS
    choose c hc using hcoeff
    have hint : ∀ v : s, ∃ d : (𝓞 F)⁰, ∃ r : 𝓞 F, algebraMap (𝓞 F) F r = (d : 𝓞 F) • c v :=
      fun v => by
        obtain ⟨d, r, hr⟩ := IsLocalization.exists_integer_multiple (𝓞 F)⁰ (c v)
        exact ⟨d, r, hr⟩
    choose d r hdr using hint
    let D : (𝓞 F)⁰ := ∏ v : s, d v
    refine ⟨D.1, D.2, fun x hx => ?_⟩
    have hxL : x • e ∈ Submodule.span ℤ (s : Set V) := hs.symm ▸ hx
    have hx_comb : x ∈ Submodule.span ℤ (Set.range c) := by
      have hmap : (Submodule.span ℤ (Set.range c)).map (f.restrictScalars ℤ) =
          Submodule.span ℤ (s : Set V) := by
        rw [Submodule.map_span]
        congr 1
        ext v
        simp only [Set.mem_image, Set.mem_range, LinearMap.coe_restrictScalars, f,
          LinearMap.toSpanSingleton_apply]
        constructor
        · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
          rw [hc u]; exact u.2
        · intro hv
          exact ⟨c ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, hc ⟨v, hv⟩⟩
      have hx_in : f x ∈ (Submodule.span ℤ (Set.range c)).map (f.restrictScalars ℤ) := by
        rw [hmap]; exact hxL
      obtain ⟨y, hy, hyx⟩ := hx_in
      rwa [← hf_inj hyx]
    have hD_int : ∀ y ∈ Submodule.span ℤ (Set.range c),
        ∃ t : 𝓞 F, algebraMap (𝓞 F) F t = D.1 • y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, rfl⟩ := hy
        have hDcoe : D.1 = ∏ u : s, (d u : 𝓞 F) := by
          simp [D]
        have hdvd : (d v : 𝓞 F) ∣ D.1 := by
          rw [hDcoe]
          exact Finset.dvd_prod_of_mem (fun u : s => (d u : 𝓞 F)) (Finset.mem_univ v)
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨q * r v, ?_⟩
        rw [map_mul, hdr v, hq, Algebra.smul_def, Algebra.smul_def, map_mul]
        ring
      | zero => exact ⟨0, by simp⟩
      | add y₁ y₂ _ _ h₁ h₂ =>
        obtain ⟨t₁, ht₁⟩ := h₁
        obtain ⟨t₂, ht₂⟩ := h₂
        exact ⟨t₁ + t₂, by rw [map_add, ht₁, ht₂, smul_add]⟩
      | smul k y _ hy =>
        obtain ⟨t, ht⟩ := hy
        exact ⟨k • t, by
          rw [map_zsmul, ht, zsmul_eq_mul, zsmul_eq_mul, Algebra.smul_def, Algebra.smul_def]
          ring⟩
    obtain ⟨t, ht⟩ := hD_int x hx_comb
    exact ⟨t, ht⟩
  let a : FractionalIdeal (𝓞 F)⁰ F := ⟨aSub, hden⟩
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 : (1 : F) ∈ a := by show (1 : F) • e ∈ L; simpa using heL
    rw [h0] at h1
    have h10 : (1 : F) = 0 := (FractionalIdeal.mem_zero_iff (𝓞 F)⁰).mp h1
    exact one_ne_zero h10
  let w : (F →+* ℝ) → ℝ := fun σ => H.h σ (H.ι σ e) (H.ι σ e)
  have hw : ∀ σ, 0 < w σ := fun σ => hH.2.1 σ _ (iota_ne_zero_of_valid H hH he0 σ)
  -- Metric preservation along `f : F →ₗ[F] V`.
  have hf_h : ∀ σ (x y : F),
      H.h σ (H.ι σ (f x)) (H.ι σ (f y)) =
        (weightHerm F w).h σ ((weightHerm F w).ι σ x) ((weightHerm F w).ι σ y) := by
    intro σ x y
    change H.h σ (H.ι σ (x • e)) (H.ι σ (y • e)) = w σ * (σ x * σ y)
    rw [H.ι_smul, H.ι_smul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [w]
    ring
  have hf_gram : ∀ {n : ℕ} (b : Fin n → F),
      H.gramDet (f ∘ b) = (weightHerm F w).gramDet b := by
    intro n b
    unfold Herm.gramDet
    congr 1
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply]
    exact Finset.sum_congr rfl fun σ _ => hf_h σ (b i) (b j)
  -- Map `fQ : ResV ℚ F F →ₗ[ℚ] ResV ℚ F V`.
  let fQ : ResV ℚ F F →ₗ[ℚ] ResV ℚ F V :=
    { toFun := fun x => f x
      map_add' := fun x y => f.map_add x y
      map_smul' := fun q x => by
        show f ((algebraMap ℚ F q) • (show F from x)) = (algebraMap ℚ F q) • f x
        exact f.map_smul (algebraMap ℚ F q) x }
  have hfQ_inj : Function.Injective fQ := hf_inj
  have hf_gramQ : ∀ {n : ℕ} (b : Fin n → ResV ℚ F F),
      (H.res (F' := ℚ)).gramDet (fun i => fQ (b i)) =
        ((weightHerm F w).res (F' := ℚ)).gramDet b := by
    intro n b
    let bF : Fin n → F := fun i => b i
    have h1 : (H.res (F' := ℚ)).gramDet (fun i => f (bF i)) =
        (1 / (Module.finrank ℚ F : ℝ)) ^ n * H.gramDet (f ∘ bF) :=
      gramDet_res (F' := ℚ) H (f ∘ bF)
    have h2 : ((weightHerm F w).res (F' := ℚ)).gramDet (fun i => bF i) =
        (1 / (Module.finrank ℚ F : ℝ)) ^ n * (weightHerm F w).gramDet bF :=
      gramDet_res (F' := ℚ) (weightHerm F w) bF
    change (H.res (F' := ℚ)).gramDet (fun i => f (bF i)) =
      ((weightHerm F w).res (F' := ℚ)).gramDet (fun i => bF i)
    rw [h1, h2, hf_gram bF]
  have hf_L : (fracIdealSub a).map (f.restrictScalars ℤ) = L := by
    ext v
    simp only [Submodule.mem_map, mem_fracIdealSub, LinearMap.coe_restrictScalars, f,
      LinearMap.toSpanSingleton_apply]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact hc
    · intro hv
      have hv' : v ∈ Submodule.span F ({e} : Set V) := hspan_eq ▸ Submodule.subset_span hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv'
      exact ⟨c, hv, rfl⟩
  have hfQ_L : (resSub (F' := ℚ) (F := F) (fracIdealSub a)).map (fQ.restrictScalars ℤ) =
      resSub (F' := ℚ) (F := F) L := by
    ext v
    have hv := SetLike.ext_iff.mp hf_L (show V from v)
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars] at hv ⊢
    exact hv
  -- `deg` agreement for `L` and `fracIdealSub a`.
  have hdegL : H.deg L = (weightHerm F w).deg (fracIdealSub a) := by
    obtain ⟨b, hb⟩ := exists_isZBasisOf_of_fg (M := resSub (F' := ℚ) (F := F) (fracIdealSub a))
      (resSub_fg (F' := ℚ) (F := F) (fracIdealSub_isLattice a).2)
    let bF : Fin (rk ℚ (resSub (F' := ℚ) (F := F) (fracIdealSub a))) → F := fun i => b i
    have hbF : IsZBasisOf (fracIdealSub a) bF := ⟨hb.1, by ext x; exact SetLike.ext_iff.mp hb.2 x⟩
    have hfb : IsZBasisOf L (f ∘ bF) := by
      refine ⟨hbF.1.map' (f.restrictScalars ℤ) (LinearMap.ker_eq_bot.mpr hf_inj), ?_⟩
      change Submodule.span ℤ (Set.range ((f.restrictScalars ℤ) ∘ bF)) = L
      rw [Set.range_comp, ← Submodule.map_span (f.restrictScalars ℤ), hbF.2, hf_L]
    rw [deg_eq_of_isZBasisOf H hfb, deg_eq_of_isZBasisOf (weightHerm F w) hbF,
      hf_gram bF, hrk, fracIdealSub_rk ha0]
  -- Correspondence of `ℚ`-submodules below `resSub L` and `resSub (fracIdealSub a)`.
  have hdegQ : ∀ S : Submodule ℤ (ResV ℚ F F), S.FG →
      (H.res (F' := ℚ)).deg (S.map (fQ.restrictScalars ℤ)) =
        ((weightHerm F w).res (F' := ℚ)).deg S := by
    intro S hSFG
    obtain ⟨b, hb⟩ := exists_isZBasisOf_of_fg hSFG
    have hfb : IsZBasisOf (S.map (fQ.restrictScalars ℤ)) (fun i => fQ (b i)) := by
      refine ⟨hb.1.map' (fQ.restrictScalars ℤ) (LinearMap.ker_eq_bot.mpr hfQ_inj), ?_⟩
      change Submodule.span ℤ (Set.range ((fQ.restrictScalars ℤ) ∘ b)) = _
      rw [Set.range_comp, ← Submodule.map_span (fQ.restrictScalars ℤ), hb.2]
    have hrk_map : rk ℚ (S.map (fQ.restrictScalars ℤ)) = rk ℚ S := by
      rw [rk_of_isZBasisOf hfb, rk_of_isZBasisOf hb]
    rw [deg_eq_of_isZBasisOf (H.res (F' := ℚ)) hfb,
      deg_eq_of_isZBasisOf ((weightHerm F w).res (F' := ℚ)) hb, hf_gramQ b, hrk_map]
  have hrkQ_map : ∀ S : Submodule ℤ (ResV ℚ F F),
      rk ℚ (S.map (fQ.restrictScalars ℤ)) = rk ℚ S := by
    intro S
    unfold rk
    have hspan_map : Submodule.span ℚ ((S.map (fQ.restrictScalars ℤ) : Submodule ℤ (ResV ℚ F V)) :
        Set (ResV ℚ F V)) = (Submodule.span ℚ (S : Set (ResV ℚ F F))).map fQ := by
      rw [Submodule.map_span]
      congr 1
    rw [hspan_map]
    exact (Submodule.equivMapOfInjective fQ hfQ_inj _).finrank_eq.symm
  have hrelQ : ∀ S : Submodule ℤ (ResV ℚ F F), S ≤ resSub (F' := ℚ) (F := F) (fracIdealSub a) →
      (H.res (F' := ℚ)).relSlope (S.map (fQ.restrictScalars ℤ)) (resSub (F' := ℚ) (F := F) L) =
        ((weightHerm F w).res (F' := ℚ)).relSlope S (resSub (F' := ℚ) (F := F) (fracIdealSub a)) := by
    intro S hS
    have hSFG : S.FG := fg_of_le_fg hS (resSub_fg (F' := ℚ) (F := F) (fracIdealSub_isLattice a).2)
    have haFG : (resSub (F' := ℚ) (F := F) (fracIdealSub a)).FG :=
      resSub_fg (F' := ℚ) (F := F) (fracIdealSub_isLattice a).2
    unfold Herm.relSlope
    rw [← hfQ_L, hdegQ S hSFG, hdegQ _ haFG, hrkQ_map S, hrkQ_map _]
  -- Exact equality of the two quotient-slope sets.
  have hset_eq :
      {μ | ∃ S : Submodule ℤ (ResV ℚ F V),
          IsSaturatedIn ℚ (resSub (F' := ℚ) (F := F) L) S ∧ IsOStable ℚ S ∧
          rk ℚ S < rk ℚ (resSub (F' := ℚ) (F := F) L) ∧
          μ = (H.res (F' := ℚ)).relSlope S (resSub (F' := ℚ) (F := F) L)} =
      {μ | ∃ S : Submodule ℤ (ResV ℚ F F),
          IsSaturatedIn ℚ (resSub (F' := ℚ) (F := F) (fracIdealSub a)) S ∧ IsOStable ℚ S ∧
          rk ℚ S < rk ℚ (resSub (F' := ℚ) (F := F) (fracIdealSub a)) ∧
          μ = ((weightHerm F w).res (F' := ℚ)).relSlope S
            (resSub (F' := ℚ) (F := F) (fracIdealSub a))} := by
    ext μ
    constructor
    · rintro ⟨S, hsat, _, hlt, rfl⟩
      let S₀ : Submodule ℤ (ResV ℚ F F) := S.comap (fQ.restrictScalars ℤ)
      have hS₀_le : S₀ ≤ resSub (F' := ℚ) (F := F) (fracIdealSub a) := by
        intro x hx
        have hxL : fQ x ∈ resSub (F' := ℚ) (F := F) L := hsat.1 hx
        rw [← hfQ_L] at hxL
        obtain ⟨y, hy, hyx⟩ := hxL
        rwa [← hfQ_inj hyx]
      have hS₀_map : S₀.map (fQ.restrictScalars ℤ) = S := by
        apply le_antisymm
        · rintro _ ⟨x, hx, rfl⟩; exact hx
        · intro v hv
          have hvL : v ∈ resSub (F' := ℚ) (F := F) L := hsat.1 hv
          rw [← hfQ_L] at hvL
          obtain ⟨x, _, rfl⟩ := hvL
          exact ⟨x, hv, rfl⟩
      have hS₀_sat : IsSaturatedIn ℚ (resSub (F' := ℚ) (F := F) (fracIdealSub a)) S₀ := by
        refine ⟨hS₀_le, fun x hxa hxspan => ?_⟩
        change fQ x ∈ S
        apply hsat.2 (fQ x)
        · rw [← hfQ_L]; exact ⟨x, hxa, rfl⟩
        · have hmem : fQ x ∈ (Submodule.span ℚ (S₀ : Set (ResV ℚ F F))).map fQ :=
            ⟨x, hxspan, rfl⟩
          rw [Submodule.map_span] at hmem
          have hsub : fQ '' (S₀ : Set (ResV ℚ F F)) ⊆ (S : Set (ResV ℚ F V)) := by
            rintro _ ⟨y, hy, rfl⟩; exact hy
          exact Submodule.span_mono hsub hmem
      have hlt₀ : rk ℚ S₀ < rk ℚ (resSub (F' := ℚ) (F := F) (fracIdealSub a)) := by
        rw [← hrkQ_map S₀, hS₀_map, ← hrkQ_map _, hfQ_L]
        exact hlt
      exact ⟨S₀, hS₀_sat, isOStable_rat S₀, hlt₀, by rw [← hS₀_map, hrelQ S₀ hS₀_le]⟩
    · rintro ⟨S₀, hsat₀, _, hlt₀, rfl⟩
      let S := S₀.map (fQ.restrictScalars ℤ)
      have hsat : IsSaturatedIn ℚ (resSub (F' := ℚ) (F := F) L) S := by
        refine ⟨by rw [← hfQ_L]; exact Submodule.map_mono hsat₀.1, fun v hvL hvspan => ?_⟩
        rw [← hfQ_L] at hvL
        obtain ⟨x, hxa, rfl⟩ := hvL
        refine ⟨x, hsat₀.2 x hxa ?_, rfl⟩
        have hspan_eq' : Submodule.span ℚ (S : Set (ResV ℚ F V)) =
            (Submodule.span ℚ (S₀ : Set (ResV ℚ F F))).map fQ := by
          rw [Submodule.map_span]
          congr 1
        rw [hspan_eq'] at hvspan
        obtain ⟨y, hy, hyx⟩ := hvspan
        rwa [← hfQ_inj hyx]
      have hlt : rk ℚ S < rk ℚ (resSub (F' := ℚ) (F := F) L) := by
        rw [← hfQ_L, hrkQ_map S₀, hrkQ_map _]
        exact hlt₀
      exact ⟨S, hsat, isOStable_rat S, hlt, (hrelQ S₀ hsat₀.1).symm⟩
  refine ⟨a, ha0, w, hw, hdegL, ?_, ?_⟩
  · unfold Herm.muMin
    rw [hset_eq]
  · intro h
    rwa [hset_eq]

end

end U12H4
