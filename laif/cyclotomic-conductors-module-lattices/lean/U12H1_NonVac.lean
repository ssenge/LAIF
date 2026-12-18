import Mathlib
import Targets.LatDefs
import Units.L5Val
import Units.T12_L4a_cF
import U12H1_Basis
import U12H1_Res

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

/-!
# Explicit calculations for the ring of integers with unit weights

For any totally real number field `F`, the trivial metric `weightHerm F (fun _ => 1)` is valid,
`intRing F` is a rank-one `O_F`-lattice of degree and slope `0`, and for `F = Eplus 5 = Q(sqrt 5)`
over `ℚ` the constant shift is `Real.log (cF ℚ / cF (Eplus 5)) = Real.log (4 / 5) / 4 < 0`.
-/

open scoped BigOperators Matrix
open NumberField Module

namespace Targets

noncomputable section
open Classical

/-- The trivial unit-weight Hermitian metric on a totally real number field is valid. -/
theorem weightHerm_one_valid (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    (weightHerm F (fun _ => 1)).Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ x y
    simp only [weightHerm, one_smul]
    exact mul_comm (show ℝ from x) (show ℝ from y)
  · intro σ x hx
    simp only [weightHerm, one_smul]
    exact mul_self_pos.mpr hx
  · intro σ
    change Submodule.span ℝ (Set.range (fun x : F => σ x)) = ⊤
    rw [eq_top_iff]
    intro r _
    have h1 : (1 : ℝ) ∈ Set.range (fun x : F => σ x) := ⟨1, map_one σ⟩
    simpa using Submodule.smul_mem _ r (Submodule.subset_span h1)
  · intro σ
    change Module.finrank ℝ ℝ = Module.finrank F F
    exact (Module.finrank_self ℝ).trans (Module.finrank_self F).symm
  · intro x hx
    have hne : Nonempty (F →+* ℝ) := by
      rw [← Fintype.card_pos_iff, card_places_real]
      exact Module.finrank_pos
    obtain ⟨σ⟩ := hne
    exact (map_eq_zero σ).mp (show σ x = 0 from hx σ)

/-- Equivalence indexing the canonical integral basis of `O_F` by `Fin [F : ℚ]`. -/
def intBasisEquiv (F : Type*) [Field F] [NumberField F] :
    Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin (Module.finrank ℚ F) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_basis (NumberField.integralBasis F)])

/-- Canonical `ℤ`-basis of `intRing F` indexed by `Fin [F : ℚ]`. -/
def intRingBasis (F : Type*) [Field F] [NumberField F] : Fin (Module.finrank ℚ F) → F :=
  (NumberField.integralBasis F) ∘ (intBasisEquiv F).symm

/-- `intRingBasis F` is a `ℤ`-basis of `intRing F`. -/
theorem isZBasisOf_intRing (F : Type*) [Field F] [NumberField F] :
    IsZBasisOf (intRing F) (intRingBasis F) := by
  let eI := intBasisEquiv F
  refine ⟨?_, ?_⟩
  · have hliQ : LinearIndependent ℚ (intRingBasis F) :=
      (NumberField.integralBasis F).linearIndependent.comp _ eI.symm.injective
    exact (LinearIndependent.iff_fractionRing ℤ ℚ).mpr hliQ
  · have hrange : Set.range (intRingBasis F) = Set.range (NumberField.integralBasis F) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨eI.symm i, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨eI j, by simp [intRingBasis, eI]⟩
    rw [hrange]
    ext x
    exact NumberField.mem_span_integralBasis F

/-- `intRing F` is an `O_F`-lattice in `F`. -/
theorem isLattice_intRing (F : Type*) [Field F] [NumberField F] :
    IsLattice F (intRing F) := by
  refine ⟨?_, ?_⟩
  · intro a x hx
    obtain ⟨y, hy⟩ : ∃ y : 𝓞 F, algebraMap (𝓞 F) F y = x := hx
    refine show ∃ z : 𝓞 F, algebraMap (𝓞 F) F z = (a : F) • x from ⟨a * y, ?_⟩
    rw [map_mul, smul_eq_mul, ← hy]
  · refine ⟨Finset.univ.image (intRingBasis F), ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact (isZBasisOf_intRing F).2

/-- `intRing F` has `F`-rank one. -/
theorem rk_intRing (F : Type*) [Field F] [NumberField F] :
    rk F (intRing F) = 1 := by
  unfold rk
  have htop : Submodule.span F (intRing F : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : (1 : F) ∈ intRing F :=
      show ∃ y : 𝓞 F, algebraMap (𝓞 F) F y = 1 from ⟨1, map_one _⟩
    simpa using Submodule.smul_mem _ x (Submodule.subset_span h1)
  rw [htop, finrank_top, Module.finrank_self]

/-- For a totally real number field `F`, the Gram determinant of `intRingBasis F` under the
unit-weight metric equals `NumberField.discr F`. -/
theorem gramDet_weightHerm_one_intRing (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    (weightHerm F (fun _ => 1)).gramDet (intRingBasis F) = (NumberField.discr F : ℝ) := by
  set N := Module.finrank ℚ F
  let eR : Fin N ≃ (F →+* ℝ) := Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_places_real])
  let eC : Fin N ≃ (F →ₐ[ℚ] ℂ) :=
    (eR.trans (realEquivComplex F)).trans (RingHom.equivRatAlgHom F ℂ)
  let E : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i k => eR k (intRingBasis F i)
  have hgram : (weightHerm F (fun _ => 1)).gramMat (intRingBasis F) = E * E.transpose := by
    ext i j
    simp only [Herm.gramMat, weightHerm, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      one_smul, E]
    exact (Fintype.sum_equiv eR _ _ (fun _ => rfl)).symm
  have hdetR : (weightHerm F (fun _ => 1)).gramDet (intRingBasis F) = E.det ^ 2 := by
    rw [Herm.gramDet_eq_det_gramMat, hgram, Matrix.det_mul, Matrix.det_transpose, pow_two]
  apply Complex.ofReal_injective
  have hmap : E.map Complex.ofRealHom = Algebra.embeddingsMatrixReindex ℚ ℂ (intRingBasis F) eC := by
    ext i k
    simp [E, eC, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, realEquivComplex_apply]
  calc (((weightHerm F (fun _ => 1)).gramDet (intRingBasis F) : ℝ) : ℂ)
      = (E.det : ℂ) ^ 2 := by rw [hdetR]; push_cast; rfl
    _ = (E.map Complex.ofRealHom).det ^ 2 := by
        rw [← RingHom.mapMatrix_apply, ← Complex.ofRealHom.map_det]; rfl
    _ = (Algebra.embeddingsMatrixReindex ℚ ℂ (intRingBasis F) eC).det ^ 2 := by rw [hmap]
    _ = algebraMap ℚ ℂ (Algebra.discr ℚ (intRingBasis F)) :=
        (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ (intRingBasis F) eC).symm
    _ = algebraMap ℚ ℂ (Algebra.discr ℚ (NumberField.integralBasis F)) := by
        rw [intRingBasis, Algebra.discr_reindex]
    _ = algebraMap ℚ ℂ (NumberField.discr F : ℚ) := by rw [← NumberField.coe_discr F]
    _ = ((NumberField.discr F : ℝ) : ℂ) := by simp

/-- The ring of integers with unit weights has degree zero. -/
theorem deg_weightHerm_one_intRing (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    (weightHerm F (fun _ => 1)).deg (intRing F) = 0 := by
  rw [(weightHerm F (fun _ => 1)).deg_eq_of_isZBasisOf (isZBasisOf_intRing F),
    gramDet_weightHerm_one_intRing, rk_intRing]
  simp

/-- The ring of integers with unit weights has slope zero. -/
theorem slope_weightHerm_one_intRing (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    (weightHerm F (fun _ => 1)).slope (intRing F) = 0 := by
  unfold Herm.slope
  rw [deg_weightHerm_one_intRing, rk_intRing]
  simp

/-- Absolute discriminant of `Eplus 5` as a real number. -/
theorem abs_discr_Eplus5 : |(NumberField.discr (Eplus 5) : ℝ)| = 5 := by
  rw [← L4aU.natAbs_cast, L4aU.natAbs_discr_Eplus5]
  norm_num

/-- Logarithm of `cF (Eplus 5)`. -/
theorem log_cF_Eplus5 : Real.log (cF (Eplus 5)) = Real.log 5 / 4 - Real.log 2 / 2 := by
  rw [log_cF, L4aU.finrank_Eplus5, abs_discr_Eplus5]
  norm_num
  ring

/-- Exact value of `log (cF ℚ / cF (Eplus 5))`. -/
theorem log_cF_rat_div_Eplus5 :
    Real.log (cF ℚ / cF (Eplus 5)) = Real.log (4 / 5) / 4 := by
  rw [Real.log_div (cF_pos ℚ).ne' (cF_pos (Eplus 5)).ne', cF_rat, Real.log_one, zero_sub,
    log_cF_Eplus5]
  have h4 : Real.log (4 / 5 : ℝ) = 2 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
      Real.log_pow]
    push_cast
    ring
  rw [h4]
  ring

/-- The constant shift `log (cF ℚ / cF (Eplus 5))` is strictly negative. -/
theorem log_cF_rat_div_Eplus5_lt_zero :
    Real.log (cF ℚ / cF (Eplus 5)) < 0 := by
  rw [log_cF_rat_div_Eplus5]
  have h : Real.log (4 / 5 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

end

end Targets
