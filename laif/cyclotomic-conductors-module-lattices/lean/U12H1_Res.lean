import Mathlib
import Targets.LatDefs
import U12H1_Basis

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

/-!
# Restriction of scalars for Hermitian lattices

For totally real number fields `F' ⊆ F`, a valid Hermitian metric `H` on a finite-dimensional
`F`-vector space `V`, and a lattice `M : Submodule ℤ V`:

* Stability, finite generation, saturation, and `F'`-rank of `resSub M`.
* Partition of the real places of `F` over those of `F'` and the scaling law
  `(H.res).gramDet b = [F : F']^(-n) * H.gramDet b`.
* Logarithmic identities for `cF F'` and `cF F`.
* Degree, slope, relative slope, and `muMax` / `muMin` / `muMaxQuot` shift lemmas under
  restriction of scalars.
-/

open scoped BigOperators Matrix
open NumberField Module

namespace Targets

noncomputable section
open Classical

section SubmoduleRes

variable {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F] [Algebra F' F]
  {V : Type*} [AddCommGroup V] [Module F V]

/-- Restriction of scalars preserves stability under the ring of integers. -/
theorem isOStable_resSub {M : Submodule ℤ V} (hM : IsOStable F M) :
    IsOStable F' (resSub (F' := F') (F := F) M) := by
  intro a x hx
  exact hM (NumberField.RingOfIntegers.mapRingHom (algebraMap F' F) a) (show V from x) hx

/-- Finite generation as a `ℤ`-submodule is preserved by `resSub`. -/
theorem fg_resSub_iff (M : Submodule ℤ V) : (resSub (F' := F') (F := F) M).FG ↔ M.FG :=
  ⟨fun ⟨s, hs⟩ => ⟨show Finset V from s, by ext x; exact SetLike.ext_iff.mp hs x⟩,
   fun ⟨s, hs⟩ => ⟨show Finset (ResV F' F V) from s, by ext x; exact SetLike.ext_iff.mp hs x⟩⟩

/-- Restriction of scalars sends an `O_F`-lattice to an `O_{F'}`-lattice. -/
theorem isLattice_resSub {M : Submodule ℤ V} (hM : IsLattice F M) :
    IsLattice F' (resSub (F' := F') (F := F) M) :=
  ⟨isOStable_resSub hM.1, (fg_resSub_iff (F' := F') (F := F) M).mpr hM.2⟩

/-- `IsZBasisOf` is unchanged under `resSub`. -/
theorem isZBasisOf_resSub_iff (M : Submodule ℤ V) {n : ℕ} (b : Fin n → V) :
    IsZBasisOf (resSub (F' := F') (F := F) M) (show Fin n → ResV F' F V from b) ↔ IsZBasisOf M b := by
  refine and_congr Iff.rfl ?_
  constructor <;> (intro h; ext x; exact SetLike.ext_iff.mp h x)

/-- For an `O_F`-stable subgroup `M`, the `F'`-span of `resSub M` equals the `F`-span of `M`. -/
theorem span_resSub_eq_span_F (M : Submodule ℤ V) (hM : IsOStable F M) :
    (show Set V from
      (Submodule.span F' (resSub (F' := F') (F := F) M : Set (ResV F' F V)) : Set (ResV F' F V))) =
      (Submodule.span F (M : Set V) : Set V) := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ F)
  have : IsScalarTower ℚ F V := IsScalarTower.rat
  let : Module F (ResV F' F V) := inferInstanceAs (Module F V)
  have : IsScalarTower F' F (ResV F' F V) := ⟨fun a b x => by
    show (a • b) • (show V from x) = algebraMap F' F a • (b • (show V from x))
    rw [Algebra.smul_def, mul_smul]⟩
  have hrat := span_rat_eq_span_F M hM
  ext x
  constructor
  · intro hx
    have hle : Submodule.span F' (resSub (F' := F') (F := F) M : Set (ResV F' F V)) ≤
        (Submodule.span F (resSub (F' := F') (F := F) M : Set (ResV F' F V))).restrictScalars F' :=
      Submodule.span_le_restrictScalars F' F _
    exact hle hx
  · intro hx
    have hxQ : x ∈ Submodule.span ℚ (M : Set V) := by
      rw [Set.ext_iff] at hrat
      exact (hrat x).mpr hx
    clear hx
    change (show ResV F' F V from x) ∈
      Submodule.span F' (resSub (F' := F') (F := F) M : Set (ResV F' F V))
    induction hxQ using Submodule.span_induction with
    | mem y hy =>
      exact Submodule.subset_span
        (show (show ResV F' F V from y) ∈ (resSub (F' := F') (F := F) M : Set (ResV F' F V)) from hy)
    | zero => exact Submodule.zero_mem _
    | add y z _ _ ihy ihz => exact Submodule.add_mem _ ihy ihz
    | smul q y _ ihy =>
      have hsm : (show ResV F' F V from q • y) =
          (algebraMap ℚ F' q : F') • (show ResV F' F V from y) := by
        show algebraMap ℚ F q • y = algebraMap F' F (algebraMap ℚ F' q) • y
        rw [← IsScalarTower.algebraMap_apply ℚ F' F]
      rw [hsm]
      exact Submodule.smul_mem _ (algebraMap ℚ F' q) ihy

/-- Saturation of an `O_F`-stable subgroup is preserved by restriction of scalars. -/
theorem isSaturatedIn_resSub_iff {M S : Submodule ℤ V} (hS : IsOStable F S) :
    IsSaturatedIn F' (resSub (F' := F') (F := F) M) (resSub (F' := F') (F := F) S) ↔
      IsSaturatedIn F M S := by
  unfold IsSaturatedIn
  have hsp := span_resSub_eq_span_F (F' := F') (F := F) S hS
  constructor
  · rintro ⟨hle, hsat⟩
    refine ⟨fun _ hx => hle hx, fun x hxM hxSp => ?_⟩
    exact hsat (show ResV F' F V from x) hxM ((Set.ext_iff.mp hsp x).mpr hxSp)
  · rintro ⟨hle, hsat⟩
    refine ⟨fun _ hx => hle hx, fun x hxM hxSp => ?_⟩
    exact hsat (show V from x) hxM ((Set.ext_iff.mp hsp (show V from x)).mp hxSp)

/-- The `F'`-rank of `resSub M` equals `[F : F'] * rk F M` for every `O_F`-stable subgroup `M`. -/
theorem rk_resSub_eq [FiniteDimensional F V] (M : Submodule ℤ V) (hM : IsOStable F M) :
    rk F' (resSub (F' := F') (F := F) M) = Module.finrank F' F * rk F M := by
  let : Module F (ResV F' F V) := inferInstanceAs (Module F V)
  have : IsScalarTower F' F (ResV F' F V) := ⟨fun a b x => by
    show (a • b) • (show V from x) = algebraMap F' F a • (b • (show V from x))
    rw [Algebra.smul_def, mul_smul]⟩
  set W : Submodule F (ResV F' F V) :=
    Submodule.span F (resSub (F' := F') (F := F) M : Set (ResV F' F V))
  have hsp : Submodule.span F' (resSub (F' := F') (F := F) M : Set (ResV F' F V)) =
      W.restrictScalars F' := by
    ext x
    exact Set.ext_iff.mp (span_resSub_eq_span_F (F' := F') (F := F) M hM) (show V from x)
  unfold rk
  rw [hsp]
  exact (Module.finrank_mul_finrank F' F W).symm

end SubmoduleRes

section PlacesAndGram

variable {F' F : Type} [Field F'] [NumberField F'] [Field F] [NumberField F] [Algebra F' F]

/-- Partition of the real places of `F` into fibers above the real places of `F'`. -/
def placesSigmaEquiv : (Σ σ' : F' →+* ℝ, Above F' F σ') ≃ (F →+* ℝ) where
  toFun p := p.2.1
  invFun σ := ⟨σ.comp (algebraMap F' F), ⟨σ, rfl⟩⟩
  left_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl
  right_inv _ := rfl

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- The Gram matrix of `H.res` scales that of `H` by `1 / [F : F']`. -/
theorem Herm.gramMat_res (H : Herm F V) {n : ℕ} (b : Fin n → V) :
    (H.res (F' := F')).gramMat (show Fin n → ResV F' F V from b) =
      (1 / (Module.finrank F' F : ℝ)) • H.gramMat b := by
  ext i j
  simp only [Herm.gramMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  change ∑ σ' : F' →+* ℝ, (1 / (Module.finrank F' F : ℝ)) *
      ∑ σ : Above F' F σ', H.h σ.1 (H.ι σ.1 (b i)) (H.ι σ.1 (b j)) = _
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv (placesSigmaEquiv (F' := F') (F := F)) _ _ (fun _ => rfl)

/-- The Gram determinant of `H.res` on a family of length `n` scales by `[F : F']^(-n)`. -/
theorem Herm.gramDet_res (H : Herm F V) {n : ℕ} (b : Fin n → V) :
    (H.res (F' := F')).gramDet (show Fin n → ResV F' F V from b) =
      (1 / (Module.finrank F' F : ℝ)) ^ n * H.gramDet b := by
  rw [Herm.gramDet_eq_det_gramMat, Herm.gramDet_eq_det_gramMat, H.gramMat_res, Matrix.det_smul,
    Fintype.card_fin]

/-- Uniform upper bound on the degrees under `H.res` of all `ℤ`-submodules of `resSub M`. -/
theorem Herm.exists_deg_res_upper_bound [IsTotallyReal F] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) (M : Submodule ℤ V) (hM : M.FG) :
    ∃ C : ℝ, ∀ S' : Submodule ℤ (ResV F' F V), S' ≤ resSub (F' := F') (F := F) M →
      (H.res (F' := F')).deg S' ≤ C := by
  obtain ⟨δ, hδ_pos, hδ⟩ := H.exists_gramDet_lower_bound hH M hM
  have hr_pos : (0 : ℝ) < Module.finrank F' F := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank F' F)
  have hr_ge1 : (1 : ℝ) ≤ Module.finrank F' F := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank F' F)
  have hinv_pos : (0 : ℝ) < 1 / (Module.finrank F' F : ℝ) := by positivity
  have hinv_le1 : 1 / (Module.finrank F' F : ℝ) ≤ 1 := by
    rw [div_le_one hr_pos]; exact hr_ge1
  let D : ℕ := Module.finrank ℚ F * Module.finrank F V
  let δ' : ℝ := (1 / (Module.finrank F' F : ℝ)) ^ D * δ
  have hδ'_pos : 0 < δ' := mul_pos (pow_pos hinv_pos D) hδ_pos
  have hN'_pos : (0 : ℝ) < Module.finrank ℚ F' := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ F')
  have hD'_ge1 : (1 : ℝ) ≤ |(NumberField.discr F' : ℝ)| := by
    have hne : NumberField.discr F' ≠ 0 := NumberField.discr_ne_zero F'
    have h1 : (1 : ℤ) ≤ |NumberField.discr F'| := Int.one_le_abs hne
    exact_mod_cast h1
  have hlogD'_nonneg : 0 ≤ Real.log |(NumberField.discr F' : ℝ)| := Real.log_nonneg hD'_ge1
  let : Module F (ResV F' F V) := inferInstanceAs (Module F V)
  have : IsScalarTower F' F (ResV F' F V) := ⟨fun a b x => by
    show (a • b) • (show V from x) = algebraMap F' F a • (b • (show V from x))
    rw [Algebra.smul_def, mul_smul]⟩
  have : Module.Finite F (ResV F' F V) := inferInstanceAs (Module.Finite F V)
  have : Module.Finite F' (ResV F' F V) := Module.Finite.trans F (ResV F' F V)
  refine ⟨-(1 / (Module.finrank ℚ F' : ℝ)) * (1 / 2 * Real.log δ') +
      (Module.finrank F' (ResV F' F V) : ℝ) / (2 * (Module.finrank ℚ F' : ℝ)) *
        Real.log |(NumberField.discr F' : ℝ)|, ?_⟩
  intro S' hS'M
  have hS'_fg : S'.FG := fg_of_le_fg ((fg_resSub_iff (F' := F') (F := F) M).mpr hM) hS'M
  obtain ⟨k, c, hc⟩ := exists_isZBasisOf_of_fg (F := F') hS'_fg
  let S : Submodule ℤ V :=
    { carrier := (S' : Set (ResV F' F V))
      add_mem' := S'.add_mem
      zero_mem' := S'.zero_mem
      smul_mem' := fun z _ hx => S'.smul_mem z hx }
  have hSM : S ≤ M := fun _ hx => hS'M hx
  have hcS : IsZBasisOf S (show Fin k → V from c) :=
    ⟨hc.1, by ext x; exact SetLike.ext_iff.mp hc.2 x⟩
  have hkD : k ≤ D := by
    let : Module ℚ V := Module.compHom V (algebraMap ℚ F)
    have : IsScalarTower ℚ F V := IsScalarTower.rat
    have : IsScalarTower ℤ ℚ V := ⟨fun z q x => by
      show algebraMap ℚ F (z • q) • x = z • (algebraMap ℚ F q • x)
      rw [zsmul_eq_mul, map_mul, map_intCast, mul_smul, Int.cast_smul_eq_zsmul]⟩
    have : Module.Finite ℚ V := Module.Finite.trans F V
    have hliQ : LinearIndependent ℚ (show Fin k → V from c) :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).mp hcS.1
    have hcard : k ≤ Module.finrank ℚ V := by
      have := hliQ.fintype_card_le_finrank
      simpa using this
    rwa [← Module.finrank_mul_finrank ℚ F V] at hcard
  have hgc_pos : 0 < H.gramDet (show Fin k → V from c) := H.gramDet_pos hH hcS.1
  have hgc_ge : δ ≤ H.gramDet (show Fin k → V from c) := hδ S hSM k (show Fin k → V from c) hcS
  have hres_pos : 0 < (H.res (F' := F')).gramDet c := by
    rw [H.gramDet_res (F' := F') (show Fin k → V from c)]
    exact mul_pos (pow_pos hinv_pos k) hgc_pos
  have hres_ge : δ' ≤ |(H.res (F' := F')).gramDet c| := by
    rw [abs_of_pos hres_pos, H.gramDet_res (F' := F') (show Fin k → V from c)]
    exact mul_le_mul (pow_le_pow_of_le_one hinv_pos.le hinv_le1 hkD) hgc_ge hδ_pos.le
      (pow_nonneg hinv_pos.le k)
  rw [(H.res (F' := F')).deg_eq_of_isZBasisOf hc]
  have hlog_le : Real.log δ' ≤ Real.log |(H.res (F' := F')).gramDet c| :=
    Real.log_le_log hδ'_pos hres_ge
  have hrk_le : (rk F' S' : ℝ) ≤ Module.finrank F' (ResV F' F V) := by
    exact_mod_cast Submodule.finrank_le (Submodule.span F' (S' : Set (ResV F' F V)))
  have h1 : -(1 / (Module.finrank ℚ F' : ℝ)) * (1 / 2 * Real.log |(H.res (F' := F')).gramDet c|) ≤
      -(1 / (Module.finrank ℚ F' : ℝ)) * (1 / 2 * Real.log δ') := by
    have hinv : 0 ≤ 1 / (Module.finrank ℚ F' : ℝ) := by positivity
    nlinarith
  have h2 : (1 / (Module.finrank ℚ F' : ℝ)) * ((rk F' S' : ℝ) / 2 * Real.log |(NumberField.discr F' : ℝ)|) ≤
      (Module.finrank F' (ResV F' F V) : ℝ) / (2 * (Module.finrank ℚ F' : ℝ)) *
        Real.log |(NumberField.discr F' : ℝ)| := by
    have hmul : (1 / (Module.finrank ℚ F' : ℝ)) * ((rk F' S' : ℝ) / 2) ≤
        (Module.finrank F' (ResV F' F V) : ℝ) / (2 * (Module.finrank ℚ F' : ℝ)) := by
      rw [show (1 / (Module.finrank ℚ F' : ℝ)) * ((rk F' S' : ℝ) / 2) =
        (rk F' S' : ℝ) / (2 * (Module.finrank ℚ F' : ℝ)) by ring]
      exact div_le_div_of_nonneg_right hrk_le (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmul hlogD'_nonneg
  linarith

/-- Boundedness above of the set of slopes defining `(H.res).muMax (resSub M)`. -/
theorem Herm.bddAbove_muMax_res [IsTotallyReal F] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) (M : Submodule ℤ V) (hM : M.FG) :
    BddAbove {μ | ∃ S' : Submodule ℤ (ResV F' F V),
      IsOStable F' S' ∧ S' ≤ resSub (F' := F') (F := F) M ∧ 0 < rk F' S' ∧
      μ = (H.res (F' := F')).slope S'} := by
  obtain ⟨C, hC⟩ := H.exists_deg_res_upper_bound (F' := F') hH M hM
  refine ⟨max C 0, ?_⟩
  rintro μ ⟨S', -, hS'M, hpos, rfl⟩
  unfold Herm.slope
  have h1 : (1 : ℝ) ≤ (rk F' S' : ℝ) := by exact_mod_cast hpos
  have hposR : (0 : ℝ) < (rk F' S' : ℝ) := by positivity
  have hd : (H.res (F' := F')).deg S' ≤ max C 0 := (hC S' hS'M).trans (le_max_left _ _)
  calc (H.res (F' := F')).deg S' / (rk F' S' : ℝ)
      ≤ max C 0 / (rk F' S' : ℝ) := div_le_div_of_nonneg_right hd hposR.le
    _ ≤ max C 0 / 1 := div_le_div_of_nonneg_left (le_max_right _ _) one_pos h1
    _ = max C 0 := div_one _

/-- Boundedness below of the set of quotient slopes defining `(H.res).muMin (resSub M)`. -/
theorem Herm.bddBelow_muMin_res [IsTotallyReal F] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) (M : Submodule ℤ V) (hM : M.FG) :
    BddBelow {μ | ∃ S' : Submodule ℤ (ResV F' F V),
      IsSaturatedIn F' (resSub (F' := F') (F := F) M) S' ∧ IsOStable F' S' ∧
      rk F' S' < rk F' (resSub (F' := F') (F := F) M) ∧
      μ = (H.res (F' := F')).relSlope S' (resSub (F' := F') (F := F) M)} := by
  obtain ⟨C, hC⟩ := H.exists_deg_res_upper_bound (F' := F') hH M hM
  let B : ℝ := max (C - (H.res (F' := F')).deg (resSub (F' := F') (F := F) M)) 0
  refine ⟨-B, ?_⟩
  rintro μ ⟨S', hsat, -, hrk, rfl⟩
  unfold Herm.relSlope
  have hdiff_ge1 : (1 : ℝ) ≤ (rk F' (resSub (F' := F') (F := F) M) : ℝ) - rk F' S' := by
    have : rk F' S' + 1 ≤ rk F' (resSub (F' := F') (F := F) M) := hrk
    have hcast : (rk F' S' : ℝ) + 1 ≤ rk F' (resSub (F' := F') (F := F) M) := by exact_mod_cast this
    linarith
  have hdiff_pos : (0 : ℝ) < (rk F' (resSub (F' := F') (F := F) M) : ℝ) - rk F' S' := by linarith
  have hnum : -B ≤ (H.res (F' := F')).deg (resSub (F' := F') (F := F) M) - (H.res (F' := F')).deg S' := by
    have hle : (H.res (F' := F')).deg S' ≤ C := hC S' hsat.1
    have hB : C - (H.res (F' := F')).deg (resSub (F' := F') (F := F) M) ≤ B := le_max_left _ _
    linarith
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have h1 : B / ((rk F' (resSub (F' := F') (F := F) M) : ℝ) - rk F' S') ≤ B := by
    calc B / ((rk F' (resSub (F' := F') (F := F) M) : ℝ) - rk F' S')
        ≤ B / 1 := div_le_div_of_nonneg_left hB_nonneg one_pos hdiff_ge1
      _ = B := div_one _
  calc -B ≤ -(B / ((rk F' (resSub (F' := F') (F := F) M) : ℝ) - rk F' S')) := neg_le_neg h1
    _ = (-B) / ((rk F' (resSub (F' := F') (F := F) M) : ℝ) - rk F' S') := by rw [neg_div]
    _ ≤ ((H.res (F' := F')).deg (resSub (F' := F') (F := F) M) - (H.res (F' := F')).deg S') /
          ((rk F' (resSub (F' := F') (F := F) M) : ℝ) - rk F' S') :=
        div_le_div_of_nonneg_right hnum hdiff_pos.le

/-- Boundedness above of the set of quotient slopes defining `(H.res).muMaxQuot (resSub M) S'`. -/
theorem Herm.bddAbove_muMaxQuot_res [IsTotallyReal F] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) (M : Submodule ℤ V) (hM : M.FG)
    (S' : Submodule ℤ (ResV F' F V)) :
    BddAbove {μ | ∃ T' : Submodule ℤ (ResV F' F V),
      IsOStable F' T' ∧ S' ≤ T' ∧ T' ≤ resSub (F' := F') (F := F) M ∧
      rk F' S' < rk F' T' ∧ μ = (H.res (F' := F')).relSlope S' T'} := by
  obtain ⟨C, hC⟩ := H.exists_deg_res_upper_bound (F' := F') hH M hM
  let B : ℝ := max (C - (H.res (F' := F')).deg S') 0
  refine ⟨B, ?_⟩
  rintro μ ⟨T', -, -, hT'M, hrk, rfl⟩
  unfold Herm.relSlope
  have hdiff_ge1 : (1 : ℝ) ≤ (rk F' T' : ℝ) - rk F' S' := by
    have : rk F' S' + 1 ≤ rk F' T' := hrk
    have hcast : (rk F' S' : ℝ) + 1 ≤ rk F' T' := by exact_mod_cast this
    linarith
  have hdiff_pos : (0 : ℝ) < (rk F' T' : ℝ) - rk F' S' := by linarith
  have hnum : (H.res (F' := F')).deg T' - (H.res (F' := F')).deg S' ≤ B := by
    have hle : (H.res (F' := F')).deg T' ≤ C := hC T' hT'M
    have hB : C - (H.res (F' := F')).deg S' ≤ B := le_max_left _ _
    linarith
  calc ((H.res (F' := F')).deg T' - (H.res (F' := F')).deg S') / ((rk F' T' : ℝ) - rk F' S')
      ≤ B / ((rk F' T' : ℝ) - rk F' S') := div_le_div_of_nonneg_right hnum hdiff_pos.le
    _ ≤ B / 1 := div_le_div_of_nonneg_left (le_max_right _ _) one_pos hdiff_ge1
    _ = B := div_one _

end PlacesAndGram

section ConstantCF

/-- Positivity of `cF F`. -/
theorem cF_pos (F : Type*) [Field F] [NumberField F] : 0 < cF F := by
  unfold cF
  have hD : (0 : ℝ) < |(NumberField.discr F : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero F)
  have hN : (0 : ℝ) < Module.finrank ℚ F := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ F)
  positivity

/-- For `ℚ`, `cF ℚ = 1`. -/
theorem cF_rat : cF ℚ = 1 := by
  unfold cF
  simp

/-- Logarithm of `cF F`. -/
theorem log_cF (F : Type*) [Field F] [NumberField F] :
    Real.log (cF F) =
      1 / (2 * (Module.finrank ℚ F : ℝ)) * Real.log |(NumberField.discr F : ℝ)| -
        1 / 2 * Real.log (Module.finrank ℚ F : ℝ) := by
  unfold cF
  have hD : (0 : ℝ) < |(NumberField.discr F : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero F)
  have hN : (0 : ℝ) < Module.finrank ℚ F := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ F)
  have hpow : (0 : ℝ) < (Module.finrank ℚ F : ℝ) ^ (Module.finrank ℚ F) := pow_pos hN _
  rw [Real.log_rpow (div_pos hD hpow), Real.log_div hD.ne' hpow.ne', Real.log_pow]
  field_simp [hN.ne']

/-- Logarithm of the ratio `cF F' / cF F` for a tower of number fields `F' ⊆ F`. -/
theorem log_cF_div (F' F : Type*) [Field F'] [NumberField F'] [Field F] [NumberField F]
    [Algebra F' F] :
    Real.log (cF F' / cF F) =
      1 / 2 * Real.log (Module.finrank F' F : ℝ) +
        1 / (2 * (Module.finrank ℚ F' : ℝ)) * Real.log |(NumberField.discr F' : ℝ)| -
        1 / (2 * (Module.finrank ℚ F : ℝ)) * Real.log |(NumberField.discr F : ℝ)| := by
  have hN' : (0 : ℝ) < Module.finrank ℚ F' := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ F')
  have hr : (0 : ℝ) < Module.finrank F' F := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank F' F)
  have hmul : (Module.finrank ℚ F : ℝ) = (Module.finrank ℚ F' : ℝ) * Module.finrank F' F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F' F).symm
  rw [Real.log_div (cF_pos F').ne' (cF_pos F).ne', log_cF F', log_cF F, hmul,
    Real.log_mul hN'.ne' hr.ne']
  ring

/-- Upper bound `log (cF F' / cF F) ≤ (1/2) log [F : F']`. -/
theorem log_cF_div_le (F' F : Type*) [Field F'] [NumberField F'] [Field F] [NumberField F]
    [Algebra F' F] :
    Real.log (cF F' / cF F) ≤ Real.log (Module.finrank F' F : ℝ) / 2 := by
  have htower := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F' (𝓞 F') F (𝓞 F)
  have hFne : (NumberField.discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F)
  have hpow_le_nat : (NumberField.discr F').natAbs ^ Module.finrank F' F ≤ (NumberField.discr F).natAbs := by
    rw [htower] at hFne ⊢
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul hFne))
  have hpow_le : |(NumberField.discr F' : ℝ)| ^ Module.finrank F' F ≤ |(NumberField.discr F : ℝ)| := by
    have hcast : ((NumberField.discr F').natAbs : ℝ) ^ Module.finrank F' F ≤
        ((NumberField.discr F).natAbs : ℝ) := by exact_mod_cast hpow_le_nat
    simpa [Nat.cast_natAbs] using hcast
  have hD' : (0 : ℝ) < |(NumberField.discr F' : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero F')
  have hlog_le : (Module.finrank F' F : ℝ) * Real.log |(NumberField.discr F' : ℝ)| ≤
      Real.log |(NumberField.discr F : ℝ)| := by
    have h1 := Real.log_le_log (pow_pos hD' _) hpow_le
    rwa [Real.log_pow] at h1
  have hN' : (0 : ℝ) < Module.finrank ℚ F' := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ F')
  have hr : (0 : ℝ) < Module.finrank F' F := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank F' F)
  have hmul : (Module.finrank ℚ F : ℝ) = (Module.finrank ℚ F' : ℝ) * Module.finrank F' F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F' F).symm
  have hterm : 1 / (2 * (Module.finrank ℚ F' : ℝ)) * Real.log |(NumberField.discr F' : ℝ)| ≤
      1 / (2 * (Module.finrank ℚ F : ℝ)) * Real.log |(NumberField.discr F : ℝ)| := by
    rw [hmul]
    have hpos : (0 : ℝ) < 2 * (Module.finrank ℚ F' : ℝ) * Module.finrank F' F := by positivity
    rw [show 1 / (2 * (Module.finrank ℚ F' : ℝ)) * Real.log |(NumberField.discr F' : ℝ)| =
        ((Module.finrank F' F : ℝ) * Real.log |(NumberField.discr F' : ℝ)|) /
          (2 * (Module.finrank ℚ F' : ℝ) * Module.finrank F' F) by
          field_simp [hN'.ne', hr.ne'],
      show 1 / (2 * ((Module.finrank ℚ F' : ℝ) * Module.finrank F' F)) *
          Real.log |(NumberField.discr F : ℝ)| =
        Real.log |(NumberField.discr F : ℝ)| /
          (2 * (Module.finrank ℚ F' : ℝ) * Module.finrank F' F) by ring]
    exact div_le_div_of_nonneg_right hlog_le hpos.le
  rw [log_cF_div F' F]
  linarith

end ConstantCF

end

end Targets
