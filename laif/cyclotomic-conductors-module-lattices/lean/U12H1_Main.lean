import Mathlib
import Targets.LatDefs
import U12H1_Basis
import U12H1_Res
import U12H1_NonVac

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

/-!
# Slope of the restriction of scalars

For totally real number fields `F' ⊆ F`, a valid Hermitian metric `H` on a finite-dimensional
`F`-vector space `V`, and an `O_F`-lattice `M : Submodule ℤ V`:

* `Targets.rk_resSub`: `rk F' (resSub M) = [F : F'] * rk F M`.
* `Targets.Herm.deg_res`:
  `(H.res).deg (resSub M) = [F : F'] * (H.deg M + rk F M * log (cF F' / cF F))`.
* `Targets.Herm.slope_res`:
  `(H.res).slope (resSub M) = H.slope M + log (cF F' / cF F)` for `0 < rk F M`.
* `Targets.Herm.relSlope_res`:
  `(H.res).relSlope (resSub S) (resSub T) = H.relSlope S T + log (cF F' / cF F)`.
* Shift inequalities for `muMax`, `muMin`, and `muMaxQuot` under restriction of scalars.
* Concrete evaluation over `Q(sqrt 5) / Q` on `O_F` with unit weights, showing that omitting
  the shift `log (cF F' / cF F)` falsifies the slope identity.
-/

open scoped BigOperators
open NumberField Module

namespace Targets

noncomputable section
open Classical

/-- The `F'`-rank of the restriction of scalars `resSub M` equals `[F : F'] * rk F M`. -/
theorem rk_resSub {F' F : Type} [Field F'] [NumberField F']
    [Field F] [NumberField F] [Algebra F' F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (M : Submodule ℤ V) (hM : IsOStable F M) :
    rk F' (resSub (F' := F') (F := F) M) = Module.finrank F' F * rk F M :=
  rk_resSub_eq M hM

/-- Degree of the restriction of scalars of a lattice `M`. -/
theorem Herm.deg_res {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F']
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra F' F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) (M : Submodule ℤ V) (hM : IsLattice F M) :
    (H.res (F' := F')).deg (resSub M) =
      (Module.finrank F' F : ℝ) * (H.deg M + (rk F M : ℝ) * Real.log (cF F' / cF F)) := by
  obtain ⟨n, b, hb⟩ := exists_isZBasisOf_of_fg (F := F) hM.2
  have hb_res : IsZBasisOf (resSub (F' := F') (F := F) M) (show Fin n → ResV F' F V from b) :=
    (isZBasisOf_resSub_iff M b).mpr hb
  have hn : n = Module.finrank ℚ F * rk F M := zbasis_card_eq_finrank_mul_rk hM.1 hb
  have hrk : rk F' (resSub (F' := F') (F := F) M) = Module.finrank F' F * rk F M :=
    rk_resSub (F' := F') M hM.1
  have hN_mul : Module.finrank ℚ F = Module.finrank ℚ F' * Module.finrank F' F :=
    (Module.finrank_mul_finrank ℚ F' F).symm
  have hN'_pos : (0 : ℝ) < Module.finrank ℚ F' := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ F')
  have hr_pos : (0 : ℝ) < Module.finrank F' F := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank F' F)
  have hg_pos : 0 < H.gramDet b := H.gramDet_pos hH hb.1
  have hinv_pos : (0 : ℝ) < 1 / (Module.finrank F' F : ℝ) := by positivity
  have hlog_res : Real.log |(H.res (F' := F')).gramDet (show Fin n → ResV F' F V from b)| =
      -(n : ℝ) * Real.log (Module.finrank F' F : ℝ) + Real.log |H.gramDet b| := by
    rw [H.gramDet_res (F' := F') b,
      abs_of_pos (mul_pos (pow_pos hinv_pos n) hg_pos),
      abs_of_pos hg_pos,
      Real.log_mul (pow_pos hinv_pos n).ne' hg_pos.ne',
      Real.log_pow, one_div, Real.log_inv]
    ring
  rw [(H.res (F' := F')).deg_eq_of_isZBasisOf hb_res, H.deg_eq_of_isZBasisOf hb,
    hlog_res, log_cF_div F' F, hrk]
  have hnR : (n : ℝ) = (Module.finrank ℚ F : ℝ) * (rk F M : ℝ) := by exact_mod_cast hn
  have hNR : (Module.finrank ℚ F : ℝ) = (Module.finrank ℚ F' : ℝ) * (Module.finrank F' F : ℝ) := by
    exact_mod_cast hN_mul
  rw [hnR, Nat.cast_mul, hNR]
  field_simp [hN'_pos.ne', hr_pos.ne'] <;> ring

/-- Slope of the restriction of scalars of a lattice of positive `F`-rank. -/
theorem Herm.slope_res {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F']
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra F' F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) (M : Submodule ℤ V) (hM : IsLattice F M) (h0 : 0 < rk F M) :
    (H.res (F' := F')).slope (resSub M) = H.slope M + Real.log (cF F' / cF F) := by
  unfold Herm.slope
  rw [H.deg_res (F' := F') hH M hM, rk_resSub (F' := F') M hM.1]
  have hr_pos : (0 : ℝ) < Module.finrank F' F := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank F' F)
  have hs_pos : (0 : ℝ) < rk F M := by exact_mod_cast h0
  rw [Nat.cast_mul, mul_div_mul_left _ _ hr_pos.ne', add_div, mul_div_cancel_left₀ _ hs_pos.ne']

/-- Upper bound for the slope of the restriction of scalars:
`(H.res).slope (resSub M) ≤ H.slope M + (1 / 2) * log [F : F']`. -/
theorem Herm.slope_res_le {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F']
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra F' F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) (M : Submodule ℤ V) (hM : IsLattice F M) (h0 : 0 < rk F M) :
    (H.res (F' := F')).slope (resSub M) ≤ H.slope M + Real.log (Module.finrank F' F : ℝ) / 2 := by
  rw [H.slope_res (F' := F') hH M hM h0]
  linarith [log_cF_div_le F' F]

/-- Slope over `F` expressed via the restriction of scalars to `ℚ`:
`H.slope M = (H.res (F' := ℚ)).slope (resSub M) + log (cF F)`. -/
theorem Herm.slope_eq_slope_res_rat {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) (M : Submodule ℤ V) (hM : IsLattice F M) (h0 : 0 < rk F M) :
    H.slope M = (H.res (F' := ℚ)).slope (resSub M) + Real.log (cF F) := by
  have h := H.slope_res (F' := ℚ) hH M hM h0
  rw [Real.log_div (cF_pos ℚ).ne' (cF_pos F).ne', cF_rat, Real.log_one, zero_sub] at h
  linarith

/-- Quotient slope shift under restriction of scalars. -/
theorem Herm.relSlope_res {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F']
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra F' F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) (S T : Submodule ℤ V)
    (hS : IsLattice F S) (hT : IsLattice F T) (hrk : rk F S < rk F T) :
    (H.res (F' := F')).relSlope (resSub S) (resSub T) =
      H.relSlope S T + Real.log (cF F' / cF F) := by
  unfold Herm.relSlope
  rw [H.deg_res (F' := F') hH T hT, H.deg_res (F' := F') hH S hS,
    rk_resSub (F' := F') T hT.1, rk_resSub (F' := F') S hS.1]
  have hr_pos : (0 : ℝ) < Module.finrank F' F := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank F' F)
  have hdiff_pos : (0 : ℝ) < (rk F T : ℝ) - (rk F S : ℝ) := by
    have hlt : (rk F S : ℝ) < (rk F T : ℝ) := by exact_mod_cast hrk
    linarith
  simp only [Nat.cast_mul]
  rw [← mul_sub, ← mul_sub, mul_div_mul_left _ _ hr_pos.ne',
    show H.deg T + (rk F T : ℝ) * Real.log (cF F' / cF F) -
        (H.deg S + (rk F S : ℝ) * Real.log (cF F' / cF F)) =
      (H.deg T - H.deg S) + ((rk F T : ℝ) - (rk F S : ℝ)) * Real.log (cF F' / cF F) by ring,
    add_div, mul_div_cancel_left₀ _ hdiff_pos.ne']

/-- Shift lower bound for `muMax` under restriction of scalars. -/
theorem Herm.muMax_le_muMax_res {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F']
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra F' F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) (M : Submodule ℤ V) (hM : IsLattice F M) (h0 : 0 < rk F M) :
    H.muMax M + Real.log (cF F' / cF F) ≤ (H.res (F' := F')).muMax (resSub M) := by
  unfold Herm.muMax
  rw [← le_sub_iff_add_le]
  have hne : {μ | ∃ S : Submodule ℤ V, IsOStable F S ∧ S ≤ M ∧ 0 < rk F S ∧ μ = H.slope S}.Nonempty :=
    ⟨H.slope M, M, hM.1, le_rfl, h0, rfl⟩
  have hbdd := H.bddAbove_muMax_res (F' := F') hH M hM.2
  refine csSup_le hne ?_
  rintro μ ⟨S, hSo, hSM, hS0, rfl⟩
  rw [le_sub_iff_add_le]
  have hS_lat : IsLattice F S := ⟨hSo, fg_of_le_fg hM.2 hSM⟩
  have hmem : H.slope S + Real.log (cF F' / cF F) ∈
      {μ | ∃ S' : Submodule ℤ (ResV F' F V), IsOStable F' S' ∧ S' ≤ resSub (F' := F') (F := F) M ∧
        0 < rk F' S' ∧ μ = (H.res (F' := F')).slope S'} := by
    refine ⟨resSub (F' := F') (F := F) S, isOStable_resSub hSo, fun _ hx => hSM hx, ?_, ?_⟩
    · rw [rk_resSub (F' := F') S hSo]
      exact Nat.mul_pos Module.finrank_pos hS0
    · exact (H.slope_res (F' := F') hH S hS_lat hS0).symm
  exact le_csSup hbdd hmem

/-- Shift upper bound for `muMin` under restriction of scalars. -/
theorem Herm.muMin_res_le_muMin {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F']
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra F' F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) (M : Submodule ℤ V) (hM : IsLattice F M) (h0 : 0 < rk F M) :
    (H.res (F' := F')).muMin (resSub M) ≤ H.muMin M + Real.log (cF F' / cF F) := by
  unfold Herm.muMin
  rw [← sub_le_iff_le_add]
  have hbot_sat : IsSaturatedIn F M ⊥ := by
    refine ⟨bot_le, fun x _ hx => ?_⟩
    have hsp : Submodule.span F ((⊥ : Submodule ℤ V) : Set V) = ⊥ := by
      apply le_antisymm
      · rw [Submodule.span_le]; intro y hy; simpa using hy
      · exact bot_le
    rw [hsp, Submodule.mem_bot] at hx
    simpa using hx
  have hbot_o : IsOStable F (⊥ : Submodule ℤ V) := by
    intro a x hx
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx, smul_zero]
  have hne : {μ | ∃ S : Submodule ℤ V, IsSaturatedIn F M S ∧ IsOStable F S ∧
      rk F S < rk F M ∧ μ = H.relSlope S M}.Nonempty :=
    ⟨H.relSlope ⊥ M, ⊥, hbot_sat, hbot_o, by rw [rk_bot]; exact h0, rfl⟩
  have hbdd := H.bddBelow_muMin_res (F' := F') hH M hM.2
  refine le_csInf hne ?_
  rintro μ ⟨S, hsat, hSo, hSrk, rfl⟩
  rw [sub_le_iff_le_add]
  have hS_lat : IsLattice F S := ⟨hSo, fg_of_le_fg hM.2 hsat.1⟩
  have hmem : H.relSlope S M + Real.log (cF F' / cF F) ∈
      {μ | ∃ S' : Submodule ℤ (ResV F' F V), IsSaturatedIn F' (resSub (F' := F') (F := F) M) S' ∧
        IsOStable F' S' ∧ rk F' S' < rk F' (resSub (F' := F') (F := F) M) ∧
        μ = (H.res (F' := F')).relSlope S' (resSub (F' := F') (F := F) M)} := by
    refine ⟨resSub (F' := F') (F := F) S, (isSaturatedIn_resSub_iff (F' := F') hSo).mpr hsat,
      isOStable_resSub hSo, ?_, ?_⟩
    · rw [rk_resSub (F' := F') S hSo, rk_resSub (F' := F') M hM.1]
      exact Nat.mul_lt_mul_of_pos_left hSrk Module.finrank_pos
    · exact (H.relSlope_res (F' := F') hH S M hS_lat hM hSrk).symm
  exact csInf_le hbdd hmem

/-- Shift lower bound for `muMaxQuot` under restriction of scalars. -/
theorem Herm.muMaxQuot_le_muMaxQuot_res {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F']
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra F' F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) (M S : Submodule ℤ V) (hM : IsLattice F M)
    (hSo : IsOStable F S) (hSM : S ≤ M) (hrk : rk F S < rk F M) :
    H.muMaxQuot M S + Real.log (cF F' / cF F) ≤
      (H.res (F' := F')).muMaxQuot (resSub M) (resSub S) := by
  unfold Herm.muMaxQuot
  rw [← le_sub_iff_add_le]
  have hne : {μ | ∃ T : Submodule ℤ V, IsOStable F T ∧ S ≤ T ∧ T ≤ M ∧
      rk F S < rk F T ∧ μ = H.relSlope S T}.Nonempty :=
    ⟨H.relSlope S M, M, hM.1, hSM, le_rfl, hrk, rfl⟩
  have hbdd := H.bddAbove_muMaxQuot_res (F' := F') hH M hM.2 (resSub (F' := F') (F := F) S)
  have hS_lat : IsLattice F S := ⟨hSo, fg_of_le_fg hM.2 hSM⟩
  refine csSup_le hne ?_
  rintro μ ⟨T, hTo, hST, hTM, hTrk, rfl⟩
  rw [le_sub_iff_add_le]
  have hT_lat : IsLattice F T := ⟨hTo, fg_of_le_fg hM.2 hTM⟩
  have hmem : H.relSlope S T + Real.log (cF F' / cF F) ∈
      {μ | ∃ T' : Submodule ℤ (ResV F' F V), IsOStable F' T' ∧
        resSub (F' := F') (F := F) S ≤ T' ∧ T' ≤ resSub (F' := F') (F := F) M ∧
        rk F' (resSub (F' := F') (F := F) S) < rk F' T' ∧
        μ = (H.res (F' := F')).relSlope (resSub (F' := F') (F := F) S) T'} := by
    refine ⟨resSub (F' := F') (F := F) T, isOStable_resSub hTo, fun _ hx => hST hx,
      fun _ hx => hTM hx, ?_, ?_⟩
    · rw [rk_resSub (F' := F') S hSo, rk_resSub (F' := F') T hTo]
      exact Nat.mul_lt_mul_of_pos_left hTrk Module.finrank_pos
    · exact (H.relSlope_res (F' := F') hH S T hS_lat hT_lat hTrk).symm
  exact le_csSup hbdd hmem

/-- Minimal slope over `F` bounded below by minimal slope over `ℚ` plus `log (cF F)`. -/
theorem Herm.muMin_ge_muMin_res_rat {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) (M : Submodule ℤ V) (hM : IsLattice F M) (h0 : 0 < rk F M) :
    (H.res (F' := ℚ)).muMin (resSub M) + Real.log (cF F) ≤ H.muMin M := by
  have h := H.muMin_res_le_muMin (F' := ℚ) hH M hM h0
  rw [Real.log_div (cF_pos ℚ).ne' (cF_pos F).ne', cF_rat, Real.log_one, zero_sub] at h
  linarith

/-- Maximal slope over `F` bounded above by maximal slope over `ℚ` plus `log (cF F)`. -/
theorem Herm.muMax_le_muMax_res_rat {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) (M : Submodule ℤ V) (hM : IsLattice F M) (h0 : 0 < rk F M) :
    H.muMax M ≤ (H.res (F' := ℚ)).muMax (resSub M) + Real.log (cF F) := by
  have h := H.muMax_le_muMax_res (F' := ℚ) hH M hM h0
  rw [Real.log_div (cF_pos ℚ).ne' (cF_pos F).ne', cF_rat, Real.log_one, zero_sub] at h
  linarith

/-- Explicit evaluation of `Herm.slope_res` for `F' = ℚ`, `F = Eplus 5 = Q(sqrt 5)`,
`V = Eplus 5`, the unit-weight metric, and the rank-one lattice `O_F`. -/
theorem slope_res_Eplus5 :
    let H := weightHerm (Eplus 5) (fun _ => 1)
    let M := intRing (Eplus 5)
    Module.finrank ℚ (Eplus 5) = 2 ∧
    H.Valid ∧
    IsLattice (Eplus 5) M ∧
    rk (Eplus 5) M = 1 ∧
    rk ℚ (resSub (F' := ℚ) (F := Eplus 5) M) = 2 ∧
    H.slope M = 0 ∧
    Real.log (cF ℚ / cF (Eplus 5)) = Real.log (4 / 5) / 4 ∧
    (H.res (F' := ℚ)).slope (resSub M) = Real.log (4 / 5) / 4 ∧
    (H.res (F' := ℚ)).slope (resSub M) = H.slope M + Real.log (cF ℚ / cF (Eplus 5)) := by
  have : IsTotallyReal (Eplus 5) := L4aU.isTotallyReal_Eplus5
  let H := weightHerm (Eplus 5) (fun _ => 1)
  let M := intRing (Eplus 5)
  have hfin : Module.finrank ℚ (Eplus 5) = 2 := L4aU.finrank_Eplus5
  have hval : H.Valid := weightHerm_one_valid (Eplus 5)
  have hlat : IsLattice (Eplus 5) M := isLattice_intRing (Eplus 5)
  have hrkF : rk (Eplus 5) M = 1 := rk_intRing (Eplus 5)
  have hrkQ : rk ℚ (resSub (F' := ℚ) (F := Eplus 5) M) = 2 := by
    rw [rk_resSub (F' := ℚ) M hlat.1, hfin, hrkF, mul_one]
  have hsl : H.slope M = 0 := slope_weightHerm_one_intRing (Eplus 5)
  have hshift : Real.log (cF ℚ / cF (Eplus 5)) = Real.log (4 / 5) / 4 := log_cF_rat_div_Eplus5
  have hres_eq : (H.res (F' := ℚ)).slope (resSub M) = H.slope M + Real.log (cF ℚ / cF (Eplus 5)) :=
    H.slope_res (F' := ℚ) hval M hlat (by rw [hrkF]; exact Nat.zero_lt_one)
  have hres_val : (H.res (F' := ℚ)).slope (resSub M) = Real.log (4 / 5) / 4 := by
    rw [hres_eq, hsl, zero_add, hshift]
  exact ⟨hfin, hval, hlat, hrkF, hrkQ, hsl, hshift, hres_val, hres_eq⟩

/-- Over `Eplus 5 / ℚ` on `O_F` with unit weights, the slope of the restriction of scalars is
strictly smaller than the original slope, so omitting `log (cF F' / cF F)` fails. -/
theorem slope_res_without_shift_fails :
    let H := weightHerm (Eplus 5) (fun _ => 1)
    let M := intRing (Eplus 5)
    H.Valid ∧ IsLattice (Eplus 5) M ∧ 0 < rk (Eplus 5) M ∧
    (H.res (F' := ℚ)).slope (resSub M) < H.slope M ∧
    (H.res (F' := ℚ)).slope (resSub M) ≠ H.slope M := by
  obtain ⟨-, hval, hlat, hrkF, -, hsl, -, hres_val, -⟩ := slope_res_Eplus5
  have hlt : ((weightHerm (Eplus 5) (fun _ => 1)).res (F' := ℚ)).slope (resSub (intRing (Eplus 5))) <
      (weightHerm (Eplus 5) (fun _ => 1)).slope (intRing (Eplus 5)) := by
    rw [hres_val, hsl]
    have h := log_cF_rat_div_Eplus5_lt_zero
    rwa [log_cF_rat_div_Eplus5] at h
  exact ⟨hval, hlat, by rw [hrkF]; exact Nat.zero_lt_one, hlt, hlt.ne⟩

/-- The unshifted slope equality `(H.res).slope (resSub M) = H.slope M` does not hold in general
for totally real quadratic extensions. -/
theorem not_slope_res_eq_slope :
    ¬ (∀ (F' F : Type) [Field F'] [NumberField F'] [IsTotallyReal F']
        [Field F] [NumberField F] [IsTotallyReal F] [Algebra F' F]
        (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (H : Herm F V), H.Valid → ∀ (M : Submodule ℤ V), IsLattice F M → 0 < rk F M →
          (H.res (F' := F')).slope (resSub M) = H.slope M) := by
  intro hall
  have : IsTotallyReal (Eplus 5) := L4aU.isTotallyReal_Eplus5
  obtain ⟨hval, hlat, hrk, -, hne⟩ := slope_res_without_shift_fails
  exact hne (hall ℚ (Eplus 5) (Eplus 5) (weightHerm (Eplus 5) (fun _ => 1)) hval
    (intRing (Eplus 5)) hlat hrk)

end

end Targets
