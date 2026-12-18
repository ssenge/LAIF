import Mathlib
import Targets.LatDefs
import CycB
import Units.T12_L4a_cF
import U12H4_Basis
import U12H4_RankOne
import U12H4_Dual

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

/-!
# Lemma 4(d) for rank-one Hermitian lattices

Main theorems:
* `lemma4d_concrete_exact`: for totally real number fields `F' ⊆ F` and any rank-one `𝓞 F`-lattice `L`,
  `μmin(Res_{F/F'} L) ≥ deg L - 2 ln c_F + ln c_{F'} - (1/2) ln N_F`;
* `lemma4d_concrete`: adding `CBounds F` (`c_F² ≤ 2`) and `2 N_F ≤ n`,
  `μmin(Res_{F/F'} L) ≥ deg L - ln n`;
* `nonvac_quad5`: explicit non-vacuity at `F = ℚ(√5) = Eplus 5`, `L = 𝓞 F`, with computed degrees
  and Euclidean duality;
* `dualityZ_lemma4c_instance_rat`: concrete verification of the conclusions of `DualityZ` and
  `Lemma4cConcrete` on `ℚ` with unit weight;
* `failing_without_different_quad5`: for `F = ℚ(√5)`, omitting the different ideal (norm `5`)
  produces a degree mismatch `(1/2) ln 5 ≠ 0` and breaks Euclidean duality (`¬ IsEuclidDual`).
-/

open scoped BigOperators Matrix nonZeroDivisors
open Targets NumberField Module

namespace U12H4

noncomputable section
open Classical

/-! ### Auxiliary bounds on `cF` and `ResV` dimensions -/

/-- `cF F > 0` for every number field `F`. -/
theorem cF_pos (F : Type*) [Field F] [NumberField F] : 0 < cF F := by
  have hN : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hD : (0 : ℝ) < |(NumberField.discr F : ℝ)| := by
    exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero F)
  unfold cF
  exact Real.rpow_pos_of_pos (div_pos hD (pow_pos hN _)) _

/-- `1 / N_F ≤ c_F²` for every number field `F`. -/
theorem one_div_le_cF_sq (F : Type*) [Field F] [NumberField F] :
    1 / (Module.finrank ℚ F : ℝ) ≤ cF F ^ 2 := by
  have hN : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hD1 : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
    have : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    exact_mod_cast this
  have hD : (0 : ℝ) < |(NumberField.discr F : ℝ)| := lt_of_lt_of_le one_pos hD1
  have hsq : cF F ^ 2 = |(NumberField.discr F : ℝ)| ^ (1 / (Module.finrank ℚ F : ℝ)) /
      (Module.finrank ℚ F : ℝ) := by
    unfold cF
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (div_pos hD (pow_pos hN _)).le]
    have hexp : (1 / (2 * (Module.finrank ℚ F : ℝ))) * ((2 : ℕ) : ℝ) =
        1 / (Module.finrank ℚ F : ℝ) := by
      push_cast
      rw [one_div, mul_inv_rev, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one, ← one_div]
    rw [hexp, Real.div_rpow hD.le (pow_pos hN _).le,
      ← Real.rpow_natCast (Module.finrank ℚ F : ℝ) (Module.finrank ℚ F), ← Real.rpow_mul hN.le]
    have hmul : (Module.finrank ℚ F : ℝ) * (1 / (Module.finrank ℚ F : ℝ)) = 1 := by
      rw [one_div, mul_inv_cancel₀ hN.ne']
    rw [hmul, Real.rpow_one]
  rw [hsq]
  have hrd : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| ^ (1 / (Module.finrank ℚ F : ℝ)) :=
    Real.one_le_rpow hD1 (by positivity)
  exact div_le_div_of_nonneg_right hrd hN.le

/-- `ResV ℚ F F` is `ℚ`-linearly isomorphic to `F`. -/
def resV_self_equiv (F : Type) [Field F] [NumberField F] : ResV ℚ F F ≃ₗ[ℚ] F where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun q x => by
    show (algebraMap ℚ F q) • (show F from x) = q • (show F from x)
    rw [smul_eq_mul, Algebra.smul_def]

/-! ### Main theorem: Lemma 4(d) for rank-one lattices -/

/-- Lemma 4(d), first inequality: for totally real number fields `F' ⊆ F`, a valid Hermitian
metric `H` on `V`, and a rank-one `𝓞 F`-lattice `L`,
`μmin(Res_{F/F'} L) ≥ deg L - 2 ln c_F + ln c_{F'} - (1/2) ln N_F`. -/
theorem lemma4d_concrete_exact {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F']
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra F' F]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) {L : Submodule ℤ V}
    (hL : IsLattice F L) (hrk : rk F L = 1)
    (hDual : DualityZ) (h4c : Lemma4cConcrete) :
    H.deg L - 2 * Real.log (cF F) + Real.log (cF F') - Real.log (Module.finrank ℚ F : ℝ) / 2 ≤
      (H.res (F' := F')).muMin (resSub (F' := F') (F := F) L) := by
  obtain ⟨a, ha, w, hw, hdegL, hmuMinQ, hbdd_trans⟩ := rankOne_exists_model H hH hL hrk
  let Ha := weightHerm F w
  let Hd := weightHerm F (dualWeights F w)
  let La := fracIdealSub a
  let Ld := fracIdealSub (dualIdeal a)
  have hHa : Ha.Valid := weightHerm_valid w hw
  have hHd : Hd.Valid := weightHerm_valid (dualWeights F w) (dualWeights_pos F hw)
  have hHaQ : (Ha.res (F' := ℚ)).Valid := res_valid_of_valid Ha hHa
  have hHdQ : (Hd.res (F' := ℚ)).Valid := res_valid_of_valid Hd hHd
  have : FiniteDimensional ℚ (ResV ℚ F F) :=
    Module.Finite.equiv (resV_self_equiv F).symm
  have hfin_eq : Module.finrank ℚ (ResV ℚ F F) = Module.finrank ℚ F :=
    (resV_self_equiv F).finrank_eq
  have hrk_a : rk ℚ (resSub (F' := ℚ) (F := F) La) = Module.finrank ℚ F := by
    rw [rk_rat_eq_finrank_mul_rk La (fracIdealSub_isLattice a).1, fracIdealSub_rk ha, mul_one]
  have hdual_pair := isEuclidDual_rankOne ha w hw
  obtain ⟨_, hmu_dual, hbdd_a⟩ :=
    hDual (ResV ℚ F F) (ResV ℚ F F) (Ha.res (F' := ℚ)) (Hd.res (F' := ℚ)) hHaQ hHdQ
      (resSub (F' := ℚ) (F := F) La) (resSub (F' := ℚ) (F := F) Ld)
      (isLattice_resSub (F' := ℚ) (F := F) (fracIdealSub_isLattice a))
      (isLattice_resSub (F' := ℚ) (F := F) (fracIdealSub_isLattice (dualIdeal a)))
      (by rw [hrk_a]; exact Module.finrank_pos)
      (by rw [hrk_a, hfin_eq])
      hdual_pair
  have h4c_dual :=
    h4c ℚ F F Hd hHd Ld (fracIdealSub_isLattice (dualIdeal a))
      (by rw [fracIdealSub_rk (dualIdeal_ne_zero ha)]; exact one_pos)
  have hmuMax_d : Hd.muMax Ld = Hd.deg Ld :=
    rankOne_muMax_eq_deg Hd hHd (fracIdealSub_isLattice (dualIdeal a))
      (fracIdealSub_rk (dualIdeal_ne_zero ha))
  have hdeg_d : Hd.deg Ld = -Ha.deg La + 2 * Real.log (cF F) :=
    deg_dual_rankOne_cF ha w hw
  have hshift := muMin_res_ge (F' := F') H hH hL (by omega) (hbdd_trans hbdd_a)
  rw [hmuMinQ] at hshift
  rw [hmu_dual, hmuMax_d, hdeg_d] at h4c_dual
  dsimp only [Ha, La] at h4c_dual
  rw [← hdegL] at h4c_dual
  linarith

/-- Lemma 4(d) for rank-one lattices: for totally real number fields `F' ⊆ F` with `CBounds F`
and `2 N_F ≤ n`, every rank-one `𝓞 F`-lattice `L` satisfies both
`μmin(Res_{F/F'} L) ≥ deg L - 2 ln c_F + ln c_{F'} - (1/2) ln N_F` and
`μmin(Res_{F/F'} L) ≥ deg L - ln n`. -/
theorem lemma4d_concrete {F' F : Type} [Field F'] [NumberField F'] [IsTotallyReal F']
    [Field F] [NumberField F] [IsTotallyReal F] [Algebra F' F]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (H : Herm F V) (hH : H.Valid) {L : Submodule ℤ V}
    (hL : IsLattice F L) (hrk : rk F L = 1)
    (hDual : DualityZ) (h4c : Lemma4cConcrete)
    (hcF : CBounds F) {n : ℕ} (hn : 2 * Module.finrank ℚ F ≤ n) :
    H.deg L - 2 * Real.log (cF F) + Real.log (cF F') - Real.log (Module.finrank ℚ F : ℝ) / 2 ≤
      (H.res (F' := F')).muMin (resSub (F' := F') (F := F) L) ∧
    H.deg L - Real.log (n : ℝ) ≤ (H.res (F' := F')).muMin (resSub (F' := F') (F := F) L) := by
  have : FiniteDimensional F' F := Module.Finite.of_restrictScalars_finite ℚ F' F
  have h1 := lemma4d_concrete_exact (F' := F') H hH hL hrk hDual h4c
  have hN1 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hN'1 : (1 : ℝ) ≤ (Module.finrank ℚ F' : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F'))
  have hNn : (Module.finrank ℚ F : ℝ) ≤ (n : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    have : (2 : ℝ) * (Module.finrank ℚ F : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hN'leN : Module.finrank ℚ F' ≤ Module.finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F' F]
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos
  have hN'n : (Module.finrank ℚ F' : ℝ) ≤ (n : ℝ) / 2 := by
    have : (Module.finrank ℚ F' : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by exact_mod_cast hN'leN
    linarith
  have harith := CycB.lemma4d_arith (cF F) (cF F') (Module.finrank ℚ F : ℝ)
    (Module.finrank ℚ F' : ℝ) (n : ℝ) hN1 hN'1 hNn hN'n (cF_pos F) (cF_pos F')
    hcF.2 (one_div_le_cF_sq F')
  exact ⟨h1, by linarith⟩

/-! ### Non-vacuity at `F = ℚ(√5) = Eplus 5` and satisfiability check on `ℚ` -/

/-- Satisfiability of the conclusions of `DualityZ` and `Lemma4cConcrete` on `ℚ` with unit weight:
`μ(ℤ^∨) = -μ(ℤ) = 0`, `μmax(ℤ^∨) = -μmin(ℤ) = 0`, and `μmax(Res_{ℚ/ℚ} ℤ) ≤ μmax(ℤ) + 0`. -/
theorem dualityZ_lemma4c_instance_rat :
    let H := weightHerm ℚ (fun _ => (1 : ℝ))
    let L := fracIdealSub (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)
    H.Valid ∧ IsLattice ℚ L ∧ rk ℚ L = 1 ∧
    IsEuclidDual (H.res (F' := ℚ)) (resSub (F' := ℚ) (F := ℚ) L)
      (H.res (F' := ℚ)) (resSub (F' := ℚ) (F := ℚ) L) ∧
    (H.res (F' := ℚ)).slope (resSub (F' := ℚ) (F := ℚ) L) =
      -(H.res (F' := ℚ)).slope (resSub (F' := ℚ) (F := ℚ) L) ∧
    (H.res (F' := ℚ)).muMax (resSub (F' := ℚ) (F := ℚ) L) =
      -(H.res (F' := ℚ)).muMin (resSub (F' := ℚ) (F := ℚ) L) ∧
    (H.res (F' := ℚ)).muMax (resSub (F' := ℚ) (F := ℚ) L) ≤
      H.muMax L + Real.log (Module.finrank ℚ ℚ : ℝ) / 2 := by
  intro H L
  have : FiniteDimensional ℚ (ResV ℚ ℚ ℚ) := Module.Finite.equiv (resV_self_equiv ℚ).symm
  have hw : ∀ σ : ℚ →+* ℝ, 0 < (1 : ℝ) := fun _ => one_pos
  have hH : H.Valid := weightHerm_valid (fun _ => (1 : ℝ)) hw
  have hL : IsLattice ℚ L := fracIdealSub_isLattice 1
  have hrk : rk ℚ L = 1 := fracIdealSub_rk one_ne_zero
  have hdegL : H.deg L = 0 := by
    rw [deg_weightHerm_fracIdeal one_ne_zero _ hw, FractionalIdeal.absNorm_one]
    simp
  have hdegQ : (H.res (F' := ℚ)).deg (resSub (F' := ℚ) (F := ℚ) L) = 0 := by
    obtain ⟨b, hb, _⟩ := discr_fracIdealBasis (F := ℚ) (a := 1) one_ne_zero
    have hbQ : IsZBasisOf (resSub (F' := ℚ) (F := ℚ) L) (fun i => b i) :=
      ⟨hb.1, by ext x; exact SetLike.ext_iff.mp hb.2 x⟩
    rw [deg_eq_of_isZBasisOf (H.res (F' := ℚ)) hbQ, gramDet_res (F' := ℚ) H b]
    have hdeg' := deg_eq_of_isZBasisOf H hb
    rw [hdegL] at hdeg'
    simp only [Module.finrank_self, Nat.cast_one, div_one, NumberField.discr_rat, Int.cast_one,
      abs_one, Real.log_one, mul_zero, sub_zero, one_pow, one_mul] at hdeg' ⊢
    exact hdeg'.symm
  have hrkQ : rk ℚ (resSub (F' := ℚ) (F := ℚ) L) = 1 := by
    rw [rk_rat_eq_finrank_mul_rk L hL.1, hrk, Module.finrank_self, one_mul]
  have hmuMaxQ : (H.res (F' := ℚ)).muMax (resSub (F' := ℚ) (F := ℚ) L) = 0 := by
    rw [rankOne_muMax_eq_deg (H.res (F' := ℚ)) (res_valid_of_valid H hH)
      (isLattice_resSub (F' := ℚ) (F := ℚ) hL) hrkQ, hdegQ]
  have hmuMinQ : (H.res (F' := ℚ)).muMin (resSub (F' := ℚ) (F := ℚ) L) = 0 := by
    unfold Herm.muMin
    have hset : {μ | ∃ S : Submodule ℤ (ResV ℚ ℚ ℚ),
        IsSaturatedIn ℚ (resSub (F' := ℚ) (F := ℚ) L) S ∧ IsOStable ℚ S ∧
        rk ℚ S < rk ℚ (resSub (F' := ℚ) (F := ℚ) L) ∧
        μ = (H.res (F' := ℚ)).relSlope S (resSub (F' := ℚ) (F := ℚ) L)} = {0} := by
      ext μ
      constructor
      · rintro ⟨S, _, _, hlt, rfl⟩
        have hrkS : rk ℚ S = 0 := by omega
        have hbot : S = ⊥ := by
          unfold rk at hrkS
          have h0 := Submodule.finrank_eq_zero.mp hrkS
          rw [eq_bot_iff]
          intro x hx
          have : x ∈ Submodule.span ℚ (S : Set (ResV ℚ ℚ ℚ)) := Submodule.subset_span hx
          rw [h0] at this
          simpa using this
        subst hbot
        have hdeg0 : (H.res (F' := ℚ)).deg (⊥ : Submodule ℤ (ResV ℚ ℚ ℚ)) = 0 := by
          have hb0 : IsZBasisOf (⊥ : Submodule ℤ (ResV ℚ ℚ ℚ)) (Fin.elim0 : Fin 0 → ResV ℚ ℚ ℚ) :=
            ⟨linearIndependent_empty_type, by rw [Set.range_eq_empty, Submodule.span_empty]⟩
          rw [deg_eq_of_isZBasisOf _ hb0]
          simp [Herm.gramDet, NumberField.discr_rat]
        unfold Herm.relSlope
        rw [hdegQ, hdeg0, hrkQ, hrkS]
        norm_num
      · intro h
        rw [Set.mem_singleton_iff.mp h]
        refine ⟨⊥, ⟨bot_le, fun x _ hx => by simpa using hx⟩, isOStable_rat _, by
          rw [rk_bot, hrkQ]; exact one_pos, ?_⟩
        have hdeg0 : (H.res (F' := ℚ)).deg (⊥ : Submodule ℤ (ResV ℚ ℚ ℚ)) = 0 := by
          have hb0 : IsZBasisOf (⊥ : Submodule ℤ (ResV ℚ ℚ ℚ)) (Fin.elim0 : Fin 0 → ResV ℚ ℚ ℚ) :=
            ⟨linearIndependent_empty_type, by rw [Set.range_eq_empty, Submodule.span_empty]⟩
          rw [deg_eq_of_isZBasisOf _ hb0]
          simp [Herm.gramDet, NumberField.discr_rat]
        unfold Herm.relSlope
        rw [hdegQ, hdeg0, hrkQ, rk_bot]
        norm_num
    rw [hset, csInf_singleton]
  have hdual_rat : IsEuclidDual (H.res (F' := ℚ)) (resSub (F' := ℚ) (F := ℚ) L)
      (H.res (F' := ℚ)) (resSub (F' := ℚ) (F := ℚ) L) := by
    have h1 := isEuclidDual_rankOne (F := ℚ) (a := 1) one_ne_zero (fun _ => (1 : ℝ)) hw
    have hw_eq : dualWeights ℚ (fun _ => (1 : ℝ)) = fun _ => (1 : ℝ) := by
      ext σ; simp [dualWeights]
    have hd_eq : dualIdeal (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 1 := by
      rw [dualIdeal, one_mul]
      have hnorm : Ideal.absNorm (differentIdeal ℤ (𝓞 ℚ)) = 1 := by
        rw [NumberField.absNorm_differentIdeal ℚ (𝓞 ℚ), NumberField.discr_rat]
        rfl
      have htop : differentIdeal ℤ (𝓞 ℚ) = ⊤ :=
        Ideal.absNorm_eq_one_iff.mp hnorm
      rw [htop, FractionalIdeal.coeIdeal_top, inv_one]
    rw [hw_eq, hd_eq] at h1
    exact h1
  refine ⟨hH, hL, hrk, hdual_rat, ?_, ?_, ?_⟩
  · unfold Herm.slope; rw [hdegQ, hrkQ]; norm_num
  · rw [hmuMaxQ, hmuMinQ]; norm_num
  · rw [hmuMaxQ, rankOne_muMax_eq_deg H hH hL hrk, hdegL]
    simp

/-- Non-vacuity at `F = ℚ(√5) = Eplus 5`, `L = 𝓞 F`, unit weights `w = 1`:
`[F : ℚ] = 2`, `Nm(D_F) = 5`, `CBounds F` holds (`c_F² = √5 / 2`), `deg L = 0`,
`deg L^∨ = (1/2) ln 5 - ln 2 = 2 ln c_F`, and Euclidean duality holds. -/
theorem nonvac_quad5 :
    let w : (Eplus 5 →+* ℝ) → ℝ := fun _ => 1
    let L : Submodule ℤ (Eplus 5) := fracIdealSub (1 : FractionalIdeal (𝓞 (Eplus 5))⁰ (Eplus 5))
    let Ldual : Submodule ℤ (Eplus 5) := fracIdealSub (dualIdeal (1 : FractionalIdeal (𝓞 (Eplus 5))⁰ (Eplus 5)))
    Module.finrank ℚ (Eplus 5) = 2 ∧
    Ideal.absNorm (differentIdeal ℤ (𝓞 (Eplus 5))) = 5 ∧
    CBounds (Eplus 5) ∧
    (weightHerm (Eplus 5) w).deg L = 0 ∧
    (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).deg Ldual = Real.log 5 / 2 - Real.log 2 ∧
    (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).deg Ldual = 2 * Real.log (cF (Eplus 5)) ∧
    IsEuclidDual
      ((weightHerm (Eplus 5) w).res (F' := ℚ)) (resSub (F' := ℚ) (F := Eplus 5) L)
      ((weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).res (F' := ℚ))
        (resSub (F' := ℚ) (F := Eplus 5) Ldual) := by
  have : IsTotallyReal (Eplus 5) := Targets.L4aU.isTotallyReal_Eplus5
  intro w L Ldual
  have hw : ∀ σ : Eplus 5 →+* ℝ, 0 < w σ := fun _ => one_pos
  have hfin : Module.finrank ℚ (Eplus 5) = 2 := Targets.L4aU.finrank_Eplus5
  have hdiscr : (NumberField.discr (Eplus 5)).natAbs = 5 := Targets.L4aU.natAbs_discr_Eplus5
  have hdiff : Ideal.absNorm (differentIdeal ℤ (𝓞 (Eplus 5))) = 5 := by
    rw [NumberField.absNorm_differentIdeal (Eplus 5) (𝓞 (Eplus 5)), hdiscr]
  have hdiscrR : |(NumberField.discr (Eplus 5) : ℝ)| = 5 := by
    have : ((NumberField.discr (Eplus 5)).natAbs : ℝ) = |(NumberField.discr (Eplus 5) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [← this, hdiscr]; norm_num
  have hcF_sq : cF (Eplus 5) ^ 2 = Real.sqrt 5 / 2 := by
    rw [Targets.L4aU.cF_sq_of_natAbs (Eplus 5) 2 hfin (by norm_num), hdiscr]
    unfold CycB.rdF
    rw [Real.sqrt_eq_rpow]
    norm_num
  have hcB : CBounds (Eplus 5) := by
    refine ⟨one_div_le_cF_sq (Eplus 5), ?_⟩
    rw [hcF_sq]
    have h5 : Real.sqrt 5 ≤ 4 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith
  have hdegL : (weightHerm (Eplus 5) w).deg L = 0 := by
    rw [deg_weightHerm_fracIdeal one_ne_zero w hw, FractionalIdeal.absNorm_one]
    simp [w]
  have hdegDual_cF :
      (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).deg Ldual = 2 * Real.log (cF (Eplus 5)) := by
    rw [deg_dual_rankOne_cF one_ne_zero w hw, hdegL, neg_zero, zero_add]
  have hdegDual_val :
      (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).deg Ldual = Real.log 5 / 2 - Real.log 2 := by
    rw [hdegDual_cF, two_mul_log_cF (Eplus 5), hfin, hdiscrR]
    push_cast
    ring
  have hdual := isEuclidDual_rankOne (F := Eplus 5) (a := 1) one_ne_zero w hw
  exact ⟨hfin, hdiff, hcB, hdegL, hdegDual_val, hdegDual_cF, hdual⟩

/-! ### Failing case: omitting the different ideal at `F = ℚ(√5)` -/

/-- Failing case at `F = ℚ(√5) = Eplus 5`: without the different ideal (norm `5`), replacing
`(a * D_F)⁻¹` by `a⁻¹ = 𝓞 F` with dual weights `N_F² / w = 4` gives degree `-ln 2` instead of
`(1/2) ln 5 - ln 2` (mismatch `(1/2) ln 5 ≠ 0`), and the Euclidean `ℤ`-dual is NOT isometric
to `Res_{F/ℚ}(𝓞 F, 4)`. -/
theorem failing_without_different_quad5 :
    let w : (Eplus 5 →+* ℝ) → ℝ := fun _ => 1
    let L : Submodule ℤ (Eplus 5) := fracIdealSub (1 : FractionalIdeal (𝓞 (Eplus 5))⁰ (Eplus 5))
    let Ldual : Submodule ℤ (Eplus 5) := fracIdealSub (dualIdeal (1 : FractionalIdeal (𝓞 (Eplus 5))⁰ (Eplus 5)))
    Ideal.absNorm (differentIdeal ℤ (𝓞 (Eplus 5))) = 5 ∧
    (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).deg L = -Real.log 2 ∧
    (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).deg Ldual -
      (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).deg L = Real.log 5 / 2 ∧
    (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).deg L ≠
      (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).deg Ldual ∧
    ¬ IsEuclidDual
      ((weightHerm (Eplus 5) w).res (F' := ℚ)) (resSub (F' := ℚ) (F := Eplus 5) L)
      ((weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).res (F' := ℚ))
        (resSub (F' := ℚ) (F := Eplus 5) L) := by
  have : IsTotallyReal (Eplus 5) := Targets.L4aU.isTotallyReal_Eplus5
  intro w L Ldual
  have hw : ∀ σ : Eplus 5 →+* ℝ, 0 < w σ := fun _ => one_pos
  have hfin : Module.finrank ℚ (Eplus 5) = 2 := Targets.L4aU.finrank_Eplus5
  have hdiscr : (NumberField.discr (Eplus 5)).natAbs = 5 := Targets.L4aU.natAbs_discr_Eplus5
  have hdiscrR : |(NumberField.discr (Eplus 5) : ℝ)| = 5 := by
    have : ((NumberField.discr (Eplus 5)).natAbs : ℝ) = |(NumberField.discr (Eplus 5) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [← this, hdiscr]; norm_num
  have hdiff : Ideal.absNorm (differentIdeal ℤ (𝓞 (Eplus 5))) = 5 := by
    rw [NumberField.absNorm_differentIdeal (Eplus 5) (𝓞 (Eplus 5)), hdiscr]
  have hdw_eq : ∀ σ : Eplus 5 →+* ℝ, dualWeights (Eplus 5) w σ = 4 := fun σ => by
    unfold dualWeights
    rw [hfin]
    norm_num [w]
  have hdeg_wrong : (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).deg L = -Real.log 2 := by
    rw [deg_weightHerm_fracIdeal one_ne_zero (dualWeights (Eplus 5) w) (dualWeights_pos _ hw),
      FractionalIdeal.absNorm_one]
    simp_rw [hdw_eq]
    rw [Finset.sum_const, Finset.card_univ, Targets.card_places_real, hfin, nsmul_eq_mul]
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]
      push_cast
      rfl
    rw [hlog4]
    simp only [Rat.cast_one, Real.log_one, mul_zero, zero_sub, Nat.cast_ofNat]
    ring
  have hdeg_true :
      (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).deg Ldual = Real.log 5 / 2 - Real.log 2 :=
    nonvac_quad5.2.2.2.2.1
  have hmismatch :
      (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).deg Ldual -
        (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).deg L = Real.log 5 / 2 := by
    rw [hdeg_true, hdeg_wrong]
    ring
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hne_deg :
      (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).deg L ≠
        (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).deg Ldual := by
    intro heq
    linarith
  -- Show `¬ IsEuclidDual` by comparing Gram determinants of the two lattices under `H'`.
  have hnot_dual :
      ¬ IsEuclidDual
        ((weightHerm (Eplus 5) w).res (F' := ℚ)) (resSub (F' := ℚ) (F := Eplus 5) L)
        ((weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).res (F' := ℚ))
          (resSub (F' := ℚ) (F := Eplus 5) L) := by
    intro hbad
    have hgood := isEuclidDual_rankOne (F := Eplus 5) (a := 1) one_ne_zero w hw
    obtain ⟨φ₁, hφ₁_iso, hφ₁_lat⟩ := hbad
    obtain ⟨φ₂, hφ₂_iso, hφ₂_lat⟩ := hgood
    let σ₀ : ℚ →+* ℝ := Rat.castHom ℝ
    let H' := (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).res (F' := ℚ)
    have hH'_valid : H'.Valid :=
      res_valid_of_valid _ (weightHerm_valid _ (dualWeights_pos _ hw))
    have hι_inj : Function.Injective (H'.ι σ₀) := by
      intro x y hxy
      have h0 : H'.ι σ₀ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hsub : x - y = 0 := hH'_valid.2.2.2.2 (x - y) fun σ => by
        rw [Subsingleton.elim σ σ₀]; exact h0
      exact sub_eq_zero.mp hsub
    let ψ : H'.P σ₀ ≃ₗ[ℝ] H'.P σ₀ := φ₁.trans φ₂.symm
    have hψ_iso : ∀ u v, H'.h σ₀ (ψ u) (ψ v) = H'.h σ₀ u v := fun u v => by
      have h1 := hφ₂_iso (ψ u) (ψ v)
      have h2 : φ₂ (ψ u) = φ₁ u := φ₂.apply_symm_apply (φ₁ u)
      have h3 : φ₂ (ψ v) = φ₁ v := φ₂.apply_symm_apply (φ₁ v)
      rw [h2, h3] at h1
      rw [← h1, hφ₁_iso]
    -- `ψ` maps `H'.ι σ₀ '' L` bijectively onto `H'.ι σ₀ '' Ldual`.
    have hmap_fwd : ∀ x ∈ resSub (F' := ℚ) (F := Eplus 5) L,
        ∃ y ∈ resSub (F' := ℚ) (F := Eplus 5) Ldual,
        H'.ι σ₀ y = ψ (H'.ι σ₀ x) := fun x hx => by
      have hp : φ₁ (H'.ι σ₀ x) ∈ euclidDualSub ((weightHerm (Eplus 5) w).res (F' := ℚ))
          (resSub (F' := ℚ) (F := Eplus 5) L) := (hφ₁_lat _).mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hy_eq⟩ := (hφ₂_lat _).mp hp
      refine ⟨y, hy, ?_⟩
      apply φ₂.injective
      rw [hy_eq]
      exact (φ₂.apply_symm_apply (φ₁ (H'.ι σ₀ x))).symm
    have hmap_bwd : ∀ y ∈ resSub (F' := ℚ) (F := Eplus 5) Ldual,
        ∃ x ∈ resSub (F' := ℚ) (F := Eplus 5) L,
        H'.ι σ₀ y = ψ (H'.ι σ₀ x) := fun y hy => by
      have hp : φ₂ (H'.ι σ₀ y) ∈ euclidDualSub ((weightHerm (Eplus 5) w).res (F' := ℚ))
          (resSub (F' := ℚ) (F := Eplus 5) L) := (hφ₂_lat _).mpr ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hx_eq⟩ := (hφ₁_lat _).mp hp
      refine ⟨x, hx, ?_⟩
      apply φ₂.injective
      rw [← hx_eq]
      exact (φ₂.apply_symm_apply (φ₁ (H'.ι σ₀ x))).symm
    obtain ⟨b₁, hb₁, hdiscr₁⟩ := discr_fracIdealBasis (F := Eplus 5) (a := 1) one_ne_zero
    obtain ⟨b₂, hb₂, hdiscr₂⟩ :=
      discr_fracIdealBasis (F := Eplus 5) (a := dualIdeal 1) (dualIdeal_ne_zero one_ne_zero)
    let b₁R : Fin (Module.finrank ℚ (Eplus 5)) → ResV ℚ (Eplus 5) (Eplus 5) := fun i => b₁ i
    let b₂R : Fin (Module.finrank ℚ (Eplus 5)) → ResV ℚ (Eplus 5) (Eplus 5) := fun i => b₂ i
    have hb₁R : IsZBasisOf (resSub (F' := ℚ) (F := Eplus 5) L) b₁R :=
      ⟨hb₁.1, by ext x; exact SetLike.ext_iff.mp hb₁.2 x⟩
    have hb₂R : IsZBasisOf (resSub (F' := ℚ) (F := Eplus 5) Ldual) b₂R :=
      ⟨hb₂.1, by ext x; exact SetLike.ext_iff.mp hb₂.2 x⟩
    have hb₁_mem : ∀ i, b₁R i ∈ resSub (F' := ℚ) (F := Eplus 5) L :=
      fun i => hb₁R.2 ▸ Submodule.subset_span ⟨i, rfl⟩
    have hb₂_mem : ∀ i, b₂R i ∈ resSub (F' := ℚ) (F := Eplus 5) Ldual :=
      fun i => hb₂R.2 ▸ Submodule.subset_span ⟨i, rfl⟩
    choose f₁ hf₁_mem hf₁_eq using fun i => hmap_fwd _ (hb₁_mem i)
    choose f₂ hf₂_mem hf₂_eq using fun i => hmap_bwd _ (hb₂_mem i)
    -- Express `f₁ i` in the `ℤ`-basis `b₂`, and `f₂ i` in the `ℤ`-basis `b₁`.
    have hc₁_ex : ∀ i, ∃ c : Fin (Module.finrank ℚ (Eplus 5)) → ℤ,
        ∑ j, c j • b₂R j = f₁ i := fun i =>
      (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hb₂R.2.symm ▸ hf₁_mem i)
    have hc₂_ex : ∀ i, ∃ c : Fin (Module.finrank ℚ (Eplus 5)) → ℤ,
        ∑ j, c j • b₁R j = f₂ i := fun i =>
      (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hb₁R.2.symm ▸ hf₂_mem i)
    choose c₁ hc₁ using hc₁_ex
    choose c₂ hc₂ using hc₂_ex
    let Z₁ : Matrix (Fin (Module.finrank ℚ (Eplus 5))) (Fin (Module.finrank ℚ (Eplus 5))) ℤ :=
      Matrix.of c₁
    let Z₂ : Matrix (Fin (Module.finrank ℚ (Eplus 5))) (Fin (Module.finrank ℚ (Eplus 5))) ℤ :=
      Matrix.of c₂
    -- `Z₂ * Z₁ = 1` because `ψ` is linear and injective.
    have hmul : Z₂ * Z₁ = 1 := by
      ext i k
      have hsum_ι : H'.ι σ₀ (∑ l, (Z₂ * Z₁) i l • b₂R l) = H'.ι σ₀ (b₂R i) := by
        have h1 : (∑ l, (Z₂ * Z₁) i l • b₂R l) = ∑ j, c₂ i j • f₁ j := by
          calc ∑ l, (Z₂ * Z₁) i l • b₂R l
              = ∑ l, (∑ j, c₂ i j * c₁ j l) • b₂R l := by
                simp [Matrix.mul_apply, Z₁, Z₂]
            _ = ∑ l, ∑ j, (c₂ i j * c₁ j l) • b₂R l :=
                Finset.sum_congr rfl fun l _ => Finset.sum_smul ..
            _ = ∑ j, ∑ l, c₂ i j • (c₁ j l • b₂R l) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
                rw [mul_smul]
            _ = ∑ j, c₂ i j • ∑ l, c₁ j l • b₂R l :=
                Finset.sum_congr rfl fun j _ => (Finset.smul_sum).symm
            _ = ∑ j, c₂ i j • f₁ j :=
                Finset.sum_congr rfl fun j _ => by rw [hc₁ j]
        rw [h1, map_sum]
        have h2 : ∑ j, H'.ι σ₀ (c₂ i j • f₁ j) = ψ (H'.ι σ₀ (f₂ i)) := by
          have h3 : ∑ j, H'.ι σ₀ (c₂ i j • f₁ j) =
              ∑ j, c₂ i j • ψ (H'.ι σ₀ (b₁R j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_zsmul, hf₁_eq j]
          rw [h3, ← hc₂ i, map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_zsmul, map_zsmul]
        rw [h2, ← hf₂_eq i]
      have hsum_eq : ∑ l, (Z₂ * Z₁) i l • b₂R l = b₂R i := hι_inj hsum_ι
      have h0 : ∑ l, ((Z₂ * Z₁) i l - (1 : Matrix _ _ ℤ) i l) • b₂R l = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]
        rw [sub_eq_zero, hsum_eq]
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [Matrix.one_apply, hli.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hb₂R_li : LinearIndependent ℤ b₂R := hb₂.1
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hb₂R_li _ h0 k)
    have hzsq : (Z₁.det : ℝ) ^ 2 = 1 := by
      have hdet_mul : Z₂.det * Z₁.det = 1 := by
        rw [← Matrix.det_mul, hmul, Matrix.det_one]
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet_mul with h | h
      · rw [h.2]; norm_num
      · rw [h.2]; norm_num
    -- Gram determinant of `b₁` under `H'` equals Gram determinant of `f₁`, hence equals that of `b₂`.
    have hgram_eq : H'.gramDet b₁R = H'.gramDet b₂R := by
      have hf₁_gram : H'.gramDet b₁R = H'.gramDet f₁ := by
        unfold Herm.gramDet
        congr 1
        ext i j
        simp only [Matrix.of_apply]
        rw [Finset.sum_eq_single σ₀, Finset.sum_eq_single σ₀]
        · rw [hf₁_eq i, hf₁_eq j, hψ_iso]
        · intro σ _ hσ; exact absurd (Subsingleton.elim σ σ₀) hσ
        · intro h; exact absurd (Finset.mem_univ σ₀) h
        · intro σ _ hσ; exact absurd (Subsingleton.elim σ σ₀) hσ
        · intro h; exact absurd (Finset.mem_univ σ₀) h
      rw [hf₁_gram, gramDet_of_matrix_mul H' f₁ b₂R Z₁ (fun i => (hc₁ i).symm), hzsq, one_mul]
    -- Compute both Gram determinants explicitly: `|det b₁| = 20` vs `|det b₂| = 4/5`.
    have hprod4 : ∏ σ : Eplus 5 →+* ℝ, dualWeights (Eplus 5) w σ = 16 := by
      simp_rw [hdw_eq]
      rw [Finset.prod_const, Finset.card_univ, Targets.card_places_real, hfin]
      norm_num
    have hdet₁ : |H'.gramDet b₁R| = 20 := by
      change |((weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).res (F' := ℚ)).gramDet (fun i => b₁ i)| = 20
      rw [gramDet_res (F' := ℚ) (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)) b₁,
        gramDet_weightHerm _ b₁, hdiscr₁, hprod4, FractionalIdeal.absNorm_one, hfin]
      push_cast
      simp only [abs_mul, hdiscrR]
      norm_num
    have hdet₂ : |H'.gramDet b₂R| = 4 / 5 := by
      change |((weightHerm (Eplus 5) (dualWeights (Eplus 5) w)).res (F' := ℚ)).gramDet (fun i => b₂ i)| = 4 / 5
      rw [gramDet_res (F' := ℚ) (weightHerm (Eplus 5) (dualWeights (Eplus 5) w)) b₂,
        gramDet_weightHerm _ b₂, hdiscr₂, hprod4, hfin]
      have hnorm_d : (FractionalIdeal.absNorm (dualIdeal (1 : FractionalIdeal (𝓞 (Eplus 5))⁰ (Eplus 5))) : ℝ) =
          1 / 5 := by
        rw [absNorm_dualIdeal one_ne_zero, FractionalIdeal.absNorm_one, Rat.cast_one, hdiscrR]
        norm_num
      push_cast
      rw [hnorm_d]
      simp only [abs_mul, hdiscrR]
      norm_num
    have heq_abs := congrArg abs hgram_eq
    rw [hdet₁, hdet₂] at heq_abs
    norm_num at heq_abs
  exact ⟨hdiff, hdeg_wrong, hmismatch, hne_deg, hnot_dual⟩

end

end U12H4
