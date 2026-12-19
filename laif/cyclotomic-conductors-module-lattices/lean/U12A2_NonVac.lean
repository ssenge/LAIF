import Mathlib
import U12A1_Defs
import U12A2_Index
import U12A2_Defs
import U12A2_Norms
import U12A2_Dual
import Units.T10_Gram_ideal

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Concrete non-vacuity instances and failing cases at conductor `c = 3`

Provides concrete evaluations on `K = CyclotomicField 3 ℚ` (`φ(3) = 2`, `ν_3^4 = 3/4 ≠ 1`) for
`detSq_index`, `nd_idealLat`, `detSq_powLat`, `index_LamA`, `nd_LamA`, `zetaMod`, `dual_zeta`,
`idealLat_dual_rank_one`, and `detSq_dual_ideal`, together with proved failing cases showing
necessity of the factor `ν_c`, the exponent `φ(c)`, the squaring in the index formula, and the
finite-index hypothesis.
-/

open scoped NumberField
open CycA U12A1 NumberField

namespace U12A2

private abbrev K3 : Type := CyclotomicField 3 ℚ

private lemma totient_three : Nat.totient 3 = 2 := by decide

/-- For `c = 3`, `ν_3^4 = 3/4`. -/
theorem nu_three_pow_four : CycC.nu 3 ^ 4 = 3 / 4 := by
  have h1 := Targets.gramDet_instance.1
  rw [Targets.gramDet_pbasis 3, ← Targets.nu_pow 3, totient_three] at h1
  exact h1

/-- For `c = 3`, `ν_3 ≠ 1`. -/
theorem nu_three_ne_one : CycC.nu 3 ≠ 1 := by
  intro h
  have h4 := nu_three_pow_four
  rw [h, one_pow] at h4
  norm_num at h4

/-- Non-vacuity of `nd_idealLat` at `c = 3`, `a = ⊤`: `detSq = 3/4`, `nd = ν_3`, and `nd ≠ 1`. -/
theorem nd_idealLat_nonvac_c3 :
    detSq (idealLat 3 K3 ⊤ top_ne_bot) ⊤ = 3 / 4 ∧
    nd (idealLat 3 K3 ⊤ top_ne_bot) ⊤ = CycC.nu 3 ∧
    nd (idealLat 3 K3 ⊤ top_ne_bot) ⊤ ≠ 1 := by
  have hdet : detSq (idealLat 3 K3 ⊤ top_ne_bot) ⊤ = 3 / 4 := by
    rw [detSq_idealLat 3 (by decide) K3 ⊤ top_ne_bot, Ideal.absNorm_top, totient_three]
    simp only [Nat.cast_one, one_pow, one_mul]
    exact nu_three_pow_four
  have hnd : nd (idealLat 3 K3 ⊤ top_ne_bot) ⊤ = CycC.nu 3 := by
    rw [nd_idealLat 3 (by decide) K3 ⊤ top_ne_bot, Ideal.absNorm_top]
    simp
  refine ⟨hdet, hnd, ?_⟩
  rw [hnd]
  exact nu_three_ne_one

/-- Failing case: for `c = 3`, `nd (idealLat ⊤) ⊤ = ν_3 ≠ 1`, so dropping the factor `ν_c` from
`nd_idealLat` produces a false statement. -/
theorem nd_ring_ne_one_c3 :
    nd (idealLat 3 K3 ⊤ top_ne_bot) ⊤ ≠ 1 ∧
    nd (idealLat 3 K3 ⊤ top_ne_bot) ⊤ ≠
      (Ideal.absNorm (⊤ : Ideal (𝓞 K3)) : ℝ) ^ (1 / (Nat.totient 3 : ℝ)) := by
  refine ⟨nd_idealLat_nonvac_c3.2.2, ?_⟩
  rw [Ideal.absNorm_top, Nat.cast_one, Real.one_rpow]
  exact nd_idealLat_nonvac_c3.2.2

/-- Non-vacuity of `detSq_powLat` at `c = 3`, `d = 1`, `m = 1`, `ω2 = 1`: `detSq = 9/16`. -/
theorem detSq_powLat_nonvac_c3 :
    detSq (subLat 3 K3 ⊤ (omegaWt 1 1 1) (omegaWt_pos 1 1 one_pos)) ⊤ = 9 / 16 := by
  rw [detSq_powLat 3 K3 1 1 1 one_pos, totient_three]
  simp only [Rat.cast_one, one_pow, one_mul]
  have h8 : CycC.nu 3 ^ (2 * (1 + 1) * 2) = (CycC.nu 3 ^ 4) ^ 2 := by ring
  rw [h8, nu_three_pow_four]
  norm_num

/-- Non-vacuity of `index_LamA` at `c = 3`, `d = 1`, `m = 1`, `q = 2`, `A = 0`: index is `4`. -/
theorem index_LamA_nonvac_c3 :
    (LamA (K := K3) 2 (0 : Matrix (Fin 1) (Fin 1) (𝓞 K3 ⧸ U12L13.qI K3 2))).toAddSubgroup.index =
      4 := by
  rw [index_LamA 3 K3 2 (0 : Matrix (Fin 1) (Fin 1) (𝓞 K3 ⧸ U12L13.qI K3 2)), totient_three]
  norm_num

/-- Failing case: for `c = 3`, `q = 2`, `m = 1`, the index of `LamA` is `4`, not `2`, so the
exponent `φ(c)` in `q^(m φ(c))` cannot be omitted. -/
theorem index_LamA_not_q :
    (LamA (K := K3) 2 (0 : Matrix (Fin 1) (Fin 1) (𝓞 K3 ⧸ U12L13.qI K3 2))).toAddSubgroup.index ≠
      2 := by
  rw [index_LamA_nonvac_c3]
  norm_num

private lemma lamq_one_two :
    U12XT10.lamq (Real.sqrt ((1 : ℚ) : ℝ)) 2 1 1 (1 + 1) = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
  unfold U12XT10.lamq
  simp only [Rat.cast_one, Real.sqrt_one, Real.one_rpow, one_mul, Nat.cast_add, Nat.cast_one]
  congr 1
  norm_num

/-- Non-vacuity of `nd_LamA` at `c = 3`, `d = 1`, `m = 1`, `q = 2`, `A = 0`, `ω2 = 1`:
`nd = ν_3 · 2^(1/2)`. -/
theorem nd_LamA_nonvac_c3 :
    nd (subLat 3 K3
      (LamA (K := K3) 2 (0 : Matrix (Fin 1) (Fin 1) (𝓞 K3 ⧸ U12L13.qI K3 2)))
      (omegaWt 1 1 1) (omegaWt_pos 1 1 one_pos)) ⊤ =
      CycC.nu 3 * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
  rw [nd_LamA 3 K3 (by decide : 0 < 1 + 1) 2 (by decide : 0 < 2)
    (0 : Matrix (Fin 1) (Fin 1) (𝓞 K3 ⧸ U12L13.qI K3 2)) 1 one_pos]
  simpa using congrArg (CycC.nu 3 * ·) lamq_one_two

/-- Failing case: for `c = 3`, `d = m = 1`, `q = 2`, `ω2 = 1`, omitting `ν_3` from `nd_LamA`
gives a false equality (`nd ≠ λ_q`). -/
theorem nd_LamA_ne_lamq_c3 :
    nd (subLat 3 K3
      (LamA (K := K3) 2 (0 : Matrix (Fin 1) (Fin 1) (𝓞 K3 ⧸ U12L13.qI K3 2)))
      (omegaWt 1 1 1) (omegaWt_pos 1 1 one_pos)) ⊤ ≠
      U12XT10.lamq (Real.sqrt ((1 : ℚ) : ℝ)) 2 1 1 (1 + 1) := by
  rw [nd_LamA_nonvac_c3, lamq_one_two]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  intro h
  have h' : CycC.nu 3 * (2 : ℝ) ^ ((1 : ℝ) / 2) = 1 * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
    simpa using h
  exact nu_three_ne_one (mul_right_cancel₀ h2pos.ne' h')

/-- Non-vacuity and squaring-necessity check for `detSq_index` at `c = 3`: the sublattice
`LamA 2 0` has relative index `4` in `R^2`, giving `detSq = 4^2 * (9/16) = 9 ≠ 4 * (9/16)`. -/
theorem detSq_index_nonvac_c3 :
    let L := subLat 3 K3 ⊤ (omegaWt 1 1 1) (omegaWt_pos 1 1 one_pos)
    let W : Submodule ℤ L.Λ :=
      ((LamA (K := K3) 2 (0 : Matrix (Fin 1) (Fin 1) (𝓞 K3 ⧸ U12L13.qI K3 2))).restrictScalars ℤ).comap
        ((⊤ : Submodule (𝓞 K3) (Fin (1 + 1) → 𝓞 K3)).subtype.restrictScalars ℤ)
    W.toAddSubgroup.relIndex (⊤ : Submodule ℤ L.Λ).toAddSubgroup = 4 ∧
    detSq L W = 9 ∧
    detSq L W ≠ (W.toAddSubgroup.relIndex (⊤ : Submodule ℤ L.Λ).toAddSubgroup : ℝ) * detSq L ⊤ := by
  intro L W
  have hW_idx : W.toAddSubgroup.index = 4 := by
    let g : L.Λ →+ (Fin (1 + 1) → 𝓞 K3) :=
      { toFun := fun x => x.1
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hgsurj : Function.Surjective g := fun v => ⟨⟨v, Submodule.mem_top⟩, rfl⟩
    have hcomap : W.toAddSubgroup =
        (LamA (K := K3) 2 (0 : Matrix (Fin 1) (Fin 1) (𝓞 K3 ⧸ U12L13.qI K3 2))).toAddSubgroup.comap g := by
      ext x; rfl
    rw [hcomap, AddSubgroup.index_comap_of_surjective _ hgsurj, index_LamA_nonvac_c3]
  have hrel : W.toAddSubgroup.relIndex (⊤ : Submodule ℤ L.Λ).toAddSubgroup = 4 := by
    rw [Submodule.top_toAddSubgroup, AddSubgroup.relIndex_top_right, hW_idx]
  have hdetL : detSq L ⊤ = 9 / 16 := detSq_powLat_nonvac_c3
  have hdetW : detSq L W = 9 := by
    rw [detSq_index L W ⊤ le_top (by rw [hrel]; decide), hrel, hdetL]
    norm_num
  refine ⟨hrel, hdetW, ?_⟩
  rw [hrel, hdetW, hdetL]
  norm_num

/-- Failing case for `detSq_index`: dropping the finite-index hypothesis fails for `⊥ ≤ ⊤` in
`idealLat 3 K3 ⊤ _`, where `relIndex = 0` but `detSq L ⊥ = 1 ≠ 0^2 * detSq L ⊤`. -/
theorem detSq_index_needs_finite_c3 :
    let L := idealLat 3 K3 ⊤ top_ne_bot
    (⊥ : Submodule ℤ L.Λ).toAddSubgroup.relIndex (⊤ : Submodule ℤ L.Λ).toAddSubgroup = 0 ∧
    detSq L ⊥ ≠
      ((⊥ : Submodule ℤ L.Λ).toAddSubgroup.relIndex (⊤ : Submodule ℤ L.Λ).toAddSubgroup : ℝ) ^ 2 *
        detSq L ⊤ := by
  intro L
  have hrkL : rkL L ⊤ = 2 := by
    change rkL (idealLat 3 K3 ⊤ top_ne_bot) ⊤ = 2
    rw [rkL_idealLat 3 K3 ⊤ top_ne_bot, totient_three]
  have hrel0 : (⊥ : Submodule ℤ L.Λ).toAddSubgroup.relIndex (⊤ : Submodule ℤ L.Λ).toAddSubgroup = 0 := by
    by_contra hne
    have hrk := rkL_eq_of_relIndex_ne_zero L ⊥ ⊤ bot_le hne
    rw [rkL_bot, hrkL] at hrk
    exact absurd hrk (by decide)
  refine ⟨hrel0, ?_⟩
  rw [hrel0, detSq_bot, Nat.cast_zero, zero_pow two_ne_zero, zero_mul]
  exact one_ne_zero

/-- Concrete `zetaMod` instance for `c = 3`, `M = ⊤`, `k = 1`. -/
noncomputable def zetaMod_nonvac_c3 :
    ModLat (subLat 3 K3 (⊤ : Submodule (𝓞 K3) (Fin 1 → 𝓞 K3)) (fun _ => 1) (fun _ => one_pos)) 3 1 :=
  zetaMod 3 K3 (⊤ : Submodule (𝓞 K3) (Fin 1 → 𝓞 K3)) (fun _ => 1) (fun _ => one_pos) (by
    rw [Submodule.top_toAddSubgroup, AddSubgroup.index_top]
    exact one_ne_zero)

/-- Non-vacuity of `dual_zeta`, `idealLat_dual_rank_one`, and `detSq_dual_ideal` at `c = 3`,
`a = ⊤`, together with a failing check showing `nd (dualLat L) ≠ nd L`. -/
theorem dual_ideal_nonvac_c3 :
    Nonempty (ModLat (dualLat (idealLat 3 K3 ⊤ top_ne_bot)) 3 1) ∧
    nd (dualLat (idealLat 3 K3 ⊤ top_ne_bot)) ⊤ = (CycC.nu 3)⁻¹ ∧
    nd (dualLat (idealLat 3 K3 ⊤ top_ne_bot)) ⊤ ≠ nd (idealLat 3 K3 ⊤ top_ne_bot) ⊤ := by
  have hmod : ModLat (dualLat (idealLat 3 K3 ⊤ top_ne_bot)) 3 1 :=
    idealLat_dual_rank_one 3 (by decide) K3 ⊤ top_ne_bot
  have hnd : nd (dualLat (idealLat 3 K3 ⊤ top_ne_bot)) ⊤ = (CycC.nu 3)⁻¹ := by
    rw [detSq_dual_ideal 3 K3 ⊤ top_ne_bot, nd_idealLat_nonvac_c3.2.1]
  refine ⟨⟨hmod⟩, hnd, ?_⟩
  rw [hnd, nd_idealLat_nonvac_c3.2.1]
  intro heq
  have hnu_pos : 0 < CycC.nu 3 := nu_pos 3
  have hsq : CycC.nu 3 ^ 2 = 1 := by
    have h1 := congrArg (fun x => CycC.nu 3 * x) heq
    rw [mul_inv_cancel₀ hnu_pos.ne'] at h1
    simpa [sq] using h1.symm
  have h4 : CycC.nu 3 ^ 4 = 1 := by
    calc CycC.nu 3 ^ 4 = (CycC.nu 3 ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hsq, one_pow]
  rw [nu_three_pow_four] at h4
  norm_num at h4

end U12A2
