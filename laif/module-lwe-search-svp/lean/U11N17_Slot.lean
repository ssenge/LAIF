import Mathlib
import U11N11_Main
import U11N12_Slot

/-!
# Slot experiment interfaces: derivative, scalar compression, and offset adjoint identity

Proves the three slot experiment interface propositions of `U11N11`:

* `I_DerivF_all`: differentiability of `E.Fμ` with derivative `E.Fμ μ * Eτ E μ - EΦτ E μ` for
  every slot experiment `E : Exp n N`.
* `I_EGE_all`: scalar compression `E.Ei ∘L gammaOp E μ ∘L E.Ei = (1 / 2) tr(E.Ei ∘L gammaOp E μ) • E.Ei`
  on `[0, hh N]` for every slot experiment `E : Exp n N`.
* `IpSlotCompat` and `I_KG_all`: the adjoint identity relating `E.Kmap` and `E.Jμ` applied to
  `gammaOp E μ (0, E.e)` on `[0, hh N]`, under the slot compatibility condition `IpSlotCompat E`
  on `E.ipm (E.Pi E.u0)`.
* `slotModel_of_exp`: assembly of `U11G.SlotModel n N` from `E` and `IpSlotCompat E`.
-/

noncomputable section

open Real Set U11G U11M6
open scoped RealInnerProductSpace

namespace U11N17

/-- Differentiability of the acceptance probability `E.Fμ` along the slot path with derivative
`E.Fμ μ * Eτ E μ - EΦτ E μ` at every `μ : ℝ`, for every slot experiment `E : Exp n N`. -/
theorem I_DerivF_all {n N : ℕ} (E : Exp n N) : U11N11.I_DerivF E :=
  U11N12.adapt_DerivF E

/-- Scalar compression `E.Ei ∘L gammaOp E μ ∘L E.Ei = (1 / 2) tr(E.Ei ∘L gammaOp E μ) • E.Ei`
on `[0, hh N]` for every slot experiment `E : Exp n N`. -/
theorem I_EGE_all {n N : ℕ} (E : Exp n N) : U11N11.I_EGE E :=
  U11N12.adapt_EGE E

/-- Slot compatibility of the offset inner-product map `E.ipm` at the slot-projected offset
`E.Pi E.u0`: for every `w : VS n`, the noise image `(0, E.ipm (E.Pi E.u0) w)` lies in the range
of the slot projection `E.Ei`, and its inner product with the slot unit vector `E.e` equals
`⟪w, E.Pi E.u0⟫`. -/
def IpSlotCompat {n N : ℕ} (E : Exp n N) : Prop :=
  (∀ w : VS n,
      E.Ei (toES n N (0, E.ipm (E.Pi E.u0) w)) = toES n N (0, E.ipm (E.Pi E.u0) w)) ∧
    (∀ w : VS n, inner ℝ (E.ipm (E.Pi E.u0) w) E.e = inner ℝ w (E.Pi E.u0))

/-- Adjoint relation between `E.Kmap` and `E.Jμ` applied to `gammaOp E μ (0, E.e)` on `[0, hh N]`
for every slot experiment `E : Exp n N` satisfying `IpSlotCompat E`. -/
theorem I_KG_all {n N : ℕ} (E : Exp n N) (hIp : IpSlotCompat E) : U11N11.I_KG E := by
  intro μ hμ
  set x : ES n N := gammaOp E μ (WithLp.toLp 2 ((0 : VS n), E.e))
  have hEGE : E.Ei ∘L gammaOp E μ ∘L E.Ei = ((1 / 2 : ℝ) * trE (E.Ei ∘L gammaOp E μ)) • E.Ei :=
    I_EGE_all E μ hμ
  have hEi_x : E.Ei x = ((1 / 2 : ℝ) * trE (E.Ei ∘L gammaOp E μ)) • toES n N (0, E.e) := by
    have h1 := congrArg (fun T : ES n N →L[ℝ] ES n N => T (toES n N (0, E.e))) hEGE
    simp only [ContinuousLinearMap.comp_apply, smul_apply, E.Ei_e] at h1
    exact h1
  have hsym : E.Ei.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp E.Ei_sa
  have hip_snd : ∀ w : VS n,
      inner ℝ (E.ipm (E.Pi E.u0) w) (WithLp.ofLp x).2 =
        ((1 / 2 : ℝ) * trE (E.Ei ∘L gammaOp E μ)) * inner ℝ w (E.Pi E.u0) := by
    intro w
    set r : RN N := E.ipm (E.Pi E.u0) w
    have hpair : inner ℝ (toES n N (0, r)) x = inner ℝ r (WithLp.ofLp x).2 := by
      simp only [toES, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, zero_add]
    have hpair_e : inner ℝ (toES n N (0, r)) (toES n N (0, E.e)) = inner ℝ r E.e := by
      simp only [toES, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, zero_add]
    calc inner ℝ r (WithLp.ofLp x).2
        = inner ℝ (toES n N (0, r)) x := hpair.symm
      _ = inner ℝ (E.Ei (toES n N (0, r))) x := by rw [hIp.1 w]
      _ = inner ℝ (toES n N (0, r)) (E.Ei x) := by
          simpa only [ContinuousLinearMap.coe_coe] using hsym (toES n N (0, r)) x
      _ = inner ℝ (toES n N (0, r))
            (((1 / 2 : ℝ) * trE (E.Ei ∘L gammaOp E μ)) • toES n N (0, E.e)) := by
          rw [hEi_x]
      _ = ((1 / 2 : ℝ) * trE (E.Ei ∘L gammaOp E μ)) *
            inner ℝ (toES n N (0, r)) (toES n N (0, E.e)) :=
          real_inner_smul_right _ _ _
      _ = ((1 / 2 : ℝ) * trE (E.Ei ∘L gammaOp E μ)) * inner ℝ r E.e := by rw [hpair_e]
      _ = ((1 / 2 : ℝ) * trE (E.Ei ∘L gammaOp E μ)) * inner ℝ w (E.Pi E.u0) := by rw [hIp.2 w]
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]
  have hK : inner ℝ (E.Kmap w) x =
      inner ℝ w (WithLp.ofLp x).1 - inner ℝ (E.ipm (E.u0 - E.Pi E.u0) w) (WithLp.ofLp x).2 := by
    simp only [Exp.Kmap, Kof, ContinuousLinearMap.comp_apply, toESL_apply, toES,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      neg_apply, WithLp.prod_inner_apply, inner_neg_left]
    ring
  have hJ : inner ℝ (E.Jμ μ w) x =
      inner ℝ w (WithLp.ofLp x).1 -
        inner ℝ (E.ipm (E.u0 - (1 - Real.exp (-μ)) • E.Pi E.u0) w) (WithLp.ofLp x).2 := by
    simp only [Exp.Jμ, Jof, ubarOf, ContinuousLinearMap.comp_apply, toESL_apply, toES,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      neg_apply, WithLp.prod_inner_apply, inner_neg_left]
    ring
  have hub : E.u0 - (1 - Real.exp (-μ)) • E.Pi E.u0 =
      (E.u0 - E.Pi E.u0) + Real.exp (-μ) • E.Pi E.u0 := by
    rw [sub_smul, one_smul]; abel
  rw [hK, hJ, hub, map_add, map_smul, add_apply, smul_apply,
    inner_add_left, real_inner_smul_left, hip_snd w]
  ring

/-- Slot segment model assembled from a slot experiment `E : Exp n N` satisfying `IpSlotCompat E`. -/
def slotModel_of_exp {n N : ℕ} (E : Exp n N) (hIp : IpSlotCompat E) : U11G.SlotModel n N :=
  U11N11.slotModel_of_experiment E (I_DerivF_all E) (I_EGE_all E) (I_KG_all E hIp)

end U11N17

end
