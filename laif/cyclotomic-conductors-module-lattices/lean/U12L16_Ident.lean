import U12L16_Degree
/-! # Subfields of `Q(ζ_p)` are fixed fields of subgroups

A subfield `F` of `K = Q(ζ_p)` of degree `N` equals the fixed field of the subgroup `H` of
`(Z/pZ)^*` of index `N`.  The maximal real subfield `E` is the fixed field of `{±1}`; if `F ⊆ E` then
`-1 ∈ H`. -/
open Classical CycD

namespace U12L16

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]
  [FiniteDimensional ℚ K]

/-- The maximal real subfield `E = K^+`: the fixed field of `ζ ↦ ζ^{-1}`. -/
noncomputable def Eplus : IntermediateField ℚ K :=
  Ffix p (K := K) (Subgroup.zpowers (-1 : (ZMod p)ˣ))

include p in
lemma isGalois_K : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K

include p hp in
lemma isCyclic_gal : IsCyclic (K ≃ₐ[ℚ] K) :=
  ((galEquiv p (K := K)).isCyclic).2 inferInstance

/-- For `F` of degree `N` and `H` of index `N`, the preimage of `H` is the fixing subgroup of `F`. -/
lemma Hgal_eq_fixingSubgroup (F : IntermediateField ℚ K) (H : Subgroup (ZMod p)ˣ)
    (hH : H.index = Module.finrank ℚ F) :
    Hgal p (K := K) H = IntermediateField.fixingSubgroup F := by
  haveI := isGalois_K p (K := K)
  haveI := isCyclic_gal p (K := K)
  have h1 : Nat.card H * H.index = p - 1 := by
    have := Subgroup.card_mul_index H
    rwa [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units p] at this
  have h2 := Module.finrank_mul_finrank ℚ F K
  rw [finrank_K p (K := K)] at h2
  have hc : Nat.card (IntermediateField.fixingSubgroup F) = Module.finrank F K :=
    IsGalois.card_fixingSubgroup_eq_finrank F
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have : Nat.card H = Module.finrank F K := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [hH] at h1; rw [mul_comm, h1, h2]
  rw [IsCyclic.subgroup_eq_iff_card_eq, card_Hgal, hc, this]

/-- A subfield `F` of degree `N` is the fixed field of the subgroup `H` of index `N`. -/
lemma Ffix_eq (F : IntermediateField ℚ K) (H : Subgroup (ZMod p)ˣ) (hH : H.index = Module.finrank ℚ F) :
    Ffix p (K := K) H = F := by
  haveI := isGalois_K p (K := K)
  unfold Ffix
  rw [Hgal_eq_fixingSubgroup p F H hH]
  exact IsGalois.fixedField_fixingSubgroup F

/-- If `F ⊆ E` then `-1 ∈ H`. -/
lemma neg_one_mem (F : IntermediateField ℚ K) (H : Subgroup (ZMod p)ˣ) (hH : H.index = Module.finrank ℚ F)
    (hFE : F ≤ Eplus p) : (-1 : (ZMod p)ˣ) ∈ H := by
  have hc : (galEquiv p (K := K)).symm (-1) ∈ IntermediateField.fixingSubgroup F := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hxE := hFE hx
    unfold Eplus Ffix at hxE
    rw [IntermediateField.mem_fixedField_iff] at hxE
    exact hxE _ (by
      show galEquiv p ((galEquiv p (K := K)).symm (-1)) ∈ Subgroup.zpowers (-1 : (ZMod p)ˣ)
      rw [MulEquiv.apply_symm_apply]
      exact Subgroup.mem_zpowers _)
  rw [← Hgal_eq_fixingSubgroup p F H hH, mem_Hgal, MulEquiv.apply_symm_apply] at hc
  exact hc

end U12L16
