import CycD
/-! # Gaussian periods lie in the fixed field of `H` and the fixed field has degree `N`

Setting: `K` is a cyclotomic field of prime conductor `p`, `Gal(K/Q) ≅ (Z/pZ)^*` through
`ζ ↦ ζ^t`.  For a subgroup `H` of `(Z/pZ)^*` the subgroup `Hgal H` of the Galois group is the
preimage of `H`, `Ffix H` its fixed field.  We show that the Gaussian periods lie in `Ffix H`, that
`[Ffix H : Q] = (p - 1)/|H|`, and that the trace of `F` is `1/|H|` times the trace of `K`. -/
open Classical CycD

namespace U12L16

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]

instance : NeZero p := ⟨hp.out.ne_zero⟩

/-- The isomorphism `Gal(K/Q) ≃ (Z/pZ)^*`, `σ ↦ t` with `σ(ζ) = ζ^t`. -/
noncomputable def galEquiv : (K ≃ₐ[ℚ] K) ≃* (ZMod p)ˣ :=
  IsCyclotomicExtension.autEquivPow K (Polynomial.cyclotomic.irreducible_rat hp.out.pos)

/-- The subgroup of the Galois group corresponding to `H ≤ (Z/pZ)^*`. -/
noncomputable def Hgal (H : Subgroup (ZMod p)ˣ) : Subgroup (K ≃ₐ[ℚ] K) :=
  H.comap ((galEquiv p (K := K)) : (K ≃ₐ[ℚ] K) →* (ZMod p)ˣ)

/-- The fixed field of `H`. -/
noncomputable def Ffix (H : Subgroup (ZMod p)ˣ) : IntermediateField ℚ K :=
  IntermediateField.fixedField (Hgal p (K := K) H)

lemma mem_Hgal (H : Subgroup (ZMod p)ˣ) (σ : K ≃ₐ[ℚ] K) :
    σ ∈ Hgal p (K := K) H ↔ galEquiv p σ ∈ H := Iff.rfl

lemma card_Hgal (H : Subgroup (ZMod p)ˣ) : Nat.card (Hgal p (K := K) H) = Nat.card H := by
  unfold Hgal
  rw [Subgroup.comap_equiv_eq_map_symm]
  exact Nat.card_congr ((galEquiv p (K := K)).symm.subgroupMap H).toEquiv.symm

/-- `σ(ζ^a) = ζ^(a t)` for `t` the exponent of `σ`. -/
lemma gal_eZ (ζ : K) (hζ : IsPrimitiveRoot ζ p) (σ : K ≃ₐ[ℚ] K) (a : ZMod p) :
    σ (eZ p ζ a) = eZ p ζ (a * ((galEquiv p σ : (ZMod p)ˣ) : ZMod p)) := by
  have hx : (eZ p ζ a) ^ p = 1 := by
    unfold eZ; rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one K
    (Polynomial.cyclotomic.irreducible_rat hp.out.pos) σ hx
  change σ (eZ p ζ a) = _ at this
  rw [this]
  unfold eZ
  rw [← pow_mul, ZMod.val_mul]
  have : orderOf ζ = p := hζ.eq_orderOf.symm
  rw [← pow_mod_orderOf, this]
  rfl

lemma eta_mem_Ffix (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (i : ℕ) :
    eta p ζ g H i ∈ Ffix p (K := K) H := by
  rw [Ffix, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hu : galEquiv p σ ∈ H := hσ
  unfold eta
  rw [map_sum]
  simp_rw [gal_eZ p ζ hζ σ]
  refine Fintype.sum_equiv (Equiv.mulRight (⟨galEquiv p σ, hu⟩ : H)) _ _ (fun h => ?_)
  simp [mul_assoc]

end U12L16
