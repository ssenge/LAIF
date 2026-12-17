import U07X_Generic
import Units.T10_Polyval_field

/-!
# Binary coordinates of the POLYVAL quotient

The powers of the residue class of the variable, in increasing order of degree,
give binary coordinates of width 128.
-/

open SimonHCTR.Simon Targets

namespace U07X

/-- The ordered basis of powers indexed by the bit positions of a block. -/
noncomputable def polyvalBasis : Module.Basis (Fin 128) (ZMod 2) Fpv :=
  (AdjoinRoot.powerBasis polyvalPoly_ne_zero).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim polyvalPoly_ne_zero).trans polyvalPoly_natDegree))

/-- Binary coefficient representation, with the constant coefficient at position zero. -/
noncomputable def polyvalBits : Fpv ≃ₗ[ZMod 2] Vec 128 :=
  polyvalBasis.equivFun

/-- The coefficient of degree `j` in the basis monomial of degree `i`. -/
theorem polyvalBits_pow (i j : Fin 128) :
    polyvalBits (polyvalX ^ i.val) j = if i = j then 1 else 0 := by
  have h : polyvalBasis i = polyvalX ^ i.val := by
    unfold polyvalBasis polyvalX
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, finCongr_symm_apply_coe,
      AdjoinRoot.powerBasis_gen]
  rw [← h]
  exact polyvalBasis.equivFun_self i j

/-- Exactly 128 bits are necessary and sufficient for a linear bijection. -/
theorem polyval_width (d : ℕ) :
    Nonempty (Fpv ≃ₗ[ZMod 2] Vec d) ↔ d = 128 := by
  constructor
  · rintro ⟨e⟩
    have h := (e.symm.trans polyvalBits).finrank_eq
    simpa only [Vec, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h
  · rintro rfl
    exact ⟨polyvalBits⟩

/-- A block admits the 128-bit representation and has no 127-bit linear representation
with a two-sided inverse. -/
theorem polyval_width_content :
    Nonempty (Fpv ≃ₗ[ZMod 2] Vec 128) ∧ ¬ Nonempty (Fpv ≃ₗ[ZMod 2] Vec 127) :=
  ⟨⟨polyvalBits⟩, fun h => (by decide : (127 : ℕ) ≠ 128) ((polyval_width 127).mp h)⟩

end U07X
