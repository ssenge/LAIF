import Mathlib
import Targets.Common

/-!
# T10 The POLYVAL field `GF(2)[x] / (x^128 + x^127 + x^126 + x^121 + 1)`

Assuming the irreducibility of the POLYVAL field polynomial (hypothesis
`[Fact (Irreducible polyvalPoly)]`), the quotient ring `Fpv` is a field of characteristic two
with `2^128` elements, the class `x` of the variable is nonzero, and the six bit-string constants
`bitConst x 1, ..., bitConst x 6` are distinct.
-/

open Polynomial

namespace Targets

/-- The field polynomial of POLYVAL over `GF(2)`. -/
noncomputable def polyvalPoly : (ZMod 2)[X] := X ^ 128 + X ^ 127 + X ^ 126 + X ^ 121 + 1

/-- Hypothesis (RFC 8452, Section 3): the POLYVAL field polynomial is irreducible. -/
def PolyvalIrreducible : Prop := Irreducible polyvalPoly

/-- The block field of HCTR2 and its variants. -/
abbrev Fpv := AdjoinRoot polyvalPoly

/-- The class of the variable. -/
noncomputable def polyvalX : Fpv := AdjoinRoot.root polyvalPoly

theorem polyvalPoly_natDegree : polyvalPoly.natDegree = 128 := by
  unfold polyvalPoly
  compute_degree!

theorem polyvalPoly_ne_zero : polyvalPoly ≠ 0 := by
  intro h
  have := polyvalPoly_natDegree
  rw [h] at this
  simp at this

theorem polyval_card [Fact (Irreducible polyvalPoly)] : Nat.card Fpv = 2 ^ 128 := by
  have hb := (AdjoinRoot.powerBasis polyvalPoly_ne_zero).basis
  have h1 : Module.finrank (ZMod 2) Fpv = 128 := by
    rw [(AdjoinRoot.powerBasis polyvalPoly_ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      polyvalPoly_natDegree]
  haveI : Module.Finite (ZMod 2) Fpv := Module.Finite.of_basis hb
  haveI : Finite Fpv := Module.finite_of_finite (ZMod 2)
  haveI := Fintype.ofFinite Fpv
  have := Module.card_eq_pow_finrank (K := ZMod 2) (V := Fpv)
  rw [Nat.card_eq_fintype_card, this, h1, ZMod.card]

theorem polyval_charP [Fact (Irreducible polyvalPoly)] : CharP Fpv 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) Fpv).injective 2

theorem polyvalX_ne_zero [Fact (Irreducible polyvalPoly)] : polyvalX ≠ 0 := by
  unfold polyvalX
  intro h
  rw [AdjoinRoot.root, AdjoinRoot.mk_eq_zero] at h
  have hd := polyvalPoly_natDegree
  generalize polyvalPoly = P at h hd
  have := Polynomial.natDegree_le_of_dvd h (X_ne_zero (R := ZMod 2))
  rw [hd] at this
  simp at this

/-- Two polynomials of degree below `128` with equal classes are equal. -/
theorem polyval_mk_inj [Fact (Irreducible polyvalPoly)] {p q : (ZMod 2)[X]}
    (hp : p.natDegree < 128) (hq : q.natDegree < 128)
    (h : AdjoinRoot.mk polyvalPoly p = AdjoinRoot.mk polyvalPoly q) : p = q := by
  rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero] at h
  by_contra hne
  have hne' : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hd := polyvalPoly_natDegree
  generalize polyvalPoly = P at h hd
  have := Polynomial.natDegree_le_of_dvd h hne'
  rw [hd] at this
  have h2 : (p - q).natDegree < 128 :=
    lt_of_le_of_lt (Polynomial.natDegree_sub_le p q) (max_lt hp hq)
  omega

/-- `bitConst` as the class of an explicit polynomial of degree at most two. -/
theorem bitConst_eq_mk (n : ℕ) :
    bitConst polyvalX n = AdjoinRoot.mk polyvalPoly
      (C (if n.testBit 0 then (1 : ZMod 2) else 0) + C (if n.testBit 1 then (1 : ZMod 2) else 0) * X
        + C (if n.testBit 2 then (1 : ZMod 2) else 0) * X ^ 2) := by
  unfold bitConst polyvalX
  split_ifs <;> simp [AdjoinRoot.mk_X]

theorem polyval_bitConst_inj [Fact (Irreducible polyvalPoly)] :
    ∀ i j : Fin 6, bitConst polyvalX (i + 1) = bitConst polyvalX (j + 1) → i = j := by
  intro i j h
  rw [bitConst_eq_mk, bitConst_eq_mk] at h
  have hdeg : ∀ a b c : ZMod 2, (C a + C b * X + C c * (X : (ZMod 2)[X]) ^ 2).natDegree < 128 := by
    intro a b c
    refine lt_of_le_of_lt ?_ (show 2 < 128 by norm_num)
    compute_degree
  have := polyval_mk_inj (hdeg _ _ _) (hdeg _ _ _) h
  have c0 := congrArg (fun p => p.coeff 0) this
  have c1 := congrArg (fun p => p.coeff 1) this
  have c2 := congrArg (fun p => p.coeff 2) this
  simp only [coeff_add, coeff_C_mul, coeff_C_zero, coeff_X_zero, coeff_X_one, coeff_X_pow,
    coeff_C] at c0 c1 c2
  norm_num at c0 c1 c2
  fin_cases i <;> fin_cases j <;> simp_all [Nat.testBit] <;> revert c0 c1 c2 <;> decide

theorem polyval_content :
    (∃ q : (ZMod 2)[X], Irreducible q ∧ q.natDegree = 128) ∧
    ¬ Irreducible ((X : (ZMod 2)[X]) * X) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod 2) (GaloisField 2 128)
    have hint : IsIntegral (ZMod 2) α := .of_finite _ _
    refine ⟨minpoly (ZMod 2) α, minpoly.irreducible hint, ?_⟩
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top',
      GaloisField.finrank 2 (by norm_num)]
  · intro h
    rcases h.isUnit_or_isUnit rfl with h1 | h1 <;> exact Polynomial.not_isUnit_X h1

end Targets
