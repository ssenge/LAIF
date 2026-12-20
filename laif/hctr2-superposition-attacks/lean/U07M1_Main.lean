import Mathlib
import U07V_Main
import Units.T10_Polyval_field
import Units.T08_Prop9_polyval_model

set_option exponentiation.threshold 1000

/-!
# Theorem 1: a joint instance of all six clauses, and Theorem 1 over the POLYVAL quotient

(A) `theorem1_content_all`. For `K = K' = GF(2^128)`, `F = GF(2^256)`, `f = id`, a bit
identification `ι : F ≃+ K' × K'` and a model `M` of the hash constants with `M.Good`, all six
clauses of `U07V.theorem1` hold together, and the existential parts have witnesses: a permutation
with `Delta < 2n`, the CHCTR pair of permutations outside the bad set, an HCTR2 key, a nonempty
HCTR++ key space and the bit identification of the HCTR++ Simon domain.

(B) `theorem1_polyval`. Let `Fpv = GF(2)[x] / (x^128 + x^127 + x^126 + x^121 + 1)`. Assuming that
the polynomial is irreducible (RFC 8452, Section 3), `Fpv` is a field of characteristic two with
`2^128` elements and the six clauses of Theorem 1 hold at `K = K' = Fpv`, `f = id`, `F = GF(2^256)`,
with a bit identification `ι : F ≃+ Fpv × Fpv` and a model `M` whose six block constants are the
bit strings `1, ..., 6` built from the class `x` of the variable.
-/

open Finset SimonHCTR SimonHCTR.Simon HctrE HctrF Polynomial

namespace U07M1

/-! ## (A) A joint instance of all six clauses -/

theorem theorem1_content_all :
    ∃ (ι : F256 ≃+ F128 × F128) (M : HctrF.Model F128 F256) (hM : M.Good),
      (U07V.Hctr2Claim F128 card_F128 ∧
        U07V.ChctrClaim F128 card_F128 id Function.injective_id ∧
        U07V.PPClaim F128 F256 ι M hM card_F128 ∧
        U07V.TwkdClaim F128 card_F128 ∧
        U07V.TweakClaim F128 card_F128 ∧
        U07V.TweakPPClaim F128 F256 ι M hM card_F128) ∧
      (∃ π : Equiv.Perm F128, HctrC.deltaMax π < 2 * 128) ∧
      (∃ (π : Equiv.Perm F128) (w : F128) (k : HCTR2Key F128 1), (⇑π = k.E) ∧
        k.lam = lamPoly 1 w ∧ Function.Injective (fun S => k.X S 0) ∧
        HctrC.deltaMax π < 2 * 128 ∧ Nonempty ((F128 × (Fin 1 → F128)) ≃+ Vec 256) ∧
        (∃ s ∈ S2 k, s.2 0 ≠ 0)) ∧
      (∃ (π1 π2 : Equiv.Perm F128) (k1 k2 : HCTR2Key F128 2), (⇑π1 = k1.E) ∧ (⇑π2 = k2.E) ∧
        k1.lam = lamPoly 2 (id (π1 0)) ∧ k2.lam = lamPoly 2 (id (π2 0)) ∧
        (π1, π2) ∉ HctrC.badC (HctrG.WConc id) ∧
        (∀ S, k1.X S 0 = k1.E (S + 1)) ∧ (∀ S, k2.X S 0 = k2.E (S + 1)) ∧ π1 0 ≠ π2 0) ∧
      Nonempty (Omega F128) ∧
      Nonempty ((F128 × (Fin 1 → F128 × F128)) ≃+ Vec 384) := by
  obtain ⟨ι, M, hM, -, hΩ, -, he⟩ := HctrF.thm1_hctrpp_concrete_content
  exact ⟨ι, M, hM,
    U07V.theorem1 F128 card_F128 id Function.injective_id F128 F256 card_F128 ι M hM,
    exists_good_perm, U07V.theorem1_content.2.1, U07V.theorem1_content.2.2, hΩ, he⟩

/-! ## (B) Theorem 1 over the POLYVAL quotient -/

open Targets

section Polyval

variable [Fact (Irreducible polyvalPoly)]

theorem fpv_finite : Finite Fpv :=
  Nat.finite_of_card_ne_zero (by rw [polyval_card]; positivity)

noncomputable instance fpvFintype : Fintype Fpv := haveI := fpv_finite; Fintype.ofFinite Fpv

noncomputable instance fpvDecEq : DecidableEq Fpv := Classical.decEq _

instance fpvCharP : CharP Fpv 2 := polyval_charP

theorem fpv_card : Fintype.card Fpv = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card]; exact polyval_card

theorem exists_iota_fpv : Nonempty (F256 ≃+ Fpv × Fpv) := by
  obtain ⟨e1⟩ : Nonempty (F256 ≃+ Vec 256) :=
    exists_bitEquiv (fun x => CharTwo.add_self_eq_zero x) card_F256
  obtain ⟨e2⟩ : Nonempty ((Fpv × Fpv) ≃+ Vec 256) :=
    exists_bitEquiv (fun x => by ext <;> simp [CharTwo.add_self_eq_zero]) (by
      rw [Fintype.card_prod, fpv_card, ← pow_add])
  exact ⟨e1.trans e2.symm⟩

/-- Theorem 1 at `K = K' = Fpv`, `f = id`, `F = GF(2^256)`: there are a bit identification `ι` and
a model `M` of the hash constants, with the six block constants the bit strings `1, ..., 6` built
from the class of the variable, for which all six clauses hold. -/
def Theorem1Polyval : Prop :=
  ∃ (ι : F256 ≃+ Fpv × Fpv) (M : HctrF.Model Fpv F256) (hM : M.Good),
    (∀ i : Fin 6, M.idx i = bitConst polyvalX (i + 1)) ∧
    U07V.Hctr2Claim Fpv fpv_card ∧
    U07V.ChctrClaim Fpv fpv_card id Function.injective_id ∧
    U07V.PPClaim Fpv F256 ι M hM fpv_card ∧
    U07V.TwkdClaim Fpv fpv_card ∧
    U07V.TweakClaim Fpv fpv_card ∧
    U07V.TweakPPClaim Fpv F256 ι M hM fpv_card

theorem theorem1_polyval : Theorem1Polyval := by
  obtain ⟨ι⟩ := exists_iota_fpv
  obtain ⟨M, hM, -, -, hidx, -⟩ := exists_model_polyval ι polyvalX polyval_bitConst_inj
    (1 : F256) 1 one_ne_zero one_ne_zero [] []
  exact ⟨ι, M, hM, hidx,
    U07V.theorem1 Fpv fpv_card id Function.injective_id Fpv F256 fpv_card ι M hM⟩

end Polyval

/-- Theorem 1 over the POLYVAL quotient, stated from the hypothesis `PolyvalIrreducible`
(RFC 8452, Section 3). -/
theorem theorem1_polyval_of (h : PolyvalIrreducible) :
    haveI : Fact (Irreducible polyvalPoly) := ⟨h⟩
    Theorem1Polyval :=
  haveI : Fact (Irreducible polyvalPoly) := ⟨h⟩
  theorem1_polyval

/-! ## Non-vacuity and failing case for (B) -/

/-- Under the hypothesis the quotient has `2^128` elements and characteristic two. -/
theorem polyval_content_B (h : PolyvalIrreducible) :
    haveI : Fact (Irreducible polyvalPoly) := ⟨h⟩
    Nat.card Fpv = 2 ^ 128 ∧ CharP Fpv 2 :=
  haveI : Fact (Irreducible polyvalPoly) := ⟨h⟩
  ⟨polyval_card, polyval_charP⟩

/-- Failing case: for `X^n` with `n ≥ 2` in place of the field polynomial the quotient is not a
field. -/
theorem not_isField_X_pow_gen (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsField (AdjoinRoot (X ^ n : (ZMod 2)[X])) := by
  intro hF
  haveI : Nontrivial (AdjoinRoot (X ^ n : (ZMod 2)[X])) := ⟨hF.exists_pair_ne⟩
  have h1 : (AdjoinRoot.root (X ^ n : (ZMod 2)[X])) ^ n = 0 := by
    have := AdjoinRoot.eval₂_root (X ^ n : (ZMod 2)[X])
    simpa [eval₂_pow, eval₂_X] using this
  have h2 : AdjoinRoot.root (X ^ n : (ZMod 2)[X]) ≠ 0 := by
    intro h
    rw [AdjoinRoot.root, AdjoinRoot.mk_eq_zero] at h
    have := Polynomial.X_pow_dvd_iff.mp h 1 (by omega)
    simp at this
  obtain ⟨b, hb⟩ := hF.mul_inv_cancel h2
  have hu : IsUnit (AdjoinRoot.root (X ^ n : (ZMod 2)[X]) ^ n) :=
    (IsUnit.of_mul_eq_one b hb).pow n
  rw [h1] at hu
  exact not_isUnit_zero hu

/-- Failing case: for `X^128` in place of the field polynomial the quotient is not a field, so
the hypothesis of (B) is needed. -/
theorem not_isField_X_pow : ¬ IsField (AdjoinRoot (X ^ 128 : (ZMod 2)[X])) :=
  not_isField_X_pow_gen 128 (by norm_num)

end U07M1
