import Mathlib
import HctrE

/-!
# T05 Lemma 3 (b): the dimension of `S_1` for a rest of one hash block

Statement: with `Λ1 = polyHash ι 1 w1` and `w1 ≠ 0`, the subgroup `S_1` has `2^n` elements when
`|K| = 2^n` (dimension `n` over `GF(2)`); the same for the exchanged instance with `w2 ≠ 0`.

Proof: README, Section 2, Lemma 3 (b) with Section 3 (`D = 3n`,
`d = 2n`). Existing pieces: `HctrE.card_S1` (gives `|S1| |K| = |K|^2` once `phiPP` is onto).
Depends on: T04_Lemma3_S1_explicit (description), none for the count itself.
-/

open SimonHCTR HctrE

namespace Targets

variable {K F : Type*} [CommRing K] [CharP K 2] [Field F] [CharP F 2]

/-- For one hash block and `w ≠ 0`, the map `δ ↦ (Λ1 δ).2` is onto `K`. -/
theorem phiPP_surj_one (ι : F ≃+ K × K) (w : F) (hw : w ≠ 0) (k : HCTRppKey K 1)
    (h1 : k.Λ1 = polyHash ι 1 w) : Function.Surjective (phiPP k) := by
  intro c
  refine ⟨fun _ => ι (ι.symm (0, c) * w⁻¹), ?_⟩
  show (k.Λ1 _).2 = c
  rw [h1]
  show (ι (lamPoly 1 w (fun i => ι.symm (ι (ι.symm (0, c) * w⁻¹))))).2 = c
  rw [lamPoly_one]
  simp [hw]

theorem card_S1_one [Fintype K] [Fintype F] (n : ℕ) (hK : Fintype.card K = 2 ^ n)
    (ι : F ≃+ K × K) (w : F) (hw : w ≠ 0) (k : HCTRppKey K 1)
    (h1 : k.Λ1 = polyHash ι 1 w) : Nat.card (S1 k) = 2 ^ n := by
  have h := card_S1 k (phiPP_surj_one ι w hw k h1)
  rw [hK] at h
  have h2 : (2 : ℕ) ^ n > 0 := by positivity
  have : Nat.card (S1 k) * 2 ^ n = 2 ^ n * 2 ^ n := by
    rw [h, ← pow_mul, ← pow_two, ← pow_mul]
  exact Nat.eq_of_mul_eq_mul_right h2 (by rw [this])

theorem lemma3_S1_card [Fintype K] [Fintype F] (n : ℕ) (hK : Fintype.card K = 2 ^ n)
    (ι : F ≃+ K × K) (w1 : F) (hw1 : w1 ≠ 0) (k : HCTRppKey K 1)
    (h1 : k.Λ1 = polyHash ι 1 w1) :
    Nat.card (S1 k) = 2 ^ n :=
  card_S1_one n hK ι w1 hw1 k h1

theorem lemma3_S1_card_dec [Fintype K] [Fintype F] (n : ℕ) (hK : Fintype.card K = 2 ^ n)
    (ι : F ≃+ K × K) (w2 : F) (hw2 : w2 ≠ 0) (k : HCTRppKey K 1)
    (h2 : k.Λ2 = polyHash ι 1 w2) :
    Nat.card (S1 k.swap) = 2 ^ n :=
  card_S1_one n hK ι w2 hw2 k.swap h2

noncomputable instance : Fintype (GaloisField 2 2) := Fintype.ofFinite _

/-- The additive identification of the field with four elements with pairs of bits. -/
noncomputable def gf4Equiv : GaloisField 2 2 ≃+ ZMod 2 × ZMod 2 := by
  have hr : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by norm_num)
  exact ((Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 2) hr).equivFun.trans
    (LinearEquiv.finTwoArrow (ZMod 2) (ZMod 2))).toAddEquiv

/-- A one-block key with `Λ1` the polynomial hash of weight `w`. -/
def keyOfW {K F : Type*} [CommRing K] [Field F] (ι : F ≃+ K × K) (w : F) : HCTRppKey K 1 :=
  { c1 := 0, c2 := 0, Λ1 := polyHash ι 1 w, Λ2 := 0, F := fun _ p => p, G := fun _ p => p,
    KS := fun _ => 0 }

/-- Non-vacuity and failure: with `w1 = 0` the subgroup is all of `{(a, d)}` with `a` arbitrary
and `d` arbitrary where `(Λ1 δ).2 = 0` holds trivially, so it has `|K|^2` elements. -/
theorem lemma3_S1_card_content :
    (∃ (K F : Type) (_ : CommRing K) (_ : CharP K 2) (_ : Field F) (_ : CharP F 2)
        (_ : Fintype K) (_ : Fintype F) (ι : F ≃+ K × K) (w1 : F) (k : HCTRppKey K 1),
        Fintype.card K = 2 ^ 1 ∧ w1 ≠ 0 ∧ k.Λ1 = polyHash ι 1 w1 ∧ Nat.card (S1 k) = 2 ^ 1) ∧
    (∃ (K F : Type) (_ : CommRing K) (_ : CharP K 2) (_ : Field F) (_ : CharP F 2)
        (_ : Fintype K) (_ : Fintype F) (ι : F ≃+ K × K) (k : HCTRppKey K 1),
        Fintype.card K = 2 ^ 1 ∧ k.Λ1 = polyHash ι 1 0 ∧ Nat.card (S1 k) ≠ 2 ^ 1) := by
  have hK : Fintype.card (ZMod 2) = 2 ^ 1 := by simp
  constructor
  · refine ⟨ZMod 2, GaloisField 2 2, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, gf4Equiv, 1, keyOfW gf4Equiv 1, hK, one_ne_zero, rfl, ?_⟩
    exact card_S1_one 1 hK gf4Equiv 1 one_ne_zero _ rfl
  · refine ⟨ZMod 2, GaloisField 2 2, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, gf4Equiv, keyOfW gf4Equiv 0, hK, rfl, ?_⟩
    have hz : phiPP (keyOfW gf4Equiv 0) = 0 := by
      refine AddMonoidHom.ext fun δ => ?_
      show ((keyOfW gf4Equiv 0).Λ1 δ).2 = 0
      show (gf4Equiv (lamPoly 1 0 (fun i => gf4Equiv.symm (δ i)))).2 = 0
      rw [lamPoly_one]; simp
    have e : S1 (keyOfW gf4Equiv 0) = (⊤ : AddSubgroup (Fin 1 → ZMod 2 × ZMod 2)).map
        (thetaPP (keyOfW gf4Equiv 0)) := by
      unfold S1; rw [hz]; congr 1; exact AddMonoidHom.ker_zero
    rw [e, AddSubgroup.card_map_of_injective (thetaPP_injective _), AddSubgroup.card_top]
    simp [Nat.card_eq_fintype_card]

end Targets
