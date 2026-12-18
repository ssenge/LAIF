import U07L2_Lemma2
import U07L3_Main

/-!
# Polynomial hash subgroups in characteristic two

For CHCTR the block field is `K`. For HCTR++ the block field is `F` and the
additive equivalence `ι : F ≃+ K × K` gives the leading and trailing halves.
Products of full blocks are taken in `F` before applying `ι`. A binary
subgroup of dimension `m` has cardinality `2 ^ m`.

Lean: cost model with named primitive costs. The primitives are field addition
(`Cadd`), field multiplication (`Cmul`) and conversion between a block and its
halves (`Ccut`). The cardinalities are independent of these costs.
-/

namespace U07W

open SimonHCTR

section CHCTR

open HctrE U07L2

/-- Lemma 2. The first rest block parametrises the two-block subgroup. -/
theorem lemma2 {K : Type*} [Field K] [CharP K 2] {n : ℕ} (hK : Nat.card K = 2 ^ n)
    {w1 w2 : K} (hw : w1 ≠ w2) (k1 k2 : HCTR2Key K 2)
    (h1 : k1.lam = lamPoly 2 w1) (h2 : k2.lam = lamPoly 2 w2) :
    (SC k1 k2 : Set (K × (Fin 2 → K))) =
      {s | ∃ d : K, s = (d * w1 * w2, ![d, d * (w1 + w2)])} ∧
    Nonempty (K ≃+ SC k1 k2) ∧ Nat.card (SC k1 k2) = 2 ^ n := by
  refine ⟨?_, ?_, lemma2_dim hK hw k1 k2 h1 h2⟩
  · apply Set.ext
    intro s
    simp only [Set.mem_setOf_eq, mul_assoc]
    exact lemma2_SC_explicit hw k1 k2 h1 h2 s
  · rw [lemma2_SC_eq_range hw k1 k2 h1 h2]
    exact ⟨AddMonoidHom.ofInjective (scParam_injective w1 w2)⟩

/-- Over the binary field, equal zero keys allow a rest with last block one. -/
theorem lemma2_nonvac :
    ((0 : ZMod 2) ≠ 1 ∧ (toyKey 0).lam = lamPoly 2 0 ∧ (toyKey 1).lam = lamPoly 2 1 ∧
      Nat.card (SC (toyKey 0) (toyKey 1)) = 2) ∧
    (∃ s ∈ SC (toyKey 0) (toyKey 0), s ∉ (scParam (0 : ZMod 2) 0).range) := by
  refine ⟨⟨zero_ne_one, rfl, rfl, ?_⟩, ?_⟩
  · exact (U07W.lemma2 (K := ZMod 2) (n := 1) (w1 := 0) (w2 := 1)
      (by simp) zero_ne_one (toyKey 0) (toyKey 1) rfl rfl).2.2
  · let δ : Fin 2 → ZMod 2 := ![0, 1]
    refine ⟨((toyKey 0).lam δ, δ), (mem_SC _ _).2 ⟨δ, rfl, rfl⟩, ?_⟩
    rintro ⟨d, hd⟩
    have h := congrFun (congrArg Prod.snd hd) 1
    simp [scParam, δ] at h

end CHCTR

section HCTRpp

open U07L3

variable {K F : Type*} [AddCommGroup K] [Field F] [CharP F 2]
  (ι : F ≃+ K × K) {n : ℕ} (hK : Nat.card K = 2 ^ n)

include hK

/-- Lemma 3(a). Distinct keys determine the last block. A nonzero product
gives dimension `n`, while a zero product gives dimension `2n`. -/
theorem lemma3a {w1 w2 : F} (hw : w1 ≠ w2) :
    (SP ι w1 w2 : Set (K × F × F)) =
      {s | s.2.2 = s.2.1 * (w1 + w2) ∧ ι (s.2.1 * w1 * w2) = (s.1, 0)} ∧
    (w1 * w2 ≠ 0 → Nonempty (K ≃+ SP ι w1 w2) ∧ Nat.card (SP ι w1 w2) = 2 ^ n) ∧
    (w1 * w2 = 0 → Nat.card (SP ι w1 w2) = 2 ^ (2 * n)) := by
  refine ⟨?_, fun hp => ⟨⟨spEquiv ι hw hp⟩, (card_SP_generic ι hw hp).trans hK⟩, ?_⟩
  · apply Set.ext
    rintro ⟨a, d, e⟩
    simp only [Set.mem_setOf_eq, mul_assoc]
    exact mem_SP_iff ι hw a d e
  · intro hp
    rw [card_SP_one_zero ι hw hp, hK, Nat.mul_comm 2 n, pow_mul]

/-- For equal nonzero keys the subgroup has dimension `3n` and contains
points outside the proposed parametrisation. Two zero keys give dimension `4n`. -/
theorem lemma3a_equal (w : F) :
    (w ≠ 0 → Nat.card (SP ι w w) = 2 ^ (3 * n) ∧
      ∃ s ∈ SP ι w w, s.2.2 ≠ s.2.1 * (w + w)) ∧
    (w = 0 → Nat.card (SP ι w w) = 2 ^ (4 * n)) := by
  constructor
  · intro hw
    haveI : Nontrivial K := by
      by_cases h : (ι w).1 = (ι 0).1
      · exact ⟨⟨(ι w).2, (ι 0).2, fun e => hw (ι.injective (Prod.ext h e))⟩⟩
      · exact ⟨⟨_, _, h⟩⟩
    refine ⟨?_, description_fails_equal ι hw⟩
    rw [card_SP_equal ι hw, hK, Nat.mul_comm 3 n, pow_mul]
  · intro hw
    rw [hw, card_SP_zero ι, hK, Nat.mul_comm 4 n, pow_mul]

/-- Lemma 3(b). The one-block equation holds for every key. -/
theorem lemma3b (w : F) :
    (S1 ι w : Set (K × F)) = {s | ι (s.2 * w) = (s.1, 0)} ∧
    (w ≠ 0 → Nonempty (K ≃+ S1 ι w) ∧ Nat.card (S1 ι w) = 2 ^ n) ∧
    (w = 0 → Nat.card (S1 ι w) = 2 ^ (2 * n)) := by
  refine ⟨rfl, fun hw => ⟨⟨s1Equiv ι hw⟩, (card_S1 ι hw).trans hK⟩, ?_⟩
  intro hw
  rw [hw, card_S1_zero ι, hK, Nat.mul_comm 2 n, pow_mul]

end HCTRpp

open U07L3

/-- Over the field of four elements the two-block cardinalities for
distinct nonzero keys, one zero key, equal nonzero keys and two zero keys
are respectively `2`, `4`, `8` and `16`. -/
theorem lemma3a_nonvac :
    (∃ w1 w2 : GaloisField 2 2, w1 ≠ w2 ∧ w1 * w2 ≠ 0 ∧
      Nat.card (SP gfIota w1 w2) = 2) ∧
    Nat.card (SP gfIota 1 0) = 4 ∧ Nat.card (SP gfIota 1 1) = 8 ∧
    Nat.card (SP gfIota 0 0) = 16 := by
  obtain ⟨w1, w2, hw, hp, hc, _⟩ := nonvac_generic
  exact ⟨⟨w1, w2, hw, hp, hc⟩, nonvac_drop_zero, nonvac_drop_equal, nonvac_drop_both⟩

/-- Over the field of four elements the one-block cardinality doubles
when the key changes from one to zero. -/
theorem lemma3b_nonvac :
    (1 : GaloisField 2 2) ≠ 0 ∧
    Nat.card (S1 gfIota 1) = 2 ∧ Nat.card (S1 gfIota 0) = 4 := by
  refine ⟨one_ne_zero, ?_, ?_⟩
  · rw [card_S1 gfIota one_ne_zero]; simp
  · rw [card_S1_zero gfIota]; simp

end U07W
