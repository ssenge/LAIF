import Mathlib
import HctrB
import HctrC
import HctrD3
import SimonHCTR.Recovery
--
-- Statements:
--   Theorem 2 (universal forgery):
--     hctr2_forge, chctr_forge, hctrpp_forge : Enc P = Enc (P + s) + s and Dec P = Dec (P + s) + s
--       for s in S_l (S2, SC, SP);
--     S2_nontrivial, SC_nontrivial, SP_nontrivial : S_l has a nonzero element (rest >= 1 block for
--       HCTR2, >= 2 blocks for CHCTR, >= 2 hash blocks for HCTR++);
--     thm2_hctr2, thm2_chctr, thm2_hctrpp : the assembled statements; thm2_content : non-vacuity.
--   Theorem 1 (key recovery, n = 128):
--     thm1_hctr2 (and thm1_twkd) : fraction of bad E below 2^-460 (hctr2_failure_le: below 2^-57),
--       output exactly S, E[queries] <= 130 = n + 2, key w = a / delta;
--     thm1_chctr : bad fraction below 2^-127 (chctr_failure_le: below 2^-57), E[queries] <= 258,
--       key pair as roots of X^2 + (d2/d1) X + a/d1;
--     thm1_hctrpp : bad fraction <= 2^-62 + 2^-900 <= 2^-61 (pp_numeric), for encryption and for
--       decryption, E[queries] <= 258 each (516 in all; 516 * 2^-61 < 2^-51 by pp_numeric_516),
--       key w = iota^-1(a, 0) / iota^-1(delta) (recover_S1);
--     simon_assembly : the bridge from collision probabilities to Simon sampling.
--   Non-vacuity: thm1_hctr2_content, thm1_chctr_content, thm1_hctrpp_content (all hypotheses except
--     PPCollisionBound), simon_assembly_content, thm2_content.
/-!
# Universal forgery and key recovery for HCTR2, CHCTR, HCTR++

Blocks lie in a field `K` of characteristic two with `2^128` elements. The hidden subgroup of the
attacked function `g = Enc + id` is `S_l` (`S2`, `SC`, `SP`, `S1`). Theorem 2 says that
`Enc P = Enc (P + s) + s` for `s` in `S_l`, so one query at `P + s` gives the ciphertext of `P`.
Theorem 1 combines the collision bounds of Propositions 7 to 9 with Simon's algorithm with known
dimension: the output is exactly `S_l`, the expected number of samples is at most `d + 1.61 + 6 d ε`
with `d = n`, `2n`, `2n`, and the hash keys are read off any element of `S_l` with `δ ≠ 0`.
-/
namespace HctrE
open Finset SimonHCTR

/-! ## Lemma 6 discharged for any finite commutative ring of characteristic two -/
section L6
variable {K : Type*} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K]

theorem pow_four_aux (n : ℕ) (hn : 2 ≤ n) : 2 ^ n = 2 ^ (n - 2) * 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp [pow_add]

theorem lemma6Delta_of_card (n : ℕ) (hn : 2 ≤ n) (hcard : Fintype.card K = 2 ^ n) :
    HctrC.Lemma6Delta K n := by
  intro m hm1 hm2
  have hk : 2 * m ≤ Fintype.card K := by
    rw [hcard, pow_four_aux n hn]; omega
  have h := HctrA.delta_tail_gen (V := K) (fun v => CharTwo.add_self_eq_zero v) m hm1 hk
  have e : Fintype.card K * Fintype.card K = 2 ^ (2 * n) := by
    rw [hcard, ← pow_add, two_mul]
  rw [Fintype.card_perm]
  rw [e] at h
  exact h

theorem lemma6Phi_of_card (n : ℕ) (hn : 2 ≤ n) (hcard : Fintype.card K = 2 ^ n) :
    HctrC.Lemma6Phi K n := by
  intro m hm1 hm2
  have hk : m ≤ Fintype.card K := by
    rw [hcard, pow_four_aux n hn]; omega
  have h := HctrA.phi_tail_gen (V := K) (fun v => CharTwo.add_self_eq_zero v) m hm1 hk
  rw [Fintype.card_perm]
  refine h.trans ?_
  rw [hcard, pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))

end L6

/-! ## Theorem 2 (universal forgery) -/
section Forgery

theorem add_cancel_of_two {G : Type*} [AddCommGroup G] (h2 : ∀ x : G, x + x = 0) (a s : G) :
    a + s + s = a := by rw [add_assoc, h2, add_zero]

theorem eq_add_of_eq_add {G : Type*} [AddCommGroup G] (h2 : ∀ x : G, x + x = 0) {a b s : G}
    (h : b = a + s) : a = b + s := by rw [h, add_cancel_of_two h2]

variable {K : Type*} [CommRing K] [CharP K 2]

theorem prod_add_self {l : ℕ} (x : K × (Fin l → K)) : x + x = 0 := by
  ext <;> simp [CharTwo.add_self_eq_zero]

theorem prod2_add_self {l : ℕ} (x : K × (Fin l → K × K)) : x + x = 0 := by
  ext <;> simp [CharTwo.add_self_eq_zero]

/-! ### HCTR2 -/
section H2
variable {l : ℕ} (k : HCTR2Key K l)

/-- HCTR2 encryption on a pair `x = (M, N)`. -/
def encP (x : K × (Fin l → K)) : K × (Fin l → K) := k.enc x.1 x.2

/-- HCTR2 decryption on a pair `y = (U, V)`. -/
def decP (y : K × (Fin l → K)) : K × (Fin l → K) := k.dec y.1 y.2

/-- The subgroup `S_l = {(lam δ, δ)}` of Lemma 1 at the length `l`. -/
def S2 : AddSubgroup (K × (Fin l → K)) := (k.lam.prod (AddMonoidHom.id _)).range

theorem mem_S2 {x : K × (Fin l → K)} : x ∈ S2 k ↔ ∃ δ, (k.lam δ, δ) = x := by
  simp [S2]

/-- Theorem 2 for HCTR2: `Enc P = Enc (P + s) + s` and `Dec P = Dec (P + s) + s` for `s ∈ S_l`. -/
theorem hctr2_forge {s : K × (Fin l → K)} (hs : s ∈ S2 k) (P : K × (Fin l → K)) :
    encP k P = encP k (P + s) + s ∧ decP k P = decP k (P + s) + s := by
  obtain ⟨δ, rfl⟩ := (mem_S2 k).1 hs
  obtain ⟨M, N⟩ := P
  constructor
  · exact eq_add_of_eq_add prod_add_self (by
      have := k.enc_shift M N δ
      simpa [encP] using this)
  · exact eq_add_of_eq_add prod_add_self (by
      have := k.dec_shift M N δ
      simpa [decP] using this)

/-- `S_l` is nontrivial for every nonempty rest (`l ≥ 1`) when blocks are nontrivial. -/
theorem S2_nontrivial [Nontrivial K] (hl : 1 ≤ l) : ∃ s ∈ S2 k, s ≠ 0 := by
  refine ⟨(k.lam (Pi.single ⟨0, hl⟩ 1), Pi.single ⟨0, hl⟩ 1), (mem_S2 k).2 ⟨_, rfl⟩, ?_⟩
  intro h
  have := congrFun (congrArg Prod.snd h) ⟨0, hl⟩
  simp at this

/-- One classical query: for `s ∈ S_l` nonzero, the ciphertext of `P` is read from the query
`P + s ≠ P`. -/
theorem hctr2_forge_query {s : K × (Fin l → K)} (hs : s ∈ S2 k) (hne : s ≠ 0)
    (P : K × (Fin l → K)) :
    P + s ≠ P ∧ encP k P = encP k (P + s) + s := by
  refine ⟨fun h => hne (by simpa using h), (hctr2_forge k hs P).1⟩

end H2

/-! ### CHCTR -/
section C
variable {l : ℕ} (k1 k2 : HCTR2Key K l)

/-- CHCTR encryption on pairs. -/
def chctrEncP (x : K × (Fin l → K)) : K × (Fin l → K) := chctrEnc k1 k2 x.1 x.2

/-- CHCTR decryption on pairs. -/
def chctrDecP (y : K × (Fin l → K)) : K × (Fin l → K) := chctrDec k1 k2 y.1 y.2

/-- The subgroup `S_C = {(lam₁ δ, δ) : lam₁ δ = lam₂ δ}` of Lemma 2 (kernel of the quotient map). -/
def SC : AddSubgroup (K × (Fin l → K)) := (quotMap k1.lam k2.lam).ker

theorem mem_SC {x : K × (Fin l → K)} :
    x ∈ SC k1 k2 ↔ ∃ δ, k1.lam δ = k2.lam δ ∧ x = (k1.lam δ, δ) := by
  rw [SC, AddMonoidHom.mem_ker]; exact quotMap_eq_zero_iff _ _ x

/-- Theorem 2 for CHCTR. -/
theorem chctr_forge {s : K × (Fin l → K)} (hs : s ∈ SC k1 k2) (P : K × (Fin l → K)) :
    chctrEncP k1 k2 P = chctrEncP k1 k2 (P + s) + s ∧
      chctrDecP k1 k2 P = chctrDecP k1 k2 (P + s) + s := by
  obtain ⟨δ, h, rfl⟩ := (mem_SC k1 k2).1 hs
  obtain ⟨M, N⟩ := P
  constructor
  · exact eq_add_of_eq_add prod_add_self (by
      have := chctrEnc_shift k1 k2 M N δ h
      simpa [chctrEncP] using this)
  · exact eq_add_of_eq_add prod_add_self (by
      have := chctrDec_shift k1 k2 M N δ h
      simpa [chctrDecP] using this)

end C


/-! ### Polynomial hashes: nontriviality of the subgroups -/
section Poly

theorem lamPoly_single {F : Type*} [Field F] (l : ℕ) (w : F) (a : Fin l) (c : F) :
    lamPoly l w (Pi.single a c) = c * w ^ (l - (a : ℕ)) := by
  simp [lamPoly_apply, Pi.single_apply]

/-- A shift on the last two blocks: `(d, d (w₁ + w₂))`. -/
def lastTwo {F : Type*} [Field F] (m : ℕ) (d e : F) : Fin (m + 2) → F :=
  Pi.single ⟨m, by omega⟩ d + Pi.single ⟨m + 1, by omega⟩ e

theorem lamPoly_lastTwo {F : Type*} [Field F] (m : ℕ) (w d e : F) :
    lamPoly (m + 2) w (lastTwo m d e) = d * w ^ 2 + e * w := by
  unfold lastTwo
  rw [map_add, lamPoly_single, lamPoly_single]
  have h1 : m + 2 - m = 2 := by omega
  have h2 : m + 2 - (m + 1) = 1 := by omega
  simp [h1, h2]

theorem lamPoly_lastTwo_eq {F : Type*} [Field F] [CharP F 2] (m : ℕ) (w1 w2 d : F) :
    lamPoly (m + 2) w1 (lastTwo m d (d * (w1 + w2))) =
      lamPoly (m + 2) w2 (lastTwo m d (d * (w1 + w2))) ∧
    lamPoly (m + 2) w1 (lastTwo m d (d * (w1 + w2))) = d * w1 * w2 := by
  rw [lamPoly_lastTwo, lamPoly_lastTwo]
  constructor
  · linear_combination (d * (w1 ^ 2 - w2 ^ 2)) * (CharTwo.two_eq_zero (R := F))
  · linear_combination (d * w1 ^ 2) * (CharTwo.two_eq_zero (R := F))

variable {F : Type*} [Field F] [CharP F 2]

/-- Theorem 2 for CHCTR, nontriviality: for a rest of at least two full blocks and `w₁ ≠ w₂`
the subgroup `S_C` contains a nonzero element supported on the last two blocks. -/
theorem SC_nontrivial {l : ℕ} (hl : 2 ≤ l) (w1 w2 : F) (k1 k2 : HCTR2Key F l)
    (h1 : k1.lam = lamPoly l w1) (h2 : k2.lam = lamPoly l w2) :
    ∃ s ∈ SC k1 k2, s ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  set δ := lastTwo m (1 : F) (w1 + w2) with hδ
  have h := (lamPoly_lastTwo_eq m w1 w2 (1 : F)).1
  rw [one_mul] at h
  refine ⟨(lamPoly (m + 2) w1 δ, δ), ?_, ?_⟩
  · rw [mem_SC, h1, h2]; exact ⟨δ, h, rfl⟩
  · intro h0
    have := congrFun (congrArg Prod.snd h0) ⟨m, by omega⟩
    simp [hδ, lastTwo] at this

end Poly

/-! ### HCTR++ -/
section PP
variable {l : ℕ} (k : HCTRppKey K l)

/-- HCTR++ encryption on pairs `(b1, R)`. -/
def encPP (x : K × (Fin l → K × K)) : K × (Fin l → K × K) := k.enc x.1 x.2

/-- HCTR++ decryption on pairs. -/
def decPP (y : K × (Fin l → K × K)) : K × (Fin l → K × K) := k.dec y.1 y.2

/-- The subgroup `S_P = {((Λ₁ δ).1, δ) : Λ₁ δ = Λ₂ δ, (Λ₁ δ).2 = 0}` of Lemma 3 (a). -/
def SP : AddSubgroup (K × (Fin l → K × K)) where
  carrier := {x | ∃ δ, k.Λ1 δ = k.Λ2 δ ∧ (k.Λ1 δ).2 = 0 ∧ x = ((k.Λ1 δ).1, δ)}
  zero_mem' := ⟨0, by simp, by simp, by simp [Prod.zero_eq_mk]⟩
  add_mem' := by
    rintro _ _ ⟨δ, h, h2, rfl⟩ ⟨δ', h', h2', rfl⟩
    refine ⟨δ + δ', ?_, ?_, ?_⟩
    · simp [map_add, h, h']
    · simp [map_add, h2, h2']
    · simp [map_add]
  neg_mem' := by
    rintro _ ⟨δ, h, h2, rfl⟩
    refine ⟨-δ, ?_, ?_, ?_⟩
    · simp [map_neg, h]
    · simp [map_neg, h2]
    · simp [map_neg]

omit [CharP K 2] in
theorem mem_SP {x : K × (Fin l → K × K)} :
    x ∈ SP k ↔ ∃ δ, k.Λ1 δ = k.Λ2 δ ∧ (k.Λ1 δ).2 = 0 ∧ x = ((k.Λ1 δ).1, δ) := Iff.rfl

/-- Theorem 2 for HCTR++ (encryption and decryption). -/
theorem hctrpp_forge {s : K × (Fin l → K × K)} (hs : s ∈ SP k) (P : K × (Fin l → K × K)) :
    encPP k P = encPP k (P + s) + s ∧ decPP k P = decPP k (P + s) + s := by
  obtain ⟨δ, h, h2, rfl⟩ := (mem_SP k).1 hs
  obtain ⟨b, R⟩ := P
  constructor
  · exact eq_add_of_eq_add prod2_add_self (by
      have := k.enc_shift b R δ h h2
      simpa [encPP] using this)
  · have h2' : (k.Λ2 δ).2 = 0 := h ▸ h2
    exact eq_add_of_eq_add prod2_add_self (by
      have := k.dec_shift b R δ h h2'
      simpa [decPP, ← h] using this)

end PP

/-! ### HCTR++: the polynomial hash over `GF(2^(2n))` and nontriviality -/
section PPPoly
variable {K F : Type*} [CommRing K] [Field F] [CharP F 2]

/-- The additive part of the `2n`-bit POLYVAL hash: the polynomial hash over the field `F`,
read through a bit identification `ι : F ≃+ K × K` of its elements with pairs of blocks. -/
def polyHash (ι : F ≃+ K × K) (l : ℕ) (w : F) : (Fin l → K × K) →+ K × K :=
  AddMonoidHom.mk' (fun R => ι (lamPoly l w (fun i => ι.symm (R i)))) (by
    intro R R'
    have : (fun i => ι.symm ((R + R') i)) = (fun i => ι.symm (R i)) + (fun i => ι.symm (R' i)) := by
      funext i; simp
    rw [this, map_add, map_add])

theorem SP_nontrivial [Nontrivial K] (ι : F ≃+ K × K) {l : ℕ} (hl : 2 ≤ l) (w1 w2 : F)
    (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) (k : HCTRppKey K l)
    (h1 : k.Λ1 = polyHash ι l w1) (h2 : k.Λ2 = polyHash ι l w2) :
    ∃ s ∈ SP k, s ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : K)
  set d : F := (w1 * w2)⁻¹ * ι.symm (x, 0) with hd
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = lastTwo m d (d * (w1 + w2)) := ⟨_, rfl⟩
  set δ : Fin (m + 2) → K × K := fun i => ι (δ' i) with hδ
  have hsymm : (fun i => ι.symm (δ i)) = δ' := by funext i; simp [hδ]
  obtain ⟨he, hv⟩ := lamPoly_lastTwo_eq m w1 w2 d
  rw [← hδ'] at he hv
  have hv' : d * w1 * w2 = ι.symm (x, 0) := by
    rw [hd]; field_simp
  have hL1 : k.Λ1 δ = (x, 0) := by
    rw [h1]; show ι (lamPoly (m + 2) w1 (fun i => ι.symm (δ i))) = _
    rw [hsymm, hv, hv']; simp
  have hL2 : k.Λ2 δ = (x, 0) := by
    rw [h2]; show ι (lamPoly (m + 2) w2 (fun i => ι.symm (δ i))) = _
    rw [hsymm, ← he, hv, hv']; simp
  refine ⟨((k.Λ1 δ).1, δ), ⟨δ, by rw [hL1, hL2], by rw [hL1], rfl⟩, ?_⟩
  intro h0
  have h3 := congrFun (congrArg Prod.snd h0) ⟨m, by omega⟩
  have hdne : d ≠ 0 := by
    rw [hd]
    refine mul_ne_zero (inv_ne_zero (mul_ne_zero hw1 hw2)) (fun h => hx ?_)
    have := congrArg ι (h)
    simpa using congrArg Prod.fst this
  simp [hδ, hδ', lastTwo, hdne] at h3

end PPPoly
end Forgery

/-! ## Bridge from collision probabilities of block-cipher modes to Simon sampling -/
section Bridge
open SimonHCTR.Simon

variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] {D : ℕ}
variable {β : Type*} [Fintype β] [DecidableEq β]

theorem card_vec (D : ℕ) : Fintype.card (Vec D) = 2 ^ D := by
  simp [Fintype.card_fun, ZMod.card]

/-- A bit identification of a finite group of exponent two and order `2^D` exists. -/
theorem exists_bitEquiv (h2 : ∀ x : X, x + x = 0) (hcard : Fintype.card X = 2 ^ D) :
    Nonempty (X ≃+ Vec D) := by
  letI : Module (ZMod 2) X :=
    AddCommGroup.zmodModule (n := 2) (fun x => by rw [two_nsmul]; exact h2 x)
  have hfin : Module.finrank (ZMod 2) X = D := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := X)
    rw [hcard, ZMod.card] at h
    exact (Nat.pow_right_injective (le_refl 2) h).symm
  have : Module.finrank (ZMod 2) X = Module.finrank (ZMod 2) (Vec D) := by
    rw [hfin]; simp
  exact ⟨(LinearEquiv.ofFinrankEq X (Vec D) this).toAddEquiv⟩

/-- The function `g` read on bit vectors through `e`. -/
def bitFn (e : X ≃+ Vec D) (g : X → β) : Vec D → β := fun v => g (e.symm v)

/-- The subgroup `S` read as a subspace of bit vectors through `e`. -/
def bitSub (e : X ≃+ Vec D) (S : AddSubgroup X) : Submodule (ZMod 2) (Vec D) :=
  AddSubgroup.toZModSubmodule 2 (S.map e.toAddMonoidHom)

theorem mem_bitSub (e : X ≃+ Vec D) (S : AddSubgroup X) (t : Vec D) :
    t ∈ bitSub e S ↔ e.symm t ∈ S := by
  unfold bitSub
  rw [AddSubgroup.mem_toZModSubmodule, AddSubgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨_, h, by simp⟩

theorem pcoll_bitFn (e : X ≃+ Vec D) (g : X → β) (t : X) :
    pcoll (bitFn e g) (e t) = HctrC.collProb g t := by
  unfold pcoll HctrC.collProb
  have hc : Fintype.card X = 2 ^ D := by rw [← card_vec D]; exact Fintype.card_congr e.toEquiv
  rw [hc]
  push_cast
  congr 2
  refine Finset.card_equiv e.symm.toEquiv ?_
  intro x
  simp [bitFn]

theorem finrank_bitSub (e : X ≃+ Vec D) (S : AddSubgroup X) (j : ℕ) (hS : Nat.card S = 2 ^ j) :
    Module.finrank (ZMod 2) (bitSub e S) = j := by
  have h1 : Nat.card (bitSub e S) = Nat.card S :=
    (Nat.card_congr (AddEquiv.addSubgroupMap e S).toEquiv).symm
  have h2 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := bitSub e S)
  rw [h1, hS, Nat.card_zmod] at h2
  exact (Nat.pow_right_injective (le_refl 2) h2).symm

theorem finrank_perp_bitSub (e : X ≃+ Vec D) (S : AddSubgroup X) (j : ℕ)
    (hS : Nat.card S = 2 ^ j) :
    Module.finrank (ZMod 2) (HctrB.perpSub (bitSub e S)) = D - j := by
  have hj := finrank_bitSub e S j hS
  have h1 := card_mul_card_perp (bitSub e S)
  have h3 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := HctrB.perpSub (bitSub e S))
  have h4 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := bitSub e S)
  rw [Nat.card_zmod] at h3 h4
  rw [hj] at h4
  have h1' : (Nat.card (bitSub e S) : ℝ) * Nat.card (HctrB.perpSub (bitSub e S)) = 2 ^ D := by
    classical
    convert h1 using 3
    · simp [Nat.card_eq_fintype_card]
    · rw [Nat.card_eq_fintype_card, HctrB.card_perp_eq]
  rw [h3, h4] at h1'
  have h5 : 2 ^ (j + Module.finrank (ZMod 2) (HctrB.perpSub (bitSub e S))) = 2 ^ D := by
    rw [pow_add]; exact_mod_cast h1'
  have := Nat.pow_right_injective (le_refl 2) h5
  omega


/-- Simon's algorithm with known dimension on a block-cipher mode (Theorem 5 composed with the
bit identification `e`): if `g` is invariant under `S` with `|S| = 2^j`, and every shift `t ∉ S`
has collision probability at most `ε ≤ 1/8`, then samples in the support spanning a space of
dimension `d = D - j` have orthogonal complement exactly `S`, and the expected number of samples
is at most `d + 1.61 + 6 d ε`. -/
theorem simon_assembly (e : X ≃+ Vec D) (g : X → β) (S : AddSubgroup X) (j : ℕ)
    (hS : Nat.card S = 2 ^ j) (hinv : ∀ s ∈ S, ∀ x, g (x + s) = g x) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 8) (hε : ∀ t, t ∉ S → HctrC.collProb g t ≤ ε) :
    (∀ (n : ℕ) (w : Fin n → Vec D), (∀ i, simonProb (bitFn e g) (w i) ≠ 0) →
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range w)) = D - j →
        ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range w)) ↔ e.symm t ∈ S) ∧
    Summable (HctrB.tailProb (bitFn e g) (D - j)) ∧
    HctrB.expectedSamples (bitFn e g) (D - j) ≤
      ((D - j : ℕ) : ℝ) + 161 / 100 + 6 * ((D - j : ℕ) : ℝ) * ε := by
  have hinv' : ∀ s ∈ bitSub e S, ∀ x, bitFn e g (x + s) = bitFn e g x := by
    intro s hs x
    have hs' := (mem_bitSub e S s).1 hs
    have := hinv _ hs' (e.symm x)
    simpa [bitFn, map_add] using this
  have hε' : ∀ t, t ∉ bitSub e S → pcoll (bitFn e g) t ≤ ε := by
    intro t ht
    have ht' : e.symm t ∉ S := fun h => ht ((mem_bitSub e S t).2 h)
    have := hε _ ht'
    rw [← pcoll_bitFn e g] at this
    simpa using this
  obtain ⟨h1, h2, h3, h4⟩ := HctrB.theorem5 (bitFn e g) (bitSub e S) ε hε0 hε1 hinv' hε' (D - j)
    (finrank_perp_bitSub e S j hS)
  refine ⟨fun n w hw hdim t => ?_, h2, h3.trans h4⟩
  rw [h1 n w hw hdim t, mem_bitSub]

end Bridge

/-! ## Cardinalities of the hidden subgroups -/
section Cards

theorem card_ker_mul {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hf : Function.Surjective f) : Nat.card A = Nat.card f.ker * Nat.card B := by
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
  rw [h1, mul_comm]
  congr 1
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv

theorem card_range_of_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hf : Function.Injective f) : Nat.card f.range = Nat.card A :=
  (Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv).symm

variable {K : Type*} [CommRing K] [CharP K 2] [Fintype K]

theorem card_pi_block (l : ℕ) : Nat.card (Fin l → K) = Fintype.card K ^ l := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

theorem card_S2 {l : ℕ} (k : HCTR2Key K l) : Nat.card (S2 k) = Fintype.card K ^ l := by
  have hinj : Function.Injective (k.lam.prod (AddMonoidHom.id (Fin l → K))) := by
    intro a b h; exact congrArg Prod.snd h
  rw [S2, card_range_of_injective _ hinj, card_pi_block]

/-- The quotient map is onto as soon as `lam₁ + lam₂` is. -/
theorem quotMap_surjective_of_add {l : ℕ} (lam1 lam2 : (Fin l → K) →+ K)
    (h : Function.Surjective (lam1 + lam2)) : Function.Surjective (quotMap lam1 lam2) := by
  rintro ⟨y, z⟩
  obtain ⟨N, hN⟩ := h z
  refine ⟨(y + lam1 N, N), ?_⟩
  simp only [quotMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_add_cancel_right]
  simpa using hN

theorem card_SC {l : ℕ} (k1 k2 : HCTR2Key K l) (h : Function.Surjective (k1.lam + k2.lam)) :
    Nat.card (SC k1 k2) * Fintype.card K ^ 2 = Fintype.card K ^ (l + 1) := by
  have h1 := card_ker_mul (quotMap k1.lam k2.lam) (quotMap_surjective_of_add _ _ h)
  have e1 : Nat.card (K × (Fin l → K)) = Fintype.card K ^ (l + 1) := by
    rw [Nat.card_prod, card_pi_block, Nat.card_eq_fintype_card, pow_succ, mul_comm]
  have e2 : Nat.card (K × K) = Fintype.card K ^ 2 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, sq]
  rw [e1, e2] at h1
  exact h1.symm

end Cards

/-! ## Theorem 1, HCTR2 and HCTR2-TwKD -/
section Thm1H2
open SimonHCTR.Simon
variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

theorem gp_eq (k : HCTR2Key K 1) (x : K × (Fin 1 → K)) : HctrC.gp k x = encP k x + x := rfl

theorem gp_invariant {l : ℕ} (k : HCTR2Key K l) :
    ∀ s ∈ S2 k, ∀ x, HctrC.gp k (x + s) = HctrC.gp k x := by
  intro s hs x
  have h := (hctr2_forge k hs x).1
  have e1 : HctrC.gp k (x + s) = encP k (x + s) + (x + s) := rfl
  have e2 : HctrC.gp k x = encP k x + x := rfl
  rw [e1, e2, h]; abel


theorem S2_exists_ne (k : HCTR2Key K 1) : ∃ s ∈ S2 k, s.2 0 ≠ 0 := by
  refine ⟨(k.lam (Pi.single 0 1), Pi.single 0 1), (mem_S2 k).2 ⟨_, rfl⟩, ?_⟩
  simp

theorem recover_S2 (w : K) (k : HCTR2Key K 1) (hk : k.lam = lamPoly 1 w) {s : K × (Fin 1 → K)}
    (hs : s ∈ S2 k) (h0 : s.2 0 ≠ 0) : w = s.1 / s.2 0 := by
  obtain ⟨δ, rfl⟩ := (mem_S2 k).1 hs
  exact recover_one (by simp [hk]) h0

/-- **Theorem 1 for HCTR2** (`n = 128`, one block of rest, in the ideal cipher model).
(1) Failure set: the permutations `E` with `Δ(E) ≥ 2n` form a fraction below `2^-460`.
(2) Outside it, for every bit identification `e` of the pairs `(M, N)` with `GF(2)^(2n)`, Simon's
procedure on `g = Enc + id` stopped at dimension `n`: the output is exactly `S`; the expected
number of samples (queries) is at most `130 = n + 2`; and every element `(a, δ)` of `S` with
`δ ≠ 0` gives the hash key `w = a / δ`. -/
theorem thm1_hctr2 (hcard : Fintype.card K = 2 ^ 128) :
    ((Finset.univ.filter fun π : Equiv.Perm K => 2 * 128 ≤ HctrC.deltaMax π).card * 2 ^ 460 <
        Fintype.card (Equiv.Perm K)) ∧
    ∀ (π : Equiv.Perm K) (w : K) (k : HCTR2Key K 1), (⇑π = k.E) → k.lam = lamPoly 1 w →
      Function.Injective (fun S => k.X S 0) → HctrC.deltaMax π < 2 * 128 →
      ∀ e : (K × (Fin 1 → K)) ≃+ Vec 256,
        (∀ (n : ℕ) (v : Fin n → Vec 256), (∀ i, simonProb (bitFn e (HctrC.gp k)) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 128 →
          ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ S2 k) ∧
        Summable (HctrB.tailProb (bitFn e (HctrC.gp k)) 128) ∧
        HctrB.expectedSamples (bitFn e (HctrC.gp k)) 128 ≤ 130 ∧
        (∃ s ∈ S2 k, s.2 0 ≠ 0) ∧ (∀ s ∈ S2 k, s.2 0 ≠ 0 → w = s.1 / s.2 0) := by
  have h6 := lemma6Delta_of_card (K := K) 128 (by norm_num) hcard
  refine ⟨(HctrC.prop7 (l := 1) hcard h6).1, ?_⟩
  intro π w k hπ hlam hX hΔ e
  have hε : ∀ t, t ∉ S2 k → HctrC.collProb (HctrC.gp k) t ≤ (256 : ℝ) / 2 ^ 128 := by
    rintro ⟨a, δ⟩ ht
    have hu : a + k.lam δ ≠ 0 := by
      intro h
      apply ht
      rw [mem_S2]
      exact ⟨δ, by rw [CharTwo.add_eq_zero] at h; rw [h]⟩
    have h1 := HctrC.prop7_prob k hX a δ hu
    have h2 : (HctrC.deltaMax k.E : ℝ) ≤ 256 := by
      rw [← hπ]; exact_mod_cast hΔ.le
    have hc : (Fintype.card K : ℝ) = 2 ^ 128 := by exact_mod_cast hcard
    rw [hc] at h1
    refine h1.trans ?_
    gcongr
  have hS : Nat.card (S2 k) = 2 ^ 128 := by rw [card_S2, hcard, pow_one]
  obtain ⟨h1, h2, h3⟩ := simon_assembly e (HctrC.gp k) (S2 k) 128 hS (gp_invariant k)
    (256 / 2 ^ 128) (by positivity) (by norm_num) hε
  refine ⟨h1, h2, ?_, S2_exists_ne k, fun s hs h0 => recover_S2 w k hlam hs h0⟩
  refine h3.trans ?_
  norm_num

/-- The failure bound of Theorem 1 for HCTR2: below `2^-57` (indeed `2^-460`). -/
theorem hctr2_failure_le (hcard : Fintype.card K = 2 ^ 128) :
    (Finset.univ.filter fun π : Equiv.Perm K => 2 * 128 ≤ HctrC.deltaMax π).card * 2 ^ 57 <
        Fintype.card (Equiv.Perm K) := by
  have h := (thm1_hctr2 hcard).1
  have hP : 0 < Fintype.card (Equiv.Perm K) := Fintype.card_pos
  calc _ ≤ (Finset.univ.filter fun π : Equiv.Perm K => 2 * 128 ≤ HctrC.deltaMax π).card * 2 ^ 460 := by
        gcongr <;> norm_num
    _ < _ := h

end Thm1H2

/-! ## Theorem 1, CHCTR -/
section Thm1C
open SimonHCTR.Simon
variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

theorem gC_invariant {l : ℕ} (k1 k2 : HCTR2Key K l) :
    ∀ s ∈ SC k1 k2, ∀ x, HctrC.gC k1 k2 (x + s) = HctrC.gC k1 k2 x := by
  intro s hs x
  have h := (chctr_forge k1 k2 hs x).1
  have e1 : HctrC.gC k1 k2 (x + s) = chctrEncP k1 k2 (x + s) + (x + s) := rfl
  have e2 : HctrC.gC k1 k2 x = chctrEncP k1 k2 x + x := rfl
  rw [e1, e2, h]; abel

theorem not_surj_of_eq (w : K) (k1 k2 : HCTR2Key K 2) (h1 : k1.lam = lamPoly 2 w)
    (h2 : k2.lam = lamPoly 2 w) : ¬ Function.Surjective (k1.lam + k2.lam) := by
  intro hs
  obtain ⟨N, hN⟩ := hs 1
  have : (k1.lam + k2.lam) N = 0 := by
    simp [h1, h2, CharTwo.add_self_eq_zero]
  rw [this] at hN
  exact zero_ne_one hN

theorem SC_exists_ne (w1 w2 : K) (hw : w1 ≠ w2) (k1 k2 : HCTR2Key K 2)
    (h1 : k1.lam = lamPoly 2 w1) (h2 : k2.lam = lamPoly 2 w2) :
    ∃ s ∈ SC k1 k2, s.2 0 ≠ 0 := by
  set δ : Fin 2 → K := ![1, w1 + w2] with hδ
  have h : lamPoly 2 w1 δ = lamPoly 2 w2 δ :=
    (lamPoly_two_eq_iff hw δ).2 (by simp [hδ])
  refine ⟨(k1.lam δ, δ), (mem_SC k1 k2).2 ⟨δ, by rw [h1, h2]; exact h, rfl⟩, ?_⟩
  simp [hδ]

theorem recover_SC (w1 w2 : K) (hw : w1 ≠ w2) (k1 k2 : HCTR2Key K 2)
    (h1 : k1.lam = lamPoly 2 w1) (h2 : k2.lam = lamPoly 2 w2) {s : K × (Fin 2 → K)}
    (hs : s ∈ SC k1 k2) (h0 : s.2 0 ≠ 0) (X : K) :
    X ^ 2 + (s.2 1 / s.2 0) * X + s.1 / s.2 0 = 0 ↔ X = w1 ∨ X = w2 := by
  obtain ⟨δ, h, rfl⟩ := (mem_SC k1 k2).1 hs
  rw [h1, h2] at h
  rw [h1]
  exact recover_two_roots hw δ h h0 X

/-- **Theorem 1 for CHCTR** (`n = 128`, rest of two blocks). -/
theorem thm1_chctr (hcard : Fintype.card K = 2 ^ 128)
    (W : Equiv.Perm K → Equiv.Perm K → Prop) [∀ p q, Decidable (W p q)]
    (hW : (Finset.univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => W p.1 p.2)).card * 2 ^ 256 ≤
      (2 ^ 128 + 1) * Fintype.card (Equiv.Perm K × Equiv.Perm K)) :
    ((HctrC.badC W).card * 2 ^ 127 < Fintype.card (Equiv.Perm K × Equiv.Perm K)) ∧
    ∀ (π1 π2 : Equiv.Perm K) (w1 w2 : K) (k1 k2 : HCTR2Key K 2), (⇑π1 = k1.E) → (⇑π2 = k2.E) →
      k1.lam = lamPoly 2 w1 → k2.lam = lamPoly 2 w2 → (π1, π2) ∉ HctrC.badC W →
      (∀ S, k1.X S 0 = k1.E (S + 1)) → (∀ S, k2.X S 0 = k2.E (S + 1)) →
      (¬ Function.Surjective (k1.lam + k2.lam) → W π1 π2) →
      ∀ e : (K × (Fin 2 → K)) ≃+ Vec 384,
        w1 ≠ w2 ∧
        (∀ (n : ℕ) (v : Fin n → Vec 384), (∀ i, simonProb (bitFn e (HctrC.gC k1 k2)) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 256 →
          ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ SC k1 k2) ∧
        Summable (HctrB.tailProb (bitFn e (HctrC.gC k1 k2)) 256) ∧
        HctrB.expectedSamples (bitFn e (HctrC.gC k1 k2)) 256 ≤ 258 ∧
        (∃ s ∈ SC k1 k2, s.2 0 ≠ 0) ∧
        (∀ s ∈ SC k1 k2, s.2 0 ≠ 0 → ∀ X : K,
          X ^ 2 + (s.2 1 / s.2 0) * X + s.1 / s.2 0 = 0 ↔ X = w1 ∨ X = w2) := by
  have h6 := lemma6Delta_of_card (K := K) 128 (by norm_num) hcard
  have h6' := lemma6Phi_of_card (K := K) 128 (by norm_num) hcard
  have P8 := HctrC.prop8 (l := 2) hcard h6 h6' W hW
  refine ⟨P8.1, ?_⟩
  intro π1 π2 w1 w2 k1 k2 hπ1 hπ2 hl1 hl2 hbad hX1 hX2 hWs e
  have hnW : ¬ W π1 π2 := fun h => hbad (by simp [HctrC.badC, h])
  have hsurj : Function.Surjective (k1.lam + k2.lam) := by
    by_contra hns; exact hnW (hWs hns)
  have hw : w1 ≠ w2 := by
    rintro rfl; exact not_surj_of_eq w1 k1 k2 hl1 hl2 hsurj
  have hε : ∀ t, t ∉ SC k1 k2 → HctrC.collProb (HctrC.gC k1 k2) t ≤ 1 / 2 ^ 112 := by
    rintro ⟨a, δ⟩ ht
    have hu : a + k1.lam δ ≠ 0 ∨ (k1.lam + k2.lam) δ ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply ht
      rw [mem_SC]
      refine ⟨δ, ?_, ?_⟩
      · have := hcon.2
        rw [AddMonoidHom.add_apply, CharTwo.add_eq_zero] at this
        exact this
      · have := hcon.1
        rw [CharTwo.add_eq_zero] at this
        rw [this]
    exact (P8.2 π1 π2 k1 k2 hπ1 hπ2 hbad hX1 hX2 hWs a δ hu).2.le
  have hS : Nat.card (SC k1 k2) = 2 ^ 128 := by
    have h := card_SC k1 k2 hsurj
    rw [hcard] at h
    have hp : 0 < (2 ^ 128) ^ 2 := by positivity
    refine Nat.eq_of_mul_eq_mul_right hp ?_
    rw [h]; ring
  obtain ⟨h1, h2, h3⟩ := simon_assembly e (HctrC.gC k1 k2) (SC k1 k2) 128 hS (gC_invariant k1 k2)
    (1 / 2 ^ 112) (by positivity) (by norm_num) hε
  refine ⟨hw, h1, h2, ?_, SC_exists_ne w1 w2 hw k1 k2 hl1 hl2,
    fun s hs h0 X => recover_SC w1 w2 hw k1 k2 hl1 hl2 hs h0 X⟩
  refine h3.trans ?_
  norm_num

end Thm1C

/-! ## Theorem 1, HCTR++: the hidden subgroup `S_1` of Lemma 3 (b) -/
section PP1
variable {K : Type*} [CommRing K] [CharP K 2] {l : ℕ} (k : HCTRppKey K l)

/-- `δ ↦ ((Λ₁ δ).1, δ)`. -/
def thetaPP : (Fin l → K × K) →+ K × (Fin l → K × K) :=
  ((AddMonoidHom.fst K K).comp k.Λ1).prod (AddMonoidHom.id _)

/-- `δ ↦ (Λ₁ δ).2`. -/
def phiPP : (Fin l → K × K) →+ K := (AddMonoidHom.snd K K).comp k.Λ1

/-- The subgroup `S_1 = {((Λ₁ δ).1, δ) : (Λ₁ δ).2 = 0}` of Lemma 3 (b). -/
def S1 : AddSubgroup (K × (Fin l → K × K)) := (phiPP k).ker.map (thetaPP k)

theorem mem_S1 {x : K × (Fin l → K × K)} :
    x ∈ S1 k ↔ ∃ δ, (k.Λ1 δ).2 = 0 ∧ x = ((k.Λ1 δ).1, δ) := by
  unfold S1
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨δ, hδ, rfl⟩
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨δ, hδ, rfl⟩

/-- The rest of `g = Enc + id` of HCTR++: `(Enc x).2 + x.2`. -/
def gpp (x : K × (Fin l → K × K)) : Fin l → K × K := (encPP k x).2 + x.2

/-- The same for decryption. -/
def gppDec (x : K × (Fin l → K × K)) : Fin l → K × K := (decPP k x).2 + x.2

theorem gpp_invariant : ∀ s ∈ S1 k, ∀ x, gpp k (x + s) = gpp k x := by
  intro s hs x
  obtain ⟨δ, h2, rfl⟩ := (mem_S1 k).1 hs
  obtain ⟨b, R⟩ := x
  have h := k.enc_rest_shift b R δ h2
  have e1 : gpp k ((b, R) + ((k.Λ1 δ).1, δ)) = (k.enc (b + (k.Λ1 δ).1) (R + δ)).2 + (R + δ) := rfl
  have e2 : gpp k (b, R) = (k.enc b R).2 + R := rfl
  rw [e1, e2, h]
  have : δ + δ = 0 := vec2_add_self δ
  calc (k.enc b R).2 + δ + (R + δ) = (k.enc b R).2 + R + (δ + δ) := by abel
    _ = _ := by rw [this, add_zero]

theorem gppDec_eq (x : K × (Fin l → K × K)) : gppDec k x = gpp k.swap x := rfl

omit [CharP K 2] in
theorem thetaPP_injective : Function.Injective (thetaPP k) := by
  intro a b h; exact congrArg Prod.snd h

theorem card_S1 [Fintype K] (h : Function.Surjective (phiPP k)) :
    Nat.card (S1 k) * Fintype.card K = Fintype.card K ^ (2 * l) := by
  have h1 := card_ker_mul (phiPP k) h
  have e1 : Nat.card (Fin l → K × K) = Fintype.card K ^ (2 * l) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq,
      ← pow_mul]
  have e2 : Nat.card (S1 k) = Nat.card (phiPP k).ker :=
    AddSubgroup.card_map_of_injective (thetaPP_injective k)
  rw [e1, Nat.card_eq_fintype_card (α := K)] at h1
  rw [e2]; exact h1.symm

end PP1

section PP1b
variable {K : Type*} [CommRing K] [CharP K 2] [Fintype K] (k : HCTRppKey K 1)

theorem S1_exists_ne (hcard : 1 < Fintype.card K) (h : Function.Surjective (phiPP k)) :
    ∃ s ∈ S1 k, s.2 0 ≠ 0 := by
  have h1 := card_S1 k h
  have hk : 1 < Nat.card (S1 k) := by
    by_contra hle
    push_neg at hle
    have hpos : 0 < Nat.card (S1 k) := Nat.card_pos
    have : Nat.card (S1 k) = 1 := by omega
    rw [this, one_mul] at h1
    have h2 : Fintype.card K ^ 1 < Fintype.card K ^ (2 * 1) := Nat.pow_lt_pow_right hcard (by norm_num)
    rw [pow_one] at h2
    omega
  have : Nontrivial (S1 k) := (Finite.one_lt_card_iff_nontrivial).1 hk
  obtain ⟨⟨s, hs⟩, hne⟩ := exists_ne (0 : S1 k)
  refine ⟨s, hs, ?_⟩
  obtain ⟨δ, h2, rfl⟩ := (mem_S1 k).1 hs
  intro h0
  apply hne
  apply Subtype.ext
  have : δ = 0 := by funext i; fin_cases i; simpa using h0
  simp [this]

end PP1b

section Thm1PP
open SimonHCTR.Simon
variable {K : Type*} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- One HCTR++ instance (one-block rest) under Simon's procedure: if every shift outside `S_1`
has collision probability at most `ε ≤ 2 / 2^64`, then the expected number of samples is at most
`258 = 2n + 2` and the output is exactly `S_1`. -/
theorem pp_simon (hcard : Fintype.card K = 2 ^ 128) (k : HCTRppKey K 1)
    (hsurj : Function.Surjective (phiPP k)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 2 / 2 ^ 64)
    (hcoll : ∀ t, t ∉ S1 k → HctrC.collProb (gpp k) t ≤ ε) (e : (K × (Fin 1 → K × K)) ≃+ Vec 384) :
    (∀ (n : ℕ) (v : Fin n → Vec 384), (∀ i, simonProb (bitFn e (gpp k)) (v i) ≠ 0) →
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 256 →
        ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ S1 k) ∧
      Summable (HctrB.tailProb (bitFn e (gpp k)) 256) ∧
      HctrB.expectedSamples (bitFn e (gpp k)) 256 ≤ 258 := by
  have h1 := card_S1 k hsurj
  rw [hcard] at h1
  have hS : Nat.card (S1 k) = 2 ^ 128 := by
    have hp : 0 < 2 ^ 128 := by positivity
    refine Nat.eq_of_mul_eq_mul_right hp ?_
    rw [h1]; norm_num [← pow_add]
  have hε8 : ε ≤ 1 / 8 := hε1.trans (by norm_num)
  obtain ⟨a1, a2, a3⟩ := simon_assembly e (gpp k) (S1 k) 128 hS (gpp_invariant k) ε hε0 hε8 hcoll
  refine ⟨a1, a2, a3.trans ?_⟩
  have : (6 : ℝ) * ((384 - 128 : ℕ) : ℝ) * ε ≤ 6 * ((384 - 128 : ℕ) : ℝ) * (2 / 2 ^ 64) := by gcongr
  norm_num at this ⊢
  linarith


/-- DEPENDENCY (the collision bound of Proposition 9, part 1: `p(t) ≤ (D* + Γ)/2^n` for every shift
`t` outside `S_1`; written proof `main.tex` lines 228-260, counts `hctrpp_collision_le`,
`ppre_eq_iff` of `HctrD1`), stated for a family of HCTR++ instances indexed by the key space
`Ω`, with `n = 128`. -/
def PPCollisionBound {Ω : Type*} (keys : Ω → HCTRppKey K 1) (D Γ : Ω → ℕ) : Prop :=
  ∀ ω, ∀ t, t ∉ S1 (keys ω) →
    HctrC.collProb (gpp (keys ω)) t ≤ ((D ω : ℝ) + Γ ω) / 2 ^ (2 * 64)

set_option exponentiation.threshold 1000 in
theorem pp_numeric : (4 : ℝ) / 2 ^ 64 + 1 / 2 ^ 900 ≤ 1 / 2 ^ 61 := by
  norm_num

set_option exponentiation.threshold 1000 in
theorem pp_numeric_516 : 516 * ((4 : ℝ) / 2 ^ 64 + 1 / 2 ^ 900) < 1 / 2 ^ 51 := by
  norm_num

/-- **Theorem 1 for HCTR++** (`n = 128`, one-block rest, encryption and decryption), in the ideal
cipher model over the key space `Ω`, with `E[Γ] < 4` and `Pr[D* ≥ 4n] ≤ 2^-900` as hypotheses of
`HctrD3`.
(1) Failure: the keys with `ε > 2^(1-n/2)` are a fraction at most `2^(2-n/2) + 2^-900 < 2^-61`,
for encryption and for decryption (the exchange `σ` of `h₁` and `h₂`).
(2) On a good key, the procedure outputs exactly `S_1` with at most `258 = 2n + 2` expected samples,
for encryption, and for decryption (the encryption of the exchanged instance). -/
theorem thm1_hctrpp {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (hcard : Fintype.card K = 2 ^ 128)
    (keys : Ω → HCTRppKey K 1) (σ : Ω ≃ Ω) (hσ : ∀ ω, keys (σ ω) = (keys ω).swap)
    (hsurj : ∀ ω, Function.Surjective (phiPP (keys ω))) (Γ D : Ω → ℕ)
    (hΓ : HctrD3.ExpGammaLt4 Γ) (hD : HctrD3.DstarTail (2 * 64) D)
    (hcoll : PPCollisionBound keys D Γ) :
    ((((Finset.univ.filter fun ω => 2 / (2 : ℝ) ^ 64 < ((D ω : ℝ) + Γ ω) / 2 ^ (2 * 64)).card : ℕ) : ℝ)
        / Fintype.card Ω ≤ 4 / 2 ^ 64 + 1 / 2 ^ 900) ∧
    ((((Finset.univ.filter fun ω => 2 / (2 : ℝ) ^ 64 <
          ((D (σ ω) : ℝ) + Γ (σ ω)) / 2 ^ (2 * 64)).card : ℕ) : ℝ)
        / Fintype.card Ω ≤ 4 / 2 ^ 64 + 1 / 2 ^ 900) ∧
    (∀ ω, ((D ω : ℝ) + Γ ω) / 2 ^ (2 * 64) ≤ 2 / 2 ^ 64 →
      ∀ e : (K × (Fin 1 → K × K)) ≃+ Vec 384,
        (∀ (n : ℕ) (v : Fin n → Vec 384), (∀ i, simonProb (bitFn e (gpp (keys ω))) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 256 →
          ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ S1 (keys ω)) ∧
        Summable (HctrB.tailProb (bitFn e (gpp (keys ω))) 256) ∧
        HctrB.expectedSamples (bitFn e (gpp (keys ω))) 256 ≤ 258) ∧
    (∀ ω, ((D (σ ω) : ℝ) + Γ (σ ω)) / 2 ^ (2 * 64) ≤ 2 / 2 ^ 64 →
      ∀ e : (K × (Fin 1 → K × K)) ≃+ Vec 384,
        (∀ (n : ℕ) (v : Fin n → Vec 384), (∀ i, simonProb (bitFn e (gppDec (keys ω))) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 256 →
          ∀ t, t ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔ e.symm t ∈ S1 (keys ω).swap) ∧
        Summable (HctrB.tailProb (bitFn e (gppDec (keys ω))) 256) ∧
        HctrB.expectedSamples (bitFn e (gppDec (keys ω))) 256 ≤ 258) := by
  have hk : 8 * 64 ≤ 2 ^ 64 := by norm_num
  have hε : ∀ ω, ((D ω : ℝ) + Γ ω) / 2 ^ (2 * 64) ≤ ((D ω : ℝ) + Γ ω) / 2 ^ (2 * 64) :=
    fun _ => le_rfl
  have g1 := HctrD3.prop9_part3 64 hk Γ D (fun ω => ((D ω : ℝ) + Γ ω) / 2 ^ (2 * 64)) hΓ hD hε
  have g2 := HctrD3.prop9_part3_dec 64 hk σ Γ D (fun ω => ((D ω : ℝ) + Γ ω) / 2 ^ (2 * 64)) hΓ hD hε
  refine ⟨g1, g2, ?_, ?_⟩
  · intro ω hω e
    exact pp_simon hcard (keys ω) (hsurj ω) _ (by positivity) hω (hcoll ω) e
  · intro ω hω e
    have h := pp_simon hcard (keys (σ ω)) (hsurj (σ ω)) _ (by positivity) hω (hcoll (σ ω)) e
    rw [hσ] at h
    have hf : gppDec (keys ω) = gpp (keys ω).swap := funext (gppDec_eq (keys ω))
    rw [hf]
    exact h

end Thm1PP

/-! ## Key recovery for HCTR++ from `S_1`, and CHCTR failure -/
section RecoverPP
variable {K F : Type*} [CommRing K] [Field F] [CharP F 2]

theorem polyHash_one_apply (ι : F ≃+ K × K) (w : F) (δ : Fin 1 → K × K) :
    polyHash ι 1 w δ = ι (ι.symm (δ 0) * w) := by
  show ι (lamPoly 1 w (fun i => ι.symm (δ i))) = _
  rw [lamPoly_one]

/-- HCTR++, one-block rest: from `s = (a, δ) ∈ S_1` with `δ ≠ 0`, the hash key is
`w = ι⁻¹(a, 0) / ι⁻¹(δ)`. -/
theorem recover_S1 [CharP K 2] (ι : F ≃+ K × K) (w : F) (k : HCTRppKey K 1)
    (hk : k.Λ1 = polyHash ι 1 w) {s : K × (Fin 1 → K × K)} (hs : s ∈ S1 k) (h0 : s.2 0 ≠ 0) :
    w = ι.symm (s.1, 0) / ι.symm (s.2 0) := by
  obtain ⟨δ, h2, rfl⟩ := (mem_S1 k).1 hs
  have hL : k.Λ1 δ = ι (ι.symm (δ 0) * w) := by rw [hk, polyHash_one_apply]
  have h3 : ((k.Λ1 δ).1, (0 : K)) = k.Λ1 δ := by
    ext
    · rfl
    · exact h2.symm
  have h4 : ι.symm (((k.Λ1 δ).1, (0 : K))) = ι.symm (δ 0) * w := by
    rw [h3, hL]; simp
  have h5 : ι.symm (δ 0) ≠ 0 := by
    intro h; apply h0; simpa using congrArg ι h
  show w = ι.symm ((k.Λ1 δ).1, 0) / ι.symm (δ 0)
  rw [h4]; field_simp

end RecoverPP

section Fail
variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- The failure bound of Theorem 1 for CHCTR: below `2^-57` (indeed `2^-127`). -/
theorem chctr_failure_le (hcard : Fintype.card K = 2 ^ 128)
    (W : Equiv.Perm K → Equiv.Perm K → Prop) [∀ p q, Decidable (W p q)]
    (hW : (Finset.univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => W p.1 p.2)).card * 2 ^ 256 ≤
      (2 ^ 128 + 1) * Fintype.card (Equiv.Perm K × Equiv.Perm K)) :
    (HctrC.badC W).card * 2 ^ 57 < Fintype.card (Equiv.Perm K × Equiv.Perm K) := by
  have h := (thm1_chctr hcard W hW).1
  calc _ ≤ (HctrC.badC W).card * 2 ^ 127 := by gcongr <;> norm_num
    _ < _ := h

/-- HCTR2-TwKD under the attacked tweak is an HCTR2 instance whose block cipher is the derived
permutation; Theorem 1 for it is `thm1_hctr2` applied to the derived instance. -/
alias thm1_twkd := thm1_hctr2

end Fail

/-! ## Theorem 2, assembled -/
section Thm2
variable {K : Type*} [CommRing K] [CharP K 2]

/-- **Theorem 2 for HCTR2** (and for HCTR2-TwKD under the attacked tweak): for every nonempty rest,
`S_l` has a nonzero element, and for every nonzero `s ∈ S_l` and every target `P` the plaintext
`P + s ≠ P` has `Enc P = Enc (P + s) + s` and `Dec P = Dec (P + s) + s`. -/
theorem thm2_hctr2 [Nontrivial K] {l : ℕ} (hl : 1 ≤ l) (k : HCTR2Key K l) :
    (∃ s ∈ S2 k, s ≠ 0) ∧ ∀ s ∈ S2 k, s ≠ 0 → ∀ P : K × (Fin l → K),
      P + s ≠ P ∧ encP k P = encP k (P + s) + s ∧ decP k P = decP k (P + s) + s :=
  ⟨S2_nontrivial k hl, fun s hs hne P =>
    ⟨(hctr2_forge_query k hs hne P).1, (hctr2_forge k hs P).1, (hctr2_forge k hs P).2⟩⟩

/-- **Theorem 2 for CHCTR**, polynomial hashes, a rest of at least two full blocks. -/
theorem thm2_chctr {F : Type*} [Field F] [CharP F 2] {l : ℕ} (hl : 2 ≤ l) (w1 w2 : F)
    (k1 k2 : HCTR2Key F l) (h1 : k1.lam = lamPoly l w1) (h2 : k2.lam = lamPoly l w2) :
    (∃ s ∈ SC k1 k2, s ≠ 0) ∧ ∀ s ∈ SC k1 k2, s ≠ 0 → ∀ P : F × (Fin l → F),
      P + s ≠ P ∧ chctrEncP k1 k2 P = chctrEncP k1 k2 (P + s) + s ∧
        chctrDecP k1 k2 P = chctrDecP k1 k2 (P + s) + s :=
  ⟨SC_nontrivial hl w1 w2 k1 k2 h1 h2, fun s hs hne P =>
    ⟨fun h => hne (by simpa using h), (chctr_forge k1 k2 hs P).1, (chctr_forge k1 k2 hs P).2⟩⟩

/-- **Theorem 2 for HCTR++**, polynomial hashes over `GF(2^(2n))`, a rest of at least two full
hash blocks. -/
theorem thm2_hctrpp {F : Type*} [Field F] [CharP F 2] [Nontrivial K] (ι : F ≃+ K × K) {l : ℕ}
    (hl : 2 ≤ l) (w1 w2 : F) (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) (k : HCTRppKey K l)
    (h1 : k.Λ1 = polyHash ι l w1) (h2 : k.Λ2 = polyHash ι l w2) :
    (∃ s ∈ SP k, s ≠ 0) ∧ ∀ s ∈ SP k, s ≠ 0 → ∀ P : K × (Fin l → K × K),
      P + s ≠ P ∧ encPP k P = encPP k (P + s) + s ∧ decPP k P = decPP k (P + s) + s :=
  ⟨SP_nontrivial ι hl w1 w2 hw1 hw2 k h1 h2, fun s hs hne P =>
    ⟨fun h => hne (by simpa using h), (hctrpp_forge k hs P).1, (hctrpp_forge k hs P).2⟩⟩

end Thm2

/-! ## Non-vacuity -/
section Content
open SimonHCTR.Simon

/-- The field with `2^128` elements. -/
abbrev F128 := GaloisField 2 128

noncomputable instance : Fintype F128 := Fintype.ofFinite _
noncomputable instance : DecidableEq F128 := Classical.decEq _

theorem card_F128 : Fintype.card F128 = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 128 (by norm_num)

theorem card_pair_F128 (l : ℕ) :
    Fintype.card (F128 × (Fin l → F128)) = 2 ^ (128 * (l + 1)) := by
  rw [Fintype.card_prod, Fintype.card_fun, card_F128, Fintype.card_fin, ← pow_mul, ← pow_add]
  congr 1; ring

theorem pair_bitEquiv_F128 (l D : ℕ) (hD : D = 128 * (l + 1)) :
    Nonempty ((F128 × (Fin l → F128)) ≃+ Vec D) :=
  exists_bitEquiv (fun x => by ext <;> simp [CharTwo.add_self_eq_zero]) (by
    rw [card_pair_F128, hD])

/-- A permutation of `F128` with `Δ < 2n` exists (the bad ones are a fraction below `2^-460`). -/
theorem exists_good_perm : ∃ π : Equiv.Perm F128, HctrC.deltaMax π < 2 * 128 := by
  have h := (thm1_hctr2 (K := F128) card_F128).1
  by_contra hcon
  push_neg at hcon
  have : (Finset.univ.filter fun π : Equiv.Perm F128 => 2 * 128 ≤ HctrC.deltaMax π) = Finset.univ := by
    ext π; simp [hcon π]
  rw [this, Finset.card_univ] at h
  have hP : 0 < Fintype.card (Equiv.Perm F128) := Fintype.card_pos
  have h2 : Fintype.card (Equiv.Perm F128) * 1 ≤ Fintype.card (Equiv.Perm F128) * 2 ^ 460 :=
    Nat.mul_le_mul_left _ Nat.one_le_two_pow
  omega

/-- Non-vacuity of `thm1_hctr2`: over `GF(2^128)` all hypotheses hold together for some
permutation and key, and bit identifications exist. -/
theorem thm1_hctr2_content :
    ∃ (π : Equiv.Perm F128) (w : F128) (k : HCTR2Key F128 1), (⇑π = k.E) ∧ k.lam = lamPoly 1 w ∧
      Function.Injective (fun S => k.X S 0) ∧ HctrC.deltaMax π < 2 * 128 ∧
      Nonempty ((F128 × (Fin 1 → F128)) ≃+ Vec 256) ∧ (∃ s ∈ S2 k, s.2 0 ≠ 0) := by
  obtain ⟨π, hπ⟩ := exists_good_perm
  let k : HCTR2Key F128 1 :=
    { E := π, Einv := π.symm, L := 0, X := fun S _ => π (S + 1), c := 0, lam := lamPoly 1 1 }
  refine ⟨π, 1, k, rfl, rfl, ?_, hπ, pair_bitEquiv_F128 1 256 (by norm_num), S2_exists_ne k⟩
  intro a b h
  have h' : π (a + 1) = π (b + 1) := h
  simpa using π.injective h'


theorem surj_of_ne {K : Type*} [Field K] [CharP K 2] {w1 w2 : K} (hw : w1 ≠ w2) :
    Function.Surjective (lamPoly 2 w1 + lamPoly 2 w2) := by
  intro z
  obtain ⟨x, hx⟩ := quotMap_surjective hw (0, z)
  have := congrArg Prod.snd hx
  exact ⟨x.2, by simpa [quotMap] using this⟩

theorem hW_false : ((Finset.univ.filter (fun p : Equiv.Perm F128 × Equiv.Perm F128 =>
      (fun _ _ : Equiv.Perm F128 => False) p.1 p.2)).card * 2 ^ 256 ≤
      (2 ^ 128 + 1) * Fintype.card (Equiv.Perm F128 × Equiv.Perm F128)) := by
  simp

/-- Non-vacuity of `thm1_chctr` (with `W` the empty event): all hypotheses hold together. -/
theorem thm1_chctr_content :
    ∃ (π1 π2 : Equiv.Perm F128) (w1 w2 : F128) (k1 k2 : HCTR2Key F128 2),
      (⇑π1 = k1.E) ∧ (⇑π2 = k2.E) ∧ k1.lam = lamPoly 2 w1 ∧ k2.lam = lamPoly 2 w2 ∧
      (π1, π2) ∉ HctrC.badC (fun _ _ : Equiv.Perm F128 => False) ∧
      (∀ S, k1.X S 0 = k1.E (S + 1)) ∧ (∀ S, k2.X S 0 = k2.E (S + 1)) ∧
      Function.Surjective (k1.lam + k2.lam) ∧ w1 ≠ w2 ∧
      Nonempty ((F128 × (Fin 2 → F128)) ≃+ Vec 384) ∧ (∃ s ∈ SC k1 k2, s.2 0 ≠ 0) := by
  have h := (thm1_chctr (K := F128) card_F128 (fun _ _ => False) hW_false).1
  have hex : ∃ p : Equiv.Perm F128 × Equiv.Perm F128,
      p ∉ HctrC.badC (fun _ _ : Equiv.Perm F128 => False) := by
    by_contra hcon
    push_neg at hcon
    have : HctrC.badC (fun _ _ : Equiv.Perm F128 => False) = Finset.univ :=
      Finset.eq_univ_of_forall hcon
    rw [this, Finset.card_univ] at h
    have hP : 0 < Fintype.card (Equiv.Perm F128 × Equiv.Perm F128) := Fintype.card_pos
    have h2 : Fintype.card (Equiv.Perm F128 × Equiv.Perm F128) * 1 ≤
        Fintype.card (Equiv.Perm F128 × Equiv.Perm F128) * 2 ^ 127 :=
      Nat.mul_le_mul_left _ Nat.one_le_two_pow
    omega
  obtain ⟨⟨π1, π2⟩, hp⟩ := hex
  have hw : (0 : F128) ≠ 1 := zero_ne_one
  let k1 : HCTR2Key F128 2 :=
    { E := π1, Einv := π1.symm, L := 0, X := fun S _ => π1 (S + 1), c := 0, lam := lamPoly 2 0 }
  let k2 : HCTR2Key F128 2 :=
    { E := π2, Einv := π2.symm, L := 0, X := fun S _ => π2 (S + 1), c := 0, lam := lamPoly 2 1 }
  exact ⟨π1, π2, 0, 1, k1, k2, rfl, rfl, rfl, rfl, hp, fun _ => rfl, fun _ => rfl,
    surj_of_ne hw, hw, pair_bitEquiv_F128 2 384 (by norm_num), SC_exists_ne 0 1 hw k1 k2 rfl rfl⟩

/-- Non-vacuity of `thm1_hctrpp` for its structural and probabilistic hypotheses other than the
collision bound `PPCollisionBound` (a one-point key space, `k = 64`). -/
theorem thm1_hctrpp_content :
    ∃ (k : HCTRppKey F128 1),
      Function.Surjective (phiPP k) ∧ k.swap = k ∧ (∃ s ∈ S1 k, s.2 0 ≠ 0) ∧
      HctrD3.ExpGammaLt4 (Ω := Unit) (fun _ => 0) ∧ HctrD3.DstarTail (Ω := Unit) (2 * 64) (fun _ => 0) ∧
      Nonempty ((F128 × (Fin 1 → F128 × F128)) ≃+ Vec 384) := by
  let Λ : (Fin 1 → F128 × F128) →+ F128 × F128 := Pi.evalAddMonoidHom (fun _ => F128 × F128) 0
  let k : HCTRppKey F128 1 := ⟨0, 0, Λ, Λ, fun _ p => p, fun _ q => q, fun _ => 0⟩
  have hs : Function.Surjective (phiPP k) := by
    intro y
    exact ⟨fun _ => (0, y), rfl⟩
  have hbit : Nonempty ((F128 × (Fin 1 → F128 × F128)) ≃+ Vec 384) :=
    exists_bitEquiv (fun x => by ext <;> simp [CharTwo.add_self_eq_zero]) (by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, card_F128, Fintype.card_fin,
        pow_one, ← pow_add, ← pow_add])
  refine ⟨k, hs, rfl, S1_exists_ne k (by rw [card_F128]; norm_num) hs, ?_, ?_, hbit⟩
  · simp [HctrD3.ExpGammaLt4]
  · simp [HctrD3.DstarTail]


theorem ne_of_forge {G : Type*} [AddCommGroup G] {a b s : G} (h : a = b + s) (hs : s ≠ 0) :
    b ≠ a := by
  intro hb
  rw [hb] at h
  exact hs (by simpa using h)

/-- Non-vacuity of Theorem 2 (toy instances over `GF(2)`): `S` has a nonzero element, and the
forgery identity is not the trivial identity, since `Enc (P + s) ≠ Enc P`. -/
theorem thm2_content :
    (∃ k : HCTR2Key (ZMod 2) 1, ∃ s ∈ S2 k, s ≠ 0 ∧ ∀ P, encP k (P + s) ≠ encP k P) ∧
    (∃ k1 k2 : HCTR2Key (ZMod 2) 2, ∃ s ∈ SC k1 k2, s ≠ 0 ∧
      ∀ P, chctrEncP k1 k2 (P + s) ≠ chctrEncP k1 k2 P) ∧
    (∃ k : HCTRppKey (ZMod 2) 1, ∃ s ∈ SP k, s ≠ 0 ∧ ∀ P, encPP k (P + s) ≠ encPP k P) := by
  refine ⟨?_, ?_, ?_⟩
  · let k : HCTR2Key (ZMod 2) 1 := ⟨id, id, 0, fun _ _ => 0, 0, lamPoly 1 1⟩
    obtain ⟨h1, h2⟩ := thm2_hctr2 le_rfl k
    obtain ⟨s, hs, hne⟩ := h1
    exact ⟨k, s, hs, hne, fun P => ne_of_forge (h2 s hs hne P).2.1 hne⟩
  · let k1 : HCTR2Key (ZMod 2) 2 := ⟨id, id, 0, fun _ _ => 0, 0, lamPoly 2 0⟩
    let k2 : HCTR2Key (ZMod 2) 2 := ⟨id, id, 0, fun _ _ => 0, 0, lamPoly 2 1⟩
    obtain ⟨h1, h2⟩ := thm2_chctr le_rfl 0 1 k1 k2 rfl rfl
    obtain ⟨s, hs, hne⟩ := h1
    exact ⟨k1, k2, s, hs, hne, fun P => ne_of_forge (h2 s hs hne P).2.1 hne⟩
  · let Λ : (Fin 1 → ZMod 2 × ZMod 2) →+ ZMod 2 × ZMod 2 :=
      Pi.evalAddMonoidHom (fun _ => ZMod 2 × ZMod 2) 0
    let k : HCTRppKey (ZMod 2) 1 := ⟨0, 0, Λ, Λ, fun _ p => p, fun _ q => q, fun _ => 0⟩
    let δ : Fin 1 → ZMod 2 × ZMod 2 := fun _ => (1, 0)
    have hs : (((k.Λ1 δ).1, δ) : ZMod 2 × (Fin 1 → ZMod 2 × ZMod 2)) ∈ SP k :=
      ⟨δ, rfl, rfl, rfl⟩
    have hne : (((k.Λ1 δ).1, δ) : ZMod 2 × (Fin 1 → ZMod 2 × ZMod 2)) ≠ 0 := by
      intro h
      have := congrFun (congrArg Prod.snd h) 0
      simp [δ] at this
    exact ⟨k, _, hs, hne, fun P => ne_of_forge (hctrpp_forge k hs P).1 hne⟩

/-- Non-vacuity of the bridge `simon_assembly`: on one bit, `g = id`, `S = 0`, `ε = 0`. -/
theorem simon_assembly_content :
    ∃ (e : ZMod 2 ≃+ Vec 1) (S : AddSubgroup (ZMod 2)), Nat.card S = 2 ^ 0 ∧
      (∀ s ∈ S, ∀ x, (id : ZMod 2 → ZMod 2) (x + s) = id x) ∧
      (∀ t, t ∉ S → HctrC.collProb (id : ZMod 2 → ZMod 2) t ≤ 0) := by
  refine ⟨(AddEquiv.funUnique (Fin 1) (ZMod 2)).symm, ⊥, by simp, ?_, ?_⟩
  · intro s hs x
    rw [AddSubgroup.mem_bot] at hs
    simp [hs]
  · intro t ht
    rw [AddSubgroup.mem_bot] at ht
    unfold HctrC.collProb
    have : (Finset.univ.filter fun x : ZMod 2 => id (x + t) = id x) = ∅ := by
      ext x; simp [ht]
    rw [this]; simp

end Content
end HctrE

open HctrE in
#print axioms thm2_hctr2
open HctrE in
#print axioms thm2_chctr
open HctrE in
#print axioms thm2_hctrpp
open HctrE in
#print axioms thm2_content
open HctrE in
#print axioms thm1_hctr2
open HctrE in
#print axioms hctr2_failure_le
open HctrE in
#print axioms thm1_twkd
open HctrE in
#print axioms thm1_chctr
open HctrE in
#print axioms chctr_failure_le
open HctrE in
#print axioms thm1_hctrpp
open HctrE in
#print axioms recover_S1
open HctrE in
#print axioms simon_assembly
open HctrE in
#print axioms thm1_hctr2_content
open HctrE in
#print axioms thm1_chctr_content
open HctrE in
#print axioms thm1_hctrpp_content
open HctrE in
#print axioms simon_assembly_content
