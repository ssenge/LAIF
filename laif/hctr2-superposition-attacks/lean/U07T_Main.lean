import U07T2_Partial
import U07W_Main

/-!
# Universal forgery at a fixed length

The rest for HCTR2 and HCTR2-TwKD at the attacked tweak consists of `l` full
blocks and `r` bits, with `1 ≤ r ≤ n`. Coordinates start at degree zero.
A short block has a one at position `r` followed by zeros. A full block
has no marker. The length and tweak contribute a fixed term to the hash.

For CHCTR and HCTR++ a nonzero shift has rest supported on the final two
blocks of widths `n` and `2 * n`, respectively. The identities hold for
every nonzero subgroup element, irrespective of its support.

Lean: cost model with named primitive costs. Given the shift, the primitives
are a classical encryption query `Cenc`, a classical decryption query `Cdec`
and a message XOR `Cxor`. The two expressions cost `Cenc + 2 * Cxor` and
`Cdec + 2 * Cxor`, respectively.
-/

namespace U07T

open SimonHCTR HctrE U07T2

/-- A nonzero shift exists, and each nonzero shift gives both identities
at a distinct input. -/
def Forgery {G : Type*} [AddCommGroup G] (S : AddSubgroup G) (enc dec : G → G) : Prop :=
  (∃ s ∈ S, s ≠ 0) ∧ ∀ s ∈ S, s ≠ 0 → ∀ P : G,
    P + s ≠ P ∧ enc P = enc (P + s) + s ∧ dec P = dec (P + s) + s

section Tail

variable {K : Type*} [Field K] [CharP K 2] {n l r : ℕ}

/-- The low `r` coefficients are the data bits. All higher coefficients vanish. -/
def zeroPad (bits : K ≃+ U07T2.Part n) (r : ℕ) : U07T2.Part r →+ K where
  toFun x := bits.symm (fun i => if h : i.val < r then x ⟨i.val, h⟩ else 0)
  map_zero' := by
    rw [← map_zero bits.symm]
    apply congrArg bits.symm
    funext i
    simp
  map_add' x y := by
    rw [← map_add]
    apply congrArg bits.symm
    funext i
    simp only [Pi.add_apply]
    by_cases h : i.val < r <;> simp [h]

/-- The marker is zero for a full block. -/
def marker (bits : K ≃+ U07T2.Part n) (r : ℕ) : K :=
  bits.symm (fun i => if i.val = r then 1 else 0)

/-- The prefix contribution `c` and the marker are independent of the data. -/
def paddedKey (bits : K ≃+ U07T2.Part n) (w : K) (k : PKey K (Rest K l r)) :
    PKey K (Rest K l r) :=
  { k with c := k.c + marker bits r * w, lam := lamPart l r w (zeroPad bits r) }

/-- The affine hash agrees with polynomial evaluation on the encoded final block. -/
theorem padded_hash (bits : K ≃+ U07T2.Part n) (w : K) (k : PKey K (Rest K l r))
    (N : Rest K l r) :
    (paddedKey bits w k).H N =
      k.c + lamPoly (l + 1) w (Fin.snoc N.1 (zeroPad bits r N.2 + marker bits r)) := by
  let z := zeroPad bits r N.2 + marker bits r
  have he := lamPart_eq l n w bits.symm.toAddMonoidHom (N.1, bits z)
  change lamPoly l w N.1 * w + bits.symm (bits z) * w =
    lamPoly (l + 1) w (Fin.snoc N.1 (bits.symm (bits z))) at he
  rw [bits.symm_apply_apply] at he
  change k.c + marker bits r * w + (lamPoly l w N.1 * w + zeroPad bits r N.2 * w) =
    k.c + lamPoly (l + 1) w (Fin.snoc N.1 z)
  rw [← he]
  unfold z
  ring

/-- The two maps on a message whose final block has `r` bits. -/
def TailForgery (k : PKey K (Rest K l r)) : Prop :=
  Forgery k.S (fun P => k.enc P.1 P.2) (fun P => k.dec P.1 P.2)

end Tail

section Pairs

variable {K F : Type*} [Field K] [CharP K 2] [Field F] [CharP F 2]

/-- A subgroup element with a nonzero shift confined in the rest to the last pair. -/
def LastPair {B : Type*} [AddCommGroup B] (m : ℕ) (cut : F ≃+ B)
    (S : AddSubgroup (K × (Fin (m + 2) → B))) : Prop :=
  ∃ s ∈ S, s ≠ 0 ∧ ∃ d e : F, s.2 = fun i => cut (lastTwo m d e i)

/-- The cascade has a witness supported on its last two rest blocks. -/
theorem cascade_pair (m : ℕ) (w1 w2 : K) (k1 k2 : HCTR2Key K (m + 2))
    (h1 : k1.lam = lamPoly (m + 2) w1) (h2 : k2.lam = lamPoly (m + 2) w2) :
    LastPair m (AddEquiv.refl K) (SC k1 k2) := by
  let δ := lastTwo m (1 : K) (w1 + w2)
  refine ⟨(k1.lam δ, δ), (mem_SC k1 k2).2 ⟨δ, ?_, rfl⟩, ?_, 1, w1 + w2, rfl⟩
  · rw [h1, h2]
    simpa only [one_mul] using (lamPoly_lastTwo_eq m w1 w2 (1 : K)).1
  · intro h
    have hz := congrFun (congrArg Prod.snd h) ⟨m, by omega⟩
    simp [δ, lastTwo] at hz

/-- All four cardinalities in Lemma 3(a) exceed one for a positive width. -/
theorem pair_nonzero {n : ℕ} (hn : 0 < n) (hK : Nat.card K = 2 ^ n)
    (ι : F ≃+ K × K) (w1 w2 : F) :
    ∃ s ∈ U07L3.SP ι w1 w2, s ≠ 0 := by
  have hc : 1 < Nat.card (U07L3.SP ι w1 w2) := by
    by_cases hw : w1 = w2
    · subst w2
      have h := U07W.lemma3a_equal ι hK w1
      by_cases hz : w1 = 0
      · rw [h.2 hz]
        exact Nat.one_lt_pow (by omega) (by decide)
      · rw [(h.1 hz).1]
        exact Nat.one_lt_pow (by omega) (by decide)
    · have h := U07W.lemma3a ι hK hw
      by_cases hz : w1 * w2 = 0
      · rw [h.2.2 hz]
        exact Nat.one_lt_pow (by omega) (by decide)
      · rw [(h.2.1 hz).2]
        exact Nat.one_lt_pow hn.ne' (by decide)
  haveI : Finite (U07L3.SP ι w1 w2) := Nat.finite_of_card_ne_zero (by omega)
  haveI : Nontrivial (U07L3.SP ι w1 w2) := Finite.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨s, hs⟩ := exists_ne (0 : U07L3.SP ι w1 w2)
  exact ⟨s.val, s.property, fun h => hs (Subtype.ext h)⟩

/-- Prepending zero hash blocks preserves the two-block polynomial and the shift. -/
theorem pp_pair {n : ℕ} (hn : 0 < n) (hK : Nat.card K = 2 ^ n)
    (ι : F ≃+ K × K) (m : ℕ) (w1 w2 : F) (k : HCTRppKey K (m + 2))
    (h1 : k.Λ1 = polyHash ι (m + 2) w1) (h2 : k.Λ2 = polyHash ι (m + 2) w2) :
    LastPair m ι (SP k) := by
  obtain ⟨⟨a, d, e⟩, hs, hne⟩ := pair_nonzero hn hK ι w1 w2
  obtain ⟨he, ha⟩ := (U07L3.mem_SP ι).mp hs
  let δ := fun i => ι (lastTwo m d e i)
  have hp (w : F) : polyHash ι (m + 2) w δ = ι (U07L3.lamHom w (d, e)) := by
    change ι (lamPoly (m + 2) w (fun i => ι.symm (ι (lastTwo m d e i)))) = _
    have hi : (fun i => ι.symm (ι (lastTwo m d e i))) = lastTwo m d e := by
      funext i
      exact ι.symm_apply_apply _
    rw [hi, lamPoly_lastTwo, U07L3.lamHom_apply]
  have hL : k.Λ1 δ = (a, 0) := by rw [h1, hp, ha]
  refine ⟨(a, δ), (mem_SP k).2 ⟨δ, ?_, ?_, ?_⟩, ?_, d, e, rfl⟩
  · rw [h1, h2, hp, hp, he]
  · rw [hL]
  · rw [hL]
  · intro h
    have h0 : a = 0 := congrArg Prod.fst h
    have hz (i : Fin (m + 2)) : lastTwo m d e i = 0 := by
      apply ι.injective
      rw [map_zero]
      exact congrFun (congrArg Prod.snd h) i
    have hd := hz ⟨m, by omega⟩
    have he' := hz ⟨m + 1, by omega⟩
    simp [lastTwo] at hd he'
    apply hne
    simp [h0, hd, he', Prod.zero_eq_mk]

end Pairs

/-- Theorem 2 for full and short final blocks, the cascade, the double-width
hash, and HCTR2 under the key selected by the attacked tweak. -/
theorem universal_forgery {K F : Type*} [Field K] [CharP K 2] [Field F] [CharP F 2]
    {n : ℕ} (bits : K ≃+ U07T2.Part n) (ι : F ≃+ K × K) :
    (∀ (l : ℕ), 1 ≤ l → ∀ k : HCTR2Key K l, Forgery (S2 k) (encP k) (decP k)) ∧
    (∀ (l r : ℕ), 1 ≤ r → r ≤ n → ∀ (w : K) (k : PKey K (Rest K l r)),
      TailForgery (paddedKey bits w k) ∧
      ∀ N : Rest K l r, (paddedKey bits w k).H N =
        k.c + lamPoly (l + 1) w (Fin.snoc N.1 (zeroPad bits r N.2 + marker bits r))) ∧
    (∀ (m : ℕ) (w1 w2 : K) (k1 k2 : HCTR2Key K (m + 2)),
      k1.lam = lamPoly (m + 2) w1 → k2.lam = lamPoly (m + 2) w2 →
      LastPair m (AddEquiv.refl K) (SC k1 k2) ∧
      Forgery (SC k1 k2) (chctrEncP k1 k2) (chctrDecP k1 k2)) ∧
    (∀ (m : ℕ) (w1 w2 : F) (k : HCTRppKey K (m + 2)),
      k.Λ1 = polyHash ι (m + 2) w1 → k.Λ2 = polyHash ι (m + 2) w2 →
      LastPair m ι (SP k) ∧ Forgery (SP k) (encPP k) (decPP k)) ∧
    (∀ (T : Type) (t : T) (l r : ℕ), 1 ≤ r → r ≤ n →
      ∀ derived : T → PKey K (Rest K l r), TailForgery (derived t)) := by
  refine ⟨fun l hl k => thm2_hctr2 hl k, ?_, ?_, ?_, ?_⟩
  · intro l r hr _ w k
    exact ⟨thm2_partial (Or.inr hr) (paddedKey bits w k), padded_hash bits w k⟩
  · intro m w1 w2 k1 k2 h1 h2
    exact ⟨cascade_pair m w1 w2 k1 k2 h1 h2, thm2_chctr (by omega) w1 w2 k1 k2 h1 h2⟩
  · intro m w1 w2 k h1 h2
    have hK : Nat.card K = 2 ^ n := by
      rw [Nat.card_congr bits.toEquiv]
      simp [U07T2.Part, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    have hn : 0 < n := by
      haveI : Finite K := Finite.of_injective bits bits.injective
      have h : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
      rw [hK] at h
      by_contra! hz
      have : n = 0 := by omega
      simp [this] at h
    have hp := pp_pair hn hK ι m w1 w2 k h1 h2
    refine ⟨hp, ?_, fun t ht ht0 P =>
      ⟨fun h => ht0 (by simpa using h), hctrpp_forge k ht P⟩⟩
    obtain ⟨s, hs, hs0, _⟩ := hp
    exact ⟨s, hs, hs0⟩
  · intro T t l r hr _ derived
    exact thm2_partial (Or.inr hr) (derived t)

section Example

noncomputable section

/-- Two binary coordinates in the field of order four. -/
def bits2 : GaloisField 2 2 ≃+ U07T2.Part 2 :=
  (LinearEquiv.ofFinrankEq (R := ZMod 2) (GaloisField 2 2) (Fin 2 → ZMod 2)
    (by rw [GaloisField.finrank 2 (by decide : 2 ≠ 0), Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin])).toAddEquiv

/-- Two halves of a block in the field of order sixteen. -/
def halves4 : GaloisField 2 4 ≃+ GaloisField 2 2 × GaloisField 2 2 :=
  (LinearEquiv.ofFinrankEq (R := ZMod 2) (GaloisField 2 4) (GaloisField 2 2 × GaloisField 2 2)
    (by rw [Module.finrank_prod, GaloisField.finrank 2 (by decide : 4 ≠ 0),
      GaloisField.finrank 2 (by decide : 2 ≠ 0)])).toAddEquiv

local notation "B" => GaloisField 2 2
local notation "D" => GaloisField 2 4

/-- One full-block layer with an identity permutation. -/
def layer (w : B) : HCTR2Key B 2 :=
  ⟨id, id, 0, fun _ => 0, 0, lamPoly 2 w⟩

/-- Two full hash blocks with polynomial linear parts. -/
def doubleLayer (u v : D) : HCTRppKey B 2 :=
  ⟨0, 0, polyHash halves4 2 u, polyHash halves4 2 v, fun _ => id, fun _ => id, fun _ => 0⟩

/-- A one-bit rest and a permutation of the four possible leading blocks. -/
def shortKey (π : Equiv.Perm B) : PKey B (Rest B 0 1) :=
  ⟨π, π.symm, 0, fun _ => 0, 0, 0⟩

/-- At width two the one-bit rest, both full-block constructions and
the fixed tweak have nonzero shifts. A shift of the leading block alone
can violate the encryption identity. -/
theorem universal_forgery_nonvac :
    Nat.card B = 4 ∧ Nat.card D = 16 ∧
    Forgery (S2 (layer 1)) (encP (layer 1)) (decP (layer 1)) ∧
    LastPair 0 (AddEquiv.refl B) (SC (layer 0) (layer 1)) ∧
    Forgery (SC (layer 0) (layer 1)) (chctrEncP (layer 0) (layer 1))
      (chctrDecP (layer 0) (layer 1)) ∧
    (∃ u v : D, u ≠ v ∧ u * v ≠ 0 ∧ LastPair 0 halves4 (SP (doubleLayer u v)) ∧
      Forgery (SP (doubleLayer u v)) (encPP (doubleLayer u v)) (decPP (doubleLayer u v))) ∧
    (∃ π : Equiv.Perm B,
      let k := paddedKey bits2 1 (shortKey π)
      TailForgery k ∧ (∀ t : B, TailForgery (paddedKey bits2 t (shortKey π))) ∧
      ∃ s : B × Rest B 0 1, s ≠ 0 ∧ s ∉ k.S ∧ ∃ P : B × Rest B 0 1,
        k.enc P.1 P.2 ≠ k.enc (P + s).1 (P + s).2 + s) := by
  classical
  obtain ⟨hf, ht, hc, hp, hd⟩ := universal_forgery bits2 halves4
  have hC := hc 0 0 1 (layer 0) (layer 1) rfl rfl
  refine ⟨?_, ?_, hf 2 (by decide) (layer 1), hC.1, hC.2, ?_, ?_⟩
  · exact GaloisField.card 2 2 (by decide)
  · exact GaloisField.card 2 4 (by decide)
  · let u := halves4.symm (1, 0)
    let v := halves4.symm (0, 1)
    have hu : u ≠ 0 := by
      intro h
      have hh := congrArg halves4 h
      simp [u, Prod.zero_eq_mk] at hh
    have hv : v ≠ 0 := by
      intro h
      have hh := congrArg halves4 h
      simp [v, Prod.zero_eq_mk] at hh
    have huv : u ≠ v := by
      intro h
      have hh := congrArg halves4 h
      simp [u, v] at hh
    exact ⟨u, v, huv, mul_ne_zero hu hv, hp 0 u v (doubleLayer u v) rfl rfl⟩
  · obtain ⟨x, y, hxy, hprod⟩ := U07L3.exists_two_keys
    obtain ⟨b, hb, hb1⟩ : ∃ b : B, b ≠ 0 ∧ b ≠ 1 := by
      by_cases hx : x = 1
      · exact ⟨y, right_ne_zero_of_mul hprod, fun h => hxy (hx.trans h.symm)⟩
      · exact ⟨x, left_ne_zero_of_mul hprod, hx⟩
    let π : Equiv.Perm B := Equiv.swap 0 1
    let k := paddedKey bits2 1 (shortKey π)
    have hgood : TailForgery k := (ht 0 1 le_rfl (by decide) 1 (shortKey π)).1
    have hbad : k.enc k.c 0 ≠ k.enc (k.c + b) 0 + (b, 0) := by
      intro h
      have hfst := congrArg Prod.fst h
      have hh : k.H 0 = k.c := by simp [PKey.H]
      have hsum : k.c + b + k.c = b := by
        rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
      have hπ0 : π 0 = 1 := Equiv.swap_apply_left 0 1
      have hπb : π b = b := Equiv.swap_apply_of_ne_of_ne hb hb1
      change π (k.c + k.H 0) + k.H (0 + 0) =
        π (k.c + b + k.H 0) + k.H (0 + 0) + b at hfst
      rw [zero_add, hh, hsum, CharTwo.add_self_eq_zero, hπ0, hπb,
        add_right_comm b, CharTwo.add_self_eq_zero, zero_add] at hfst
      exact one_ne_zero (add_right_cancel (hfst.trans (zero_add k.c).symm))
    let s : B × Rest B 0 1 := (b, 0)
    let P : B × Rest B 0 1 := (k.c, 0)
    have hne : s ≠ 0 := fun h => hb (congrArg Prod.fst h)
    have hfail : k.enc P.1 P.2 ≠ k.enc (P + s).1 (P + s).2 + s := by
      simpa only [P, s, Prod.fst_add, Prod.snd_add, zero_add] using hbad
    refine ⟨π, hgood, fun t => hd B t 0 1 le_rfl (by decide)
      (fun a => paddedKey bits2 a (shortKey π)), s, hne, ?_, P, hfail⟩
    intro hs
    exact hfail ((hgood.2 s hs hne P).2.1)

end
end Example

end U07T
