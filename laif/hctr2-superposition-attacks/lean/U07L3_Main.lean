import Mathlib
import U07L3_Scheme

/-!
# HCTR++ Lemma 3 (two hash blocks, and one hash block)

Setting: `K` is the ring of `n`-bit halves (`GF(2^n)`), `F` a field of characteristic two
(`GF(2^{2n})`), `ι : F ≃+ K × K` the cut into leading and trailing halves. The hash keys are
`w₁, w₂ ∈ F`. The scheme is the abstract HCTR++ map `SimonHCTR.HCTRppKey` whose hash linear
parts are `δ ↦ δ₁ w² + δ₂ w` (two blocks) resp. `δ ↦ δ w` (one block). Nothing beyond the
equations of the scheme and the additivity of the cut is used; no hypothesis about other
results is needed.

* `lemma3_two_blocks`: the shift identities for encryption and decryption on the hidden
  subgroup `S_P` (all keys), its explicit description for `w₁ ≠ w₂`, and for
  `w₁ ≠ w₂`, `w₁ w₂ ≠ 0` an additive bijection `K ≃+ S_P` (dimension `n`).
* `lemma3_degenerate`: the three degenerate key cases, with dimensions `2n`, `3n`, `4n`.
* `lemma3_one_block`: the one-block statement, dimension `n` iff the relevant key is nonzero.
-/

set_option linter.unusedSectionVars false

namespace U07L3

open SimonHCTR

section Main

variable {K F : Type*} [CommRing K] [CharP K 2] [Field F] [CharP F 2] (ι : F ≃+ K × K)

/-- **Lemma 3 (a)**, rest of two hash blocks, with the corrected hypotheses. -/
theorem lemma3_two_blocks (w1 w2 : F) (c1 c2 : K × K) (Fm Gm : K → K → K)
    (KS : K → Fin 2 → K × K) :
    -- (A1) shift identities for encryption and decryption, no condition on the keys
    (∀ (a : K) (d1 d2 : F), (a, d1, d2) ∈ SP ι w1 w2 → ∀ (b1 : K) (R : Fin 2 → K × K),
      (key2 ι w1 w2 c1 c2 Fm Gm KS).enc (b1 + a) (R + rest2 ι d1 d2) =
        (key2 ι w1 w2 c1 c2 Fm Gm KS).enc b1 R + (a, rest2 ι d1 d2) ∧
      (key2 ι w1 w2 c1 c2 Fm Gm KS).dec (b1 + a) (R + rest2 ι d1 d2) =
        (key2 ι w1 w2 c1 c2 Fm Gm KS).dec b1 R + (a, rest2 ι d1 d2)) ∧
    -- (A5) decryption inverts encryption, and the subgroup is symmetric in the keys
    ((∀ r p, Gm r (Fm r p) = p) → (∀ r q, Fm r (Gm r q) = q) → ∀ (b1 : K) (R : Fin 2 → K × K),
      (key2 ι w1 w2 c1 c2 Fm Gm KS).dec ((key2 ι w1 w2 c1 c2 Fm Gm KS).enc b1 R).1
        ((key2 ι w1 w2 c1 c2 Fm Gm KS).enc b1 R).2 = (b1, R)) ∧
    SP ι w1 w2 = SP ι w2 w1 ∧
    -- (A2) description when `w₁ ≠ w₂`
    (w1 ≠ w2 → ∀ (a : K) (d1 d2 : F), (a, d1, d2) ∈ SP ι w1 w2 ↔
      d2 = d1 * (w1 + w2) ∧ ι (d1 * (w1 * w2)) = (a, 0)) ∧
    -- (A3) dimension `n` when `w₁ ≠ w₂` and `w₁ w₂ ≠ 0`
    (∀ (hw : w1 ≠ w2) (hp : w1 * w2 ≠ 0),
      (∃ φ : K ≃+ SP ι w1 w2, (∀ a, ((φ a : SP ι w1 w2) : K × F × F).1 = a) ∧
        ∀ a, a ≠ 0 → φ a ≠ 0) ∧ Nat.card (SP ι w1 w2) = Nat.card K) :=
  ⟨fun a d1 d2 hs b1 R =>
      ⟨enc_shift_SP ι w1 w2 c1 c2 Fm Gm KS hs b1 R, dec_shift_SP ι w1 w2 c1 c2 Fm Gm KS hs b1 R⟩,
    fun hGF hFG b1 R => dec_enc_key2 ι w1 w2 c1 c2 Fm Gm KS hGF hFG b1 R,
    SP_symm ι w1 w2,
    fun hw a d1 d2 => mem_SP_iff ι hw a d1 d2,
    fun hw hp =>
      ⟨⟨spEquiv ι hw hp, spEquiv_apply_fst ι hw hp, fun a ha => spEquiv_ne_zero ι hw hp ha⟩,
        card_SP_generic ι hw hp⟩⟩

/-- **Lemma 3 (a)**, degenerate keys: the hypotheses of `lemma3_two_blocks` are needed. -/
theorem lemma3_degenerate [Nontrivial K] :
    (∀ w1 w2 : F, w1 ≠ w2 → w1 * w2 = 0 → Nat.card (SP ι w1 w2) = Nat.card K ^ 2) ∧
    (∀ w : F, w ≠ 0 → Nat.card (SP ι w w) = Nat.card K ^ 3 ∧
      ∃ s ∈ SP ι w w, s.2.2 ≠ s.2.1 * (w + w)) ∧
    Nat.card (SP ι (0 : F) 0) = Nat.card K ^ 4 :=
  ⟨fun _ _ hw hp => card_SP_one_zero ι hw hp,
    fun w hw => ⟨card_SP_equal ι hw, description_fails_equal ι hw⟩,
    card_SP_zero ι⟩

/-- **Lemma 3 (b)**, rest of one hash block. -/
theorem lemma3_one_block (w1 w2 : F) (c1 c2 : K × K) (Fm Gm : K → K → K)
    (KS : K → Fin 1 → K × K) :
    (∀ (a : K) (d : F), (a, d) ∈ S1 ι w1 → ∀ (b1 : K) (R : Fin 1 → K × K),
      ((key1 ι w1 w2 c1 c2 Fm Gm KS).enc (b1 + a) (R + ![ι d])).2 =
        ((key1 ι w1 w2 c1 c2 Fm Gm KS).enc b1 R).2 + ![ι d]) ∧
    (∀ (a : K) (d : F), (a, d) ∈ S1 ι w2 → ∀ (b1 : K) (R : Fin 1 → K × K),
      ((key1 ι w1 w2 c1 c2 Fm Gm KS).dec (b1 + a) (R + ![ι d])).2 =
        ((key1 ι w1 w2 c1 c2 Fm Gm KS).dec b1 R).2 + ![ι d]) ∧
    (∀ w : F, w ≠ 0 → ∃ φ : K ≃+ S1 ι w, ∀ a, ((φ a : S1 ι w) : K × F).1 = a) ∧
    (∀ w : F, w ≠ 0 → Nat.card (S1 ι w) = Nat.card K) ∧
    Nat.card (S1 ι (0 : F)) = Nat.card K ^ 2 :=
  ⟨fun a d hs b1 R => enc_rest_shift_S1 ι w1 w2 c1 c2 Fm Gm KS hs b1 R,
    fun a d hs b1 R => dec_rest_shift_S1 ι w1 w2 c1 c2 Fm Gm KS hs b1 R,
    fun w hw => ⟨s1Equiv ι hw, fun a => rfl⟩,
    fun w hw => card_S1 ι hw,
    card_S1_zero ι⟩

end Main

/-! ### Keys of HCTR++ derived from an injective master permutation -/

section Keys

variable {K F : Type*} [AddCommGroup K] [Field F] [CharP F 2] (ι : F ≃+ K × K)

/-- For HCTR++ hash keys `h₁ = E(c₁) ‖ E(c₂)`, `h₂ = E(c₃) ‖ E(c₄)` with distinct constants
and `E` injective, the hypotheses of `lemma3_two_blocks` (A3) hold. -/
theorem lemma3_keys_good (E : K → K) (hE : Function.Injective E) {c1 c2 c3 c4 : K}
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h34 : c3 ≠ c4) {u : F} (hu : u ≠ 0) :
    ∃ (hw : ι.symm (E c1, E c2) * u ≠ ι.symm (E c3, E c4) * u)
      (hp : ι.symm (E c1, E c2) * u * (ι.symm (E c3, E c4) * u) ≠ 0),
      Nat.card (SP ι (ι.symm (E c1, E c2) * u) (ι.symm (E c3, E c4) * u)) = Nat.card K := by
  obtain ⟨hw, -, -, hp⟩ := hctrpp_keys_good ι E hE h12 h13 h34 hu
  exact ⟨hw, hp, card_SP_generic ι hw hp⟩

end Keys

/-! ### Non-vacuity -/

section NonVacuity

/-- The cut of `GF(4)` into two bits. -/
noncomputable def gfIota : GaloisField 2 2 ≃+ ZMod 2 × ZMod 2 :=
  (LinearEquiv.ofFinrankEq (GaloisField 2 2) (ZMod 2 × ZMod 2)
    (by rw [GaloisField.finrank 2 (by norm_num)]; simp)).toAddEquiv

theorem exists_two_keys : ∃ w1 w2 : GaloisField 2 2, w1 ≠ w2 ∧ w1 * w2 ≠ 0 := by
  classical
  haveI : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hc : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 (by norm_num)]; norm_num
  by_contra hcon
  push_neg at hcon
  have hsub : (Finset.univ : Finset (GaloisField 2 2)) ⊆ {0, 1} := by
    intro x _
    by_contra hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have := hcon x 1 (fun h => hx.2 h) 
    exact (mul_ne_zero hx.1 one_ne_zero) (by simpa using this)
  have := Finset.card_le_card hsub
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hc] at this
  have h2 := Finset.card_le_two (a := (0 : GaloisField 2 2)) (b := 1)
  omega

/-- A concrete instance: over `GF(4)` with `K = GF(2)`, two keys with `w₁ ≠ w₂`,
`w₁ w₂ ≠ 0`, where the hidden subgroup has exactly two elements (dimension `n = 1`) and a
nonzero element, and the shift identity holds for the trivial scheme. -/
theorem nonvac_generic :
    ∃ w1 w2 : GaloisField 2 2, w1 ≠ w2 ∧ w1 * w2 ≠ 0 ∧
      Nat.card (SP gfIota w1 w2) = 2 ∧ ∃ s ∈ SP gfIota w1 w2, s ≠ 0 := by
  obtain ⟨w1, w2, hw, hp⟩ := exists_two_keys
  refine ⟨w1, w2, hw, hp, ?_, ?_⟩
  · rw [card_SP_generic gfIota hw hp]; simp
  · refine ⟨((spEquiv gfIota hw hp 1 : SP gfIota w1 w2) : ZMod 2 × GaloisField 2 2 × GaloisField 2 2),
      (spEquiv gfIota hw hp 1).2, ?_⟩
    intro h
    have := congrArg Prod.fst h
    rw [spEquiv_apply_fst] at this
    exact one_ne_zero this

/-- Dropping the hypotheses changes the conclusion: with `w₁ = w₂ = 1` the subgroup has
`8` elements, not `2`. -/
theorem nonvac_drop_equal : Nat.card (SP gfIota (1 : GaloisField 2 2) 1) = 8 := by
  rw [card_SP_equal gfIota one_ne_zero]; simp

/-- With `w₁ = 1 ≠ w₂ = 0` the subgroup has `4` elements, not `2`. -/
theorem nonvac_drop_zero : Nat.card (SP gfIota (1 : GaloisField 2 2) 0) = 4 := by
  rw [card_SP_one_zero gfIota one_ne_zero (by simp)]; simp

/-- With `w₁ = w₂ = 0` the subgroup has `16` elements. -/
theorem nonvac_drop_both : Nat.card (SP gfIota (0 : GaloisField 2 2) 0) = 16 := by
  rw [card_SP_zero gfIota]; simp

/-- The trivial scheme (identity block function, zero keystream and constants) satisfies the
inverse hypotheses of `lemma3_two_blocks` (A5). -/
example : ∀ (r p : ZMod 2), (fun _ x : ZMod 2 => x) r ((fun _ x : ZMod 2 => x) r p) = p :=
  fun _ _ => rfl

end NonVacuity

end U07L3
