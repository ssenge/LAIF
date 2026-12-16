import Mathlib
import HctrE

/-!
# Lemma 2 (CHCTR): the shift subgroup

For the cascade of two block-cipher layers with additive hashes `lam₁`, `lam₂`, the subgroup
`S_C = {(lam₁ δ, δ) : lam₁ δ = lam₂ δ}` is a period of `Enc + id` and of `Dec + id`.
For two blocks and polynomial hashes with keys `w₁ ≠ w₂` in a field of characteristic two,
`S_C = {(d w₁ w₂, d, d (w₁ + w₂)) : d ∈ K}`, a group in bijection with `K`, hence of
dimension `n` over `GF(2)` when `|K| = 2^n`.
-/

namespace U07L2

open SimonHCTR HctrE

variable {K : Type*} [Field K] [CharP K 2]

/-- The parametrisation `d ↦ (d w₁ w₂, d, d (w₁ + w₂))` of the subgroup for two blocks. -/
def scParam (w1 w2 : K) : K →+ K × (Fin 2 → K) where
  toFun d := (d * (w1 * w2), ![d, d * (w1 + w2)])
  map_zero' := by
    refine Prod.ext (by simp) (funext fun i => ?_)
    fin_cases i <;> simp
  map_add' a b := by
    refine Prod.ext (by simp; ring) (funext fun i => ?_)
    fin_cases i <;> simp; ring

theorem scParam_injective (w1 w2 : K) : Function.Injective (scParam w1 w2) := by
  intro a b h
  have := congrFun (congrArg Prod.snd h) 0
  simpa [scParam] using this

/-- Shift identity for both directions, in the form `Enc (x + s) = Enc x + s`. -/
theorem lemma2_shift {l : ℕ} (k1 k2 : HCTR2Key K l) {s : K × (Fin l → K)}
    (hs : s ∈ SC k1 k2) (x : K × (Fin l → K)) :
    chctrEncP k1 k2 (x + s) = chctrEncP k1 k2 x + s ∧
      chctrDecP k1 k2 (x + s) = chctrDecP k1 k2 x + s := by
  obtain ⟨he, hd⟩ := chctr_forge k1 k2 hs x
  have hss : s + s = 0 := by
    ext <;> simp [CharTwo.add_self_eq_zero]
  constructor
  · rw [he, add_assoc, hss, add_zero]
  · rw [hd, add_assoc, hss, add_zero]

/-- Explicit description of `S_C` for two blocks and `w₁ ≠ w₂`. -/
theorem lemma2_SC_explicit {w1 w2 : K} (hw : w1 ≠ w2) (k1 k2 : HCTR2Key K 2)
    (h1 : k1.lam = lamPoly 2 w1) (h2 : k2.lam = lamPoly 2 w2) (s : K × (Fin 2 → K)) :
    s ∈ SC k1 k2 ↔ ∃ d : K, s = (d * (w1 * w2), ![d, d * (w1 + w2)]) := by
  rw [mem_SC]
  constructor
  · rintro ⟨δ, h, rfl⟩
    rw [h1, h2] at h
    have e := (lamPoly_two_eq_iff hw δ).1 h
    refine ⟨δ 0, ?_⟩
    ext i
    · simp only [h1]
      rw [lamPoly_two_of δ e]; ring
    · fin_cases i
      · simp
      · simp [e]
  · rintro ⟨d, rfl⟩
    set δ : Fin 2 → K := ![d, d * (w1 + w2)] with hδ
    have e : δ 1 = δ 0 * (w1 + w2) := by simp [hδ]
    refine ⟨δ, ?_, ?_⟩
    · rw [h1, h2]; exact (lamPoly_two_eq_iff hw δ).2 e
    · ext
      · simp only [h1]
        rw [lamPoly_two_of δ e]; simp [hδ]; ring
      · rfl

/-- `S_C` is the image of the parametrisation, as subgroups. -/
theorem lemma2_SC_eq_range {w1 w2 : K} (hw : w1 ≠ w2) (k1 k2 : HCTR2Key K 2)
    (h1 : k1.lam = lamPoly 2 w1) (h2 : k2.lam = lamPoly 2 w2) :
    SC k1 k2 = (scParam w1 w2).range := by
  ext s
  rw [lemma2_SC_explicit hw k1 k2 h1 h2, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨d, rfl⟩; exact ⟨d, rfl⟩
  · rintro ⟨d, rfl⟩; exact ⟨d, rfl⟩

/-- Dimension: `S_C` has as many elements as `K`. -/
theorem lemma2_card {w1 w2 : K} (hw : w1 ≠ w2) (k1 k2 : HCTR2Key K 2)
    (h1 : k1.lam = lamPoly 2 w1) (h2 : k2.lam = lamPoly 2 w2) :
    Nat.card (SC k1 k2) = Nat.card K := by
  rw [lemma2_SC_eq_range hw k1 k2 h1 h2]
  exact (Nat.card_congr (AddMonoidHom.ofInjective (scParam_injective w1 w2)).toEquiv).symm

/-- **Lemma 2 (CHCTR).** (i) For every `l` and every `s ∈ S_C`, `Enc (x + s) = Enc x + s` and
`Dec (x + s) = Dec x + s`. (ii) For `l = 2`, `w₁ ≠ w₂` (hash keys of the two layers),
`S_C = {(d w₁ w₂, d, d (w₁ + w₂)) : d ∈ K}`. (iii) The map `d ↦ (d w₁ w₂, d, d (w₁ + w₂))` is an
injective group homomorphism onto `S_C`, so `|S_C| = |K| = 2^n` when `|K| = 2^n`. -/
theorem lemma2 :
    (∀ (l : ℕ) (k1 k2 : HCTR2Key K l) (s : K × (Fin l → K)), s ∈ SC k1 k2 →
      ∀ x, chctrEncP k1 k2 (x + s) = chctrEncP k1 k2 x + s ∧
        chctrDecP k1 k2 (x + s) = chctrDecP k1 k2 x + s) ∧
    (∀ (w1 w2 : K), w1 ≠ w2 → ∀ (k1 k2 : HCTR2Key K 2),
      k1.lam = lamPoly 2 w1 → k2.lam = lamPoly 2 w2 →
      (∀ s, s ∈ SC k1 k2 ↔ ∃ d : K, s = (d * (w1 * w2), ![d, d * (w1 + w2)])) ∧
      SC k1 k2 = (scParam w1 w2).range ∧ Function.Injective (scParam w1 w2) ∧
      Nat.card (SC k1 k2) = Nat.card K) :=
  ⟨fun _ k1 k2 _ hs x => lemma2_shift k1 k2 hs x,
   fun w1 w2 hw k1 k2 h1 h2 =>
    ⟨lemma2_SC_explicit hw k1 k2 h1 h2, lemma2_SC_eq_range hw k1 k2 h1 h2,
      scParam_injective w1 w2, lemma2_card hw k1 k2 h1 h2⟩⟩

/-- Dimension statement: with `|K| = 2^n`, `|S_C| = 2^n`. -/
theorem lemma2_dim {n : ℕ} (hK : Nat.card K = 2 ^ n) {w1 w2 : K} (hw : w1 ≠ w2)
    (k1 k2 : HCTR2Key K 2) (h1 : k1.lam = lamPoly 2 w1) (h2 : k2.lam = lamPoly 2 w2) :
    Nat.card (SC k1 k2) = 2 ^ n := by
  rw [lemma2_card hw k1 k2 h1 h2, hK]

/-! ### Non-vacuity -/

/-- Key for the toy instance over `ZMod 2`: identity permutation, hash `lamPoly 2 w`. -/
def toyKey (w : ZMod 2) : HCTR2Key (ZMod 2) 2 :=
  { E := id, Einv := id, L := 0, X := fun S _ => S + 1, c := 0, lam := lamPoly 2 w }

/-- The hypotheses hold: `w₁ = 0 ≠ 1 = w₂` over `ZMod 2`, and the group has `2 = |K|` elements. -/
example : Nat.card (SC (toyKey 0) (toyKey 1)) = 2 := by
  have := lemma2_card (K := ZMod 2) (w1 := 0) (w2 := 1) (by decide) (toyKey 0) (toyKey 1) rfl rfl
  simpa using this

/-- Without `w₁ ≠ w₂` the explicit description fails: for `w₁ = w₂ = 0` over `ZMod 2` the
element `(0, 0, 1)` lies in `S_C`, but no `d` gives it. -/
example : ∃ s ∈ SC (toyKey 0) (toyKey 0), ¬ ∃ d : ZMod 2, s = (d * (0 * 0), ![d, d * (0 + 0)]) := by
  refine ⟨(0, ![0, 1]), ?_, ?_⟩
  · rw [mem_SC]
    refine ⟨![0, 1], rfl, ?_⟩
    ext i
    · simp [toyKey, lamPoly_two]
    · rfl
  · rintro ⟨d, h⟩
    have := congrFun (congrArg Prod.snd h) 1
    simp at this

end U07L2
