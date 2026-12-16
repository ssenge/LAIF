import Mathlib
import HctrE

/-!
# T01 Lemma 2: the explicit hidden subgroup of the cascade for a rest of two blocks

Statement: for two hash points `w1 ≠ w2` of a field `F` of characteristic two, and two
HCTR2 instances whose hashes are `lamPoly 2 w1` and `lamPoly 2 w2`, the hidden subgroup
`S_C = {(λ₁ δ, δ) : λ₁ δ = λ₂ δ}` equals
`{(d w1 w2, d, d (w1 + w2)) : d ∈ F}` and has `2^n` elements when `|F| = 2^n`.

Proof: README, Section 2, Lemma 2 (second sentence and its proof).
Existing pieces: `HctrE.mem_SC`, `lamPoly_two_eq_iff`, `HctrE.card_SC`, `HctrE.surj_of_ne`.
-/

open SimonHCTR HctrE

namespace Units

variable {F : Type*} [Field F] [CharP F 2]

theorem lemma2_SC_explicit (w1 w2 : F) (hw : w1 ≠ w2) (k1 k2 : HCTR2Key F 2)
    (h1 : k1.lam = lamPoly 2 w1) (h2 : k2.lam = lamPoly 2 w2) (x : F × (Fin 2 → F)) :
    x ∈ SC k1 k2 ↔ ∃ d : F, x = (d * w1 * w2, ![d, d * (w1 + w2)]) := by
  rw [mem_SC, h1, h2]
  constructor
  · rintro ⟨δ, h, rfl⟩
    have h' := (lamPoly_two_eq_iff hw δ).1 h
    refine ⟨δ 0, ?_⟩
    have e : δ = ![δ 0, δ 0 * (w1 + w2)] := by
      ext i; fin_cases i <;> simp [h']
    rw [lamPoly_two_of δ h', ← e]
  · rintro ⟨d, rfl⟩
    have h' : (![d, d * (w1 + w2)] : Fin 2 → F) 1 = (![d, d * (w1 + w2)] : Fin 2 → F) 0 * (w1 + w2) := by
      simp
    exact ⟨_, (lamPoly_two_eq_iff hw _).2 h', by rw [lamPoly_two_of _ h']; simp⟩

theorem lemma2_SC_card [Fintype F] (n : ℕ) (hcard : Fintype.card F = 2 ^ n) (w1 w2 : F)
    (hw : w1 ≠ w2) (k1 k2 : HCTR2Key F 2)
    (h1 : k1.lam = lamPoly 2 w1) (h2 : k2.lam = lamPoly 2 w2) :
    Nat.card (SC k1 k2) = 2 ^ n := by
  have h := card_SC k1 k2 (by rw [h1, h2]; exact surj_of_ne hw)
  rw [hcard] at h
  have hpos : 0 < ((2 : ℕ) ^ n) ^ 2 := by positivity
  have : Nat.card (SC k1 k2) * ((2 : ℕ) ^ n) ^ 2 = 2 ^ n * ((2 : ℕ) ^ n) ^ 2 := by
    rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_right hpos this

/-- Non-vacuity: over `ZMod 2` with `w1 = 0`, `w2 = 1` the hypotheses hold and the subgroup has
`2` elements; with `w1 = w2` the subgroup has `4` elements, so the hypothesis `w1 ≠ w2` is needed. -/
theorem lemma2_SC_content :
    (∃ k1 k2 : HCTR2Key (ZMod 2) 2, k1.lam = lamPoly 2 0 ∧ k2.lam = lamPoly 2 1 ∧
      Nat.card (SC k1 k2) = 2 ^ 1) ∧
    (∃ k1 k2 : HCTR2Key (ZMod 2) 2, k1.lam = lamPoly 2 0 ∧ k2.lam = lamPoly 2 0 ∧
      Nat.card (SC k1 k2) ≠ 2 ^ 1) := by
  have hz : ∀ w : ZMod 2, ∃ k : HCTR2Key (ZMod 2) 2, k.lam = lamPoly 2 w :=
    fun w => ⟨⟨id, id, 0, fun _ => 0, 0, lamPoly 2 w⟩, rfl⟩
  obtain ⟨k0, h0⟩ := hz 0
  obtain ⟨k1, h1⟩ := hz 1
  refine ⟨⟨k0, k1, h0, h1, ?_⟩, ⟨k0, k0, h0, h0, ?_⟩⟩
  · exact lemma2_SC_card 1 (by simp) 0 1 (by decide) k0 k1 h0 h1
  · have e : SC k0 k0 ≃ (Fin 2 → ZMod 2) :=
      { toFun := fun x => x.1.2
        invFun := fun δ => ⟨(k0.lam δ, δ), (mem_SC k0 k0).2 ⟨δ, rfl, rfl⟩⟩
        left_inv := by
          rintro ⟨x, hx⟩
          obtain ⟨δ, -, rfl⟩ := (mem_SC k0 k0).1 hx
          rfl
        right_inv := fun δ => rfl }
    rw [Nat.card_congr e]
    simp

end Units
