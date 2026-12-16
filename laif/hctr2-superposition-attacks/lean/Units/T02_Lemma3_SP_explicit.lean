import Mathlib
import HctrE

/-!
# T02 Lemma 3 (a): the explicit two-block subgroup `S_P` of HCTR++

Statement: for a rest of two hash blocks, hashes `Λ_i = polyHash ι 2 w_i` over a field `F` of
characteristic two identified with `K × K` by `ι`, and `w1 ≠ w2`,
`S_P = {(a, d, d (w1 + w2)) : d w1 w2 = (a, 0)}`. The subgroup `S_P` is unchanged when the two
hashes are exchanged, so the same description holds for decryption.
The hypothesis `w1 ≠ w2` is needed: for `w1 = w2` the set is larger.
-/

open SimonHCTR HctrE

namespace Targets

variable {K F : Type*} [CommRing K] [CharP K 2] [Field F] [CharP F 2]

/-- Value of the two-block hash on `δ`, in terms of the field elements `ι⁻¹ (δ i)`. -/
theorem polyHash_two_apply (ι : F ≃+ K × K) (w : F) (δ : Fin 2 → K × K) :
    polyHash ι 2 w δ = ι (ι.symm (δ 0) * w ^ 2 + ι.symm (δ 1) * w) := by
  show ι (lamPoly 2 w (fun i => ι.symm (δ i))) = _
  rw [lamPoly_two]

theorem lemma3_SP_explicit (ι : F ≃+ K × K) (w1 w2 : F) (hw : w1 ≠ w2)
    (k : HCTRppKey K 2) (h1 : k.Λ1 = polyHash ι 2 w1) (h2 : k.Λ2 = polyHash ι 2 w2)
    (x : K × (Fin 2 → K × K)) :
    x ∈ SP k ↔ ∃ d : F, (ι (d * w1 * w2)).2 = 0 ∧
      x = ((ι (d * w1 * w2)).1, ![ι d, ι (d * (w1 + w2))]) := by
  have hne : w1 - w2 ≠ 0 := sub_ne_zero.mpr hw
  have h2F : (2 : F) = 0 := CharTwo.two_eq_zero
  -- the value of the hash on the shifts `(d, d (w1 + w2))`
  have hval : ∀ d : F, d * w1 ^ 2 + (d * (w1 + w2)) * w1 = d * w1 * w2 := by
    intro d; linear_combination (d * w1 ^ 2) * h2F
  have hval2 : ∀ d : F, d * w2 ^ 2 + (d * (w1 + w2)) * w2 = d * w1 * w2 := by
    intro d; linear_combination (d * w2 ^ 2) * h2F
  rw [mem_SP]
  constructor
  · rintro ⟨δ, he, hs, rfl⟩
    rw [h1, h2, polyHash_two_apply, polyHash_two_apply] at he
    have he' := ι.injective he
    set e0 := ι.symm (δ 0)
    set e1 := ι.symm (δ 1)
    have hq : e1 = e0 * (w1 + w2) := by
      have : (w1 - w2) * (e1 - e0 * (w1 + w2)) = 0 := by
        linear_combination he' - (e0 * (w1 ^ 2 - w2 ^ 2)) * h2F
      have := (mul_eq_zero.mp this).resolve_left hne
      linear_combination this
    have hv : e0 * w1 ^ 2 + e1 * w1 = e0 * w1 * w2 := by rw [hq]; exact hval e0
    refine ⟨e0, ?_, ?_⟩
    · rw [h1, polyHash_two_apply, hv] at hs; exact hs
    · rw [h1, polyHash_two_apply, hv]
      congr 1
      funext i
      fin_cases i
      · simp [e0]
      · simp [← hq, e1]
  · rintro ⟨d, hs, rfl⟩
    refine ⟨![ι d, ι (d * (w1 + w2))], ?_, ?_, ?_⟩
    · rw [h1, h2, polyHash_two_apply, polyHash_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, AddEquiv.symm_apply_apply]
      rw [hval, hval2]
    · rw [h1, polyHash_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, AddEquiv.symm_apply_apply]
      rw [hval]; exact hs
    · rw [h1, polyHash_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, AddEquiv.symm_apply_apply]
      rw [hval]

/-- Decryption: `S_P` of the instance with the two hashes exchanged is the same subgroup. -/
theorem lemma3_SP_swap {l : ℕ} (k : HCTRppKey K l) : SP k.swap = SP k := by
  ext x
  rw [mem_SP, mem_SP]
  constructor
  · rintro ⟨δ, he, hs, rfl⟩
    have he' : k.Λ2 δ = k.Λ1 δ := he
    have hs' : (k.Λ2 δ).2 = 0 := hs
    exact ⟨δ, he'.symm, he' ▸ hs', by show ((k.Λ2 δ).1, δ) = _; rw [he']⟩
  · rintro ⟨δ, he, hs, rfl⟩
    have he' : k.swap.Λ1 δ = k.swap.Λ2 δ := he.symm
    exact ⟨δ, he', by show (k.Λ2 δ).2 = 0; rw [← he]; exact hs,
      by show _ = ((k.Λ2 δ).1, δ); rw [← he]⟩

/-- The field with four elements, identified additively with `ZMod 2 × ZMod 2`. -/
noncomputable def gf4Equiv : GaloisField 2 2 ≃+ ZMod 2 × ZMod 2 :=
  have hd : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by norm_num)
  ((Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 2) hd).equivFun.toAddEquiv).trans
    (LinearEquiv.finTwoArrow (ZMod 2) (ZMod 2)).toAddEquiv

/-- Non-vacuity and necessity of `w1 ≠ w2`: over `K = ZMod 2`, `F = ZMod 2 × ZMod 2` is not a
field, so the instance uses the field with four elements `GaloisField 2 2`. -/
theorem lemma3_SP_content :
    (∃ (F : Type) (_ : Field F) (_ : CharP F 2) (ι : F ≃+ ZMod 2 × ZMod 2) (w1 w2 : F)
        (k : HCTRppKey (ZMod 2) 2), w1 ≠ w2 ∧ k.Λ1 = polyHash ι 2 w1 ∧ k.Λ2 = polyHash ι 2 w2) ∧
    (∃ (F : Type) (_ : Field F) (_ : CharP F 2) (ι : F ≃+ ZMod 2 × ZMod 2) (w : F)
        (k : HCTRppKey (ZMod 2) 2), k.Λ1 = polyHash ι 2 w ∧ k.Λ2 = polyHash ι 2 w ∧
        ∃ x ∈ SP k, ¬ ∃ d : F, (ι (d * w * w)).2 = 0 ∧
          x = ((ι (d * w * w)).1, ![ι d, ι (d * (w + w))])) := by
  refine ⟨⟨GaloisField 2 2, inferInstance, inferInstance, gf4Equiv, 0, 1, 
    ⟨0, 0, polyHash gf4Equiv 2 0, polyHash gf4Equiv 2 1, fun _ p => p, fun _ q => q, fun _ => 0⟩,
    zero_ne_one, rfl, rfl⟩,
    ⟨GaloisField 2 2, inferInstance, inferInstance, gf4Equiv, 1,
    ⟨0, 0, polyHash gf4Equiv 2 1, polyHash gf4Equiv 2 1, fun _ p => p, fun _ q => q, fun _ => 0⟩,
    rfl, rfl, ?_⟩⟩
  set ι := gf4Equiv
  set c : GaloisField 2 2 := ι.symm (1, 0) with hc
  have hc0 : c ≠ 0 := by
    intro h
    have := congrArg ι h
    simp [hc] at this
  let δ : Fin 2 → ZMod 2 × ZMod 2 := ![0, (1, 0)]
  have hΛ : polyHash ι 2 (1 : GaloisField 2 2) δ = (1, 0) := by
    rw [polyHash_two_apply]
    simp [δ, hc]
  refine ⟨(1, δ), ⟨δ, rfl, ?_, ?_⟩, ?_⟩
  · show (polyHash ι 2 1 δ).2 = 0
    rw [hΛ]
  · show _ = ((polyHash ι 2 1 δ).1, δ)
    rw [hΛ]
  · rintro ⟨d, -, hx⟩
    have h2 := congrArg (fun p => p.2 0) hx
    have h3 := congrArg (fun p => p.2 1) hx
    simp [δ] at h2 h3
    have hd : d = 0 := by simpa using h2.symm
    subst hd
    simp at h3
