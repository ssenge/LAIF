import Mathlib
import MultiFactorSBHyp
namespace U04T1

open Finset MultiFactor
open scoped Classical

set_option linter.unusedSectionVars false

/-- A character of a finite group of units takes the value `∏ χ(c_i)^{v_i}` on `∏ c_i^{v_i}`. -/
lemma char_prod_zpow {N : ℕ} (χ : DirichletCharacter ℂ N) {n : ℕ} (c : Fin n → (ZMod N)ˣ)
    (v : Fin n → ℤ) :
    χ (((∏ i, c i ^ v i : (ZMod N)ˣ)) : ZMod N) = ∏ i, (χ ((c i : (ZMod N)ˣ) : ZMod N)) ^ v i := by
  have h1 : χ (((∏ i, c i ^ v i : (ZMod N)ˣ)) : ZMod N)
      = ((χ.toUnitHom (∏ i, c i ^ v i) : ℂˣ) : ℂ) := by
    rw [MulChar.coe_toUnitHom]
  rw [h1, map_prod]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow, Units.val_zpow_eq_zpow_val, MulChar.coe_toUnitHom]

/-- Orthogonality count: the number of lattice points of `L(c)` in the cube `[-H,H]^n` equals
`φ(N)^{-1} ∑_χ F_{χ,H}(c)`. -/
theorem count_eq {N : ℕ} [NeZero N] {n : ℕ} (c : Fin n → (ZMod N)ˣ) (H : ℕ) :
    ((cubeCount (relLat c) H : ℕ) : ℂ) =
      (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N, FU χ H c := by
  have hφ : (N.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  have hind : ∀ v : Fin n → ℤ, ((if v ∈ relLat c then 1 else 0 : ℕ) : ℂ) =
      (N.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ N,
        ∏ i, (χ ((c i : (ZMod N)ˣ) : ZMod N)) ^ v i := by
    intro v
    simp_rw [← char_prod_zpow]
    rw [DirichletCharacter.sum_characters_eq]
    by_cases hv : v ∈ relLat c
    · have : ((∏ i, c i ^ v i : (ZMod N)ˣ) : ZMod N) = 1 := by
        rw [mem_relLat] at hv; rw [hv]; simp
      rw [if_pos this]; simp [hv, hφ]
    · have : ((∏ i, c i ^ v i : (ZMod N)ˣ) : ZMod N) ≠ 1 := by
        intro h
        apply hv; rw [mem_relLat]
        exact Units.ext (by simpa using h)
      rw [if_neg this]; simp [hv]
  have e1 : ((cubeCount (relLat c) H : ℕ) : ℂ) =
      ∑ v ∈ cube n H, ((if v ∈ relLat c then 1 else 0 : ℕ) : ℂ) := by
    unfold cubeCount
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [e1, Finset.sum_congr rfl (fun v _ => hind v)]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun χ _ => ?_
  unfold FU cube
  rw [Finset.prod_univ_sum (fun _ : Fin n => Icc (-(H : ℤ)) H)
    (fun i h => (χ ((c i : (ZMod N)ˣ) : ZMod N)) ^ h)]

end U04T1
