import Mathlib
import MultiFactorSBHyp
namespace MultiFactor

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- The tuple `(b_1, ..., b_d, x_1, ..., x_r)` of units. -/
noncomputable def cU {N d r : ℕ} (b : Fin d → ℕ) (x : Fin r → (ZMod N)ˣ) :
    Fin (d + r) → (ZMod N)ˣ :=
  Fin.append (fun i => unitOf N (b i)) x

lemma inRel_iff_relLat {N d r : ℕ} (b : Fin d → ℕ) (x : Fin r → (ZMod N)ˣ) (v : Fin (d + r) → ℤ) :
    InRel N d r b x v ↔ v ∈ relLat (cU b x) := by
  rw [mem_relLat, Fin.prod_univ_add]
  unfold InRel cU
  simp [Fin.append_left, Fin.append_right]

lemma unitOf_coe {N : ℕ} {a : ℕ} (h : IsUnit (a : ZMod N)) : ((unitOf N a : (ZMod N)ˣ) : ZMod N) = a := by
  unfold unitOf; rw [dif_pos h]; exact h.unit_spec

lemma norm_sum_zpow_le {N : ℕ} (χ : DirichletCharacter ℂ N) (u : (ZMod N)ˣ) (H : ℕ) :
    ‖∑ h ∈ Icc (-(H : ℤ)) H, (χ (u : ZMod N)) ^ h‖ ≤ 2 * (H : ℝ) + 1 := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ h ∈ Icc (-(H : ℤ)) H, ‖(χ (u : ZMod N)) ^ h‖ = 1 := by
    intro h _
    rw [norm_zpow, DirichletCharacter.unit_norm_eq_one, one_zpow]
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
  have e : ((H : ℤ) + 1 - -(H : ℤ)).toNat = 2 * H + 1 := by omega
  rw [e]; push_cast; exact le_refl _

lemma norm_FU_le {N d r : ℕ} (χ : DirichletCharacter ℂ N) (H : ℕ) (b : Fin d → ℕ)
    (x : Fin r → (ZMod N)ˣ) (hb : ∀ i, IsUnit ((b i : ℕ) : ZMod N)) :
    ‖FU χ H (cU b x)‖ ≤ (2 * (H : ℝ) + 1) ^ r * ‖Fchar χ H d b‖ := by
  unfold FU
  rw [Fin.prod_univ_add, norm_mul]
  have h1 : (∏ i : Fin d, ∑ h ∈ Icc (-(H : ℤ)) H,
      (χ ((cU b x (Fin.castAdd r i) : (ZMod N)ˣ) : ZMod N)) ^ h) = Fchar χ H d b := by
    unfold Fchar
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [cU, Fin.append_left]
    rw [unitOf_coe (hb i)]
  rw [h1, mul_comm]
  gcongr
  refine (Finset.norm_prod_le _ _).trans ?_
  calc _ ≤ ∏ _j : Fin r, (2 * (H : ℝ) + 1) := by
        gcongr with j _
        exact norm_sum_zpow_le χ _ H
    _ = _ := by simp

end MultiFactor
