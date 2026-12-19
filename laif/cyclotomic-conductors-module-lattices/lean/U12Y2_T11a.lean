import Mathlib
import CycA
import U12L19_Norm
import U12XT11_NTRU
import U12Y2_NtruGram

/-!
# Embedding computations for the NTRU orbit lattice

Under every complex embedding `σ`, `u = f f̄ + g ḡ` becomes `|σ f|^2 + |σ g|^2`; the field norm of `u`
is the product of these values and the squared length of `z = (f, g)` is their mean.
-/

open CycA U12A1 Polynomial U12L19 Matrix

set_option linter.unusedSectionVars false

namespace U12Y2

variable {K : Type} [Field K] [CharZero K] {c : ℕ} [NeZero c] [IsCyclotomicExtension {c} ℚ K]
  [NumberField K] {ζ : K} (hζ : IsPrimitiveRoot ζ c)
include hζ

/-- The weight of `z` at the embedding `σ`. -/
noncomputable def Dw (z : (Rsq hζ).Λ) (σ : K →ₐ[ℚ] ℂ) : ℝ :=
  ‖σ (cK hζ z.1)‖ ^ 2 + ‖σ (cK hζ z.2)‖ ^ 2

theorem Dw_nonneg (z : (Rsq hζ).Λ) (σ : K →ₐ[ℚ] ℂ) : 0 ≤ Dw hζ z σ := by
  unfold Dw; positivity

theorem emb_uOf (z : (Rsq hζ).Λ) (σ : K →ₐ[ℚ] ℂ) : σ (uOf hζ z) = ((Dw hζ z σ : ℝ) : ℂ) := by
  unfold uOf Dw
  rw [map_add, map_mul, map_mul, emb_cj, emb_cj]
  push_cast
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  push_cast; ring

theorem card_emb : Fintype.card (K →ₐ[ℚ] ℂ) = Nat.totient c := by
  rw [AlgHom.card, IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat
    (Nat.pos_of_ne_zero (NeZero.ne c)))]

/-- The field norm of `u` is the product of the weights. -/
theorem norm_uOf (z : (Rsq hζ).Λ) :
    ((Algebra.norm ℚ (uOf hζ z) : ℚ) : ℝ) = ∏ σ : K →ₐ[ℚ] ℂ, Dw hζ z σ := by
  apply Complex.ofReal_injective
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (uOf hζ z)
  rw [Complex.ofReal_ratCast]
  have h' : ((Algebra.norm ℚ (uOf hζ z) : ℚ) : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ (uOf hζ z) := h
  rw [h']
  simp only [emb_uOf]
  push_cast; rfl

theorem sq_len (z : (Rsq hζ).Λ) :
    (((Rsq hζ).B z z : ℚ) : ℝ) = (1 / (Nat.totient c : ℝ)) * ∑ σ : K →ₐ[ℚ] ℂ, Dw hζ z σ := by
  have hB : (Rsq hζ).B z z =
      form c K (cK hζ z.1) (cK hζ z.1) + form c K (cK hζ z.2) (cK hζ z.2) := rfl
  rw [hB]
  push_cast
  rw [form_self_real, form_self_real, ← mul_add, ← Finset.sum_add_distrib]
  have : (Module.finrank ℚ K : ℝ) = Nat.totient c := by
    rw [IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat
      (Nat.pos_of_ne_zero (NeZero.ne c)))]
  rw [this]; rfl

end U12Y2
