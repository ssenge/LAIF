import Mathlib
import MlweE

open scoped ComplexConjugate BigOperators

namespace U11M9

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

/-- Orthogonality of characters: `∑_χ χ(h) conj(χ(g)) = |T|` if `h = g`, else `0`. -/
lemma sum_char_mul_conj (h g : T) :
    ∑ χ : AddChar T ℂ, χ h * conj (χ g) =
      if h = g then (Fintype.card T : ℂ) else 0 := by
  have : ∀ χ : AddChar T ℂ, χ h * conj (χ g) = χ (h - g) := by
    intro χ
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
  simp_rw [this, AddChar.sum_apply_eq_ite, sub_eq_zero]

/-- Fourier inversion for a function on a finite abelian group. -/
theorem fourier_inversion (p : T → ℝ) (g : T) :
    (p g : ℂ) = (Fintype.card T : ℂ)⁻¹ *
      ∑ χ : AddChar T ℂ, (∑ h, (p h : ℂ) * χ h) * conj (χ g) := by
  have hc : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have : ∑ χ : AddChar T ℂ, (∑ h, (p h : ℂ) * χ h) * conj (χ g) =
      ∑ h, (p h : ℂ) * ∑ χ : AddChar T ℂ, χ h * conj (χ g) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun χ _ => by ring
  rw [this]
  simp_rw [sum_char_mul_conj]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_comm (p g : ℂ), ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- The total variation distance to the uniform law is bounded by the nontrivial
character sums. -/
theorem tv_le_sum_fourier (p : T → ℝ) (hp : MlweE.IsLaw p) :
    MlweE.tv p (fun _ => (Fintype.card T : ℝ)⁻¹) ≤
      (1 / 2) * ∑ χ ∈ (Finset.univ.erase 1 : Finset (AddChar T ℂ)),
        ‖∑ h, (p h : ℂ) * χ h‖ := by
  classical
  have hN : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hNc : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- pointwise bound
  have key : ∀ g, |p g - (Fintype.card T : ℝ)⁻¹| ≤
      (Fintype.card T : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ.erase 1 : Finset (AddChar T ℂ)), ‖∑ h, (p h : ℂ) * χ h‖ := by
    intro g
    have hinv := fourier_inversion p g
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : AddChar T ℂ))] at hinv
    have h1 : (∑ h, (p h : ℂ) * (1 : AddChar T ℂ) h) * conj ((1 : AddChar T ℂ) g) = 1 := by
      have : ∑ h, (p h : ℂ) * (1 : AddChar T ℂ) h = 1 := by
        have := hp.2
        simp only [AddChar.one_apply, mul_one]
        exact_mod_cast this
      simp only [AddChar.one_apply, map_one, mul_one] at this ⊢
      rw [this]
    rw [h1] at hinv
    have hd : ((p g - (Fintype.card T : ℝ)⁻¹ : ℝ) : ℂ) =
        (Fintype.card T : ℂ)⁻¹ *
          ∑ χ ∈ (Finset.univ.erase 1 : Finset (AddChar T ℂ)),
            (∑ h, (p h : ℂ) * χ h) * conj (χ g) := by
      push_cast
      rw [hinv, mul_add]
      ring
    have := congrArg (fun z : ℂ => ‖z‖) hd
    simp only [Complex.norm_real, norm_mul, norm_inv, Real.norm_eq_abs] at this
    rw [this]
    have hn : ‖(Fintype.card T : ℂ)‖ = (Fintype.card T : ℝ) := by simp
    rw [hn]
    gcongr
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [norm_mul, ← AddChar.map_neg_eq_conj]
    have : ‖χ (-g)‖ = 1 := AddChar.norm_apply _ _
    rw [this, mul_one]
  unfold MlweE.tv
  calc (∑ g, |p g - (Fintype.card T : ℝ)⁻¹|) / 2
      ≤ (∑ _g : T, (Fintype.card T : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ.erase 1 : Finset (AddChar T ℂ)),
            ‖∑ h, (p h : ℂ) * χ h‖) / 2 := by
        gcongr with g _; exact key g
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

end U11M9
