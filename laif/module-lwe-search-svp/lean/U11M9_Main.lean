import Mathlib
import MlweE
import MlweI
import U11M9_Fourier

open scoped ComplexConjugate BigOperators

namespace U11M9

section Pnu

variable {F U T : Type} [Field F] [Fintype F] [DecidableEq F] [CommGroup U] [Fintype U]
  [DecidableEq U] [AddCommGroup T] [Fintype T] [DecidableEq T]

/-- Character sum of the translated-convolution law `y ↦ ι y + e` with `y` uniform
and `e` of law `ν`: it factors as the character sum of `ν` times the average of
`χ (ι y)`. -/
theorem fourier_Pnu (ι : (U → F) →+ T) (ν : T → ℝ) (χ : AddChar T ℂ) :
    ∑ b, (MlweI.Pnu ι ν b : ℂ) * χ b =
      (∑ g, (ν g : ℂ) * χ g) * (Fintype.card (U → F) : ℂ)⁻¹ * ∑ y, χ (ι y) := by
  unfold MlweI.Pnu
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ y : U → F, ∑ b : T, (Fintype.card (U → F) : ℂ)⁻¹ * (ν (b - ι y) : ℂ) * χ b =
      (Fintype.card (U → F) : ℂ)⁻¹ * χ (ι y) * ∑ g, (ν g : ℂ) * χ g := by
    intro y
    rw [Finset.mul_sum]
    rw [← Equiv.sum_comp (Equiv.addRight (ι y))]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, AddChar.map_add_eq_mul]
    ring
  simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- The average of `χ (ι y)` is `0` unless `χ` is trivial on the range of `ι`. -/
lemma sum_char_range (ι : (U → F) →+ T) (χ : AddChar T ℂ) (h : ¬ ∀ y, χ (ι y) = 1) :
    ∑ y, χ (ι y) = 0 := by
  have hne : χ.compAddMonoidHom ι ≠ 0 := by
    intro h0
    apply h
    intro y
    have := congrArg (fun ψ : AddChar (U → F) ℂ => ψ y) h0
    simpa using this
  have := AddChar.sum_eq_ite (χ.compAddMonoidHom ι)
  rw [if_neg hne] at this
  simpa using this

lemma sum_char_range_triv (ι : (U → F) →+ T) (χ : AddChar T ℂ) (h : ∀ y, χ (ι y) = 1) :
    (Fintype.card (U → F) : ℂ)⁻¹ * ∑ y, χ (ι y) = 1 := by
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- `Pnu` is a law when `ν` is. -/
lemma isLaw_Pnu (ι : (U → F) →+ T) (ν : T → ℝ) (hν : MlweE.IsLaw ν) :
    MlweE.IsLaw (MlweI.Pnu ι ν) := by
  refine ⟨fun b => ?_, ?_⟩
  · unfold MlweI.Pnu
    exact Finset.sum_nonneg fun y _ => mul_nonneg (by positivity) (hν.1 _)
  · unfold MlweI.Pnu
    rw [Finset.sum_comm]
    have : ∀ y : U → F, ∑ b : T, (Fintype.card (U → F) : ℝ)⁻¹ * ν (b - ι y) =
        (Fintype.card (U → F) : ℝ)⁻¹ := by
      intro y
      rw [← Finset.mul_sum]
      have h2 : ∑ b : T, ν (b - ι y) = ∑ b : T, ν b :=
        Equiv.sum_comp (Equiv.subRight (ι y)) ν
      rw [h2, hν.2, mul_one]
    simp_rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- Total variation of the translated-convolution law from the uniform law is bounded by
the character sums of `ν` over the nontrivial characters trivial on the range of `ι`. -/
theorem tv_Pnu_le (ι : (U → F) →+ T) (ν : T → ℝ) (hν : MlweE.IsLaw ν) :
    MlweE.tv (MlweI.Pnu ι ν) (fun _ => (Fintype.card T : ℝ)⁻¹) ≤
      (1 / 2) * ∑ χ ∈ (Finset.univ.filter
          (fun χ : AddChar T ℂ => χ ≠ 1 ∧ ∀ y, χ (ι y) = 1)),
        ‖∑ g, (ν g : ℂ) * χ g‖ := by
  classical
  refine (tv_le_sum_fourier _ (isLaw_Pnu ι ν hν)).trans ?_
  gcongr 1
  refine le_of_eq ?_
  have e : ∀ χ : AddChar T ℂ, ‖∑ b, (MlweI.Pnu ι ν b : ℂ) * χ b‖ =
      if (∀ y, χ (ι y) = 1) then ‖∑ g, (ν g : ℂ) * χ g‖ else 0 := by
    intro χ
    rw [fourier_Pnu]
    by_cases h : ∀ y, χ (ι y) = 1
    · rw [if_pos h, mul_assoc, sum_char_range_triv ι χ h, mul_one]
    · rw [if_neg h, sum_char_range ι χ h, mul_zero, norm_zero]
  simp_rw [e]
  rw [← Finset.sum_filter]
  congr 1
  ext χ
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]

end Pnu


/-! ### Non-vacuity and a failing case -/

/-- With `ι = 0` the law `Pnu` is `ν` itself. -/
lemma Pnu_zero {F U T : Type} [Field F] [Fintype F] [DecidableEq F] [CommGroup U] [Fintype U]
    [DecidableEq U] [AddCommGroup T] (ν : T → ℝ) (b : T) :
    MlweI.Pnu (0 : (U → F) →+ T) ν b = ν b := by
  unfold MlweI.Pnu
  simp only [AddMonoidHom.zero_apply, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

/-- The point mass at `0` on a finite abelian group. -/
noncomputable def pt (T : Type) [AddCommGroup T] [DecidableEq T] : T → ℝ :=
  fun g => if g = 0 then 1 else 0

lemma pt_isLaw (T : Type) [AddCommGroup T] [Fintype T] [DecidableEq T] :
    MlweE.IsLaw (pt T) := by
  refine ⟨fun g => ?_, ?_⟩
  · unfold pt; split_ifs <;> norm_num
  · simp [pt]

lemma pt_sum (T : Type) [AddCommGroup T] [Fintype T] [DecidableEq T] (χ : AddChar T ℂ) :
    ∑ g, ((pt T g : ℝ) : ℂ) * χ g = 1 := by
  rw [Finset.sum_eq_single (0 : T)]
  · simp [pt]
  · intro b _ hb; simp [pt, hb]
  · simp

/-- Point mass: the right side of the bound is `(1/2) * (|T| - 1)`. -/
lemma rhs_pt (T : Type) [AddCommGroup T] [Fintype T] [DecidableEq T] :
    (1 / 2 : ℝ) * ∑ χ ∈ (Finset.univ : Finset (AddChar T ℂ)).erase 1,
        ‖∑ g, ((pt T g : ℝ) : ℂ) * χ g‖ = (1 / 2) * ((Fintype.card T : ℝ) - 1) := by
  simp only [pt_sum, norm_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, AddChar.card_eq]
  rw [Nat.cast_sub Fintype.card_pos]
  simp

/-- Non-vacuity on `ZMod 5`: `ι = 0` from the one-point group, `ν` the point mass at `0`;
the left side is `4/5`, the right side is `2`. -/
theorem nonvac_point :
    MlweE.IsLaw (pt (ZMod 5)) ∧
    MlweE.tv (MlweI.Pnu (0 : (Unit → ZMod 2) →+ ZMod 5) (pt (ZMod 5)))
        (fun _ => (Fintype.card (ZMod 5) : ℝ)⁻¹) = 4 / 5 ∧
    (1 / 2 : ℝ) * ∑ χ ∈ (Finset.univ.filter
          (fun χ : AddChar (ZMod 5) ℂ => χ ≠ 1 ∧ ∀ y, χ ((0 : (Unit → ZMod 2) →+ ZMod 5) y) = 1)),
        ‖∑ g, ((pt (ZMod 5) g : ℝ) : ℂ) * χ g‖ = 2 := by
  classical
  refine ⟨pt_isLaw _, ?_, ?_⟩
  · unfold MlweE.tv
    simp_rw [Pnu_zero]
    simp only [ZMod.card]
    have : ∀ g : ZMod 5, |pt (ZMod 5) g - ((5 : ℕ) : ℝ)⁻¹| =
        if g = 0 then 4 / 5 else 1 / 5 := by
      intro g
      by_cases hg : g = 0 <;> simp [pt, hg] <;> norm_num [abs_of_nonneg]
    simp_rw [this]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have h0 : (Finset.univ.filter (fun g : ZMod 5 => g = 0)).card = 1 := by decide
    have h1 : (Finset.univ.filter (fun g : ZMod 5 => ¬ g = 0)).card = 4 := by decide
    rw [h0, h1]; norm_num
  · have : (Finset.univ.filter
          (fun χ : AddChar (ZMod 5) ℂ => χ ≠ 1 ∧
            ∀ y, χ ((0 : (Unit → ZMod 2) →+ ZMod 5) y) = 1)) = Finset.univ.erase 1 := by
      ext χ; simp
    rw [this, rhs_pt]
    simp [ZMod.card]
    norm_num

/-- Non-vacuity with `ν` uniform: both sides vanish. -/
theorem nonvac_uniform :
    MlweE.IsLaw (fun _ : ZMod 5 => (Fintype.card (ZMod 5) : ℝ)⁻¹) ∧
    MlweE.tv (MlweI.Pnu (0 : (Unit → ZMod 2) →+ ZMod 5) (fun _ : ZMod 5 => (Fintype.card (ZMod 5) : ℝ)⁻¹))
        (fun _ => (Fintype.card (ZMod 5) : ℝ)⁻¹) = 0 ∧
    (1 / 2 : ℝ) * ∑ χ ∈ (Finset.univ.filter
          (fun χ : AddChar (ZMod 5) ℂ => χ ≠ 1 ∧ ∀ y, χ ((0 : (Unit → ZMod 2) →+ ZMod 5) y) = 1)),
        ‖∑ g, (((fun _ : ZMod 5 => (Fintype.card (ZMod 5) : ℝ)⁻¹) g : ℝ) : ℂ) * χ g‖ = 0 := by
  classical
  refine ⟨⟨fun _ => by positivity, ?_⟩, ?_, ?_⟩
  · simp [ZMod.card]
  · unfold MlweE.tv
    simp_rw [Pnu_zero]
    simp
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun χ hχ => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    rw [← Finset.mul_sum, AddChar.sum_eq_ite χ, if_neg (show ¬ χ = 0 from hχ.1)]
    simp

/-- Failing case: if `p` is not a law (it sums to `0`), the bound of `tv_le_sum_fourier`
fails: the left side is `1/2`, the right side is `0`. -/
theorem fails_without_law :
    ¬ MlweE.IsLaw (fun _ : ZMod 5 => (0 : ℝ)) ∧
    ¬ (MlweE.tv (fun _ : ZMod 5 => (0 : ℝ)) (fun _ => (Fintype.card (ZMod 5) : ℝ)⁻¹) ≤
      (1 / 2) * ∑ χ ∈ (Finset.univ.erase 1 : Finset (AddChar (ZMod 5) ℂ)),
        ‖∑ h, (((fun _ : ZMod 5 => (0 : ℝ)) h : ℝ) : ℂ) * χ h‖) := by
  refine ⟨fun h => by simpa using h.2, ?_⟩
  simp only [Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, norm_zero, mul_zero]
  unfold MlweE.tv
  simp [ZMod.card]

end U11M9
