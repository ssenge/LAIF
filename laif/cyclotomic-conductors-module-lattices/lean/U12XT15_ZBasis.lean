import Mathlib
/-! # Integral bases from a discriminant comparison

A family of `N = [F:Q]` algebraic integers of a number field `F` whose discriminant has the same absolute
value as the discriminant of `F` is a `Z`-basis of the ring of integers. This is the last step of the proof
that the Gaussian periods form a `Z`-basis of `O_F`. -/
open NumberField Module Matrix

namespace U12XT15

/-- A family `b` in `O_F` indexed by a type of cardinality `[F:Q]` with `|disc b| = |Δ_F|` spans `O_F`
and is linearly independent over `Z`. -/
theorem zbasis_of_discr {F : Type*} [Field F] [NumberField F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = finrank ℚ F) (b : ι → 𝓞 F)
    (hdisc : |Algebra.discr ℤ b| = |NumberField.discr F|) :
    LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = ⊤ := by
  classical
  have hcard' : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = Fintype.card ι := by
    rw [hcard, ← RingOfIntegers.rank, Module.finrank_eq_card_chooseBasisIndex]
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ ι := Fintype.equivOfCardEq hcard'
  let ω : Basis ι ℤ (𝓞 F) := (RingOfIntegers.basis F).reindex e
  have hωd : Algebra.discr ℤ ω = NumberField.discr F := by
    rw [NumberField.discr_eq_discr F ω]
  set P : Matrix ι ι ℤ := ω.toMatrix b with hP
  have hb : b = ω ᵥ* P.map (algebraMap ℤ (𝓞 F)) := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, hP, Basis.toMatrix_apply, algebraMap_int_eq,
      eq_intCast]
    conv_lhs => rw [← ω.sum_repr (b j)]
    simp [zsmul_eq_mul, mul_comm]
  have h1 : Algebra.discr ℤ b = P.det ^ 2 * NumberField.discr F := by
    conv_lhs => rw [hb]
    rw [Algebra.discr_of_matrix_vecMul, hωd]
  have hne : NumberField.discr F ≠ 0 := NumberField.discr_ne_zero F
  have h2 : P.det ^ 2 = 1 := by
    have : |P.det ^ 2 * NumberField.discr F| = |NumberField.discr F| := by rw [← h1]; exact hdisc
    rw [abs_mul, abs_pow] at this
    have habs : (0 : ℤ) < |NumberField.discr F| := abs_pos.2 hne
    have : |P.det| ^ 2 = 1 := by nlinarith [this]
    rwa [sq_abs] at this
  have hu : IsUnit (ω.det b) := by
    rw [Basis.det_apply]
    have : IsUnit (P.det) := by
      exact isUnit_iff_exists_inv.2 ⟨P.det, by rw [← pow_two]; exact h2⟩
    exact this
  exact (Basis.is_basis_iff_det ω).2 hu

end U12XT15
