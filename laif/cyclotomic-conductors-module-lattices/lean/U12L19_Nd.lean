import Mathlib
import U12L19_Norm
import U12L19_Gram
import CycC
/-!
# Normalized determinant of the ring of integers of a cyclotomic field

The normalized determinant of a lattice with Gram determinant `g` and rank `N` is
`(√g)^(1/N)`. For the ring of integers of a cyclotomic field `K` with the form of the Setting this
equals `ν_K = (rd_K / N)^(1/2)`, where `rd_K = |Δ_K|^(1/N)`.
-/

open Polynomial Algebra IntermediateField

set_option linter.unusedSectionVars false

namespace U12L19

/-- Normalized determinant of a lattice of rank `N` with Gram determinant `g`. -/
noncomputable def ndOfGram (N : ℕ) (g : ℝ) : ℝ := (Real.sqrt g) ^ (1 / (N : ℝ))

/-- `ν_K = (rd_K / [K : Q])^(1/2)`. -/
noncomputable def nuField (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.sqrt (NumberField.rootDiscr K / (Module.finrank ℚ K : ℝ))

lemma aux_pow (a : ℝ) (ha : 0 < a) (N : ℕ) (hN : 0 < N) :
    (Real.sqrt (a / (N : ℝ) ^ N)) ^ (1 / (N : ℝ)) = Real.sqrt (a ^ ((N : ℝ)⁻¹) / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ((N : ℝ) ^ N) ^ (1 / (2 * (N : ℝ))) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le]
    congr 1
    field_simp
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    Real.div_rpow ha.le (by positivity), Real.div_rpow (by positivity) hNr.le,
    ← Real.rpow_mul ha.le]
  have e : (1 : ℝ) / 2 * (1 / (N : ℝ)) = 1 / (2 * (N : ℝ)) := by field_simp
  rw [e, h1]
  congr 2
  rw [inv_eq_one_div, mul_comm]; field_simp

lemma ndOfGram_eq {K : Type*} [Field K] [NumberField K] (N : ℕ) (hN : N = Module.finrank ℚ K) :
    ndOfGram N (|(NumberField.discr K : ℝ)| / (N : ℝ) ^ N) = nuField K := by
  have hNpos : 0 < N := by
    rw [hN]; exact Module.finrank_pos
  have ha : 0 < |(NumberField.discr K : ℝ)| := by
    have := NumberField.discr_ne_zero K
    positivity
  unfold ndOfGram nuField
  rw [NumberField.rootDiscr_def, ← hN, Int.cast_abs]
  have := aux_pow (|(NumberField.discr K : ℝ)|) ha N hNpos
  rw [this]

variable (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K] [IsCyclotomicExtension {n} ℚ K]
  [NumberField K]

/-- The Gram determinant of the integral basis for the form of the Setting. -/
theorem det_gram_integralBasis :
    (gram n K (NumberField.integralBasis K)).det =
      |(NumberField.discr K : ℚ)| / (Module.finrank ℚ K : ℚ) ^ Module.finrank ℚ K := by
  rw [det_gram n K _ (by simpa using (Module.finrank_eq_card_basis (NumberField.integralBasis K)).symm),
    NumberField.coe_discr]

/-- The normalized determinant of the lattice `O_K` with the form of the Setting is `ν_K`. -/
theorem nd_integralBasis :
    ndOfGram (Module.finrank ℚ K) (((gram n K (NumberField.integralBasis K)).det : ℚ) : ℝ) =
      nuField K := by
  rw [det_gram_integralBasis n K]
  have := ndOfGram_eq (K := K) (Module.finrank ℚ K) rfl
  rw [← this]
  push_cast
  rfl

end U12L19
