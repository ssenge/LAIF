import Mathlib

/-!
# Restriction of scalars, Lemma 4(a): the constant `c_F` of a number field

For a number field `F` of degree `N` put `rd_F = |Δ_F|^{1/N}` and `c_F^2 = rd_F / N`.
Proved here for every tower `F' ⊆ F` of number fields with `r' = [F : F']`:

* `U12L4.one_le_cF2_mul`: `1 / N ≤ c_F^2`;
* `U12L4.rd_mono`: `rd_{F'} ≤ rd_F`;
* `U12L4.cF2_ratio_le`: `c_{F'}^2 ≤ r' * c_F^2`;
* `U12L4.log_cF_ratio_le`: `ln c_{F'} - ln c_F ≤ (1/2) ln r'`.
-/

open NumberField Module

namespace U12L4

variable (F : Type*) [Field F] [NumberField F]

/-- Root discriminant `|Δ_F|^{1/N}`. -/
noncomputable def rd : ℝ := (|(discr F : ℝ)|) ^ ((1 : ℝ) / finrank ℚ F)

/-- `c_F^2 = rd_F / N_F`. -/
noncomputable def cF2 : ℝ := rd F / finrank ℚ F

/-- `c_F = (|Δ_F| / N^N)^{1/(2N)}`. -/
noncomputable def cF : ℝ := Real.sqrt (cF2 F)

lemma one_le_abs_discr : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  have h : (discr F) ≠ 0 := discr_ne_zero F
  have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs h
  exact_mod_cast this

lemma one_le_rd : 1 ≤ rd F :=
  Real.one_le_rpow (one_le_abs_discr F) (by positivity)

lemma cF2_pos : 0 < cF2 F := by
  unfold cF2
  have : 0 < rd F := lt_of_lt_of_le one_pos (one_le_rd F)
  have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  positivity

/-- Lemma 4(a), lower bound: `1 / N ≤ c_F^2`. -/
theorem one_le_cF2_mul : 1 / (finrank ℚ F : ℝ) ≤ cF2 F := by
  unfold cF2
  have hN : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  exact div_le_div_of_nonneg_right (one_le_rd F) hN.le

/-- `Δ_{F'}^{[F:F']}` divides `Δ_F`. -/
theorem discr_pow_dvd (F' : Type*) [Field F'] [NumberField F'] [Algebra F' F] :
    discr F' ^ finrank F' F ∣ discr F := by
  rw [← Int.dvd_natAbs,
    natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F' (𝓞 F') F (𝓞 F),
    Nat.cast_mul, Nat.cast_pow, ← Int.mul_sign_self, mul_pow, ← mul_assoc,
    mul_comm _ (discr F' ^ _), mul_assoc]
  exact Int.dvd_mul_right _ _

variable (F' : Type*) [Field F'] [NumberField F'] [Algebra F' F]

lemma finrank_mul : finrank ℚ F = finrank ℚ F' * finrank F' F := by
  haveI : Module.Finite F' F := inferInstance
  exact (finrank_mul_finrank ℚ F' F).symm

/-- `|Δ_{F'}|^{r'} ≤ |Δ_F|`. -/
lemma abs_discr_pow_le : |(discr F' : ℝ)| ^ finrank F' F ≤ |(discr F : ℝ)| := by
  have h := Int.le_of_dvd (abs_pos.mpr (discr_ne_zero F)) ((abs_dvd_abs _ _).mpr (discr_pow_dvd F F'))
  rw [abs_pow] at h
  exact_mod_cast h

/-- Root discriminants increase along a tower. -/
theorem rd_mono : rd F' ≤ rd F := by
  unfold rd
  have hN' : (0 : ℝ) < finrank ℚ F' := by exact_mod_cast finrank_pos
  have hr : (0 : ℝ) < finrank F' F := by exact_mod_cast finrank_pos
  have hmul : (finrank ℚ F : ℝ) = finrank ℚ F' * finrank F' F := by
    exact_mod_cast finrank_mul F F'
  have h0 : (0 : ℝ) ≤ |(discr F' : ℝ)| := abs_nonneg _
  calc |(discr F' : ℝ)| ^ ((1 : ℝ) / finrank ℚ F')
      = (|(discr F' : ℝ)| ^ (finrank F' F : ℝ)) ^ ((1 : ℝ) / finrank ℚ F) := by
        rw [← Real.rpow_mul h0, hmul]; congr 1; field_simp
    _ ≤ |(discr F : ℝ)| ^ ((1 : ℝ) / finrank ℚ F) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        rw [Real.rpow_natCast]; exact abs_discr_pow_le F F'

/-- Lemma 4(a): `c_{F'}^2 ≤ r' c_F^2` with `r' = [F : F']`. -/
theorem cF2_ratio_le : cF2 F' ≤ finrank F' F * cF2 F := by
  unfold cF2
  have hN' : (0 : ℝ) < finrank ℚ F' := by exact_mod_cast finrank_pos
  have hmul : (finrank ℚ F : ℝ) = finrank ℚ F' * finrank F' F := by
    exact_mod_cast finrank_mul F F'
  have h := rd_mono F F'
  rw [hmul]
  have hr : (0 : ℝ) < finrank F' F := by exact_mod_cast finrank_pos
  rw [show (finrank F' F : ℝ) * (rd F / (finrank ℚ F' * finrank F' F)) = rd F / finrank ℚ F' by
    field_simp]
  exact div_le_div_of_nonneg_right h hN'.le

lemma log_cF_eq (G : Type*) [Field G] [NumberField G] : Real.log (cF G) = Real.log (cF2 G) / 2 := by
  unfold cF
  rw [Real.log_sqrt (cF2_pos G).le]

/-- Lemma 4(a): `ln c_{F'} - ln c_F ≤ (1/2) ln r'`. -/
theorem log_cF_ratio_le : Real.log (cF F') - Real.log (cF F) ≤ Real.log (finrank F' F) / 2 := by
  have hr : (0 : ℝ) < finrank F' F := by exact_mod_cast finrank_pos
  have h1 := cF2_pos F'
  have h2 := cF2_pos F
  have hl : Real.log (cF2 F') ≤ Real.log (finrank F' F * cF2 F) :=
    Real.log_le_log h1 (cF2_ratio_le F F')
  rw [Real.log_mul hr.ne' h2.ne'] at hl
  rw [log_cF_eq F', log_cF_eq F]; linarith

end U12L4

/-- Non-vacuity: for `F' = F = ℚ` all constants equal one. -/
example : U12L4.cF2 ℚ = 1 := by
  unfold U12L4.cF2 U12L4.rd
  simp [NumberField.discr_rat]

