import Mathlib
import U12L19_Nd
import CycC
import CycE
/-!
# The constants `ν_d`

`ν_d = (rd_{Q(ζ_d)} / φ(d))^(1/2)` and its comparison with the product formula
`ν_d² = ∏_{p ∣ d} p^(1 - 1/(p-1)) / (p - 1)`. The discriminant formula of cyclotomic fields enters as
the hypothesis `CycC.DiscrFormula`.
-/

open Polynomial Algebra IntermediateField

set_option linter.unusedSectionVars false

namespace U12L19

/-- For a cyclotomic field of conductor `d`, `ν_F` is the constant `ν_d`. -/
theorem nuField_eq_nu (d : ℕ) [NeZero d] (F : Type*) [Field F] [CharZero F]
    [IsCyclotomicExtension {d} ℚ F] [NumberField F] : nuField F = CycC.nu d := by
  have hfin : Module.finrank ℚ F = d.totient := IsCyclotomicExtension.Rat.finrank d F
  have : NeZero (d : ℚ) := ⟨by exact_mod_cast NeZero.ne d⟩
  have : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
    CyclotomicField.isCyclotomicExtension d ℚ
  have : NumberField (CyclotomicField d ℚ) := IsCyclotomicExtension.numberField {d} ℚ _
  let f : F ≃ₐ[ℚ] CyclotomicField d ℚ := IsCyclotomicExtension.algEquiv {d} ℚ F (CyclotomicField d ℚ)
  have hdisc : NumberField.discr F = NumberField.discr (CyclotomicField d ℚ) :=
    NumberField.discr_eq_discr_of_algEquiv F f
  unfold nuField CycC.nu CycC.rd
  rw [NumberField.rootDiscr_def, hfin, hdisc, Int.cast_abs]
  simp

lemma nuInvSqFactor_inv {p : ℕ} (hp : p.Prime) :
    (CycC.nuInvSqFactor p)⁻¹ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) / ((p : ℝ) - 1) := by
  unfold CycC.nuInvSqFactor
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hc : (((p - 1 : ℕ)) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le]; simp
  rw [hc, Real.rpow_sub hp0, Real.rpow_one]
  have hx : 0 < (p : ℝ) ^ (1 / ((p : ℝ) - 1)) := Real.rpow_pos_of_pos hp0 _
  field_simp

lemma nuSq_eq_inv (d : ℕ) : CycE.nuSq d = (CycC.nuInvSq d)⁻¹ := by
  unfold CycE.nuSq CycC.nuInvSq
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun p hp => (nuInvSqFactor_inv (Nat.prime_of_mem_primeFactors hp)).symm

/-- Under the discriminant formula, `ν_d` is given by the product formula. -/
theorem nu_eq_prod (d : ℕ) [NeZero d] (h : CycC.DiscrFormula d) : CycC.nu d = CycE.nu d := by
  have h1 : (CycC.nu d) ^ 2 = CycE.nuSq d := by
    rw [nuSq_eq_inv, ← CycC.nu_inv_sq d h, inv_pow, inv_inv]
  unfold CycE.nu
  rw [← h1, Real.sqrt_sq (CycC.nu_pos d h).le]

/-- Lemma 19(a), the inequality: for `d ∣ c`, `ν_c ≤ ν_d`. -/
theorem nu_le_of_dvd {c d : ℕ} [NeZero c] [NeZero d] (hd : d ∣ c) (hc : CycC.DiscrFormula c)
    (hd' : CycC.DiscrFormula d) : CycC.nu c ≤ CycC.nu d := by
  rw [nu_eq_prod c hc, nu_eq_prod d hd']
  exact CycE.lemma19a_nu_ge (NeZero.ne c) hd

end U12L19
