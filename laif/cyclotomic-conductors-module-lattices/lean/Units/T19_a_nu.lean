import Mathlib
import Targets.Common
import CycE

/-!
# Lemma 19(a), step 3: `ν_d ≥ ν_c` for `d ∣ c`

With `ν_d^(-2) = ∏_{p ∣ d} (1 - 1/p) p^(1/(p-1))` (discriminant formula, cited [5, Prop. 2.7], `CycC.DiscrFormula`), each factor is at least `1` with equality for `p = 2`,
because `(1 + 1/(p-1))^(p-1) < e ≤ p` for `p ≥ 3`; the primes dividing `d` divide `c`, so `ν_{d}^(-2) ≤ ν_c^(-2)`, i.e. `ν_d ≥ ν_c`. Also `ν_d ≤ 1`.

Cited hypotheses: `CycC.DiscrFormula d`, `CycC.DiscrFormula c`. Existing: `CycE.lemma19a_nu_ge` for the product formula `CycE.nuSq`.
-/

open scoped NumberField

namespace Targets

/-- The local factor of `ν^{-2}` is the inverse of the local factor of `ν^2`. -/
lemma nuSq_factor_eq (p : ℕ) (hp : p.Prime) :
    (CycC.nuInvSqFactor p)⁻¹ = (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le]; simp
  unfold CycC.nuInvSqFactor
  rw [hc, Real.rpow_sub hp0, Real.rpow_one]
  have hq : (0 : ℝ) < (p : ℝ) ^ (1 / ((p : ℝ) - 1)) := Real.rpow_pos_of_pos hp0 _
  have : (1 - 1 / (p : ℝ)) = ((p : ℝ) - 1) / p := by field_simp
  rw [this]
  field_simp

/-- The real `ν_d` agrees with the product formula `CycE.nu d` under the discriminant formula. -/
theorem nu_eq_CycE_nu (d : ℕ) [NeZero d] (hD : CycC.DiscrFormula d) : CycC.nu d = CycE.nu d := by
  have h := CycC.nu_inv_sq d hD
  have hpos := CycC.nu_pos d hD
  have hsq : CycE.nuSq d = (CycC.nu d) ^ 2 := by
    have : CycE.nuSq d = (CycC.nuInvSq d)⁻¹ := by
      unfold CycE.nuSq CycC.nuInvSq
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl (fun p hp => (nuSq_factor_eq p (Nat.prime_of_mem_primeFactors hp)).symm)
    rw [this, ← h, inv_pow, inv_inv]
  unfold CycE.nu
  rw [hsq, Real.sqrt_sq hpos.le]

/-- `ν_c ≤ ν_d ≤ 1` for `d ∣ c`. -/
theorem nu_le_nu_of_dvd (c d : ℕ) [NeZero c] [NeZero d] (hd : d ∣ c) (hDc : CycC.DiscrFormula c)
    (hDd : CycC.DiscrFormula d) : CycC.nu c ≤ CycC.nu d ∧ CycC.nu d ≤ 1 := by
  refine ⟨?_, CycC.nu_le_one d hDd⟩
  rw [nu_eq_CycE_nu c hDc, nu_eq_CycE_nu d hDd]
  exact CycE.lemma19a_nu_ge (NeZero.ne c) hd

/-- `DiscrFormula` holds for `c = 6` (`Δ = -3`, the field is `ℚ(ζ_3)`). -/
theorem discrFormula_six : CycC.DiscrFormula 6 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hK : IsCyclotomicExtension {6} ℚ (CyclotomicField 6 ℚ) := CyclotomicField.isCyclotomicExtension 6 ℚ
  obtain ⟨ζ, hζ⟩ := hK.exists_isPrimitiveRoot (n := 6) (Set.mem_singleton 6) (by norm_num)
  have hω : IsPrimitiveRoot (ζ ^ 2) 3 := by
    have := hζ.pow_of_dvd (p := 2) (by norm_num) (by norm_num : 2 ∣ 6)
    simpa using this
  have hζ3 : ζ ^ 3 = -1 := by
    have h1 : (ζ ^ 3) ^ 2 = 1 := by rw [← pow_mul]; exact hζ.pow_eq_one
    have h2 : ζ ^ 3 ≠ 1 := fun h => by
      have := (hζ.pow_eq_one_iff_dvd 3).1 h
      omega
    rcases mul_self_eq_one_iff.1 (by rw [← sq]; exact h1 : ζ ^ 3 * ζ ^ 3 = 1) with h | h
    · exact absurd h h2
    · exact h
  have hζeq : ζ = -(ζ ^ 2) ^ 2 := by
    have h6 : ζ ^ 6 = 1 := hζ.pow_eq_one
    calc ζ = ζ ^ 6 * ζ := by rw [h6, one_mul]
      _ = ζ ^ 3 * ζ ^ 4 := by ring
      _ = -(ζ ^ 2) ^ 2 := by rw [hζ3]; ring
  have hK3 : IsCyclotomicExtension {3} ℚ (CyclotomicField 6 ℚ) := by
    rw [IsCyclotomicExtension.iff_singleton]
    refine ⟨⟨ζ ^ 2, hω⟩, fun x => ?_⟩
    have hx := hK.adjoin_roots x
    refine (Algebra.adjoin_le ?_) hx
    rintro b ⟨n, hn, -, hb⟩
    rw [Set.mem_singleton_iff] at hn
    subst hn
    obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hb
    have hmem : ζ ^ 2 ∈ Algebra.adjoin ℚ {b : CyclotomicField 6 ℚ | b ^ 3 = 1} :=
      Algebra.subset_adjoin (by simpa using hω.pow_eq_one)
    have : ζ ∈ Algebra.adjoin ℚ {b : CyclotomicField 6 ℚ | b ^ 3 = 1} := by
      rw [hζeq]; exact Subalgebra.neg_mem _ (Subalgebra.pow_mem _ hmem 2)
    exact Subalgebra.pow_mem _ this k
  have hd : NumberField.discr (CyclotomicField 6 ℚ) = -3 := by
    have : IsCyclotomicExtension {3 ^ 1} ℚ (CyclotomicField 6 ℚ) := by simpa using hK3
    have h := IsCyclotomicExtension.Rat.discr_prime_pow (p := 3) (k := 1) (K := CyclotomicField 6 ℚ)
    convert h using 1
    decide +kernel
  unfold CycC.DiscrFormula
  rw [hd]
  have h6 : Nat.primeFactors 6 = {2, 3} := by decide +kernel
  have ht : Nat.totient 6 = 2 := by decide +kernel
  rw [h6, ht]
  simp [Finset.prod_pair (by norm_num : (2:ℕ) ≠ 3)]
  norm_num

/-- Non-vacuity: `d = 3 ∣ c = 6`: `ν_3 = ν_6` (same prime set up to the factor `2`, for which the local factor is `1`), and `ν_3 ≤ 1`. -/
theorem nu_dvd_instance : CycC.nu 6 ≤ CycC.nu 3 ∧ CycC.nu 3 ≤ 1 := by
  have : NeZero (6 : ℕ) := ⟨by norm_num⟩
  exact nu_le_nu_of_dvd 6 3 (by norm_num) discrFormula_six CycC.discrFormula_three

end Targets
