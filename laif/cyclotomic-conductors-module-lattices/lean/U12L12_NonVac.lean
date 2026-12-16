import Mathlib
import CycC
import U12L12_RowSum
import U12L12_Lemma12

/-!
Non-vacuity of Lemma 12: both cited hypotheses hold for `c = 3` (`Q(ζ_3)`, `n = 2`), and each is needed:
without the Ramanujan sum for the trace the bound on `τ²` fails for a matrix of the same shape, and without the
discriminant formula the bound on `ν^{-2}` fails for a wrong discriminant.
-/

open Finset
namespace U12L12

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

lemma zeta3_spec : IsPrimitiveRoot (zetaC 3) 3 := by
  unfold zetaC
  exact IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)

lemma zeta3_sq : zetaC 3 ^ 2 + zetaC 3 + 1 = 0 := by
  have hirr : Irreducible (Polynomial.cyclotomic 3 ℚ) := Polynomial.cyclotomic.irreducible_rat (by norm_num)
  have h := zeta3_spec.isRoot_cyclotomic (by norm_num : 0 < 3)
  rw [Polynomial.cyclotomic_three] at h
  simpa [Polynomial.IsRoot] using h

lemma trace_zeta3 : Algebra.trace ℚ (CyclotomicField 3 ℚ) (zetaC 3) = -1 := by
  have hirr : Irreducible (Polynomial.cyclotomic 3 ℚ) := Polynomial.cyclotomic.irreducible_rat (by norm_num)
  have hmin := zeta3_spec.minpoly_eq_cyclotomic_of_irreducible hirr
  have h := PowerBasis.trace_gen_eq_nextCoeff_minpoly (zeta3_spec.powerBasis ℚ)
  rw [IsPrimitiveRoot.powerBasis_gen] at h
  rw [h, ← hmin, Polynomial.cyclotomic_three]
  have hd : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ).natDegree = 2 := by
    compute_degree!
  rw [Polynomial.nextCoeff, hd]
  simp [Polynomial.coeff_one]

lemma finrank3 : Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 := by
  have hirr : Irreducible (Polynomial.cyclotomic 3 ℚ) := Polynomial.cyclotomic.irreducible_rat (by norm_num)
  have := IsCyclotomicExtension.finrank (n := 3) (K := ℚ) (L := CyclotomicField 3 ℚ) hirr
  rw [this]; decide

lemma trace_one3 : Algebra.trace ℚ (CyclotomicField 3 ℚ) (1 : CyclotomicField 3 ℚ) = 2 := by
  have := Algebra.trace_algebraMap (R := ℚ) (S := CyclotomicField 3 ℚ) (1 : ℚ)
  rw [map_one, finrank3] at this
  rw [this]; norm_num

lemma uOf3 (t : ℤ) : (3 ∣ t → uOf 3 t = 1) ∧ (¬ 3 ∣ t → uOf 3 t = 3) := by
  have h3 : Nat.Prime 3 := by norm_num
  constructor
  · intro h
    have : 3 ∣ t.natAbs := Int.natCast_dvd.1 (by exact_mod_cast h)
    simp [uOf, Nat.gcd_eq_right this]
  · intro h
    have : ¬ 3 ∣ t.natAbs := fun h' => h (Int.natCast_dvd.2 h')
    have : Nat.Coprime t.natAbs 3 := (Nat.Prime.coprime_iff_not_dvd h3).2 this |>.symm
    simp [uOf, Nat.Coprime.gcd_eq_one this]

/-- The Ramanujan sum for the trace holds for `c = 3`. -/
theorem ramanujanTrace_three : RamanujanTrace 3 := by
  intro t
  have hz3 : zetaC 3 ^ 3 = 1 := zeta3_spec.pow_eq_one
  have hsplit : zetaC 3 ^ t = zetaC 3 ^ (t % 3) := by
    have : zetaC 3 ^ (t - t % 3) = 1 := by
      rw [zeta3_spec.zpow_eq_one_iff_dvd]
      exact ⟨t / 3, by omega⟩
    calc zetaC 3 ^ t = zetaC 3 ^ (t - t % 3) * zetaC 3 ^ (t % 3) := by
          rw [← zpow_add₀ (zeta3_spec.ne_zero (by norm_num))]; congr 1; ring
      _ = _ := by rw [this, one_mul]
  have hzne : zetaC 3 ≠ 0 := zeta3_spec.ne_zero (by norm_num)
  have hφ3 : (Nat.totient 3) = 2 := by decide
  by_cases h0 : t % 3 = 0
  · have hd : (3:ℤ) ∣ t := by omega
    rw [hsplit, h0, (uOf3 t).1 hd]
    simp [trace_one3, hφ3]
  · have hd : ¬ (3:ℤ) ∣ t := by omega
    rw [(uOf3 t).2 hd]
    have hμ : (ArithmeticFunction.moebius 3 : ℤ) = -1 := by
      rw [ArithmeticFunction.moebius_apply_prime (by norm_num)]
    rw [hμ, hφ3]
    have : t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases this with h1 | h2
    · rw [hsplit, h1]; simp [trace_zeta3]
    · rw [hsplit, h2]
      have : zetaC 3 ^ (2:ℤ) = -1 - zetaC 3 := by
        have := zeta3_sq
        rw [zpow_ofNat]; linear_combination this
      rw [this, map_sub, map_neg, trace_zeta3, trace_one3]
      norm_num

/-- The hypotheses of Lemma 12 hold together for `c = 3`, and so does the conclusion. -/
theorem lemma12_instance_three :
    tauC 3 ^ 2 ≤ 3 ^ (CycC.omega 3 + 1) ∧ (CycC.nu 3)⁻¹ ^ 2 ≤ (5/4 : ℝ) ^ CycC.omega 3 ∧
    tauC 3 / CycC.nu 3 ≤ Real.sqrt 3 * 2 ^ CycC.omega 3 :=
  lemma12 (by norm_num) CycC.discrFormula_three ramanujanTrace_three

/-- Without the Ramanujan sum for the trace the bound on `τ²` fails: the symmetric `100 × 100` matrix with all
entries `1` has largest eigenvalue `100 > 3^{ω(2)+1} = 9`. -/
theorem tauSq_bound_fails_without_trace :
    ¬ CycC.tauSq (Matrix.of fun _ _ : Fin 100 => (1:ℝ)) ≤ 3 ^ (CycC.omega 2 + 1) := by
  intro h
  have hom : CycC.omega 2 = 1 := by
    unfold CycC.omega; rw [Nat.prime_two.primeFactors]; rfl
  rw [hom] at h
  have hb : BddAbove {t | ∃ x : Fin 100 → ℝ, ∑ i, x i ^ 2 = 1 ∧
      t = ∑ i, ∑ j, x i * (Matrix.of fun _ _ : Fin 100 => (1:ℝ)) i j * x j} := by
    refine ⟨100, ?_⟩
    rintro t ⟨x, hx, rfl⟩
    have := CycC.quad_le_rowsum (Matrix.of fun _ _ : Fin 100 => (1:ℝ)) (fun _ _ => rfl) 100
      (fun i => by simp) x
    rwa [hx, mul_one] at this
  have h100 : (100:ℝ) ≤ CycC.tauSq (Matrix.of fun _ _ : Fin 100 => (1:ℝ)) := by
    unfold CycC.tauSq
    refine le_csSup hb ⟨fun _ => 1/10, ?_, ?_⟩
    · simp; norm_num
    · simp; norm_num
  norm_num at h
  linarith

/-- Without the discriminant formula the bound on `ν^{-2}` fails: with the value `1` in place of `|Δ_K|` for
`n = 2`, `ν^{-2} = 2 > 5/4`. -/
theorem nu_bound_fails_without_formula :
    ¬ (Real.sqrt (((1:ℝ) ^ ((1:ℝ) / 2)) / 2))⁻¹ ^ 2 ≤ (5/4 : ℝ) ^ CycC.omega 3 := by
  intro h
  have hom : CycC.omega 3 = 1 := by
    unfold CycC.omega; rw [Nat.prime_three.primeFactors]; rfl
  rw [hom, inv_pow, Real.sq_sqrt (by norm_num)] at h
  norm_num at h

end U12L12
