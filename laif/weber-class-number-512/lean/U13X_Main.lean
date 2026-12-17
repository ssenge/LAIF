import U13X_Integral
import U13X_Numeric

open NumberField Real MeasureTheory

noncomputable section
namespace Weber512

/-- [2, Section 6], root discriminant formula for the real field of conductor 2^9. -/
def Discriminant512 : Prop :=
  rootDiscr realSubfield = (2 : ℝ) ^ (8 - 1 / 128 : ℝ)

/-- [2, Lemma 7.1 and Section 7], complete principal splitting of the ten primes
of residue class 1 or -1 modulo 512. -/
def PrincipalPrimes512 : Prop :=
  ∀ p ∈ primes512, SplitsPrincipally realSubfield p

lemma denominator512_lower (hd : Discriminant512) :
    0.1863 < classDenom realSubfield 8.7 primes512 := by
  unfold classDenom
  linarith only [constant_lower, archIntegral_lt, log_discr_upper hd, primes_lower]

lemma rounded_512 (h : ℕ) (B : ℝ) (hb : 0.1863 < B)
    (hh : (h : ℝ) < 2 * 8.7 * √π * exp (8.7 ^ 2 / 16) / (128 * B)) : h < 147 := by
  have hb' : 0 < B := by linarith
  have he : 2 * 8.7 * √π * exp (8.7 ^ 2 / 16) / (128 * B) < 147 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hb, numerator_upper]
  exact_mod_cast hh.trans he

/-- Corollary E. The class number of the real field of conductor 512 is less than 147. -/
theorem corollaryE (hERH : ERHTotallyReal) (hFE : DedekindFunctionalEquation)
    (hEF : GaussianExplicitFormula)
    (hK : HilbertClassFieldExists realSubfield) (hD : HilbertClassFieldData realSubfield)
    (hsp : PrincipalSplitting realSubfield) (hd : Discriminant512) (hp : PrincipalPrimes512) :
    classNumber realSubfield < 147 := by
  have hb := denominator512_lower hd
  apply rounded_512 _ _ hb
  have hh := theoremD hERH hFE hEF realSubfield hK hD hsp 8.7 (by norm_num)
    primes512 (fun p h => ⟨primes512_prime p h, hp p h⟩) (by linarith only [hb])
  rw [finrank_realSubfield, Nat.cast_ofNat] at hh
  exact hh

lemma numerator_lower : 3490 < 2 * 8.7 * √π * exp (8.7 ^ 2 / 16) := by
  have hs : 1.772 < √π := Real.lt_sqrt_of_sq_lt ((by norm_num : (1.772 : ℝ)^2 < 3.141592).trans
    Real.pi_gt_d6)
  have he : 113.3 < exp (8.7 ^ 2 / 16) := by
    apply exp_lower_test <;> norm_num [expPoly]
  refine lt_of_lt_of_le (b := (2 : ℝ) * 8.7 * 1.772 * 113.3) (by norm_num) ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs.le (by norm_num)) he.le
    (by norm_num) (by positivity)

/-- Over the rationals the empty set of primes gives a positive denominator.
Reversing the sign of c preserves the denominator and makes the asserted bound false. -/
lemma theoremD_nonvacuous :
    (0 < (8.7 : ℝ) ∧ (∀ p ∈ (∅ : Finset ℕ), Nat.Prime p ∧ SplitsPrincipally ℚ p) ∧
      0 < classDenom ℚ 8.7 ∅ ∧
      (classNumber ℚ : ℝ) < 2 * 8.7 * √π * exp (8.7 ^ 2 / 16) /
        ((Module.finrank ℚ ℚ : ℝ) * classDenom ℚ 8.7 ∅)) ∧
    (0 < classDenom ℚ (-8.7) ∅ ∧
      ¬ ((classNumber ℚ : ℝ) < 2 * (-8.7) * √π * exp ((-8.7) ^ 2 / 16) /
        ((Module.finrank ℚ ℚ : ℝ) * classDenom ℚ (-8.7) ∅))) := by
  have h0 : 0 ≤ archIntegral 8.7 := by
    unfold archIntegral
    exact setIntegral_nonneg measurableSet_Ioi (fun x hx => (archMajorant_bound x hx).1)
  have hu : archConstant < 30 := by
    unfold archConstant
    linarith only [Real.pi_lt_d4, Real.eulerMascheroniConstant_lt_two_thirds,
      Real.log_le_sub_one_of_pos (show 0 < 8 * π by positivity)]
  have he : classDenom ℚ 8.7 ∅ = archConstant - archIntegral 8.7 := by
    simp [classDenom, rootDiscr_rat]
  have hb : 0 < classDenom ℚ 8.7 ∅ := by
    linarith only [he, constant_lower, archIntegral_lt]
  have hn : classDenom ℚ (-8.7) ∅ = classDenom ℚ 8.7 ∅ := by
    have hsym : archIntegrand (-8.7) = archIntegrand 8.7 := by
      funext x
      simp only [archIntegrand, gaussian, div_neg, neg_sq]
    simp only [classDenom, Finset.sum_empty, archIntegral, hsym]
  simp only [hn, classNumber_rat, finrank_rat, Nat.cast_one, one_mul, neg_sq]
  refine ⟨⟨by norm_num, by simp, hb, ?_⟩, hb, ?_⟩
  · rw [lt_div_iff₀ hb]
    linarith only [he, hu, h0, numerator_lower]
  · rw [not_lt, div_le_iff₀ hb]
    linarith only [hb, numerator_lower]

/-- At B = 0.1864 the degree 128 inequality allows h = 146.
At B = 0.18 it allows h = 147. -/
lemma corollaryE_nonvacuous :
    (0.1863 < (0.1864 : ℝ) ∧
      (146 : ℝ) < 2 * 8.7 * √π * exp (8.7 ^ 2 / 16) / (128 * 0.1864) ∧
      (146 : ℕ) < 147) ∧
    (0 < (0.18 : ℝ) ∧ ¬ (0.1863 < (0.18 : ℝ)) ∧
      (147 : ℝ) < 2 * 8.7 * √π * exp (8.7 ^ 2 / 16) / (128 * 0.18) ∧
      ¬ (147 : ℕ) < 147) := by
  refine ⟨⟨by norm_num, ?_, by decide⟩, by norm_num, by norm_num, ?_, by decide⟩
  all_goals rw [lt_div_iff₀ (by norm_num)]; linarith only [numerator_lower]

end Weber512
