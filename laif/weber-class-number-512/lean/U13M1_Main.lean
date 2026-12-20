import U13X_Main
import U13M1_Pow2

open NumberField

noncomputable section
namespace Weber512

/-- `ℚ(ζ_512 + ζ_512⁻¹)` is the real subfield of the cyclotomic field of conductor `2 ^ (6 + 3)`. -/
lemma realSubfield_eq : realSubfield = Pow2.realSub zetaRoot := rfl

lemma zetaRoot_prim_pow : IsPrimitiveRoot zetaRoot (2 ^ (6 + 2 + 1)) := by
  first
    | exact zetaRoot_prim
    | simpa using zetaRoot_prim

lemma isCyc512_pow : IsCyclotomicExtension {2 ^ (6 + 2 + 1)} ℚ CycField := by
  first
    | exact inst512
    | simpa using inst512

/-- The absolute discriminant of `ℚ(ζ_512 + ζ_512⁻¹)` is `2 ^ 1023`. -/
theorem natAbs_discr_realSubfield : (NumberField.discr realSubfield).natAbs = 2 ^ 1023 := by
  haveI := isCyc512_pow
  have h := Pow2.natAbs_discr_realSub (j := 6) (L := CycField) (ζ := zetaRoot) zetaRoot_prim_pow
  have e : 2 ^ (6 + 1) * (6 + 2) - 1 = 1023 := by norm_num
  rw [e] at h
  first
    | exact h
    | (rw [realSubfield_eq]; exact h)

/-- Proof of the formerly assumed root discriminant formula for the real field of conductor
`2 ^ 9`: `rootDiscr = 2 ^ (8 - 1 / 128)`. -/
theorem discriminant512 : Discriminant512 := by
  haveI := isCyc512_pow
  have h := Pow2.rootDiscr_realSub (j := 6) (L := CycField) (ζ := zetaRoot) zetaRoot_prim_pow
  have e : (((2 ^ (6 + 1) * (6 + 2) - 1 : ℕ) : ℝ) / ((2 ^ (6 + 1) : ℕ) : ℝ)) = 8 - 1 / 128 := by
    norm_num
  rw [e] at h
  unfold Discriminant512
  first
    | exact h
    | (rw [realSubfield_eq]; exact h)

/-- [2, Section 6, Section 7] with the root discriminant formula proved. -/
lemma denominator512_lower' :
    0.1863 < classDenom realSubfield 8.7 primes512 :=
  denominator512_lower discriminant512

/-- Corollary E. The class number of the real field of conductor 512 is less than 147. -/
theorem corollaryE' (hERH : ERHTotallyReal) (hFE : DedekindFunctionalEquation)
    (hEF : GaussianExplicitFormula)
    (hK : HilbertClassFieldExists realSubfield) (hD : HilbertClassFieldData realSubfield)
    (hsp : PrincipalSplitting realSubfield) (hp : PrincipalPrimes512) :
    classNumber realSubfield < 147 :=
  corollaryE hERH hFE hEF hK hD hsp discriminant512 hp

/-- The discriminant statement fails for the neighbouring exponent. -/
lemma natAbs_discr_realSubfield_ne : (NumberField.discr realSubfield).natAbs ≠ 2 ^ 1022 := by
  intro h
  rw [natAbs_discr_realSubfield] at h
  have h2 := Nat.pow_right_injective (le_refl 2) h
  omega

instance cycPow2 (j : ℕ) :
    IsCyclotomicExtension {2 ^ (j + 2 + 1)} ℚ (CyclotomicField (2 ^ (j + 2 + 1)) ℚ) :=
  CyclotomicField.isCyclotomicExtension _ ℚ

/-- Conductor `2 ^ 3`: the real subfield is `ℚ(√2)` of discriminant `8`. -/
lemma disc_conductor8 :
    (NumberField.discr (Pow2.realSub (IsCyclotomicExtension.zeta (2 ^ (0 + 2 + 1)) ℚ
      (CyclotomicField (2 ^ (0 + 2 + 1)) ℚ)))).natAbs = 2 ^ 3 :=
  (Pow2.natAbs_discr_realSub (j := 0)
    (IsCyclotomicExtension.zeta_spec (2 ^ (0 + 2 + 1)) ℚ
      (CyclotomicField (2 ^ (0 + 2 + 1)) ℚ))).trans (by norm_num)

/-- Conductor `2 ^ 4`: the real subfield has discriminant `2 ^ 11`. -/
lemma disc_conductor16 :
    (NumberField.discr (Pow2.realSub (IsCyclotomicExtension.zeta (2 ^ (1 + 2 + 1)) ℚ
      (CyclotomicField (2 ^ (1 + 2 + 1)) ℚ)))).natAbs = 2 ^ 11 :=
  (Pow2.natAbs_discr_realSub (j := 1)
    (IsCyclotomicExtension.zeta_spec (2 ^ (1 + 2 + 1)) ℚ
      (CyclotomicField (2 ^ (1 + 2 + 1)) ℚ))).trans (by norm_num)

end Weber512
