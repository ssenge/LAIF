import U13X_Main
import U13M1_Main
import Row.Field
import U13W1_Elem
import U13W1_Split
import U13W1_Cert32
import U13W1_CertBad
import U13W1_Vec
import U13W1_Cert0
import U13W1_Cert1
import U13W1_Cert2
import U13W1_Cert3
import U13W1_Cert4
import U13W1_Cert5
import U13W1_Cert6
import U13W1_Cert7
import U13W1_Cert8
import U13W1_Cert9

open NumberField

namespace Weber512

open Pow2 in
/-- Generic form: in the real subfield of conductor `2 ^ (j + 3)`, an element given by integer
coefficients of prime norm `p`, with `p` odd, gives complete principal splitting of `p`. -/
theorem splits_generic {j : ℕ} {L : Type} [Field L] [NumberField L]
    [IsCyclotomicExtension {2 ^ (j + 2 + 1)} ℚ L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ (2 ^ (j + 2 + 1)))
    (hexp : 3 ^ (2 ^ j) % 2 ^ (j + 2 + 1) = 2 ^ (j + 2) + 1)
    (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (a : List ℤ) (ha : a.length ≤ 2 ^ (j + 2) + 1)
    (c : ℤ) (n : ℕ)
    (hc : U13W1.liter (2 ^ (j + 2)) 3 (j + 1) (U13W1.alphaList (2 ^ (j + 2)) a) =
      c :: List.replicate n 0)
    (hcp : c.natAbs = p) : SplitsPrincipally (realSub ζ) p := by
  haveI := U13W1.isGalois_realSub hζ
  obtain ⟨x, hx, -⟩ := U13W1.exists_elem hζ hexp a ha c n hc
  have hα : Ideal.absNorm (Ideal.span {x}) = p := by
    rw [Ideal.absNorm_span_singleton]
    have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = c := by
      rw [Algebra.coe_norm_int]; exact hx
    have h2 : Algebra.norm ℤ x = c := by exact_mod_cast h1
    rw [h2, hcp]
  have hdisc : ¬ (p : ℤ) ∣ NumberField.discr (realSub ζ) := by
    intro h
    have h1 : p ∣ (NumberField.discr (realSub ζ)).natAbs := Int.natCast_dvd.mp h
    rw [natAbs_discr_realSub hζ] at h1
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h1)
    exact hodd this
  obtain ⟨t, ht, ht'⟩ := U13W1.split_of_norm (realSub ζ) p hp hdisc x hα
  exact ⟨t, ht, fun P hP => by
    obtain ⟨h1, h2⟩ := ht' P hP
    exact ⟨h1, h2⟩⟩

/-- An algebraic integer of the real subfield of conductor `512`, given by integer
coefficients, with prescribed norm. -/
theorem exists_elem512 (a : List ℤ) (ha : a.length ≤ 257) (c : ℤ) (n : ℕ)
    (hc : U13W1.liter 256 3 7 (U13W1.alphaList 256 a) = c :: List.replicate n 0) :
    ∃ x : 𝓞 realSubfield, Algebra.norm ℚ (x : realSubfield) = c ∧
      ((x : realSubfield) : CycField) = U13W1.ev zetaRoot (U13W1.alphaList 256 a) := by
  haveI := isCyc512_pow
  have hexp : 3 ^ (2 ^ 6) % 2 ^ (6 + 2 + 1) = 2 ^ (6 + 2) + 1 := by norm_num
  exact U13W1.exists_elem (j := 6) (L := CycField) (ζ := zetaRoot) zetaRoot_prim_pow hexp a
    (by norm_num; exact ha) c n (by norm_num; exact hc)

/-- An element given by integer coefficients of norm of absolute value an odd prime `p` makes
`p` split completely into principal primes of norm `p` in conductor `512`. -/
theorem splits_of_cert (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (a : List ℤ) (ha : a.length ≤ 257)
    (c : ℤ) (n : ℕ) (hc : U13W1.liter 256 3 7 (U13W1.alphaList 256 a) = c :: List.replicate n 0)
    (hcp : c.natAbs = p) : SplitsPrincipally realSubfield p := by
  haveI := isCyc512_pow
  have hexp : 3 ^ (2 ^ 6) % 2 ^ (6 + 2 + 1) = 2 ^ (6 + 2) + 1 := by norm_num
  exact splits_generic (j := 6) (L := CycField) (ζ := zetaRoot) zetaRoot_prim_pow hexp p hp hodd a
    (by norm_num; exact ha) c n (by norm_num; exact hc) hcp

/-- [2, Lemma 7.1 and Section 7]: the ten primes of residue class `1` or `-1` modulo `512`
split completely into principal prime ideals of norm `p` in the real subfield of conductor
`512`. -/
theorem principalPrimes512 : PrincipalPrimes512 := by
  intro p hp
  have hpr := primes512_prime p hp
  simp only [primes512, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact splits_of_cert _ (by norm_num) (by norm_num) (U13W1.vecA 0) (by decide +kernel) (-3583) 255 U13W1.cert0 (by norm_num)
  · exact splits_of_cert _ (by norm_num) (by norm_num) (U13W1.vecA 1) (by decide +kernel) (-5119) 255 U13W1.cert1 (by norm_num)
  · exact splits_of_cert _ (by norm_num) (by norm_num) (U13W1.vecA 2) (by decide +kernel) (6143) 255 U13W1.cert2 (by norm_num)
  · exact splits_of_cert _ (by norm_num) (by norm_num) (U13W1.vecA 3) (by decide +kernel) (7681) 255 U13W1.cert3 (by norm_num)
  · exact splits_of_cert _ (by norm_num) (by norm_num) (U13W1.vecA 4) (by decide +kernel) (-8191) 255 U13W1.cert4 (by norm_num)
  · exact splits_of_cert _ (by norm_num) (by norm_num) (U13W1.vecA 5) (by decide +kernel) (10753) 255 U13W1.cert5 (by norm_num)
  · exact splits_of_cert _ (by norm_num) (by norm_num) (U13W1.vecA 6) (by decide +kernel) (-11777) 255 U13W1.cert6 (by norm_num)
  · exact splits_of_cert _ (by norm_num) (by norm_num) (U13W1.vecA 7) (by decide +kernel) (12289) 255 U13W1.cert7 (by norm_num)
  · exact splits_of_cert _ (by norm_num) (by norm_num) (U13W1.vecA 8) (by decide +kernel) (-12799) 255 U13W1.cert8 (by norm_num)
  · exact splits_of_cert _ (by norm_num) (by norm_num) (U13W1.vecA 9) (by decide +kernel) (13313) 255 U13W1.cert9 (by norm_num)



/-- The cyclotomic field of conductor `32`. -/
abbrev L32 : Type := CyclotomicField 32 ℚ

instance inst32 : IsCyclotomicExtension {32} ℚ L32 := CyclotomicField.isCyclotomicExtension 32 ℚ

lemma isCyc32 : IsCyclotomicExtension {2 ^ (2 + 2 + 1)} ℚ L32 := by
  first
    | exact CyclotomicField.isCyclotomicExtension 32 ℚ
    | simpa using CyclotomicField.isCyclotomicExtension 32 ℚ

/-- A primitive `32`nd root of unity. -/
noncomputable def ζ32 : L32 := IsCyclotomicExtension.zeta 32 ℚ L32

lemma ζ32_prim : IsPrimitiveRoot ζ32 (2 ^ (2 + 2 + 1)) := by
  first
    | exact IsCyclotomicExtension.zeta_spec 32 ℚ L32
    | simpa using IsCyclotomicExtension.zeta_spec 32 ℚ L32

/-- Non-vacuity: the same mechanism in conductor `32` (degree `8`), where the prime `31` splits
into principal primes of norm `31` via an explicit element of norm `-31`. -/
theorem splits_conductor32 : SplitsPrincipally (Pow2.realSub ζ32) 31 := by
  haveI := isCyc32
  have hexp : 3 ^ (2 ^ 2) % 2 ^ (2 + 2 + 1) = 2 ^ (2 + 2) + 1 := by norm_num
  exact splits_generic (j := 2) (L := L32) (ζ := ζ32) ζ32_prim hexp 31 (by norm_num) (by norm_num)
    U13W1.a32 (by decide) (-31) 15 (by norm_num; exact U13W1.cert32) (by norm_num)

/-- The element of the first vector has norm `-3583`. -/
theorem good_vector :
    ∃ x : 𝓞 realSubfield, ((x : realSubfield) : CycField) =
        U13W1.ev zetaRoot (U13W1.alphaList 256 (U13W1.vecA 0)) ∧
      Algebra.norm ℚ (x : realSubfield) = -3583 :=
  let ⟨x, hx, hx'⟩ := exists_elem512 (U13W1.vecA 0) (by decide +kernel) (-3583) 255 U13W1.cert0
  ⟨x, hx', hx⟩

/-- Failing case: raising the constant term of the first vector by one destroys the norm: it is
neither `3583` nor `-3583`. -/
theorem bad_vector :
    ∃ x : 𝓞 realSubfield, ((x : realSubfield) : CycField) =
        U13W1.ev zetaRoot (U13W1.alphaList 256 U13W1.aBad) ∧
      Algebra.norm ℚ (x : realSubfield) ≠ 3583 ∧ Algebra.norm ℚ (x : realSubfield) ≠ -3583 := by
  obtain ⟨x, hx, hx'⟩ := exists_elem512 U13W1.aBad (by decide +kernel) ((-44802948275319099559299210033425689709250716437743128366992455335621595867608727961774040278840984598969732007439502796743509841182166668260428571567871297067144260824059250790235386797569926966204642645676845754440877870847506824333172892254192 : ℤ)) 255 U13W1.certBad
  refine ⟨x, hx', ?_, ?_⟩ <;> rw [hx] <;> norm_num

/-- The norm of a prime above `p` is `p` and it is principal, for each `p` in the list. -/
theorem exists_principal_prime (p : ℕ) (hp : p ∈ primes512) :
    ∃ P : FinitePrime realSubfield, primeNorm P = p ∧ Submodule.IsPrincipal P.asIdeal := by
  obtain ⟨t, ht, h⟩ := principalPrimes512 p hp
  have : t.Nonempty := by
    rw [← Finset.card_pos, ht, finrank_realSubfield]; norm_num
  obtain ⟨P, hP⟩ := this
  exact ⟨P, h P hP⟩

end Weber512
