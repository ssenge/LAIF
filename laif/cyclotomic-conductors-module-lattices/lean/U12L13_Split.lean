import Mathlib
import U12L13_Divisors
open Ideal NumberField RingOfIntegers

/-!
# Primes of the cyclotomic ring above a rational prime
-/

namespace U12L13
variable (c : ℕ) [NeZero c] (K : Type*) [Field K] [NumberField K] [hK : IsCyclotomicExtension {c} ℚ K]
  (p : ℕ) [hp : Fact p.Prime]

local notation3 "𝒑" => (span {(p:ℤ)})

include hK in
theorem absNorm_primeOver (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver 𝒑] :
    absNorm P = p ^ (𝒑.inertiaDegIn (𝓞 K)) := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {c} ℚ K
  rw [Ideal.inertiaDegIn_eq_inertiaDeg 𝒑 P Gal(K/ℚ)]
  exact (Ideal.pow_inertiaDeg p P).symm

include hK in
theorem gef_eq : (primesOver 𝒑 (𝓞 K)).ncard *
    (𝒑.ramificationIdxIn (𝓞 K) * 𝒑.inertiaDegIn (𝓞 K)) = c.totient := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {c} ℚ K
  rw [Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn 𝒑 (𝓞 K) Gal(K/ℚ)]
  rw [IsGalois.card_aut_eq_finrank]
  exact IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos c))

/-- Splitting data of a rational prime `p` in `ℚ(ζ_c)`: with `m` the part of `c` prime to `p`,
`g f = φ(m)` and `p^f ≡ 1 mod m`. -/
theorem split_data :
    ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ (p ∣ c ∨ m = c) ∧
      (primesOver 𝒑 (𝓞 K)).ncard * 𝒑.inertiaDegIn (𝓞 K) = m.totient ∧
      p ^ (𝒑.inertiaDegIn (𝓞 K)) ≡ 1 [MOD m] := by
  have hgef := gef_eq c K p
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {c} ℚ K
  by_cases hpc : p ∣ c
  · obtain ⟨k, m, hm, hk⟩ : ∃ k m, ¬ p ∣ m ∧ c = p ^ (k+1) * m := by
      have hc0 : c ≠ 0 := NeZero.ne c
      refine ⟨c.factorization p - 1, c / p ^ c.factorization p, ?_, ?_⟩
      · exact Nat.not_dvd_ordCompl hp.out hc0
      · have h1 : 0 < c.factorization p := (hp.out.factorization_pos_of_dvd hc0 hpc)
        rw [Nat.sub_add_cancel h1]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd c p)).symm
    have hf := IsCyclotomicExtension.Rat.inertiaDegIn_eq c K hk hm
    have he := IsCyclotomicExtension.Rat.ramificationIdxIn_eq c K hk hm
    refine ⟨m, Nat.pos_of_ne_zero (fun h => by simp [h] at hk; exact NeZero.ne c hk), hm, Or.inl hpc, ?_, ?_⟩
    · have hcop : Nat.Coprime (p ^ (k+1)) m := (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hm))
      rw [hk, Nat.totient_mul hcop, Nat.totient_prime_pow_succ hp.out, he] at hgef
      have hpos : 0 < p ^ k * (p - 1) := Nat.mul_pos (pow_pos hp.out.pos _) (Nat.sub_pos_of_lt hp.out.one_lt)
      rw [mul_assoc] at hgef
      nlinarith [hgef]
    · rw [hf]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using pow_orderOf_eq_one (p : ZMod m))
  · have hf := IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hpc
    have he := IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hpc
    refine ⟨c, Nat.pos_of_ne_zero (NeZero.ne c), hpc, Or.inr rfl, ?_, ?_⟩
    · rw [he] at hgef; simpa using hgef
    · rw [hf]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using pow_orderOf_eq_one (p : ZMod c))

section Group
variable (K : Type*) [Field K] [NumberField K]

/-- The ideal `q R`. -/
noncomputable abbrev qI (q : ℕ) : Ideal (𝓞 K) := span {(q : 𝓞 K)}

lemma qI_ne_bot {q : ℕ} (hq : q ≠ 0) : qI K q ≠ ⊥ := by
  simp [qI, hq]

open Classical in
/-- Primes above `p` as a finset. -/
noncomputable def T (p : ℕ) : Finset (Ideal (𝓞 K)) :=
  if h : p.Prime then
    haveI : Fact p.Prime := ⟨h⟩
    (IsDedekindDomain.primesOver_finite (span {((p : ℕ) : ℤ)}) (𝓞 K)).toFinset
  else ∅

lemma mem_T {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)} :
    P ∈ T K p ↔ P.IsPrime ∧ P.LiesOver (span {((p : ℕ) : ℤ)}) := by
  unfold T
  rw [dif_pos hp]
  simp [Ideal.primesOver]

lemma exists_prime_of_under {q : ℕ} (hq : q ≠ 0) {P : Ideal (𝓞 K)} [hP : P.IsPrime]
    (hqP : (q : 𝓞 K) ∈ P) : ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ P.LiesOver (span {((p : ℕ) : ℤ)}) := by
  have hu : (P.under ℤ).IsPrime := Ideal.IsPrime.under ℤ P
  have hqu : (q : ℤ) ∈ P.under ℤ := by
    rw [Ideal.mem_comap]; simpa using hqP
  have hne : P.under ℤ ≠ ⊥ := fun h => by
    rw [h] at hqu; simp at hqu; exact hq hqu
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (P.under ℤ)).principal
  have hgp : Prime g := by
    rw [hg] at hu hne
    exact (Ideal.span_singleton_prime (by rintro rfl; simp at hne)).1 hu
  have hnat : g.natAbs.Prime := Int.prime_iff_natAbs_prime.1 hgp
  refine ⟨g.natAbs, hnat, ?_, ⟨?_⟩⟩
  · have : g ∣ (q : ℤ) := by
      rw [hg] at hqu; exact Ideal.mem_span_singleton.1 hqu
    exact Int.natAbs_dvd_natAbs.2 this |> fun h => by simpa using h
  · rw [hg]; exact Ideal.span_singleton_eq_span_singleton.2 (Int.associated_natAbs g).symm

lemma mem_pf_qI {q : ℕ} (hq : q ≠ 0) {P : Ideal (𝓞 K)} :
    P ∈ pf (qI K q) ↔ ∃ p ∈ q.primeFactors, P ∈ T K p := by
  have hI := qI_ne_bot K hq
  unfold pf
  rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hI]
  constructor
  · rintro ⟨hP, hle⟩
    have hqP : (q : 𝓞 K) ∈ P := hle (Ideal.mem_span_singleton_self _)
    obtain ⟨p, hp, hpq, hl⟩ := exists_prime_of_under K hq hqP
    exact ⟨p, Nat.mem_primeFactors.2 ⟨hp, hpq, hq⟩, (mem_T K hp).2 ⟨hP, hl⟩⟩
  · rintro ⟨p, hp, hT⟩
    have hpp := (Nat.mem_primeFactors.1 hp)
    obtain ⟨hP, hl⟩ := (mem_T K hpp.1).1 hT
    refine ⟨hP, ?_⟩
    rw [Ideal.span_singleton_le_iff_mem]
    have : (p : ℤ) ∈ P.under ℤ := by
      rw [← hl.over]; exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_comap] at this
    obtain ⟨r, hr⟩ := hpp.2.1
    have h2 : ((p : ℕ) : 𝓞 K) ∈ P := by simpa using this
    rw [hr]; push_cast
    exact Ideal.mul_mem_right _ _ h2

lemma T_disjoint {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (h : p ≠ p') : Disjoint (T K p) (T K p') := by
  rw [Finset.disjoint_left]
  intro P h1 h2
  obtain ⟨_, l1⟩ := (mem_T K hp).1 h1
  obtain ⟨_, l2⟩ := (mem_T K hp').1 h2
  have : span {((p : ℕ) : ℤ)} = span {((p' : ℕ) : ℤ)} := by rw [l1.over, l2.over]
  rw [Ideal.span_singleton_eq_span_singleton] at this
  have := Int.natAbs_eq_natAbs_iff.2 (Int.associated_iff.1 this) 
  simp at this
  exact h this

lemma prod_pf_qI {q : ℕ} (hq : q ≠ 0) {M : Type*} [CommMonoid M] (h : Ideal (𝓞 K) → M) :
    ∏ P : pf (qI K q), h P = ∏ p ∈ q.primeFactors, ∏ P ∈ T K p, h P := by
  rw [Finset.prod_coe_sort (pf (qI K q)) h]
  have : pf (qI K q) = q.primeFactors.biUnion (T K) := by
    ext P; rw [mem_pf_qI K hq]; simp
  rw [this, Finset.prod_biUnion]
  intro p hp p' hp' hne
  exact T_disjoint K (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hp') hne
end Group

end U12L13
