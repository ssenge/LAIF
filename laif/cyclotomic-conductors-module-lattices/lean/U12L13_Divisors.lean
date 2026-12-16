import Mathlib

/-!
# Ideals dividing a nonzero ideal of a Dedekind domain

In a Dedekind domain `A` the ideals dividing a nonzero ideal `I` correspond bijectively to the
exponent vectors `k` with `k P ≤ e P`, where `P` runs over the prime factors of `I` and `e P` is the
multiplicity of `P` in `I`.  Consequently a multiplicative sum over the divisors is a product of
geometric-type sums, and the number of divisors is `∏ (e P + 1)`.
-/

open Finset

namespace U12L13

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [DecidableEq (Ideal A)]

open UniqueFactorizationMonoid

/-- The prime factors of an ideal. -/
noncomputable def pf (I : Ideal A) : Finset (Ideal A) := (normalizedFactors I).toFinset

/-- The multiplicity of a prime factor. -/
noncomputable def mult (I : Ideal A) (P : Ideal A) : ℕ := (normalizedFactors I).count P

/-- The ideal with exponent vector `k` on the prime factors of `I`. -/
noncomputable def expIdeal (I : Ideal A) (k : pf I → ℕ) : Ideal A := ∏ P : pf I, (P : Ideal A) ^ k P

lemma prime_of_mem_pf {I : Ideal A} {P : Ideal A} (hP : P ∈ pf I) : Prime P := by
  have : P ∈ normalizedFactors I := Multiset.mem_toFinset.1 hP
  exact prime_of_normalized_factor P this

lemma expIdeal_eq_prod (I : Ideal A) (k : pf I → ℕ) :
    expIdeal I k = (∑ P : pf I, Multiset.replicate (k P) (P : Ideal A)).prod := by
  unfold expIdeal
  rw [Multiset.prod_sum]
  simp [Multiset.prod_replicate]

lemma count_sum_replicate (I : Ideal A) (k : pf I → ℕ) (Q : pf I) :
    (∑ P : pf I, Multiset.replicate (k P) (P : Ideal A)).count (Q : Ideal A) = k Q := by
  rw [Multiset.count_sum']
  rw [Finset.sum_eq_single Q]
  · simp
  · intro P _ hPQ
    rw [Multiset.count_replicate]
    have : (P : Ideal A) ≠ Q := fun h => hPQ (Subtype.ext h)
    simp [this]
  · simp

lemma nf_expIdeal (I : Ideal A) (k : pf I → ℕ) :
    normalizedFactors (expIdeal I k) = ∑ P : pf I, Multiset.replicate (k P) (P : Ideal A) := by
  rw [expIdeal_eq_prod]
  apply normalizedFactors_prod_of_prime
  intro p hp
  rw [Multiset.mem_sum] at hp
  obtain ⟨P, _, hp⟩ := hp
  rw [Multiset.eq_of_mem_replicate hp]
  exact prime_of_mem_pf P.2

lemma count_nf_expIdeal (I : Ideal A) (k : pf I → ℕ) (Q : pf I) :
    (normalizedFactors (expIdeal I k)).count (Q : Ideal A) = k Q := by
  rw [nf_expIdeal, count_sum_replicate]

lemma expIdeal_ne_bot (I : Ideal A) (k : pf I → ℕ) : expIdeal I k ≠ ⊥ := by
  unfold expIdeal
  change _ ≠ (0 : Ideal A)
  rw [Finset.prod_ne_zero_iff]
  intro P _
  exact pow_ne_zero _ (prime_of_mem_pf P.2).ne_zero

lemma expIdeal_injective (I : Ideal A) : Function.Injective (expIdeal I) := by
  intro k k' h
  funext Q
  rw [← count_nf_expIdeal I k Q, ← count_nf_expIdeal I k' Q, h]

lemma prod_pf_pow (I : Ideal A) (hI : I ≠ ⊥) :
    expIdeal I (fun P => mult I P) = I := by
  unfold expIdeal mult
  have h := Ideal.prod_normalizedFactors_eq_self hI
  conv_rhs => rw [← h]
  rw [Finset.prod_coe_sort (pf I) (fun P => P ^ (normalizedFactors I).count P), pf]
  exact (Finset.prod_multiset_count _).symm

/-- The exponent vectors bounded by the multiplicities. -/
noncomputable def box (I : Ideal A) : Finset (pf I → ℕ) :=
  Fintype.piFinset (fun P : pf I => Finset.range (mult I P + 1))

/-- The finite set of ideals dividing `I`. -/
noncomputable def divs (I : Ideal A) : Finset (Ideal A) := (box I).image (expIdeal I)

lemma mem_divs_of_dvd {I a : Ideal A} (hI : I ≠ ⊥) (ha : a ∣ I) : a ∈ divs I := by
  have ha0 : a ≠ ⊥ := fun h => hI (by simpa [h] using ha |> fun x => eq_bot_iff.2 (by
    obtain ⟨c, hc⟩ := ha; rw [hc, h]; simp))
  have hle := (dvd_iff_normalizedFactors_le_normalizedFactors ha0 hI).1 ha
  refine Finset.mem_image.2 ⟨fun P : pf I => (normalizedFactors a).count (P : Ideal A), ?_, ?_⟩
  · unfold box
    rw [Fintype.mem_piFinset]
    intro P
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Multiset.le_iff_count.1 hle) P
  · have hsub : (normalizedFactors a).toFinset ⊆ pf I := by
      intro x hx
      exact Multiset.mem_toFinset.2 (Multiset.subset_of_le hle (Multiset.mem_toFinset.1 hx))
    unfold expIdeal
    conv_rhs => rw [← Ideal.prod_normalizedFactors_eq_self ha0, Finset.prod_multiset_count]
    rw [Finset.prod_coe_sort (pf I) (fun P => P ^ (normalizedFactors a).count P)]
    refine (Finset.prod_subset hsub ?_).symm
    intro x _ hx
    rw [Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h)), pow_zero]

lemma dvd_of_mem_divs {I a : Ideal A} (hI : I ≠ ⊥) (ha : a ∈ divs I) : a ∣ I := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
  have h0 := prod_pf_pow I hI
  unfold box at hk
  rw [Fintype.mem_piFinset] at hk
  have : expIdeal I k ∣ expIdeal I (fun P => mult I P) := by
    unfold expIdeal
    refine Finset.prod_dvd_prod_of_dvd _ _ fun P _ => pow_dvd_pow _ ?_
    have := hk P
    rw [Finset.mem_range] at this
    show k P ≤ mult I P
    omega
  rwa [h0] at this

theorem mem_divs_iff {I a : Ideal A} (hI : I ≠ ⊥) : a ∈ divs I ↔ a ∣ I :=
  ⟨dvd_of_mem_divs hI, mem_divs_of_dvd hI⟩

/-- The number of ideals dividing `I` is `∏ (e_P + 1)`. -/
theorem card_divs (I : Ideal A) : (divs I).card = ∏ P : pf I, (mult I P + 1) := by
  unfold divs
  rw [Finset.card_image_of_injective _ (expIdeal_injective I)]
  unfold box
  rw [Fintype.card_piFinset]
  simp

/-- A multiplicative sum over the ideals dividing `I` factors over the prime factors. -/
theorem sum_divs (I : Ideal A) {M : Type*} [CommSemiring M] (F : Ideal A → M)
    (hF : ∀ k : pf I → ℕ, F (expIdeal I k) = ∏ P : pf I, F ((P : Ideal A) ^ k P)) :
    ∑ a ∈ divs I, F a = ∏ P : pf I, ∑ j ∈ Finset.range (mult I P + 1), F ((P : Ideal A) ^ j) := by
  unfold divs
  rw [Finset.sum_image (fun x _ y _ h => expIdeal_injective I h)]
  unfold box
  exact (Finset.sum_congr rfl (fun k _ => hF k)).trans
    (Finset.prod_univ_sum (fun P : pf I => Finset.range (mult I P + 1))
    (fun P j => F ((P : Ideal A) ^ j))).symm

end U12L13
