import Mathlib
import U12L13_Mat
import U12L13_Divisors
import U12L13_Split

/-!
# Lemma 13(b), algebra: the proportion of invertible matrices over `R / q R`
-/

open Ideal NumberField RingOfIntegers Matrix

namespace U12L13

open UniqueFactorizationMonoid

lemma nInv_congr (d : ℕ) {S T : Type*} [CommRing S] [CommRing T] (e : S ≃+* T) :
    nInv d S = nInv d T := by
  unfold nInv
  refine Nat.card_congr ((e.mapMatrix (m := Fin d)).toEquiv.subtypeEquiv (fun A => ?_))
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  have : (e.mapMatrix (m := Fin d) A).det = e A.det := by
    have := RingHom.map_det (e : S →+* T) A
    exact this.symm
  show IsUnit A.det ↔ IsUnit ((e.mapMatrix (m := Fin d)) A).det
  rw [this]
  exact (MulEquiv.isUnit_map (e : S ≃* T)).symm

variable (K : Type*) [Field K] [NumberField K]

/-- The product of the prime factors of `I`. -/
noncomputable def radProd (I : Ideal (𝓞 K)) : Ideal (𝓞 K) := ∏ P : pf I, (P : Ideal (𝓞 K))

variable {K}

lemma mult_pos {I : Ideal (𝓞 K)} (P : pf I) : 1 ≤ mult I P := by
  have h : (P : Ideal (𝓞 K)) ∈ normalizedFactors I := Multiset.mem_toFinset.1 P.2
  exact Multiset.count_pos.2 h

lemma le_radProd {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : I ≤ radProd K I := by
  have h0 := prod_pf_pow I hI
  have h1 : ∀ P : pf I, (P : Ideal (𝓞 K)) ∣ (P : Ideal (𝓞 K)) ^ mult I P :=
    fun P => dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (mult_pos P))
  have : radProd K I ∣ expIdeal I (fun P => mult I P) :=
    Finset.prod_dvd_prod_of_dvd _ _ (fun P _ => h1 P)
  rw [h0] at this
  exact Ideal.dvd_iff_le.1 this

lemma radProd_pow_le {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ N : ℕ, radProd K I ^ N ≤ I := by
  have h0 := prod_pf_pow I hI
  refine ⟨Finset.univ.sup (fun P : pf I => mult I P), ?_⟩
  have : expIdeal I (fun P => mult I P) ∣ radProd K I ^ (Finset.univ.sup (fun P : pf I => mult I P)) := by
    unfold radProd expIdeal
    rw [← Finset.prod_pow]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun P _ => pow_dvd_pow _ ?_)
    exact Finset.le_sup (f := fun P : pf I => mult I P) (Finset.mem_univ P)
  rw [h0] at this
  exact Ideal.dvd_iff_le.1 this

/-- Chinese remainder theorem for the product of the prime factors. -/
noncomputable def crtRad (I : Ideal (𝓞 K)) :
    (𝓞 K ⧸ radProd K I) ≃+* ∀ P : pf I, 𝓞 K ⧸ (P : Ideal (𝓞 K)) := by
  refine (IsDedekindDomain.quotientEquivPiOfFinsetProdEq (s := pf I) (radProd K I)
    (fun P => P) (fun _ => 1) (fun P hP => prime_of_mem_pf hP) (fun P _ Q _ h => h) ?_).trans
    (RingEquiv.piCongrRight (fun P => Ideal.quotEquivOfEq (pow_one _)))
  simp only [pow_one]
  unfold radProd
  exact (Finset.prod_coe_sort (pf I) (fun P => P)).symm

lemma isMaximal_of_mem_pf {I : Ideal (𝓞 K)} (P : pf I) : (P : Ideal (𝓞 K)).IsMaximal := by
  have hp := prime_of_mem_pf P.2
  exact (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero

lemma card_quot_eq_absNorm (P : Ideal (𝓞 K)) : Nat.card (𝓞 K ⧸ P) = absNorm P := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem inv_ratio {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (d : ℕ) :
    (nInv d (𝓞 K ⧸ I) : ℝ) / (Nat.card (𝓞 K ⧸ I) : ℝ) ^ (d * d) =
      ∏ P : pf I, ∏ l ∈ Finset.Icc 1 d, (1 - 1 / ((absNorm (P : Ideal (𝓞 K)) : ℕ) : ℝ) ^ l) := by
  classical
  haveI : Finite (𝓞 K ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI
  have hle := le_radProd hI
  obtain ⟨N, hN⟩ := radProd_pow_le hI
  set J := radProd K I with hJ
  let f : 𝓞 K ⧸ I →+* 𝓞 K ⧸ J := Ideal.Quotient.factor hle
  have hsurj : Function.Surjective f := Ideal.Quotient.factor_surjective hle
  haveI : Finite (𝓞 K ⧸ J) := Finite.of_surjective f hsurj
  have hnil : ∀ x, f x = 0 → IsNilpotent x := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy : y ∈ J := by
      have : Ideal.Quotient.mk J y = 0 := hx
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    refine ⟨N, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hN (Ideal.pow_mem_pow hy N)
  have h := nInv_mul_card d f hsurj hnil
  have hS : (0:ℝ) < Nat.card (𝓞 K ⧸ I) := by exact_mod_cast Nat.card_pos
  have hS' : (0:ℝ) < Nat.card (𝓞 K ⧸ J) := by exact_mod_cast Nat.card_pos
  have h' : (nInv d (𝓞 K ⧸ I) : ℝ) / (Nat.card (𝓞 K ⧸ I) : ℝ) ^ (d * d) =
      (nInv d (𝓞 K ⧸ J) : ℝ) / (Nat.card (𝓞 K ⧸ J) : ℝ) ^ (d * d) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast h
  rw [h']
  -- Chinese remainder theorem
  let e := crtRad I
  haveI : ∀ P : pf I, (P : Ideal (𝓞 K)).IsMaximal := fun P => isMaximal_of_mem_pf P
  haveI : ∀ P : pf I, Finite (𝓞 K ⧸ (P : Ideal (𝓞 K))) := fun P =>
    Ideal.finiteQuotientOfFreeOfNeBot _ (prime_of_mem_pf P.2).ne_zero
  have hn1 : nInv d (𝓞 K ⧸ J) = ∏ P : pf I, nInv d (𝓞 K ⧸ (P : Ideal (𝓞 K))) := by
    rw [nInv_congr d e, nInv_pi]
  have hn2 : Nat.card (𝓞 K ⧸ J) = ∏ P : pf I, Nat.card (𝓞 K ⧸ (P : Ideal (𝓞 K))) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_pi]
  rw [hn1, hn2]
  push_cast
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro P _
  letI : Field (𝓞 K ⧸ (P : Ideal (𝓞 K))) := Ideal.Quotient.field _
  letI : Fintype (𝓞 K ⧸ (P : Ideal (𝓞 K))) := Fintype.ofFinite _
  have := nInv_field_ratio d (𝓞 K ⧸ (P : Ideal (𝓞 K)))
  rw [Nat.card_eq_fintype_card, ← card_quot_eq_absNorm, Nat.card_eq_fintype_card]
  exact this

end U12L13
