import Mathlib

open NumberField IsDedekindDomain Ideal

namespace U13W1

/-- In a Galois number field, a rational prime not dividing the discriminant, for which some
principal ideal has absolute norm `p`, splits into `[K : ℚ]` principal prime ideals of norm `p`. -/
theorem split_of_norm (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (p : ℕ) (hp : p.Prime)
    (hdisc : ¬ (p : ℤ) ∣ NumberField.discr K) (α : 𝓞 K)
    (hα : Ideal.absNorm (Ideal.span {α}) = p) :
    ∃ t : Finset (HeightOneSpectrum (𝓞 K)), t.card = Module.finrank ℚ K ∧
      ∀ P ∈ t, Ideal.absNorm P.asIdeal = p ∧ Submodule.IsPrincipal P.asIdeal := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hPprime : (Ideal.span {α}).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by rw [hα]; exact hp)
  have hmem : (p : 𝓞 K) ∈ Ideal.span {α} := by
    have := Ideal.absNorm_mem (Ideal.span {α})
    rw [hα] at this
    simpa using this
  have hlies : (Ideal.span {α}).LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hPprime.ne_top' hpZ).mpr (by simpa using hmem)
  have hP0 : Ideal.span {α} ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hα; exact hp.ne_zero hα.symm
  have hpI : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ
  haveI : IsGaloisGroup (K ≃ₐ[ℚ] K) ℤ (𝓞 K) := IsGaloisGroup.of_isFractionRing (K ≃ₐ[ℚ] K) ℤ (𝓞 K) ℚ K
  have hmain := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(p : ℤ)}) (𝓞 K) (K ≃ₐ[ℚ] K)
  have he : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) = 1 := by
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) (Ideal.span {α}) (K ≃ₐ[ℚ] K)]
    exact Algebra.IsUnramifiedIn.ramificationIdx_eq_one
      ((NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hpZ).mp hdisc) hlies
  have hf : (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) = 1 := by
    rw [Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) (Ideal.span {α}) (K ≃ₐ[ℚ] K)]
    have h1 := Ideal.pow_inertiaDeg p (Ideal.span {α})
    rw [hα] at h1
    exact Nat.pow_right_injective hp.two_le (by simpa using h1)
  have hcard : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = Module.finrank ℚ K := by
    rw [he, hf, IsGaloisGroup.card_eq_finrank (K ≃ₐ[ℚ] K) ℚ K] at hmain
    simpa using hmain
  have hfin : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).Finite :=
    Algebra.QuasiFinite.finite_primesOver _
  have hp0 : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    simpa using hpZ.ne_zero
  have hinj : Function.Injective (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) :=
    fun v w h => HeightOneSpectrum.ext h
  set T : Set (HeightOneSpectrum (𝓞 K)) :=
    (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) ⁻¹'
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)) with hT
  have hTfin : T.Finite := hfin.preimage (hinj.injOn)
  have hrange : Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) ⊆
      Set.range (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) := by
    intro Q hQ
    haveI : Q.IsPrime := hQ.1
    haveI : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ.2
    exact ⟨⟨Q, hQ.1, Ideal.ne_bot_of_liesOver_of_ne_bot hp0 Q⟩, rfl⟩
  have hTcard : T.ncard = Module.finrank ℚ K := by
    rw [hT, Set.ncard_preimage_of_injective_subset_range hinj hrange, hcard]
  refine ⟨hTfin.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card T hTfin, hTcard]
  · intro v hv
    have hvS : v.asIdeal ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) := by
      simpa [hT] using hv
    haveI : v.asIdeal.IsPrime := hvS.1
    haveI : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hvS.2
    have hfv : v.asIdeal.inertiaDeg ℤ = 1 := by
      have h2 := Ideal.inertiaDeg_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) (Ideal.span {α})
        v.asIdeal (K ≃ₐ[ℚ] K)
      rw [← h2]
      have h1 := Ideal.pow_inertiaDeg p (Ideal.span {α})
      rw [hα] at h1
      exact Nat.pow_right_injective hp.two_le (by simpa using h1)
    refine ⟨?_, ?_⟩
    · have h1 := Ideal.pow_inertiaDeg p v.asIdeal
      rw [hfv] at h1
      simpa using h1.symm
    · obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)})
        (Ideal.span {α}) v.asIdeal (K ≃ₐ[ℚ] K)
      refine ⟨⟨σ • α, ?_⟩⟩
      rw [← hσ]
      show _ = Ideal.span {σ • α}
      rw [Ideal.smul_closure, Set.smul_set_singleton]

end U13W1
