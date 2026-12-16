import Mathlib
import Targets.LatDefs
import CycB

/-!
# Unit T12_L9_a: Lemma 9 (a prime of small norm), the prime ideal

Mathematics.  For `c ≥ 3` and `E ≅ Q(ζ_c)^+` (`E = Q(θ_1)`, `θ_1 = ζ_c + ζ_c^{-1}`, `O_E = Z[θ_1]` by `RingIntReal`), assume
the least prime in an arithmetic progression ([3, 4]) (`CycB.LinnikLeastPrime C L`: a prime `ℓ ≡ 1 mod c`, `ℓ ≤ C c^L`).  Then `ℓ` splits completely in
`Q(ζ_c)`, hence in `E`; with `a ∈ F_ℓ^*` of order `c` and `α = a + a^{-1}`, the ideal `p = (ℓ, θ_1 - α)` of `O_E` is
maximal with `O_E / p ≅ F_ℓ`.  Proof: README, Lemma 9 (existence part).  `CycB.lemma9` is the case `O_E` replaced
by `Z[θ_1]` in the abstract model `AdjoinRoot`; this unit states it for the ring of integers of `E`.
-/

open Targets NumberField CycB Polynomial

namespace Targets

section L9

variable (c : ℕ)

lemma zetaC_prim (hc : 0 < c) : IsPrimitiveRoot (zetaC c) c :=
  Complex.isPrimitiveRoot_exp c hc.ne'

/-- The evaluation `Z[x]/(Φ_c) → ℂ`, `x ↦ ζ_c`. -/
noncomputable def psiC (hc : 0 < c) : Zc c →+* ℂ :=
  AdjoinRoot.lift (Int.castRingHom ℂ) (zetaC c) (by
    have h := (zetaC_prim c hc)
    rw [Polynomial.cyclotomic_eq_minpoly h hc]
    have := minpoly.aeval ℤ (zetaC c)
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this)

lemma psiC_root (hc : 0 < c) : psiC c hc (AdjoinRoot.root _) = zetaC c := by
  simp [psiC]

lemma psiC_injective (hc : 0 < c) : Function.Injective (psiC c hc) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  have h1 : Polynomial.aeval (zetaC c) p = 0 := by
    have : psiC c hc (AdjoinRoot.mk _ p) = Polynomial.eval₂ (Int.castRingHom ℂ) (zetaC c) p := by
      simp [psiC, AdjoinRoot.lift_mk]
    rw [this] at hx
    simpa [Polynomial.aeval_def] using hx
  have h2 : minpoly ℤ (zetaC c) ∣ p := minpoly.isIntegrallyClosed_dvd
    ((zetaC_prim c hc).isIntegral hc) h1
  rw [← Polynomial.cyclotomic_eq_minpoly (zetaC_prim c hc) hc] at h2
  exact AdjoinRoot.mk_eq_zero.mpr h2

lemma psiC_theta1 (hc : 0 < c) : psiC c hc (theta1 c) = zetaC c + (zetaC c)⁻¹ := by
  have hz := zetaC_prim c hc
  have hinv : (zetaC c) ^ (c - 1) = (zetaC c)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have : (zetaC c) ^ (c - 1) * zetaC c = (zetaC c) ^ c := by
      rw [← pow_succ, Nat.sub_add_cancel hc]
    rw [this]; exact hz.pow_eq_one
  simp [theta1, psiC_root, hinv]

lemma map_OE (hc : 0 < c) :
    (OE c).map (psiC c hc) = Subring.closure {zetaC c + (zetaC c)⁻¹} := by
  unfold OE
  rw [RingHom.map_closure]
  simp [psiC_theta1]

/-- The ring of integers of `Q(ζ_c)^+`, given `RingIntReal`, is `Z[θ]`. -/
lemma ringInt_equiv_closure (hR : RingIntReal) (hc : 0 < c) (F : Type) [Field F] [NumberField F]
    (e : F ≃ₐ[ℚ] Eplus c) : Nonempty (𝓞 F ≃+* Subring.closure ({thetaE c} : Set (Eplus c))) := by
  have hθ : IsIntegral ℤ (thetaE c) := by
    have hz : IsIntegral ℤ (zetaC c) := (zetaC_prim c hc).isIntegral hc
    have h1 : IsIntegral ℤ (zetaC c + (zetaC c)⁻¹) := by
      have : (zetaC c)⁻¹ = (zetaC c) ^ (c - 1) := by
        apply eq_comm.mp
        apply eq_inv_of_mul_eq_one_left
        have : (zetaC c) ^ (c - 1) * zetaC c = (zetaC c) ^ c := by
          rw [← pow_succ, Nat.sub_add_cancel hc]
        rw [this]; exact (zetaC_prim c hc).pow_eq_one
      rw [this]; exact hz.add (hz.pow _)
    have hinj : Function.Injective ((Eplus c).val : Eplus c → ℂ) := Subtype.val_injective
    exact (isIntegral_algHom_iff ((Eplus c).val.restrictScalars ℤ) hinj).mp h1
  let f0 : 𝓞 F →+* Eplus c := (e.toRingEquiv).toRingHom.comp (algebraMap (𝓞 F) F)
  have hmem : ∀ x : 𝓞 F, f0 x ∈ Subring.closure ({thetaE c} : Set (Eplus c)) := by
    intro x
    have hi : IsIntegral ℤ (f0 x) := by
      have := x.isIntegral_coe
      exact this.map (e.toRingEquiv.toRingHom.toIntAlgHom)
    have := hR c (f0 x) hi
    rw [Algebra.adjoin_int] at this
    exact this
  let f1 : 𝓞 F →+* Subring.closure ({thetaE c} : Set (Eplus c)) := f0.codRestrict _ hmem
  refine ⟨RingEquiv.ofBijective f1 ⟨?_, ?_⟩⟩
  · intro x y hxy
    have : f0 x = f0 y := congrArg Subtype.val hxy
    exact Subtype.val_injective (e.toRingEquiv.injective this)
  · rintro ⟨y, hy⟩
    have hyi : IsIntegral ℤ y := by
      have hs : Subring.closure ({thetaE c} : Set (Eplus c)) ≤
          (integralClosure ℤ (Eplus c)).toSubring := by
        rw [Subring.closure_le]
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst hz
        exact hθ
      exact hs hy
    have hx : IsIntegral ℤ (e.symm y) := hyi.map (e.symm.toRingEquiv.toRingHom.toIntAlgHom)
    refine ⟨⟨e.symm y, hx⟩, ?_⟩
    apply Subtype.val_injective
    show e (e.symm y) = y
    simp

lemma OE_equiv_closure (hc : 0 < c) :
    Nonempty (OE c ≃+* Subring.closure ({thetaE c} : Set (Eplus c))) := by
  have hinj : Function.Injective ((Eplus c).val.toRingHom : Eplus c →+* ℂ) := Subtype.val_injective
  have h : (OE c).map (psiC c hc) =
      (Subring.closure ({thetaE c} : Set (Eplus c))).map (Eplus c).val.toRingHom := by
    rw [map_OE c hc, RingHom.map_closure]
    congr 1
    simp [thetaE]
  exact ⟨(Subring.equivMapOfInjective _ _ (psiC_injective c hc)).trans
    ((RingEquiv.subringCongr h).trans (Subring.equivMapOfInjective _ _ hinj).symm)⟩

end L9

theorem lemma9_prime_ideal (C L : ℕ) (hLin : CycB.LinnikLeastPrime C L) (hR : RingIntReal) (c : ℕ) (hc : 3 ≤ c)
    (F : Type) [Field F] [NumberField F] (e : F ≃ₐ[ℚ] Eplus c) :
    ∃ (p : Ideal (𝓞 F)) (ℓ : ℕ), p.IsMaximal ∧ ℓ.Prime ∧ ℓ ≤ C * c ^ L ∧ ℓ ≡ 1 [MOD c] ∧
      Nonempty ((𝓞 F ⧸ p) ≃+* ZMod ℓ) := by
  have hc0 : 0 < c := by omega
  obtain ⟨ℓ, hℓ, hle, hmod, I, hI, ⟨q⟩⟩ := CycB.lemma9 C L hLin c hc
  obtain ⟨e1⟩ := ringInt_equiv_closure c hR hc0 F e
  obtain ⟨e2⟩ := OE_equiv_closure c hc0
  let eq : 𝓞 F ≃+* OE c := e1.trans e2.symm
  refine ⟨I.comap (eq : 𝓞 F →+* OE c), ℓ, ?_, hℓ, hle, hmod, ?_⟩
  · exact Ideal.comap_isMaximal_of_surjective _ eq.surjective
  · exact ⟨(Ideal.quotientEquiv (I.comap (eq : 𝓞 F →+* OE c)) I eq
      (Ideal.map_comap_of_surjective _ eq.surjective I).symm).trans q⟩

/-- Non-vacuity: for `c = 7` the least prime `ℓ ≡ 1 mod 7` is `29`, and `29 ≤ C c^L` for admissible `C, L`; the primes
`2, 3, 5, ..., 23` are not `≡ 1 mod 7`, so the residue field `F_ℓ` of the lemma needs `ℓ ≡ 1 mod c`. -/
theorem lemma9_prime_ideal_content :
    Nat.Prime 29 ∧ 29 ≡ 1 [MOD 7] ∧ (∀ ℓ < 29, ℓ.Prime → ¬ ℓ ≡ 1 [MOD 7]) := by
  refine ⟨by norm_num, by decide, ?_⟩
  intro ℓ hℓ hp hm
  interval_cases ℓ <;> first | (revert hm; decide) | (revert hp; norm_num)

end Targets
