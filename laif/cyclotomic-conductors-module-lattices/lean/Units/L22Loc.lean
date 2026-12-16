import Mathlib

/-!
# Localization at the integers prime to `q`: a Dedekind domain with finitely many maximal ideals

For a Dedekind domain `A` and an ideal `I` with `A/I` finite and nontrivial, the localization of `A`
at the elements that are units modulo `I` is a principal ideal domain.
-/

open Polynomial

set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

namespace T12c

section Loc

variable {A : Type*} [CommRing A] (I : Ideal A)

/-- The elements of `A` that are units modulo `I`. -/
def unitsMod : Submonoid A := (IsUnit.submonoid (A ⧸ I)).comap (Ideal.Quotient.mk I)

theorem mem_unitsMod {s : A} : s ∈ unitsMod I ↔ IsUnit (Ideal.Quotient.mk I s) := Iff.rfl

theorem exists_inv_of_mem_unitsMod {s : A} (hs : s ∈ unitsMod I) : ∃ t : A, s * t - 1 ∈ I := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : A ⧸ I)
  refine ⟨t, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ht, map_one, ← hu]
  simp

theorem one_add_mem_unitsMod {x : A} (hx : x - 1 ∈ I) : x ∈ unitsMod I := by
  rw [mem_unitsMod]
  have : Ideal.Quotient.mk I x = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [this]; exact isUnit_one

variable [IsDomain A]

theorem unitsMod_le_nonZeroDivisors [Nontrivial (A ⧸ I)] : unitsMod I ≤ nonZeroDivisors A := by
  intro s hs
  apply mem_nonZeroDivisors_of_ne_zero
  rintro rfl
  have : IsUnit (Ideal.Quotient.mk I (0 : A)) := hs
  rw [map_zero] at this
  exact not_isUnit_zero this

variable [IsDedekindDomain A]

theorem finite_primes_localization [Finite (A ⧸ I)] [Nontrivial (A ⧸ I)] :
    {J : Ideal (Localization (unitsMod I)) | J.IsPrime}.Finite := by
  classical
  set S := unitsMod I
  -- primes of the localization inject into `{⊥} ∪ {P | I ≤ P}`
  let f : Ideal (Localization S) → Ideal A := fun J => J.under A
  have hinj : Set.InjOn f {J | J.IsPrime} := by
    intro J hJ J' hJ' h
    have h1 := IsLocalization.map_under S (Localization S) J
    have h2 := IsLocalization.map_under S (Localization S) J'
    rw [← h1, ← h2]
    exact congrArg _ h
  have hfin : {P : Ideal A | I ≤ P}.Finite := by
    have : Finite (Ideal (A ⧸ I)) := by
      refine Finite.of_injective (fun J : Ideal (A ⧸ I) => (J : Set (A ⧸ I))) ?_
      intro J J' h; exact SetLike.coe_injective h
    have hs : {P : Ideal A | I ≤ P} ⊆ Set.range (Ideal.comap (Ideal.Quotient.mk I)) := by
      intro P hP
      refine ⟨Ideal.map (Ideal.Quotient.mk I) P, ?_⟩
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
      refine le_antisymm ?_ le_sup_left
      refine sup_le le_rfl ?_
      rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]; exact hP
    exact (Set.finite_range _).subset hs
  refine Set.Finite.of_finite_image (f := f) ?_ hinj
  refine ((hfin.insert ⊥)).subset ?_
  rintro _ ⟨J, hJ, rfl⟩
  have hP : (f J).IsPrime := (IsLocalization.isPrime_iff_isPrime_disjoint S _ J).1 hJ |>.1
  have hdisj : Disjoint (S : Set A) (f J) := (IsLocalization.isPrime_iff_isPrime_disjoint S _ J).1 hJ |>.2
  by_cases h0 : f J = ⊥
  · exact Or.inl h0
  · right
    haveI : (f J).IsMaximal := Ideal.IsPrime.isMaximal hP h0
    by_contra hnot
    have hsup : f J ⊔ I = ⊤ := by
      refine (inferInstance : (f J).IsMaximal).out.2 _ (lt_of_le_of_ne le_sup_left ?_)
      intro h
      exact hnot (le_of_le_of_eq le_sup_right h.symm)
    have h1 : (1 : A) ∈ f J ⊔ I := hsup ▸ Submodule.mem_top
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 h1
    have hxS : x ∈ S := one_add_mem_unitsMod I (by
      have : x - 1 = -y := by rw [← hxy]; ring
      rw [this]; exact I.neg_mem hy)
    exact Set.disjoint_left.1 hdisj hxS hx

theorem isPrincipalIdealRing_localization [Finite (A ⧸ I)] [Nontrivial (A ⧸ I)] :
    IsPrincipalIdealRing (Localization (unitsMod I)) := by
  haveI : IsDomain (Localization (unitsMod I)) :=
    IsLocalization.isDomain_localization (unitsMod_le_nonZeroDivisors I)
  haveI : IsDedekindDomain (Localization (unitsMod I)) :=
    IsLocalization.isDedekindDomain A (unitsMod_le_nonZeroDivisors I) _
  exact IsPrincipalIdealRing.of_finite_primes (finite_primes_localization I)

end Loc

section Mod
variable {A : Type*} [CommRing A]

/-- The submodule `a N` of multiples of `a`. -/
def mulRange (a : A) (N : Type*) [AddCommGroup N] [Module A N] : Submodule A N :=
  LinearMap.range (LinearMap.lsmul A N a)

theorem mem_mulRange {N : Type*} [AddCommGroup N] [Module A N] {a : A} {x : N} :
    x ∈ mulRange a N ↔ ∃ y, a • y = x := by
  simp [mulRange]

/-- Every `s` that is a unit modulo `a` has an inverse modulo `a`: `s t = 1 + a b`. -/
theorem exists_inv_mul {a s : A} (hs : s ∈ unitsMod (Ideal.span {a})) :
    ∃ t b : A, s * t = 1 + a * b := by
  obtain ⟨t, ht⟩ := exists_inv_of_mem_unitsMod _ hs
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 ht
  refine ⟨t, b, ?_⟩
  linear_combination -hb + (0:A)

theorem mulRange_le_comap {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (a : A) (f : M →ₗ[A] N) : mulRange a M ≤ (mulRange a N).comap f := by
  rintro _ ⟨y, rfl⟩
  exact ⟨f y, by simp⟩

/-- Localization induces a bijection `M/aM → N/aN` when `a` is inverted in the sense that all
elements of `S` are units modulo `a`. -/
theorem bijective_mapQ {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (a : A) (f : M →ₗ[A] N) [IsLocalizedModule (unitsMod (Ideal.span {a})) f] :
    Function.Bijective (Submodule.mapQ (mulRange a M) (mulRange a N) f (mulRange_le_comap a f)) := by
  constructor
  · intro x y hxy
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨m', rfl⟩ := Submodule.Quotient.mk_surjective _ y
    suffices h : ∀ m : M, f m ∈ mulRange a N → m ∈ mulRange a M by
      rw [Submodule.Quotient.eq]
      apply h
      rw [map_sub]
      exact (Submodule.Quotient.eq _).1 hxy
    intro m hm
    obtain ⟨y, hy⟩ := mem_mulRange.1 hm
    obtain ⟨⟨n, s⟩, hns⟩ := IsLocalizedModule.surj (unitsMod (Ideal.span {a})) f y
    have hns' : (s : A) • y = f n := hns
    have h1 : f ((s : A) • m) = f (a • n) := by
      rw [map_smul, map_smul, ← hy, smul_comm (s : A) a y, hns']
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := unitsMod (Ideal.span {a})) h1
    have hc' : (c : A) • (s : A) • m = (c : A) • a • n := hc
    obtain ⟨t, b, htb⟩ := exists_inv_mul (a := a) (c * s).2
    refine mem_mulRange.2 ⟨t • (c : A) • n - b • m, ?_⟩
    have h2 : ((c : A) * s) • m = a • ((c : A) • n) := by
      rw [mul_smul, hc', smul_comm]
    have htb' : t * ((c : A) * s) = 1 + a * b := by rw [mul_comm]; exact htb
    have h4 : a • (t • (c : A) • n) = (t * ((c : A) * s)) • m := by
      rw [smul_comm a t, ← h2]; exact (mul_smul _ _ _).symm
    rw [smul_sub, h4, htb', add_smul, one_smul, mul_smul a b m, smul_comm a b m]
    abel
  · intro z'
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z'
    obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj (unitsMod (Ideal.span {a})) f z
    have hms' : (s : A) • z = f m := hms
    obtain ⟨t, b, htb⟩ := exists_inv_mul (a := a) s.2
    refine ⟨Submodule.Quotient.mk (t • m), ?_⟩
    rw [Submodule.mapQ_apply, Submodule.Quotient.eq]
    refine mem_mulRange.2 ⟨b • z, ?_⟩
    rw [map_smul, ← hms', smul_comm a b z, ← mul_smul, ← mul_smul, mul_comm t, htb]
    rw [add_smul, one_smul, mul_comm b a]; abel

section Main

theorem mem_mulRange_pi {ι B : Type*} [CommRing A] [CommRing B] [Algebra A B] {a : A} {g : ι → B} :
    g ∈ mulRange a (ι → B) ↔ ∀ i, g i ∈ mulRange a B := by
  constructor
  · rintro hg i
    obtain ⟨y, rfl⟩ := mem_mulRange.1 hg
    exact mem_mulRange.2 ⟨y i, rfl⟩
  · intro h
    choose y hy using fun i => mem_mulRange.1 (h i)
    exact mem_mulRange.2 ⟨y, funext hy⟩

theorem mem_mulRange_equiv {N N' : Type*} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']
    {a : A} (e : N ≃ₗ[A] N') (x : N) : e x ∈ mulRange a N' ↔ x ∈ mulRange a N := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := mem_mulRange.1 h
    exact mem_mulRange.2 ⟨e.symm y, by apply e.injective; simp [hy]⟩
  · intro h
    obtain ⟨y, rfl⟩ := mem_mulRange.1 h
    exact mem_mulRange.2 ⟨e y, by simp⟩

variable [IsDomain A] [IsDedekindDomain A]

/-- A finitely generated torsion free module over a Dedekind domain `A`, modulo `a`, where `A/a` is
finite and nontrivial, is free over `A/a`. -/
theorem quot_free (a : A) [Finite (A ⧸ Ideal.span {a})] [Nontrivial (A ⧸ Ideal.span {a})]
    (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.IsTorsionFree A M] :
    ∃ r : ℕ, Nonempty ((M ⧸ mulRange a M) ≃ₗ[A] (Fin r → A ⧸ mulRange a A)) := by
  classical
  set I := Ideal.span {a}
  set S := unitsMod I with hSdef
  haveI : IsPrincipalIdealRing (Localization S) := isPrincipalIdealRing_localization I
  haveI : IsDomain (Localization S) := IsLocalization.isDomain_localization (unitsMod_le_nonZeroDivisors I)
  set MS := LocalizedModule S M
  let mk : M →ₗ[A] MS := LocalizedModule.mkLinearMap S M
  haveI : IsLocalizedModule (unitsMod (Ideal.span {a})) mk := inferInstance
  haveI : IsLocalizedModule (unitsMod (Ideal.span {a})) (Algebra.linearMap A (Localization S)) := inferInstance
  have hM := bijective_mapQ a mk
  have hB := bijective_mapQ a (Algebra.linearMap A (Localization S))
  let QB := LinearEquiv.ofBijective _ hB
  -- the projection `B → A/a`
  let π : Localization S →ₗ[A] A ⧸ mulRange a A :=
    (QB.symm : (Localization S ⧸ mulRange a (Localization S)) →ₗ[A] _) ∘ₗ (mulRange a (Localization S)).mkQ
  have hπker : ∀ x, π x = 0 ↔ x ∈ mulRange a (Localization S) := by
    intro x
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero _
  have hπsurj : Function.Surjective π := by
    intro y
    refine ⟨Submodule.Quotient.mk_surjective _ (QB y) |>.choose, ?_⟩
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_surjective _ (QB y)).choose_spec]
    simp
  let b := Module.finBasis (Localization S) MS
  let e : MS ≃ₗ[A] (Fin (Module.finrank (Localization S) MS) → Localization S) :=
    (b.equivFun).restrictScalars A
  refine ⟨Module.finrank (Localization S) MS, ?_⟩
  let Ψ : M →ₗ[A] (Fin (Module.finrank (Localization S) MS) → A ⧸ mulRange a A) :=
    LinearMap.pi (fun i => π ∘ₗ (LinearMap.proj i) ∘ₗ e.toLinearMap ∘ₗ mk)
  have hker : LinearMap.ker Ψ = mulRange a M := by
    ext m
    simp only [LinearMap.mem_ker, Ψ, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    constructor
    · intro h
      have h1 : ∀ i, e (mk m) i ∈ mulRange a (Localization S) := fun i =>
        (hπker _).1 (congrFun h i)
      have h2 : e (mk m) ∈ mulRange a (Fin (Module.finrank (Localization S) MS) → Localization S) :=
        mem_mulRange_pi.2 h1
      have h3 : mk m ∈ mulRange a MS := (mem_mulRange_equiv e _).1 h2
      have h4 : Submodule.mapQ (mulRange a M) (mulRange a MS) mk (mulRange_le_comap a mk)
          (Submodule.Quotient.mk m) = 0 := by
        rw [Submodule.mapQ_apply]; exact (Submodule.Quotient.mk_eq_zero _).2 h3
      have h5 := hM.1 (h4.trans (map_zero _).symm)
      exact (Submodule.Quotient.mk_eq_zero _).1 h5
    · intro h
      funext i
      refine (hπker _).2 ?_
      have : mk m ∈ mulRange a MS := mulRange_le_comap a mk h
      have h2 := (mem_mulRange_equiv e _).2 this
      exact mem_mulRange_pi.1 h2 i
  have hsurj : Function.Surjective Ψ := by
    intro g
    choose y hy using fun i => hπsurj (g i)
    obtain ⟨z, hz⟩ := hM.2 (Submodule.Quotient.mk (e.symm y))
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine ⟨m, ?_⟩
    rw [Submodule.mapQ_apply, Submodule.Quotient.eq] at hz
    have h2 := (mem_mulRange_equiv e _).2 hz
    rw [map_sub, LinearEquiv.apply_symm_apply] at h2
    have h3 := mem_mulRange_pi.1 h2
    funext i
    simp only [Ψ, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [← hy i]
    have h4 := (hπker _).2 (h3 i)
    rw [Pi.sub_apply, map_sub, sub_eq_zero] at h4
    exact h4
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective Ψ hsurj)⟩

end Main

end Mod
end T12c
