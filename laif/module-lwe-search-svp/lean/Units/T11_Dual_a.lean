import Mathlib
import Targets.CycDefs
/-!
# Unit T11_Dual_a: the dual `R^⋆` of `R = Z[ζ_c]` for the canonical norm

Statement: with `N = φ(c)`, `R^⋆ = {y ∈ K : (1/N) Tr(x y) ∈ Z for all x ∈ R}` equals `N` times the
trace dual of `R`; it equals `R` for `c = 2^a`; and the quotient `R^⋆/qR^⋆` has `q^N` elements.
-/
open MlweTargets NumberField Pointwise

namespace MlweTargets

theorem dualStar_eq_traceDual (c : ℕ) [NeZero c] (y : K c) :
    y ∈ dualStar c ↔
      ((Nat.totient c : ℚ)⁻¹ • y) ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (R c) (K c)) := by
  have hN : (Nat.totient c : ℚ) ≠ 0 := by
    have := Nat.totient_pos.mpr (Nat.pos_of_neZero c); exact_mod_cast this.ne'
  have h1 : ∀ (q : ℚ) (z : K c), q • z = (q : K c) * z := fun q z => Rat.smul_def q z
  have key : ∀ x : R c, Algebra.trace ℚ (K c) (((Nat.totient c : ℚ)⁻¹ • y) * (x : K c)) =
      (Nat.totient c : ℚ)⁻¹ * Algebra.trace ℚ (K c) ((x : K c) * y) := by
    intro x
    have : ((Nat.totient c : ℚ)⁻¹ • y) * (x : K c) = (Nat.totient c : ℚ)⁻¹ • ((x : K c) * y) := by
      rw [h1, h1]; ring
    rw [this, map_smul, smul_eq_mul]
  rw [Submodule.mem_traceDual]
  constructor
  · intro h a ha
    obtain ⟨x, rfl⟩ : a ∈ (algebraMap (R c) (K c)).range := by simpa using ha
    obtain ⟨z, hz⟩ := h x
    refine ⟨z, ?_⟩
    simp only [Algebra.traceForm_apply, key, hz]
    simp [hN]
  · intro h x
    obtain ⟨z, hz⟩ := h (x : K c) (by simp)
    refine ⟨z, ?_⟩
    simp only [Algebra.traceForm_apply, key] at hz
    simp only [algebraMap_int_eq, eq_intCast] at hz
    field_simp at hz
    linarith

/-- A `ℤ`-basis of `R^⋆`, indexed by a type with `φ(c)` elements. -/
theorem exists_dualStar_basis (c : ℕ) [NeZero c] :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Module.Basis ι ℤ ↥(dualStar c)),
      Fintype.card ι = Nat.totient c := by
  classical
  have hN : (Nat.totient c : ℚ) ≠ 0 := by
    have := Nat.totient_pos.mpr (Nat.pos_of_neZero c); exact_mod_cast this.ne'
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 (K c))
  let b : Module.Basis ι ℚ (K c) := NumberField.integralBasis (K c)
  have hb : (1 : Submodule (R c) (K c)).restrictScalars ℤ = Submodule.span ℤ (Set.range b) := by
    ext x
    rw [NumberField.mem_span_integralBasis]
    simp [Submodule.mem_one]
  have hD := Submodule.traceDual_span_of_basis ℤ (1 : Submodule (R c) (K c)) b hb
  let e0 : K c ≃ₗ[ℚ] K c := LinearEquiv.smulOfNeZero ℚ (K c) (Nat.totient c : ℚ) hN
  let b2 : Module.Basis ι ℚ (K c) := b.traceDual.map e0
  have hM : (dualStar c).restrictScalars ℤ = Submodule.span ℤ (Set.range b2) := by
    have : Submodule.span ℤ (Set.range b2) =
        (Submodule.span ℤ (Set.range b.traceDual)).map (e0.toLinearMap.restrictScalars ℤ) := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 1
    rw [this, ← hD]
    ext y
    simp only [Submodule.restrictScalars_mem, Submodule.mem_map]
    constructor
    · intro hy
      exact ⟨(Nat.totient c : ℚ)⁻¹ • y, (dualStar_eq_traceDual c y).1 hy, 
        smul_inv_smul₀ hN y⟩
    · rintro ⟨s, hs, rfl⟩
      rw [dualStar_eq_traceDual]
      have h2 : (Nat.totient c : ℚ)⁻¹ • ((e0.toLinearMap.restrictScalars ℤ) s) = s :=
        inv_smul_smul₀ hN s
      rw [h2]; exact hs
  have hli : LinearIndependent ℤ b2 :=
    b2.linearIndependent.restrict_scalars (fun a a' h => by simpa using h)
  let B0 : Module.Basis ι ℤ (Submodule.span ℤ (Set.range b2)) := Module.Basis.span hli
  let E : ↥(dualStar c) ≃ₗ[ℤ] ↥(Submodule.span ℤ (Set.range b2)) :=
    (({ AddEquiv.refl ↥(dualStar c) with map_smul' := fun _ _ => rfl } :
      ↥((dualStar c).restrictScalars ℤ) ≃ₗ[ℤ] ↥(dualStar c)).symm.trans
      (LinearEquiv.ofEq ((dualStar c).restrictScalars ℤ) _ hM))
  refine ⟨ι, inferInstance, B0.map E.symm, ?_⟩
  have h1 := Module.finrank_eq_card_chooseBasisIndex ℤ (𝓞 (K c))
  have h2 := NumberField.RingOfIntegers.rank (K c)
  have h3 := IsCyclotomicExtension.Rat.finrank (K c) (k := c)
  show Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 (K c))) = _
  omega

theorem dualStar_quot_card (c q : ℕ) [NeZero c] (hc : 3 ≤ c) (hq : 1 ≤ q) :
    Nat.card (↥(dualStar c) ⧸ qMod c q) = q ^ Nat.totient c := by
  classical
  have : NeZero q := ⟨by omega⟩
  obtain ⟨ι, hι, B, hcard⟩ := exists_dualStar_basis c
  let f : ↥(dualStar c) →+ (ι → ZMod q) :=
    { toFun := fun y i => ((B.repr y i : ℤ) : ZMod q)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hf : Function.Surjective f := by
    intro g
    have key : ∀ (v : ι → ℤ) (i : ι), B.repr (B.equivFun.symm v) i = v i := fun v i => by
      have := congrFun (B.equivFun.apply_symm_apply v) i
      rw [Module.Basis.equivFun_apply] at this; exact this
    refine ⟨B.equivFun.symm (fun i => ((g i).val : ℤ)), ?_⟩
    ext i
    show ((B.repr (B.equivFun.symm (fun i => ((g i).val : ℤ))) i : ℤ) : ZMod q) = g i
    rw [key]
    simp
  have hker : f.ker = (qMod c q).toAddSubgroup := by
    ext y
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, qMod, LinearMap.mem_range]
    have hz : ∀ z : ↥(dualStar c), ((q : R c) • z : ↥(dualStar c)) = (q : ℤ) • z := by
      intro z
      rw [Nat.cast_smul_eq_nsmul, natCast_zsmul]
    constructor
    · intro h
      have hd : ∀ i, (q : ℤ) ∣ B.repr y i := fun i => by
        have := congrFun h i
        simpa [f, ZMod.intCast_zmod_eq_zero_iff_dvd] using this
      refine ⟨B.equivFun.symm (fun i => B.repr y i / q), ?_⟩
      simp only [LinearMap.smul_apply, LinearMap.id_apply]
      rw [hz]
      apply B.equivFun.injective
      rw [map_zsmul, LinearEquiv.apply_symm_apply]
      ext i
      simp [Module.Basis.equivFun_apply, Int.mul_ediv_cancel' (hd i)]
    · rintro ⟨z, rfl⟩
      simp only [LinearMap.smul_apply, LinearMap.id_apply]
      rw [hz]
      ext i
      simp [f]
  have e1 : Nat.card (↥(dualStar c) ⧸ qMod c q) = Nat.card (↥(dualStar c) ⧸ f.ker) := by
    rw [hker]; rfl
  rw [e1, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv,
    Nat.card_pi]
  simp [hcard]

theorem dualStar_pow2 (a : ℕ) (ha : 2 ≤ a) [NeZero (2 ^ a)] (y : K (2 ^ a)) :
    y ∈ dualStar (2 ^ a) ↔ ∃ x : R (2 ^ a), (x : K (2 ^ a)) = y := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  set c := 2 ^ (k + 1) with hc
  set ζ : K c := zetaK c with hζdef
  have hζ : IsPrimitiveRoot ζ c := IsCyclotomicExtension.zeta_spec c ℚ (K c)
  have hint : IsIntegral ℤ ζ := hζ.isIntegral (NeZero.pos _)
  have hclos : IsIntegralClosure (Algebra.adjoin ℤ ({ζ} : Set (K c))) ℤ (K c) :=
    IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow hζ
  have hmem : ∀ x : K c, x ∈ Algebra.adjoin ℤ ({ζ} : Set (K c)) ↔ IsIntegral ℤ x := by
    intro x
    constructor
    · intro hx
      exact (IsIntegralClosure.isIntegral_iff (A := Algebra.adjoin ℤ ({ζ} : Set (K c)))).2 ⟨⟨x, hx⟩, rfl⟩
    · intro hx
      obtain ⟨z, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := Algebra.adjoin ℤ ({ζ} : Set (K c)))).1 hx
      exact z.2
  have hone : (1 : Submodule (R c) (K c)).restrictScalars ℤ =
      Subalgebra.toSubmodule (Algebra.adjoin ℤ ({ζ} : Set (K c))) := by
    ext x
    simp only [Submodule.restrictScalars_mem, Submodule.mem_one, Subalgebra.mem_toSubmodule, hmem]
    constructor
    · rintro ⟨r, rfl⟩
      exact r.2
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  have hadj : Algebra.adjoin ℚ ({ζ} : Set (K c)) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hdual := traceForm_dualSubmodule_adjoin (A := ℤ) (K := ℚ) hadj hint
  have hmin : minpoly ℚ ζ = Polynomial.X ^ (2 ^ k) + 1 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ (NeZero.pos _), hc,
      Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ, add_comm]
  have hder : (Polynomial.aeval ζ (Polynomial.derivative (minpoly ℚ ζ)) : K c) =
      ((2 ^ k : ℕ) : K c) * ζ ^ (2 ^ k - 1) := by
    rw [hmin]
    simp [Polynomial.derivative_X_pow]
  have hφ : Nat.totient c = 2 ^ k := by
    rw [hc, Nat.totient_prime_pow_succ Nat.prime_two]; simp
  have hN0 : ((2 ^ k : ℕ) : K c) ≠ 0 := by exact_mod_cast (pow_pos (by norm_num : 0 < 2) k).ne'
  have hu0 : ζ ^ (2 ^ k - 1) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (NeZero.ne _))
  have h1 : ∀ (q : ℚ) (z : K c), q • z = (q : K c) * z := fun q z => Rat.smul_def q z
  have h2 : (Submodule.traceDual ℤ ℚ (1 : Submodule (R c) (K c))).restrictScalars ℤ =
      (((2 ^ k : ℕ) : K c) * ζ ^ (2 ^ k - 1))⁻¹ •
        Subalgebra.toSubmodule (Algebra.adjoin ℤ ({ζ} : Set (K c))) := by
    rw [Submodule.restrictScalars_traceDual (A := ℤ) (K := ℚ), hone, hdual, hder]
  have hu : IsIntegral ℤ (ζ ^ (2 ^ k - 1)) := hint.pow _
  have hui : IsIntegral ℤ (ζ ^ (2 ^ k - 1))⁻¹ := by
    have : (ζ ^ (2 ^ k - 1))⁻¹ = ζ ^ (c * (2 ^ k - 1) - (2 ^ k - 1)) := by
      have hle : 2 ^ k - 1 ≤ c * (2 ^ k - 1) := Nat.le_mul_of_pos_left _ (NeZero.pos c)
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hu0, ← pow_add, Nat.sub_add_cancel hle, pow_mul,
        hζ.pow_eq_one, one_pow]
    rw [this]; exact hint.pow _
  rw [dualStar_eq_traceDual, hφ]
  have h3 : ((((2 ^ k : ℕ) : ℚ))⁻¹ • y) ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (R c) (K c)) ↔
      ∃ b ∈ Subalgebra.toSubmodule (Algebra.adjoin ℤ ({ζ} : Set (K c))),
        (((2 ^ k : ℕ) : K c) * ζ ^ (2 ^ k - 1))⁻¹ * b = (((2 ^ k : ℕ) : ℚ)⁻¹ • y) := by
    have := congrArg (fun S : Submodule ℤ (K c) => (((2 ^ k : ℕ) : ℚ)⁻¹ • y) ∈ S) h2
    simp only [Submodule.restrictScalars_mem, eq_iff_iff] at this
    rw [this, Submodule.mem_smul_pointwise_iff_exists]
    simp only [smul_eq_mul]
    exact Iff.rfl
  rw [h3]
  simp only [Subalgebra.mem_toSubmodule, hmem]
  constructor
  · rintro ⟨b, hb, hby⟩
    have : y = (ζ ^ (2 ^ k - 1))⁻¹ * b := by
      rw [h1] at hby
      push_cast at hby
      field_simp at hby
      rw [hby]; field_simp
    have hy : IsIntegral ℤ y := this ▸ hui.mul hb
    exact ⟨⟨y, hy⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨ζ ^ (2 ^ k - 1) * (x : K c), hu.mul x.2, ?_⟩
    rw [h1]
    push_cast
    field_simp

theorem trace_zeta_three : Algebra.trace ℚ (K 3) (zetaK 3) = -1 := by
  have hζ : IsPrimitiveRoot (zetaK 3) 3 := IsCyclotomicExtension.zeta_spec 3 ℚ (K 3)
  have hmin : minpoly ℚ (zetaK 3) = Polynomial.X ^ 2 + Polynomial.X + 1 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ (by norm_num), Polynomial.cyclotomic_three]
  have := (hζ.powerBasis ℚ).trace_gen_eq_nextCoeff_minpoly
  rw [IsPrimitiveRoot.powerBasis_gen, hmin] at this
  rw [this]
  have : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ).nextCoeff = 1 := by
    have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ).natDegree = 2 := by
      compute_degree!
    rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [hdeg]; norm_num), hdeg]
    simp [Polynomial.coeff_one, Polynomial.coeff_X]
  rw [this]

/-- Non-vacuity: for `c = 4` the dual is `R`; for `c = 3` the element `1` is not in `R^⋆`. -/
theorem dualStar_nonvac :
    (∀ y : K 4, y ∈ dualStar 4 ↔ ∃ x : R 4, (x : K 4) = y) ∧ (1 : K 3) ∉ dualStar 3 := by
  refine ⟨fun y => dualStar_pow2 2 le_rfl y, ?_⟩
  intro h
  have hζ : IsPrimitiveRoot (zetaK 3) 3 := IsCyclotomicExtension.zeta_spec 3 ℚ (K 3)
  have hint : IsIntegral ℤ (zetaK 3) := hζ.isIntegral (by norm_num)
  obtain ⟨z, hz⟩ := h ⟨zetaK 3, hint⟩
  change Algebra.trace ℚ (K 3) (zetaK 3 * 1) = _ at hz
  rw [mul_one, trace_zeta_three, Nat.totient_prime Nat.prime_three] at hz
  have h2 : (-1 : ℚ) = 2 * (z : ℚ) := by simpa using hz
  have h3 : (-1 : ℤ) = 2 * z := by exact_mod_cast h2
  omega

end MlweTargets
