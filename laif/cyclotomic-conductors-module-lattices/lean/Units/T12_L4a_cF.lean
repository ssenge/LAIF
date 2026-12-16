import Mathlib
import Targets.LatDefs
import CycB

/-!
# Unit T12_L4a_cF: Lemma 4(a), `N_F^{-1/2} ≤ c_F ≤ √2` for the fields of the chain

Mathematics.  For `d ≥ 3` and a field `F ≅ E_d = Q(ζ_d + ζ_d^{-1})` of degree `N = φ(d)/2`:
`1/N ≤ c_F^2 = rd_F / N ≤ 2`.  Proof: `|Δ_F| ≥ 1`, so `rd_F ≥ 1`; `Δ_F^2` divides `Δ_K` for `K = Q(ζ_d)`
(tower formula, `[K : F] = 2`), so `rd_F ≤ rd_K`; the conductor-discriminant formula gives
`rd_K = ∏_{p^e ∥ d} p^(e - 1/(p-1)) ≤ ∏ p^(e-1)(p-1) = φ(d) = 2N` (using `(p/(p-1))^(p-1) < e ≤ p` for odd `p`);
`CycB.rdCyc_le_totient` is the numerical part.  For `d ∈ {1, 2}`, `F = Q` and `c_F = 1`.  Proof: README,
Lemma 4(a) (last sentence of the proof).
-/

open Targets NumberField

namespace Targets

namespace L4aU


/-- `Q(ζ_d)` inside `C`. -/
noncomputable abbrev Kc (d : ℕ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {zetaC d}

lemma zetaC_prim (d : ℕ) (hd : d ≠ 0) : IsPrimitiveRoot (zetaC d) d := by
  unfold zetaC
  have := Complex.isPrimitiveRoot_exp d hd
  convert this using 2

instance (d : ℕ) [NeZero d] : IsCyclotomicExtension {d} ℚ (Kc d) :=
  by
    have hζ := zetaC_prim d (NeZero.ne d)
    have hi : IsAlgebraic ℚ (zetaC d) := (IsIntegral.tower_top (hζ.isIntegral (Nat.pos_of_ne_zero (NeZero.ne d)))).isAlgebraic
    change IsCyclotomicExtension {d} ℚ (IntermediateField.adjoin ℚ {zetaC d}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi]
    exact hζ.adjoin_isCyclotomicExtension ℚ

lemma Eplus_le (d : ℕ) : Eplus d ≤ Kc d := by
  unfold Eplus
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  have h : zetaC d ∈ Kc d := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  exact add_mem h (inv_mem h)


lemma zetaC_eq (d : ℕ) : zetaC d = Complex.exp (((2 * Real.pi / d : ℝ) : ℂ) * Complex.I) := by
  unfold zetaC; push_cast; ring_nf

lemma theta_eq (d : ℕ) : zetaC d + (zetaC d)⁻¹ = (((2 * Real.cos (2 * Real.pi / d) : ℝ)) : ℂ) := by
  rw [zetaC_eq, ← Complex.exp_neg]
  push_cast
  rw [Complex.two_cos]
  congr 2; ring

lemma zeta_im_pos (d : ℕ) (hd : 3 ≤ d) : 0 < (zetaC d).im := by
  rw [zetaC_eq, Complex.exp_ofReal_mul_I_im]
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]


/-- every element of `Eplus d` is real -/
lemma Eplus_real (d : ℕ) (x : ℂ) (hx : x ∈ Eplus d) : x.im = 0 := by
  let S : Subfield ℂ := Complex.ofRealHom.fieldRange
  let T : IntermediateField ℚ ℂ := S.toIntermediateField (fun q => ⟨(q : ℝ), by simp⟩)
  have hle : Eplus d ≤ T := by
    unfold Eplus
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    rw [theta_eq]
    exact ⟨_, rfl⟩
  obtain ⟨r, rfl⟩ := hle hx
  simp

lemma zeta_not_mem (d : ℕ) (hd : 3 ≤ d) : zetaC d ∉ Eplus d := fun h =>
  (zeta_im_pos d hd).ne' (Eplus_real d _ h)


open Polynomial in
lemma finrank_Kc (d : ℕ) (hd : 3 ≤ d) :
    Module.finrank ℚ (Kc d) = 2 * Module.finrank ℚ (Eplus d) := by
  haveI : NeZero d := ⟨by omega⟩
  have hζ := zetaC_prim d (NeZero.ne d)
  set E := Eplus d with hE
  set ζ := zetaC d with hζdef
  have hint : IsIntegral E ζ :=
    IsIntegral.tower_top (hζ.isIntegral (Nat.pos_of_ne_zero (NeZero.ne d)))
  have hmin : (minpoly E ζ).natDegree = 2 := by
    let θ : E := ⟨ζ + ζ⁻¹, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
    let p : E[X] := X ^ 2 - C θ * X + 1
    have hp2 : p.natDegree = 2 := by
      unfold p; compute_degree!
    have hpm : p.Monic := by
      unfold p; monicity!
    have hpr : aeval ζ p = 0 := by
      have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
      simp only [p, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one]
      show ζ ^ 2 - (ζ + ζ⁻¹) * ζ + 1 = 0
      field_simp
      ring
    have hle : (minpoly E ζ).natDegree ≤ 2 := by
      rw [← hp2]
      exact Polynomial.natDegree_le_natDegree (minpoly.min E ζ hpm hpr)
    have hge : 0 < (minpoly E ζ).natDegree := minpoly.natDegree_pos hint
    have hne : (minpoly E ζ).natDegree ≠ 1 := by
      intro h1
      rw [minpoly.natDegree_eq_one_iff] at h1
      obtain ⟨y, hy⟩ := h1
      have hy' : (y : ℂ) = zetaC d := hy
      exact zeta_not_mem d hd (hy' ▸ y.2)
    omega
  have h1 : Module.finrank E (IntermediateField.adjoin E {ζ}) = 2 := by
    rw [IntermediateField.adjoin.finrank hint, hmin]
  have h2 : (IntermediateField.adjoin E {ζ}).restrictScalars ℚ = Kc d := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup]
    exact sup_eq_right.mpr (Eplus_le d)
  haveI : Module.Free E (IntermediateField.adjoin E {ζ}) := Module.Free.of_divisionRing _ _
  haveI : Module.Free ℚ E := Module.Free.of_divisionRing _ _
  have h3 := Module.finrank_mul_finrank ℚ E (IntermediateField.adjoin E {ζ})
  rw [h1] at h3
  rw [← h2]
  show Module.finrank ℚ (IntermediateField.adjoin E {ζ}) = _
  rw [← h3]; ring

lemma prod_rpow_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow (hf a (by simp))
      (Finset.prod_nonneg fun i hi => hf i (by simp [hi])), ih fun i hi => hf i (by simp [hi])]

/-- exact division -/
lemma pred_dvd_totient (d p : ℕ) (hp : p ∈ d.primeFactors) : (p - 1) ∣ d.totient := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
  rwa [Nat.totient_prime hpp] at this

lemma rd_formula (d : ℕ) (hd : 0 < d) (D : ℕ) (hD : (D : ℝ) =
      (d : ℝ) ^ Nat.totient d / ∏ p ∈ d.primeFactors, (p : ℝ) ^ (Nat.totient d / (p - 1))) :
    CycB.rdF D (Nat.totient d) = CycB.rdCyc d := by
  have hφ : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold CycB.rdF CycB.rdCyc
  rw [hD, Real.div_rpow (by positivity) (Finset.prod_nonneg fun p _ => by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hdR.le]
  have h1 : ((Nat.totient d : ℕ) : ℝ) * (1 / ((Nat.totient d : ℕ) : ℝ)) = 1 := by field_simp
  rw [h1, Real.rpow_one, prod_rpow_aux _ _ (fun p _ => by positivity)]
  have hd' : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) ^ (d.factorization p : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_pow_factorization hd.ne')
    refine h.trans ?_
    push_cast
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_natCast]
  have h2 : ∀ p ∈ d.primeFactors, ((p : ℝ) ^ (Nat.totient d / (p - 1))) ^ (1 / (Nat.totient d : ℝ)) =
      (p : ℝ) ^ (1 / ((p : ℝ) - 1)) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    obtain ⟨k, hk⟩ := pred_dvd_totient d p hp
    have hk0 : 0 < p - 1 := by have := hpp.two_le; omega
    have hdiv : Nat.totient d / (p - 1) = k := by rw [hk]; exact Nat.mul_div_cancel_left _ hk0
    rw [hdiv, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    have hpR : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hpp.one_le]; simp
    have hkR : (Nat.totient d : ℝ) = ((p : ℝ) - 1) * k := by rw [hk]; push_cast [hpR]; ring
    have : ((p : ℝ) - 1) ≠ 0 := by linarith
    have hk' : (k : ℝ) ≠ 0 := by
      intro h0; rw [h0] at hkR; simp at hkR; linarith
    rw [hkR]; field_simp
  rw [Finset.prod_congr rfl h2, hd']
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [Real.rpow_sub (by exact_mod_cast hpp.pos)]


lemma zetaC_pow_one (d : ℕ) : ∃ n : ℕ, 0 < n ∧ zetaC d ^ n = 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, one_pos, by simp [zetaC]⟩
  · exact ⟨d, hd, (zetaC_prim d hd.ne').pow_eq_one⟩

lemma isIntegral_theta (d : ℕ) : IsIntegral ℚ (zetaC d + (zetaC d)⁻¹) := by
  obtain ⟨n, hn, h⟩ := zetaC_pow_one d
  have h1 : IsIntegral ℚ (zetaC d) := by
    refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
    simp [h]
  have h2 : IsIntegral ℚ (zetaC d)⁻¹ := by
    refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
    simp [inv_pow, h]
  exact h1.add h2

instance (d : ℕ) : NumberField (Eplus d) where
  to_finiteDimensional := by
    unfold Eplus
    haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := {zetaC d + (zetaC d)⁻¹})
      (by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact isIntegral_theta d)
    exact this

instance (d : ℕ) : NumberField (Kc d) where
  to_finiteDimensional := by
    haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := {zetaC d})
      (by
        intro x hx; rw [Set.mem_singleton_iff.mp hx]
        obtain ⟨n, hn, h⟩ := zetaC_pow_one d
        exact ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', by simp [h]⟩)
    exact this

/-- the inclusion makes `Q(ζ_d)` an algebra over `E_d` -/
noncomputable instance algEK (d : ℕ) : Algebra (Eplus d) (Kc d) :=
  (IntermediateField.inclusion (Eplus_le d)).toRingHom.toAlgebra

instance (d : ℕ) : IsScalarTower ℚ (Eplus d) (Kc d) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    simp

lemma finrank_Eplus_Kc (d : ℕ) (hd : 3 ≤ d) : Module.finrank (Eplus d) (Kc d) = 2 := by
  haveI : NeZero d := ⟨by omega⟩
  haveI : Module.Free (Eplus d) (Kc d) := Module.Free.of_divisionRing _ _
  haveI : Module.Free ℚ (Eplus d) := Module.Free.of_divisionRing _ _
  have h := Module.finrank_mul_finrank ℚ (Eplus d) (Kc d)
  have h2 := finrank_Kc d hd
  have hpos : 0 < Module.finrank ℚ (Eplus d) := Module.finrank_pos
  nlinarith

lemma sq_le_discr (d : ℕ) (hd : 3 ≤ d) :
    (NumberField.discr (Eplus d)).natAbs ^ 2 ≤ (NumberField.discr (Kc d)).natAbs := by
  haveI : NeZero d := ⟨by omega⟩
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow (Eplus d)
    (𝓞 (Eplus d)) (Kc d) (𝓞 (Kc d))
  rw [finrank_Eplus_Kc d hd] at h
  have hne : (NumberField.discr (Kc d)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero _)
  rw [h] at hne ⊢
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul hne))

lemma cF_eq_cyc (F : Type) [Field F] [NumberField F] (D N : ℕ)
    (hN : Module.finrank ℚ F = N) (hD : (NumberField.discr F).natAbs = D) : cF F = CycB.cF D N := by
  unfold cF CycB.cF
  rw [hN, ← hD]
  simp [Nat.cast_natAbs]

lemma natAbs_cast (K : Type) [Field K] [NumberField K] :
    (((NumberField.discr K).natAbs : ℕ) : ℝ) = |(NumberField.discr K : ℝ)| := by
  simp [Nat.cast_natAbs]

theorem chain_aux (hD : DiscrCyc) (d : ℕ) (hd : 3 ≤ d) (F : Type) [Field F] [NumberField F]
    (e : F ≃ₐ[ℚ] Eplus d) :
    Module.finrank ℚ F = Nat.totient d / 2 ∧ 1 / (Module.finrank ℚ F : ℝ) ≤ cF F ^ 2 ∧ cF F ^ 2 ≤ 2 := by
  haveI : NeZero d := ⟨by omega⟩
  set N := Module.finrank ℚ (Eplus d) with hNdef
  have hfin : Module.finrank ℚ F = N := e.toLinearEquiv.finrank_eq
  have hφ : d.totient = 2 * N := by
    rw [← IsCyclotomicExtension.Rat.finrank (Kc d) (k := d), finrank_Kc d hd]
  have hN : 0 < N := Module.finrank_pos
  refine ⟨by omega, ?_⟩
  have hdisc : NumberField.discr F = NumberField.discr (Eplus d) :=
    NumberField.discr_eq_discr_of_algEquiv _ e
  have hDne : (NumberField.discr (Eplus d)).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero _)
  have hcF : cF F = CycB.cF (NumberField.discr (Eplus d)).natAbs N :=
    cF_eq_cyc F _ N hfin (by rw [hdisc])
  rw [hfin, hcF]
  refine CycB.lemma4a_cF_bounds (NumberField.discr (Eplus d)).natAbs N d
    (NumberField.discr (Kc d)).natAbs hN (Nat.one_le_iff_ne_zero.mpr hDne) hd hφ (sq_le_discr d hd) ?_
  apply rd_formula d (by omega)
  rw [natAbs_cast]
  exact hD d (Kc d) (by omega)


lemma theta_small (d : ℕ) (hd : d ≤ 2) : ∃ q : ℚ, zetaC d + (zetaC d)⁻¹ = (q : ℂ) := by
  interval_cases d
  · exact ⟨2, by simp [zetaC]; norm_num⟩
  · refine ⟨2, ?_⟩
    have : zetaC 1 = 1 := by
      unfold zetaC; simp
    rw [this]; norm_num
  · refine ⟨-2, ?_⟩
    have : zetaC 2 = -1 := by
      unfold zetaC
      have : (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) = Real.pi * Complex.I := by push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    rw [this]; norm_num

lemma Eplus_small (d : ℕ) (hd : d ≤ 2) : Eplus d = ⊥ := by
  obtain ⟨q, hq⟩ := theta_small d hd
  unfold Eplus
  rw [IntermediateField.adjoin_simple_eq_bot_iff, hq]
  exact ⟨q, rfl⟩


theorem small_aux (d : ℕ) (hd : d ≤ 2) (F : Type) [Field F] [NumberField F] (e : F ≃ₐ[ℚ] Eplus d) :
    Module.finrank ℚ F = 1 ∧ cF F = 1 := by
  have h := Eplus_small d hd
  let e2 : F ≃ₐ[ℚ] ℚ := (e.trans (IntermediateField.equivOfEq h)).trans (IntermediateField.botEquiv ℚ ℂ)
  have h1 : Module.finrank ℚ F = 1 := by
    rw [e2.toLinearEquiv.finrank_eq, Module.finrank_self]
  have h2 : NumberField.discr F = 1 := by
    rw [NumberField.discr_eq_discr_of_algEquiv F e2, NumberField.discr_rat]
  refine ⟨h1, ?_⟩
  unfold cF
  rw [h2, h1]
  simp


lemma exists_quad_big_discr :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), Module.finrank ℚ F = 2 ∧
      16 < (NumberField.discr F).natAbs := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  haveI : NeZero 17 := ⟨by norm_num⟩
  let K := Kc 17
  haveI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {17} ℚ K
  have hK : Module.finrank ℚ K = 16 := by
    rw [IsCyclotomicExtension.Rat.finrank K (k := 17)]; decide
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = 16 := by rw [IsGalois.card_aut_eq_finrank, hK]
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := K ≃ₐ[ℚ] K) 2 (n := 3)
    (by rw [hcard]; norm_num)
  let F := IntermediateField.fixedField H
  have hFK : Module.finrank F K = 8 := by
    rw [IntermediateField.finrank_fixedField_eq_card, hH]; norm_num
  haveI : Module.Free F K := Module.Free.of_divisionRing _ _
  haveI : Module.Free ℚ F := Module.Free.of_divisionRing _ _
  have hF : Module.finrank ℚ F = 2 := by
    have h := Module.finrank_mul_finrank ℚ F K
    rw [hK, hFK] at h; omega
  haveI : NumberField F := ⟨⟩
  refine ⟨F, inferInstance, inferInstance, hF, ?_⟩
  have h1 : NumberField.discr F ∣ NumberField.discr K := NumberField.discr_dvd_discr F K
  have h2 : (NumberField.discr K).natAbs = 17 ^ 15 := by
    rw [IsCyclotomicExtension.Rat.discr_prime 17 K]
    simp
  have h3 : (NumberField.discr F).natAbs ∣ 17 ^ 15 := h2 ▸ Int.natAbs_dvd_natAbs.mpr h1
  obtain ⟨k, hk, hk2⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 17)).1 h3
  have h4 : 2 < |NumberField.discr F| := NumberField.abs_discr_gt_two (by omega)
  rw [hk2]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exfalso
    simp at hk2
    rw [Int.abs_eq_natAbs] at h4
    omega
  · calc 16 < 17 := by norm_num
      _ = 17 ^ 1 := by norm_num
      _ ≤ 17 ^ k := Nat.pow_le_pow_right (by norm_num) hk0


lemma finrank_Eplus5 : Module.finrank ℚ (Eplus 5) = 2 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : NeZero 5 := ⟨by norm_num⟩
  have h := finrank_Kc 5 (by norm_num)
  rw [IsCyclotomicExtension.Rat.finrank (Kc 5) (k := 5)] at h
  have : Nat.totient 5 = 4 := by decide
  omega

lemma natAbs_discr_Eplus5 : (NumberField.discr (Eplus 5)).natAbs = 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : NeZero 5 := ⟨by norm_num⟩
  have h1 : (NumberField.discr (Kc 5)).natAbs = 5 ^ 3 := by
    rw [IsCyclotomicExtension.Rat.discr_prime 5 (Kc 5)]
    simp
  have h2 := sq_le_discr 5 (by norm_num)
  have h3 : (NumberField.discr (Eplus 5)).natAbs ^ 2 ∣ 5 ^ 3 := by
    have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow (Eplus 5)
      (𝓞 (Eplus 5)) (Kc 5) (𝓞 (Kc 5))
    rw [finrank_Eplus_Kc 5 (by norm_num), h1] at h
    exact Dvd.intro_left _ h.symm
  have h4 : 2 < |NumberField.discr (Eplus 5)| :=
    NumberField.abs_discr_gt_two (by rw [finrank_Eplus5]; norm_num)
  rw [Int.abs_eq_natAbs] at h4
  set D := (NumberField.discr (Eplus 5)).natAbs
  have hD : D ≤ 11 := by
    by_contra hc
    have : 12 ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  have h5 : 2 < D := by exact_mod_cast h4
  interval_cases D <;> simp_all


lemma theta5_eq : (zetaC 5 + (zetaC 5)⁻¹) ^ 2 + (zetaC 5 + (zetaC 5)⁻¹) - 1 = 0 := by
  have hζ := zetaC_prim 5 (by norm_num)
  have hz : zetaC 5 ≠ 0 := hζ.ne_zero (by norm_num)
  have hs := hζ.geom_sum_eq_zero (by norm_num)
  simp [Finset.sum_range_succ] at hs
  field_simp
  linear_combination hs

lemma root_real (t : ℂ) (ht : t ^ 2 + t - 1 = 0) : t.im = 0 := by
  have h1 := congrArg Complex.re ht
  have h2 := congrArg Complex.im ht
  simp [pow_two] at h1 h2
  by_contra hb
  have : 2 * t.re + 1 = 0 := by
    have : t.im * (2 * t.re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hb
    · exact h
  have hre : t.re = -1 / 2 := by linarith
  rw [hre] at h1
  nlinarith [sq_nonneg t.im]

lemma Eplus5_im (φ : Eplus 5 →+* ℂ) (x : Eplus 5) : (φ x).im = 0 := by
  let θ' : Eplus 5 := ⟨zetaC 5 + (zetaC 5)⁻¹, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have hθ' : θ' ^ 2 + θ' - 1 = 0 := Subtype.ext (by simpa using theta5_eq)
  have ht : (φ θ') ^ 2 + φ θ' - 1 = 0 := by
    have := congrArg φ hθ'
    simpa using this
  have hreal : ∃ τ : ℝ, φ θ' = (τ : ℂ) := ⟨(φ θ').re, Complex.ext (by simp) (by simp [root_real _ ht])⟩
  obtain ⟨τ, hτ⟩ := hreal
  let ψ : Eplus 5 →ₐ[ℚ] ℂ := φ.toRatAlgHom
  have hx : (x : ℂ) ∈ IntermediateField.adjoin ℚ {zetaC 5 + (zetaC 5)⁻¹} := x.2
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ _).mp hx
  have hx' : x = Polynomial.aeval θ' r / Polynomial.aeval θ' s := by
    apply Subtype.ext
    have e1 := Polynomial.aeval_algHom_apply (Eplus 5).val θ' r
    have e2 := Polynomial.aeval_algHom_apply (Eplus 5).val θ' s
    rw [hrs]
    simp only [IntermediateField.coe_div]
    exact congr_arg₂ _ e1 e2
  have hφx : φ x = Polynomial.aeval (φ θ') r / Polynomial.aeval (φ θ') s := by
    have e1 := Polynomial.aeval_algHom_apply ψ θ' r
    have e2 := Polynomial.aeval_algHom_apply ψ θ' s
    rw [hx', map_div₀]
    exact congr_arg₂ _ (by simpa [ψ] using e1.symm) (by simpa [ψ] using e2.symm)
  rw [hφx, hτ]
  have e3 : ∀ q : Polynomial ℚ, Polynomial.aeval (τ : ℂ) q = ((Polynomial.aeval τ q : ℝ) : ℂ) := fun q => by
    have := Polynomial.aeval_algebraMap_apply ℂ τ q
    simpa using this
  rw [e3, e3, ← Complex.ofReal_div]
  simp


lemma isTotallyReal_Eplus5 : IsTotallyReal (Eplus 5) := by
  refine ⟨fun v => ?_⟩
  rw [← InfinitePlace.mk_embedding v]
  refine InfinitePlace.isReal_mk_iff.mpr (ComplexEmbedding.isReal_iff.mpr ?_)
  refine RingHom.ext fun x => ?_
  rw [ComplexEmbedding.conjugate_coe_eq]
  exact Complex.conj_eq_iff_im.mpr (Eplus5_im _ x)

lemma cF_sq_of_natAbs (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : Module.finrank ℚ F = N) (hN0 : 0 < N) :
    cF F ^ 2 = CycB.rdF (NumberField.discr F).natAbs N / N := by
  rw [cF_eq_cyc F _ N hN rfl, CycB.cF_sq _ _ hN0]

end L4aU

theorem lemma4a_cF_chain (hD : DiscrCyc) (d : ℕ) (hd : 3 ≤ d) (F : Type) [Field F] [NumberField F]
    (e : F ≃ₐ[ℚ] Eplus d) :
    Module.finrank ℚ F = Nat.totient d / 2 ∧ 1 / (Module.finrank ℚ F : ℝ) ≤ cF F ^ 2 ∧ cF F ^ 2 ≤ 2 :=
  L4aU.chain_aux hD d hd F e

theorem lemma4a_cF_small (d : ℕ) (hd : d ≤ 2) (F : Type) [Field F] [NumberField F] (e : F ≃ₐ[ℚ] Eplus d) :
    Module.finrank ℚ F = 1 ∧ cF F = 1 :=
  L4aU.small_aux d hd F e

/-- Non-vacuity: `E_5 = Q(√5)` has `N = 2` and `c_F^2 = √5 / 2`, which lies in `[1/2, 2]`; for an arbitrary number field
of degree `2` the upper bound `c_F^2 ≤ 2` can fail (a quadratic field of large discriminant), so the hypothesis
`F ≅ E_d` is needed. -/
theorem lemma4a_cF_content :
    (∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsTotallyReal F) (_ : F ≃ₐ[ℚ] Eplus 5),
        cF F ^ 2 = Real.sqrt 5 / 2) ∧
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), Module.finrank ℚ F = 2 ∧ 2 < cF F ^ 2 := by
  refine ⟨⟨Eplus 5, inferInstance, inferInstance, L4aU.isTotallyReal_Eplus5, AlgEquiv.refl, ?_⟩, ?_⟩
  · rw [L4aU.cF_sq_of_natAbs (Eplus 5) 2 L4aU.finrank_Eplus5 (by norm_num), L4aU.natAbs_discr_Eplus5]
    unfold CycB.rdF
    rw [Real.sqrt_eq_rpow]
    norm_num
  · obtain ⟨F, hF1, hF2, hfin, hbig⟩ := L4aU.exists_quad_big_discr
    refine ⟨F, hF1, hF2, hfin, ?_⟩
    rw [L4aU.cF_sq_of_natAbs F 2 hfin (by norm_num)]
    unfold CycB.rdF
    have h1 : (16 : ℝ) < ((NumberField.discr F).natAbs : ℝ) := by exact_mod_cast hbig
    have h2 : (4 : ℝ) < ((NumberField.discr F).natAbs : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) := by
      have : ((NumberField.discr F).natAbs : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) =
          Real.sqrt ((NumberField.discr F).natAbs : ℝ) := by
        rw [Real.sqrt_eq_rpow]; norm_num
      rw [this]
      exact Real.lt_sqrt_of_sq_lt (by linarith)
    push_cast
    linarith

end Targets
