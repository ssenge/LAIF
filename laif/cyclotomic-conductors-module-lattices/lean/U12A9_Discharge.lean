import Mathlib
import U12A9_Bridge
import U12A9_Copies
import U12A3_Main
import U12A5_Main
import U12A7_Main
import U12A8_Ten_c

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

/-!
# Discharge of upstream hypotheses

Discharges the argument hypotheses of `U12A5` (`IdealFacts`, `LatFacts`, `ExpectFacts`) to prove
`ringTransfer_final` unconditionally from `PoissonFacts`, `ReverseMinkowski`, and `CanonSpec`,
and discharges the argument hypotheses of `U12A8` (`RTP127`, `NormBound1P`, `NormBoundP`,
`WindowUniformP`, `SumsqTailP`, and `OneSidedTailP` for the truncated sum of squares on `Omega`).
-/

open scoped NumberField
open CycA U12A1 NumberField RingOfIntegers MeasureTheory ProbabilityTheory Matrix

namespace U12A9

section A5Discharge

variable (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {c} ℚ K] (q : ℕ) [NeZero q]

/-- Every divisor of `q R` is a nonzero ideal. -/
lemma ideal_ne_bot_of_mem_divs {a : Ideal (𝓞 K)} (ha : a ∈ U12L13.divs (U12L13.qI K q)) :
    a ≠ ⊥ := by
  have hqI : U12L13.qI K q ≠ ⊥ := U12L13.qI_ne_bot K (NeZero.ne q)
  have hdvd : a ∣ U12L13.qI K q := (U12L13.mem_divs_iff hqI).1 ha
  intro hbot
  rcases hdvd with ⟨b, hb⟩
  rw [← Ideal.zero_eq_bot] at hbot hqI
  rw [hbot, zero_mul] at hb
  exact hqI hb

/-- Discharge of `U12A5.IdealFacts` for the concrete ideal lattices `concreteIdealLat c K`. -/
theorem idealFacts_concrete (hc : 3 ≤ c) (hcan : CanonSpec) :
    U12A5.IdealFacts K c.totient q (concreteIdealLat c K) (CycC.nu c) := by
  obtain ⟨hiso, hfirst, hex, _⟩ := canonSpec_frag hcan
  intro a ha_mem
  have ha : a ≠ ⊥ := ideal_ne_bot_of_mem_divs K q ha_mem
  rw [concreteIdealLat_of_ne_bot c K ha]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact U12A2.nd_idealLat c hc K a ha
  · exact U12A3.semistable_rank1_le hiso hfirst hex
      (U12A2.zetaMod c K (U12A2.idealSub a) (fun _ => 1) (fun _ => one_pos)
        (U12A2.idealSub_index_ne_zero K a ha)) (by omega)
  · exact U12A2.detSq_dual_ideal c K a ha
  · exact U12A3.semistable_rank1_le hiso hfirst hex
      (U12A2.idealLat_dual_rank_one c (by omega) K a ha) (by omega)
  · exact U12A2.rkL_idealLat c K a ha

/-- Discharge of `U12A5.LatFacts` for the concrete `q`-ary lattices `concreteLatA`. -/
theorem latFacts_concrete {d m : ℕ} (hd : 0 < d + m) (ω2 : ℚ) (hω2 : 0 < ω2)
    (hP : PoissonFacts) (hcan : CanonSpec) :
    U12A5.LatFacts c.totient (concreteLatA c K q (d := d) (m := m) ω2 hω2)
      (CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m)) := by
  obtain ⟨hiso, hfirst, hex, _⟩ := canonSpec_frag hcan
  obtain ⟨hP_low, _, _⟩ := poissonFacts_frag hP
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hfin : ∀ A : Matrix (Fin m) (Fin d) (U12A4.Rq K q),
      (U12A2.LamA q A).toAddSubgroup.index ≠ 0 := fun A => by
    rw [U12A2.index_LamA c K q A]
    exact pow_ne_zero _ (NeZero.ne q)
  have hne : ∀ A : Matrix (Fin m) (Fin d) (U12A4.Rq K q),
      (⊥ : Submodule ℤ (concreteLatA c K q ω2 hω2 A).Λ) ≠ ⊤ := fun A h => by
    have hr := congrArg (fun W => rkL (concreteLatA c K q ω2 hω2 A) W) h
    rw [rkL_bot, rkL_top] at hr
    have hM : Module.finrank ℤ (concreteLatA c K q ω2 hω2 A).Λ = (d + m) * c.totient :=
      U12A2.finrank_of_index_ne_zero c K (U12A2.LamA q A) (hfin A)
    have hpos : 0 < (d + m) * c.totient := Nat.mul_pos hd (Nat.totient_pos.2 (NeZero.pos c))
    omega
  refine ⟨fun A => nd_LamA_eq c K q hd hq0 A ω2 hω2, fun A => ?_, fun A => ?_⟩
  · obtain ⟨W, _, _, hndW, _⟩ := U12A3.exists_stable_min_le hiso hfirst hex
      (U12A2.zetaMod c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
        (U12A2.omegaWt_pos d m hω2) (hfin A)) (hne A)
    unfold concreteLatA
    rw [← hndW]
    exact nd_pos _ W
  · exact U12A3.lemma124_le hP_low hiso hfirst hex
      (U12A2.zetaMod c K (U12A2.LamA q A) (U12A2.omegaWt d m ω2)
        (U12A2.omegaWt_pos d m hω2) (hfin A)) (hne A)

/-- Discharge of `U12A5.ExpectFacts` from `U12A4.expect_le` and the mass bridges. -/
theorem expectFacts_concrete {d m : ℕ} (ω2 : ℚ) (hω2 : 0 < ω2) :
    U12A5.ExpectFacts (U12A4.μA K q d m) K c.totient q d m (concreteIdealLat c K)
      (concreteLatA c K q (d := d) (m := m) ω2 hω2)
      (fun a => ENNReal.ofReal ((U12A5.Nm a / (q : ℝ) ^ c.totient) ^ m))
      (Real.sqrt (ω2 : ℝ))
      (CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m)) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hω2R : (0 : ℝ) < (ω2 : ℝ) := Rat.cast_pos.2 hω2
  have hlam0 : 0 < CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m) :=
    mul_pos (U12A2.nu_pos c)
      (U12XT10.lamq_pos _ _ _ _ _ (Real.sqrt_pos.2 hω2R) (Nat.cast_pos.2 hq0))
  refine ⟨(Measurable.of_discrete).aemeasurable, ?_, fun _ _ => rfl⟩
  have hfun : (fun A : Matrix (Fin m) (Fin d) (U12A4.Rq K q) =>
      rho (concreteLatA c K q ω2 hω2 A)
        (CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m)) ⊤) =
      fun A => U12A4.massA c K q A (ω2 : ℝ)
        (CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m)) := by
    funext A
    exact (massA_eq_rho c K q A ω2 hω2 _).symm
  rw [hfun]
  refine (U12A4.expect_le c K q d m hq0 (ω2 : ℝ) _ hω2R hlam0).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_ne : a ≠ ⊥ := ideal_ne_bot_of_mem_divs K q ha
  rw [concreteIdealLat_of_ne_bot c K ha_ne, massIdeal_eq_rho c K a ha_ne,
    massIdeal_eq_rho c K a ha_ne]
  rfl

/-- Unconditional ring-transfer bound (`U12XT10.RingTransferProp127`) for the concrete `q`-ary
module lattice `Λ_A^ω`, from the three named statements `PoissonFacts`, `ReverseMinkowski`, and
`CanonSpec`. -/
theorem ringTransfer_final (hc : 3 ≤ c) {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (ω2 : ℚ) (hω2 : 1 ≤ ω2)
    (hlarge : U12A8.LargeModulus c K q (d := d) (m := m) (Real.sqrt (ω2 : ℝ)))
    (η : ℝ) (hη : 0 < η)
    (hP : PoissonFacts) (hRM : ReverseMinkowski) (hcan : CanonSpec) :
    U12XT10.RingTransferProp127 (U12A4.μA K q d m)
      {A | ndmin (concreteLatA c K q ω2 (by linarith) A) ≤
        Real.exp (-η / 5) * (CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m))}
      (d + m) c.totient η (∑ a ∈ U12L13.divs (U12L13.qI K q), (U12A5.Nm a)⁻¹) ∧
    (∑ a ∈ U12L13.divs (U12L13.qI K q), (U12A5.Nm a)⁻¹) ≤
      3 * Real.exp (2 * ((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card) * Real.log (2 * q) := by
  have hω2_pos : (0 : ℚ) < ω2 := by linarith
  have hω1 : (1 : ℝ) ≤ Real.sqrt (ω2 : ℝ) := by
    have : (1 : ℝ) ≤ (ω2 : ℝ) := by exact_mod_cast hω2
    simpa using Real.sqrt_le_sqrt this
  obtain ⟨_, hP_eq, hP_mono⟩ := poissonFacts_frag hP
  have hRM' := reverseMinkowski_frag hRM
  have hid := idealFacts_concrete c K q hc hcan
  have hlat := latFacts_concrete c K q (d := d) (m := m) (by omega) ω2 hω2_pos hP hcan
  have hexp := expectFacts_concrete c K q (d := d) (m := m) ω2 hω2_pos
  have hlarge' :
      ((q : ℝ) / Real.sqrt (ω2 : ℝ)) ^ ((d : ℝ) * m / (d + m : ℕ)) ≥
        U12L13.thetaQ c K q * (10 * (Real.log c.totient + 2)) ^ (d + m) := by
    unfold U12A8.LargeModulus at hlarge
    simpa [Nat.cast_mul] using hlarge
  have hres := U12A5.prop127_R_ring_shape c K (U12A4.μA K q d m) q d m (d + m) rfl hd hm
    (concreteIdealLat c K) (concreteLatA c K q ω2 hω2_pos)
    (fun a => ENNReal.ofReal ((U12A5.Nm a / (q : ℝ) ^ c.totient) ^ m))
    (CycC.nu c) (Real.sqrt (ω2 : ℝ))
    (CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m))
    hRM' hP_eq hP_mono hid hlat hexp rfl hω1 hlarge' η hη
  exact ⟨(rtp127_A5_iff_XT10 _ _ _ _ _ _).1 hres.1, hres.2⟩

/-- Lift of `ringTransfer_final` to the product probability space `U12A8.mu`. -/
theorem ringTransfer_mu (hc : 3 ≤ c) {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (laws_s : Fin d → Fin (U12A8.nn c K) → Measure ℤ)
    (laws_e : Fin m → Fin (U12A8.nn c K) → Measure ℤ)
    [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
    (ω2 : ℚ) (hω2 : 1 ≤ ω2)
    (hlarge : U12A8.LargeModulus c K q (d := d) (m := m) (Real.sqrt (ω2 : ℝ)))
    (η : ℝ) (hη : 0 < η)
    (hP : PoissonFacts) (hRM : ReverseMinkowski) (hcan : CanonSpec) :
    U12A8.RTP127 (U12A8.mu c K q d m laws_s laws_e)
      {x | (concreteLatIface c K q d m ω2 (by linarith)).ndmin x.1 ≤
        Real.exp (-η / 5) * (CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m))}
      (d + m) (U12A8.nn c K) η (∑ a ∈ U12L13.divs (U12L13.qI K q), (U12A5.Nm a)⁻¹) ∧
    (∑ a ∈ U12L13.divs (U12L13.qI K q), (U12A5.Nm a)⁻¹) ≤
      3 * Real.exp (2 * ((q.primeFactors).filter (· ∣ Nat.lcm 2 c)).card) * Real.log (2 * q) := by
  obtain ⟨hRT, hS⟩ := ringTransfer_final c K q hc hd hm ω2 hω2 hlarge η hη hP hRM hcan
  refine ⟨?_, hS⟩
  unfold U12A8.RTP127
  set E : Set (Matrix (Fin m) (Fin d) (U12A4.Rq K q)) :=
    {A | ndmin (concreteLatA c K q ω2 (by linarith) A) ≤
      Real.exp (-η / 5) * (CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m))}
  have hpre : {x : U12A8.Omega c K q d m |
      (concreteLatIface c K q d m ω2 (by linarith)).ndmin x.1 ≤
        Real.exp (-η / 5) * (CycC.nu c * U12XT10.lamq (Real.sqrt (ω2 : ℝ)) q d m (d + m))} =
      E ×ˢ Set.univ := by
    ext x
    simp [E, concreteLatIface]
  have := U12A8.muA_prob K q (d := d) (m := m)
  rw [hpre, U12A8.mu, Measure.prod_prod, measure_univ, mul_one, ← muA_eq K q d m, U12A8.nn_eq c K]
  exact hRT

/-- From `CanonSpec` and `3 ≤ c`, the constant `CycC.nu c` satisfies `CycC.nu c ≤ 1`. -/
theorem nu_le_one_of_canon (hc : 3 ≤ c) (hcan : CanonSpec) : CycC.nu c ≤ 1 := by
  obtain ⟨hiso, hfirst, hex, _⟩ := canonSpec_frag hcan
  set L := U12A2.idealLat c (Targets.Kc c) (⊤ : Ideal (𝓞 (Targets.Kc c))) top_ne_bot
  have hnd_top : nd L ⊤ = CycC.nu c := by
    have h := U12A2.nd_idealLat c hc (Targets.Kc c) ⊤ top_ne_bot
    simp only [Ideal.absNorm_top, Nat.cast_one, Real.one_rpow, mul_one] at h
    exact h
  have hsemi : ndmin L = nd L ⊤ :=
    U12A3.semistable_rank1_le hiso hfirst hex
      (U12A2.zetaMod c (Targets.Kc c) (U12A2.idealSub (⊤ : Ideal (𝓞 (Targets.Kc c))))
        (fun _ => 1) (fun _ => one_pos)
        (U12A2.idealSub_index_ne_zero (Targets.Kc c) ⊤ top_ne_bot)) (by omega)
  let v : L.Λ := ⟨fun _ => (1 : 𝓞 (Targets.Kc c)), fun _ _ => Submodule.mem_top⟩
  have hv0 : v ≠ 0 := fun h => one_ne_zero (congrFun (congrArg Subtype.val h) 0)
  have hli : LinearIndependent ℤ (fun _ : Fin 1 => v) := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    rw [Fin.sum_univ_one] at hg
    have hB0 : L.B (g 0 • v) v = 0 := by rw [hg, map_zero, LinearMap.zero_apply]
    rw [map_smul, LinearMap.smul_apply, zsmul_eq_mul] at hB0
    have hpos : (0 : ℚ) < L.B v v := L.pos v hv0
    have hg0 : (g 0 : ℚ) = 0 := (mul_eq_zero.mp hB0).resolve_right hpos.ne'
    have hg0Z : g 0 = 0 := Int.cast_eq_zero.mp hg0
    rwa [Subsingleton.elim i 0]
  set W : Submodule ℤ L.Λ := Submodule.span ℤ (Set.range fun _ : Fin 1 => v)
  have hW_ne : W ≠ ⊥ := fun h => hv0 (by
    have hvW : v ∈ W := Submodule.subset_span ⟨0, rfl⟩
    rwa [h, Submodule.mem_bot] at hvW)
  let b : Module.Basis (Fin 1) ℤ W := Module.Basis.span hli
  have hb0 : ((b 0 : W) : L.Λ) = v := Module.Basis.coe_span_apply hli 0
  have hrk : rkL L W = 1 := by
    rw [rkL, Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hdet : detSq L W = 1 := by
    rw [detSq_eq L W b, Matrix.det_eq_elem_of_subsingleton _ (0 : Fin 1)]
    simp only [Matrix.of_apply, hb0]
    change |(((U12A2.idealLat c (Targets.Kc c) ⊤ top_ne_bot).B v v : ℚ) : ℝ)| = 1
    rw [U12A2.idealLat_B]
    change |((U12L19.form c (Targets.Kc c) 1 1 : ℚ) : ℝ)| = 1
    rw [form_one_one c (Targets.Kc c), abs_one]
  have hndW : nd L W = 1 := by
    simp [nd, hdet, hrk]
  calc CycC.nu c = nd L ⊤ := hnd_top.symm
    _ = ndmin L := hsemi.symm
    _ ≤ nd L W := ndmin_le_nd L W hW_ne
    _ = 1 := hndW

end A5Discharge

section NormDischarge

variable (c : ℕ) [NeZero c]

/-- The constant `U12L12.tauC c` is strictly positive. -/
theorem tauC_pos : 0 < U12L12.tauC c := by
  have hnn : 0 ≤ U12L12.tauC c := Real.sqrt_nonneg _
  have h1 := U12A7.form_le_tau c (1 : Targets.Rc c)
  have hf : ((U12L19.form c (Targets.Kc c) 1 1 : ℚ) : ℝ) = 1 := form_one_one c (Targets.Kc c)
  change ((U12L19.form c (Targets.Kc c) 1 1 : ℚ) : ℝ) ≤ _ at h1
  rw [hf] at h1
  refine lt_of_le_of_ne hnn fun h0 => ?_
  rw [← h0, zero_pow two_ne_zero, zero_mul] at h1
  linarith

/-- Discharge of `U12A8.NormBound1P c K (U12L12.tauC c)` from `U12A7.form_le_tau` for every
cyclotomic extension `K` of conductor `c`. -/
theorem normBound1_concrete (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {c} ℚ K] :
    U12A8.NormBound1P c K (U12L12.tauC c) := by
  have hζK := IsCyclotomicExtension.zeta_spec c ℚ K
  have hζC := IsCyclotomicExtension.zeta_spec c ℚ (Targets.Kc c)
  let pbK := hζK.powerBasis ℚ
  let pbC := hζC.powerBasis ℚ
  have hmin : minpoly ℚ pbK.gen = minpoly ℚ pbC.gen := by
    simp only [pbK, pbC, IsPrimitiveRoot.powerBasis_gen]
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζK (NeZero.pos c),
      ← Polynomial.cyclotomic_eq_minpoly_rat hζC (NeZero.pos c)]
  let e : K ≃ₐ[ℚ] Targets.Kc c := pbK.equivOfMinpoly pbC hmin
  have he_gen : e (IsCyclotomicExtension.zeta c ℚ K) =
      IsCyclotomicExtension.zeta c ℚ (Targets.Kc c) := by
    simpa [pbK, pbC] using pbK.equivOfMinpoly_gen pbC hmin
  let eO : 𝓞 K ≃+* Targets.Rc c := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  have heO_gen : eO (U12L13.pbZ c K).gen = hζC.toInteger := by
    apply RingOfIntegers.ext
    rw [U12L13.pbZ_gen]
    change e (IsCyclotomicExtension.zeta c ℚ K) = IsCyclotomicExtension.zeta c ℚ (Targets.Kc c)
    exact he_gen
  have heO_basis : ∀ j : Fin (U12A8.nn c K),
      eO ((U12L13.pbZ c K).basis j) = Targets.pbasis c (finCongr (U12A8.nn_eq c K) j) := by
    intro j
    rw [U12L13.basis_eq_pow, map_pow, heO_gen]
    simp only [Targets.pbasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
      IsPrimitiveRoot.integralPowerBasis_gen, finCongr_symm_apply_coe, finCongr_apply_coe]
  intro z
  set x := U12A8.ofCoef c K z with hx_def
  have hxO : eO x =
      ∑ i : Fin c.totient, z ((finCongr (U12A8.nn_eq c K)).symm i) • Targets.pbasis c i := by
    rw [hx_def, U12A8.ofCoef, map_sum]
    refine Fintype.sum_equiv (finCongr (U12A8.nn_eq c K)) _ _ fun j => ?_
    rw [map_zsmul, heO_basis j, Equiv.symm_apply_apply]
  have hcoef : ∀ i : Fin c.totient,
      Targets.coef c (eO x) i = z ((finCongr (U12A8.nn_eq c K)).symm i) := by
    intro i
    unfold Targets.coef
    rw [hxO, map_sum, Finsupp.finsetSum_apply]
    simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  rw [Nrm_eq_form c K x]
  have hform : U12L19.form c K (x : K) (x : K) =
      U12L19.form c (Targets.Kc c) ((eO x : Targets.Rc c) : Targets.Kc c)
        ((eO x : Targets.Rc c) : Targets.Kc c) := by
    change U12L19.form c K (x : K) (x : K) = U12L19.form c (Targets.Kc c) (e (x : K)) (e (x : K))
    exact (U12A2.form_algEquiv c e (x : K) (x : K)).symm
  rw [hform]
  refine (U12A7.form_le_tau c (eO x)).trans (le_of_eq ?_)
  congr 1
  simp_rw [hcoef]
  exact Fintype.sum_equiv (finCongr (U12A8.nn_eq c K)).symm _ _ fun _ => rfl

/-- Discharge of `U12A8.NormBoundP` at `τ = U12L12.tauC c`. -/
theorem normBound_concrete (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {c} ℚ K] (q : ℕ) [NeZero q] {d m : ℕ} (ω B0 σe : ℝ) :
    U12A8.NormBoundP c K q (d := d) (m := m) ω (U12L12.tauC c) B0 σe :=
  U12A8.normBound_of_one c K q (U12L12.tauC c) (tauC_pos c).le (normBound1_concrete c K) ω B0 σe

end NormDischarge

section WindowDischarge

/-- Discharge of `U12A8.WindowUniformP` from `U12A4.window_uniform`. -/
theorem windowUniform_concrete (c : ℕ) [NeZero c] (hc : 3 ≤ c) (K : Type) [Field K]
    [NumberField K] [IsCyclotomicExtension {c} ℚ K] (q : ℕ) [NeZero q] [Fact q.Prime]
    {d m : ℕ} :
    U12A8.WindowUniformP c K q (d := d) (m := m) := by
  intro J hJ a ⟨l, hsl, hnorm⟩ w
  set s : Fin d → 𝓞 K := fun i => U12A8.ofCoef c K (a i)
  have hs : s ≠ 0 := fun h => hsl (congrFun h l)
  have hspan_le : Ideal.span {s l} ≤ U12A4.axI K q s := by
    unfold U12A4.axI
    refine le_trans ?_ le_sup_left
    exact Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self l))
  have hspan_ne : Ideal.span {s l} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hsl
  have hnorm_le : Ideal.absNorm (U12A4.axI K q s) ≤ Ideal.absNorm (Ideal.span {s l}) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hspan_ne))
      (Ideal.absNorm_dvd_absNorm_of_le hspan_le)
  have hcard_emb : Fintype.card (K →+* ℂ) = c.totient := by
    rw [Fintype.card_congr (RingHom.equivRatAlgHom K ℂ), AlgHom.card ℚ K ℂ]
    exact IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos c))
  have hsqrt : Real.sqrt (q : ℝ) ^ Fintype.card (K →+* ℂ) = (q : ℝ) ^ ((c.totient : ℝ) / 2) := by
    rw [hcard_emb, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
    congr 1; ring
  have hN : ((Ideal.absNorm (U12A4.axI K q s) : ℕ) : ℝ) ≤ (q : ℝ) ^ ((c.totient : ℝ) / 2) := by
    calc ((Ideal.absNorm (U12A4.axI K q s) : ℕ) : ℝ)
        ≤ ((Ideal.absNorm (Ideal.span {s l}) : ℕ) : ℝ) := by exact_mod_cast hnorm_le
      _ ≤ Real.sqrt (q : ℝ) ^ Fintype.card (K →+* ℂ) := hnorm
      _ = (q : ℝ) ^ ((c.totient : ℝ) / 2) := hsqrt
  have hW : (∀ j ∈ J, 2 * (j : ℕ) < c.totient) ∨ (∀ j ∈ J, c.totient ≤ 2 * (j : ℕ)) := by
    obtain ⟨M, hM⟩ := Nat.totient_even (n := c) (by omega)
    have hnn : U12A8.nn c K = 2 * M := by rw [U12A8.nn_eq]; omega
    rcases hJ with rfl | rfl
    · left
      intro j hj
      simp only [U12A8.Jlo, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      omega
    · right
      intro j hj
      simp only [U12A8.Jhi, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      omega
  have hcf : ∀ v : 𝓞 K ⧸ U12L13.qI K q, U12A8.cfQ c K q v = U12L13.cfS c K q v := by
    intro v
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [U12A8.cfQ_mk, U12L13.cfS_mk]
  let f : Matrix (Fin m) (Fin d) (U12A4.Rq K q) → (Fin m → J → ZMod q) :=
    fun A i j => U12L13.cfS c K q ((A.mulVec fun i' => Ideal.Quotient.mk (U12L13.qI K q) (s i')) i) j.1
  let t : Fin m → J → ZMod q := fun i j => w i j.1
  have hpre : {A : Matrix (Fin m) (Fin d) (U12A4.Rq K q) |
      ∀ i, ∀ j ∈ J, U12A8.winOf c K q A s i j = w i j} = f ⁻¹' {t} := by
    ext A
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, U12A8.winOf, hcf, f, t]
    constructor
    · intro h
      funext i j
      exact h i j.1 j.2
    · intro h i j hj
      exact congrFun (congrFun h i) ⟨j, hj⟩
  have hwin := U12A4.window_uniform c K q m s hs hN J hW
  rw [← muA_eq K q d m, hpre, ← Measure.map_apply (Measurable.of_discrete) (MeasurableSet.singleton t),
    hwin, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ t), Finset.card_univ]
  have hcard : Fintype.card (Fin m → J → ZMod q) = q ^ (m * J.card) := by
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ZMod.card, ← pow_mul]
    rw [mul_comm]
  rw [hcard, Nat.cast_pow, ENNReal.inv_pow]

end WindowDischarge

section TailDischarge

/-- Unconditional proof of `U12A8.SumsqTailP` by Hoeffding's inequality for bounded independent
squares. -/
theorem sumsqTail_concrete : U12A8.SumsqTailP := by
  intro Ω' _ P _ ι _ Y ES t b hind hmeas hb ht hae hES
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp only [h0, Nat.cast_zero, zero_mul, div_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
    exact prob_le_one
  · set z : ι → Ω' → ℝ := fun κ x => Y κ x ^ 2 with hz_def
    have hzm : ∀ κ, Measurable (z κ) := fun κ => (hmeas κ).pow_const 2
    have hzind : iIndepFun z P := hind.comp (fun _ v => v ^ 2) (fun _ => measurable_id.pow_const 2)
    set X : ι → Ω' → ℝ := fun κ x => z κ x - ∫ ω', z κ ω' ∂P with hX_def
    have hXind : iIndepFun X P :=
      hzind.comp (fun κ v => v - ∫ ω', z κ ω' ∂P) (fun _ => measurable_id.sub_const _)
    have hsub : ∀ κ ∈ (Finset.univ : Finset ι), HasSubgaussianMGF (X κ) ((‖b - 0‖₊ / 2) ^ 2) P := by
      intro κ _
      refine hasSubgaussianMGF_of_mem_Icc (hzm κ).aemeasurable
        ((hae κ).mono fun x hx => ⟨sq_nonneg _, hx⟩)
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hXind hsub ht
    have hinc : {x | t ≤ ∑ κ, Y κ x ^ 2 - ES} ⊆ {x | t ≤ ∑ κ ∈ Finset.univ, X κ x} := by
      intro x hx
      simp only [Set.mem_setOf_eq, hX_def, hz_def, Finset.sum_sub_distrib] at hx ⊢
      linarith
    have hexp : -t ^ 2 / (2 * ((∑ _κ ∈ (Finset.univ : Finset ι), ((‖b - 0‖₊ / 2) ^ 2 : NNReal) : NNReal) : ℝ)) =
        -(2 * t ^ 2 / ((Fintype.card ι : ℝ) * b ^ 2)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_zero]
      have hn : ‖b‖ = b := by rw [Real.norm_eq_abs]; exact abs_of_pos hb
      push_cast
      rw [hn]
      have hι : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hpos
      field_simp [hι.ne', hb.ne']
    rw [hexp] at h
    calc P {x | t ≤ ∑ κ, Y κ x ^ 2 - ES}
        ≤ P {x | t ≤ ∑ κ ∈ Finset.univ, X κ x} := measure_mono hinc
      _ = ENNReal.ofReal (P.real {x | t ≤ ∑ κ ∈ Finset.univ, X κ x}) := by
          rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal h

section TruncatedOmega

variable (c : ℕ) [NeZero c] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {c} ℚ K] (q : ℕ) [NeZero q] {d m : ℕ}

/-- Combined index type for the `(d + m) * n` integer coefficients of `(s, e)`. -/
abbrev CoordIdx (d m : ℕ) := (Fin d ⊕ Fin m) × Fin (U12A8.nn c K)

/-- The equivalence unpacking a combined coefficient vector into `(s, e)` coefficients. -/
def eCoords (d m : ℕ) :
    (CoordIdx c K d m → ℤ) ≃
      (Fin d → Fin (U12A8.nn c K) → ℤ) × (Fin m → Fin (U12A8.nn c K) → ℤ) where
  toFun f := (fun i j => f (Sum.inl i, j), fun i j => f (Sum.inr i, j))
  invFun p κ := Sum.elim p.1 p.2 κ.1 κ.2
  left_inv f := by
    funext κ
    rcases κ with ⟨i | i, j⟩ <;> rfl
  right_inv p := by
    apply Prod.ext <;> funext i j <;> rfl

@[simp] private lemma eCoords_symm_inl
    (p : (Fin d → Fin (U12A8.nn c K) → ℤ) × (Fin m → Fin (U12A8.nn c K) → ℤ))
    (i : Fin d) (j : Fin (U12A8.nn c K)) :
    (eCoords c K d m).symm p (Sum.inl i, j) = p.1 i j := rfl

@[simp] private lemma eCoords_symm_inr
    (p : (Fin d → Fin (U12A8.nn c K) → ℤ) × (Fin m → Fin (U12A8.nn c K) → ℤ))
    (i : Fin m) (j : Fin (U12A8.nn c K)) :
    (eCoords c K d m).symm p (Sum.inr i, j) = p.2 i j := rfl

/-- The coordinate law on `CoordIdx c K d m`. -/
def coordLaw (laws_s : Fin d → Fin (U12A8.nn c K) → Measure ℤ)
    (laws_e : Fin m → Fin (U12A8.nn c K) → Measure ℤ) : CoordIdx c K d m → Measure ℤ :=
  fun κ => Sum.elim laws_s laws_e κ.1 κ.2

/-- Single truncated weighted coordinate: `ω z` (for `s`) or `z` (for `e`), zeroed when
the absolute value exceeds `B0 σe`. -/
noncomputable def truncCoord (ω B0 σe : ℝ) : CoordIdx c K d m → ℤ → ℝ
  | (Sum.inl _, _), z => if |ω * ((z : ℤ) : ℝ)| ≤ B0 * σe then ω * ((z : ℤ) : ℝ) else 0
  | (Sum.inr _, _), z => if |((z : ℤ) : ℝ)| ≤ B0 * σe then ((z : ℤ) : ℝ) else 0

/-- Truncated weighted sum of squares on `U12A8.Omega c K q d m`. -/
noncomputable def SXtrunc (ω B0 σe : ℝ) (x : U12A8.Omega c K q d m) : ℝ :=
  ∑ κ : CoordIdx c K d m, truncCoord c K ω B0 σe κ ((eCoords c K d m).symm x.2 κ) ^ 2

/-- Expectation of the truncated weighted sum of squares. -/
noncomputable def EStrunc (laws_s : Fin d → Fin (U12A8.nn c K) → Measure ℤ)
    (laws_e : Fin m → Fin (U12A8.nn c K) → Measure ℤ) (ω B0 σe : ℝ) : ℝ :=
  ∑ κ : CoordIdx c K d m,
    ∫ z : ℤ, truncCoord c K ω B0 σe κ z ^ 2 ∂(coordLaw c K laws_s laws_e κ)

/-- Outside `U12A8.E3of`, the truncated sum of squares equals `U12A8.SXof`. -/
theorem SXtrunc_eq_of_not_mem (ω B0 σe : ℝ) (x : U12A8.Omega c K q d m)
    (hx : x ∉ U12A8.E3of c K q ω B0 σe) :
    SXtrunc c K q ω B0 σe x = U12A8.SXof c K q ω x := by
  have h1 : ∀ i j, |ω * ((x.2.1 i j : ℤ) : ℝ)| ≤ B0 * σe := fun i j => by
    by_contra hlt
    exact hx (Or.inl ⟨i, j, lt_of_not_ge hlt⟩)
  have h2 : ∀ i j, |((x.2.2 i j : ℤ) : ℝ)| ≤ B0 * σe := fun i j => by
    by_contra hlt
    exact hx (Or.inr ⟨i, j, lt_of_not_ge hlt⟩)
  unfold SXtrunc U12A8.SXof
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : (eCoords c K d m).symm x.2 (Sum.inl i, j) = x.2.1 i j := rfl
    rw [he]
    simp only [truncCoord]
    split_ifs with h
    · exact mul_pow _ _ _
    · exact absurd (h1 i j) h
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have he : (eCoords c K d m).symm x.2 (Sum.inr i, j) = x.2.2 i j := rfl
    rw [he]
    simp only [truncCoord]
    split_ifs with h
    · rfl
    · exact absurd (h2 i j) h

/-- The expectation of the truncated sum of squares is at most `(d + m) * n * σe²`. -/
theorem EStrunc_le (laws_s : Fin d → Fin (U12A8.nn c K) → Measure ℤ)
    (laws_e : Fin m → Fin (U12A8.nn c K) → Measure ℤ)
    (ω σs σe B0 : ℝ) (hω : 0 ≤ ω) (hσs : 0 ≤ σs) (hωσ : ω * σs ≤ σe)
    (hsmom : ∀ i j, Integrable (fun z : ℤ => ((z : ℤ) : ℝ) ^ 2) (laws_s i j) ∧
      ∫ z : ℤ, ((z : ℤ) : ℝ) ^ 2 ∂laws_s i j ≤ σs ^ 2)
    (hemom : ∀ i j, Integrable (fun z : ℤ => ((z : ℤ) : ℝ) ^ 2) (laws_e i j) ∧
      ∫ z : ℤ, ((z : ℤ) : ℝ) ^ 2 ∂laws_e i j ≤ σe ^ 2) :
    EStrunc c K laws_s laws_e ω B0 σe ≤ ((((d + m) * U12A8.nn c K : ℕ) : ℝ)) * σe ^ 2 := by
  unfold EStrunc
  calc ∑ κ : CoordIdx c K d m,
        ∫ z : ℤ, truncCoord c K ω B0 σe κ z ^ 2 ∂(coordLaw c K laws_s laws_e κ)
      ≤ ∑ _κ : CoordIdx c K d m, σe ^ 2 := by
        refine Finset.sum_le_sum fun κ _ => ?_
        rcases κ with ⟨i | i, j⟩
        · simp only [coordLaw, Sum.elim_inl, truncCoord]
          have hle : ∀ z : ℤ,
              (if |ω * ((z : ℤ) : ℝ)| ≤ B0 * σe then ω * ((z : ℤ) : ℝ) else 0) ^ 2 ≤
                ω ^ 2 * ((z : ℤ) : ℝ) ^ 2 := fun z => by
            split_ifs
            · exact le_of_eq (mul_pow _ _ _)
            · rw [zero_pow two_ne_zero]; positivity
          have hint : Integrable (fun z : ℤ => ω ^ 2 * ((z : ℤ) : ℝ) ^ 2) (laws_s i j) :=
            (hsmom i j).1.const_mul (ω ^ 2)
          calc ∫ z : ℤ, (if |ω * ((z : ℤ) : ℝ)| ≤ B0 * σe then ω * ((z : ℤ) : ℝ) else 0) ^ 2
                  ∂laws_s i j
              ≤ ∫ z : ℤ, ω ^ 2 * ((z : ℤ) : ℝ) ^ 2 ∂laws_s i j :=
                integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint
                  (Filter.Eventually.of_forall hle)
            _ = ω ^ 2 * ∫ z : ℤ, ((z : ℤ) : ℝ) ^ 2 ∂laws_s i j := integral_const_mul _ _
            _ ≤ ω ^ 2 * σs ^ 2 := mul_le_mul_of_nonneg_left (hsmom i j).2 (sq_nonneg _)
            _ = (ω * σs) ^ 2 := (mul_pow _ _ _).symm
            _ ≤ σe ^ 2 := pow_le_pow_left₀ (mul_nonneg hω hσs) hωσ 2
        · simp only [coordLaw, Sum.elim_inr, truncCoord]
          have hle : ∀ z : ℤ,
              (if |((z : ℤ) : ℝ)| ≤ B0 * σe then ((z : ℤ) : ℝ) else 0) ^ 2 ≤
                ((z : ℤ) : ℝ) ^ 2 := fun z => by
            split_ifs
            · exact le_rfl
            · rw [zero_pow two_ne_zero]; positivity
          calc ∫ z : ℤ, (if |((z : ℤ) : ℝ)| ≤ B0 * σe then ((z : ℤ) : ℝ) else 0) ^ 2 ∂laws_e i j
              ≤ ∫ z : ℤ, ((z : ℤ) : ℝ) ^ 2 ∂laws_e i j :=
                integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
                  (hemom i j).1 (Filter.Eventually.of_forall hle)
            _ ≤ σe ^ 2 := (hemom i j).2
    _ = ((((d + m) * U12A8.nn c K : ℕ) : ℝ)) * σe ^ 2 := by
        simp [CoordIdx, Fintype.card_prod, Fintype.card_sum]

/-- Pushforward of `U12A8.mu` to the combined coefficient vector space is the product measure
`Measure.pi (coordLaw ...)`. -/
theorem map_coords_mu (laws_s : Fin d → Fin (U12A8.nn c K) → Measure ℤ)
    (laws_e : Fin m → Fin (U12A8.nn c K) → Measure ℤ)
    [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)] :
    (U12A8.mu c K q d m laws_s laws_e).map (fun x => (eCoords c K d m).symm x.2) =
      Measure.pi (coordLaw c K laws_s laws_e) := by
  have := U12A8.muA_prob K q (d := d) (m := m)
  have : ∀ κ : CoordIdx c K d m, IsProbabilityMeasure (coordLaw c K laws_s laws_e κ) := by
    rintro ⟨i | i, j⟩ <;> simp only [coordLaw, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  refine Measure.ext_of_singleton fun f => ?_
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton f)]
  have hpre : (fun x : U12A8.Omega c K q d m => (eCoords c K d m).symm x.2) ⁻¹' {f} =
      Set.univ ×ˢ ({(eCoords c K d m f).1} ×ˢ {(eCoords c K d m f).2}) := by
    ext ⟨A, a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_univ, true_and]
    constructor
    · intro h
      have h2 := congrArg (eCoords c K d m) h
      simp only [Equiv.apply_symm_apply] at h2
      exact Prod.ext_iff.1 h2
    · rintro ⟨rfl, rfl⟩
      exact Equiv.symm_apply_apply (eCoords c K d m) f
  rw [hpre, U12A8.mu, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
    Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton]
  simp_rw [Measure.pi_singleton]
  rw [Fintype.prod_prod_type, Fintype.prod_sum_type]
  rfl

/-- Discharge of `U12A8.OneSidedTailP` for the truncated sum of squares `SXtrunc` on `U12A8.mu`. -/
theorem oneSidedTail_trunc_mu (laws_s : Fin d → Fin (U12A8.nn c K) → Measure ℤ)
    (laws_e : Fin m → Fin (U12A8.nn c K) → Measure ℤ)
    [∀ i j, IsProbabilityMeasure (laws_s i j)] [∀ i j, IsProbabilityMeasure (laws_e i j)]
    (ω B0 σe t : ℝ) (hB : 0 < B0) (hσ : 0 < σe) (ht : 0 ≤ t) :
    U12A8.OneSidedTailP (U12A8.mu c K q d m laws_s laws_e) (SXtrunc c K q ω B0 σe)
      (EStrunc c K laws_s laws_e ω B0 σe) t (B0 ^ 2 * σe ^ 2) ((d + m) * U12A8.nn c K) := by
  have : ∀ κ : CoordIdx c K d m, IsProbabilityMeasure (coordLaw c K laws_s laws_e κ) := by
    rintro ⟨i | i, j⟩ <;> simp only [coordLaw, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  set Q : Measure (CoordIdx c K d m → ℤ) := Measure.pi (coordLaw c K laws_s laws_e) with hQ_def
  have : IsProbabilityMeasure Q := by rw [hQ_def]; infer_instance
  let Y : CoordIdx c K d m → (CoordIdx c K d m → ℤ) → ℝ :=
    fun κ f => truncCoord c K ω B0 σe κ (f κ)
  have hind : iIndepFun Y Q :=
    iIndepFun_pi (μ := coordLaw c K laws_s laws_e) (X := truncCoord c K ω B0 σe)
      (fun _ => (measurable_of_countable _).aemeasurable)
  have hae : ∀ κ, ∀ᵐ f ∂Q, Y κ f ^ 2 ≤ B0 ^ 2 * σe ^ 2 := by
    intro κ
    refine Filter.Eventually.of_forall fun f => ?_
    rcases κ with ⟨i | i, j⟩
    · simp only [Y, truncCoord]
      split_ifs with h
      · calc (ω * ((f (Sum.inl i, j) : ℤ) : ℝ)) ^ 2
            = |ω * ((f (Sum.inl i, j) : ℤ) : ℝ)| ^ 2 := (sq_abs _).symm
          _ ≤ (B0 * σe) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
          _ = B0 ^ 2 * σe ^ 2 := mul_pow _ _ _
      · rw [zero_pow two_ne_zero]; positivity
    · simp only [Y, truncCoord]
      split_ifs with h
      · calc ((f (Sum.inr i, j) : ℤ) : ℝ) ^ 2
            = |((f (Sum.inr i, j) : ℤ) : ℝ)| ^ 2 := (sq_abs _).symm
          _ ≤ (B0 * σe) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
          _ = B0 ^ 2 * σe ^ 2 := mul_pow _ _ _
      · rw [zero_pow two_ne_zero]; positivity
  have hES_eq : ∑ κ : CoordIdx c K d m, ∫ f, Y κ f ^ 2 ∂Q =
      EStrunc c K laws_s laws_e ω B0 σe := by
    unfold EStrunc
    refine Finset.sum_congr rfl fun κ _ => ?_
    exact integral_comp_eval (μ := coordLaw c K laws_s laws_e) (i := κ)
      (f := fun z => truncCoord c K ω B0 σe κ z ^ 2)
      (measurable_of_countable _).aestronglyMeasurable
  have htail := sumsqTail_concrete Q Y (EStrunc c K laws_s laws_e ω B0 σe) t (B0 ^ 2 * σe ^ 2)
    hind (fun _ => measurable_of_countable _) (by positivity) ht hae hES_eq.le
  have hcard : (Fintype.card (CoordIdx c K d m) : ℝ) = (((d + m) * U12A8.nn c K : ℕ) : ℝ) := by
    simp [CoordIdx, Fintype.card_prod, Fintype.card_sum]
  rw [hcard] at htail
  unfold U12A8.OneSidedTailP
  set T : Set (CoordIdx c K d m → ℤ) :=
    {f | t ≤ ∑ κ, Y κ f ^ 2 - EStrunc c K laws_s laws_e ω B0 σe}
  have hpre : {x : U12A8.Omega c K q d m |
      t ≤ SXtrunc c K q ω B0 σe x - EStrunc c K laws_s laws_e ω B0 σe} =
      (fun x => (eCoords c K d m).symm x.2) ⁻¹' T := rfl
  rw [hpre, ← Measure.map_apply (measurable_of_countable _) (Set.to_countable T).measurableSet,
    map_coords_mu c K q laws_s laws_e]
  exact htail

end TruncatedOmega

end TailDischarge

end U12A9
