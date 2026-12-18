import U11A_Test

/-!
# Lemma 3(a)

For N = 2M, multiplication of both parts of every sample by the same
power of x preserves the law for each fixed secret. The slot widths are
positive and may differ. The result holds for every positive M.

Lean: cost model with named primitive costs. The primitives are a uniform
exponent draw, a signed permutation of a residue vector, a cell read,
a midpoint computation, a signed permutation of a torus vector and an
invocation of the test with its advice.
-/

noncomputable section

open Real MeasureTheory ProbabilityTheory MlweA MlweM U11Z

namespace U11A

structure RotationCosts where
  draw : ℕ
  permuteKey : ℕ
  read : ℕ
  midpoint : ℕ
  permuteTorus : ℕ
  test : ℕ

def circuitCost (C : RotationCosts) (M k m : ℕ) : ℕ :=
  C.draw + (∑ _i : Fin m, ((∑ _t : Fin k, C.permuteKey) +
    (∑ _c : Fin (2 * M), (C.read + C.midpoint)) + C.permuteTorus +
    ∑ _c : Fin (2 * M), C.read)) + C.test

theorem circuitCost_eq (C : RotationCosts) (M k m : ℕ) :
    circuitCost C M k m = C.draw +
      m * (k * C.permuteKey + 2 * M * (C.read + C.midpoint) + C.permuteTorus +
        2 * M * C.read) + C.test := by
  simp [circuitCost]

/-- Fixed secret, independent samples and a common exponent for the entire input. -/
theorem lemma3a {M k q m : ℕ} [NeZero M] [NeZero q] (_hk : 1 ≤ k) (_hm : 1 ≤ m)
    (_hq : 2 ≤ q) (p : ℕ) (r : Fin M → ℝ) (hr : ∀ j, 0 < r j) (s : Key M k q) :
    (∀ C : ℝ, MeasurePreserving (xmul (2 * M)) (volume.withDensity (density r C))
      (volume.withDensity (density r C))) ∧
    MeasurePreserving (xmul (2 * M)) (nuE M r) (nuE M r) ∧
    RotationIdentity m p (mlwe r s) ∧ RotationIdentity m p (uniformLaw M k q) ∧
    (∀ C : ℝ, IsProbabilityMeasure (volume.withDensity (density r C)) →
      RotationIdentity m p (fromNoise s (volume.withDensity (density r C)))) ∧
    (∀ C, circuitCost C M k m = C.draw +
      m * (k * C.permuteKey + 2 * M * (C.read + C.midpoint) + C.permuteTorus +
        2 * M * C.read) + C.test) :=
  ⟨gaussian_rotation r, ⟨(xmul _).continuous.measurable, nuE_xmul M r⟩,
    rotation_identity m p _ (mlwe_rotation r s)
      (fromNoise_offGrid s _ (nuE_nonatomic r hr) p),
    rotation_identity m p _ uniform_rotation (uniform_offGrid p),
    fun C hC => by
      letI := hC
      exact density_identity m p r C s,
    fun C => circuitCost_eq C M k m⟩

/-- The constant polynomials 1 and 2 in the ring modulo 4. -/
def publicOne : Key 1 1 4 := fun _ c => if c = 0 then 1 else 0
def secretTwo : Key 1 1 4 := fun _ c => if c = 0 then 2 else 0
def rates : Fin 1 → ℝ := fun _ => 1 / 2

def gate : Key 1 1 4 → ℝ := ({publicOne} : Set (Key 1 1 4)).indicator 1

def probe (y : Sample 1 1 4) : ℝ := gate y.1 * ((1 + cos (2 * π * y.2 0)) / 2)

def testOne (w : Batch 1 1 4 1) : ℝ := probe (w 0)

lemma probe_meas : Measurable probe := by
  have hg : Measurable fun y : Sample 1 1 4 => gate y.1 :=
    (measurable_of_finite gate).comp measurable_fst
  have hc : Measurable fun y : Sample 1 1 4 => y.2 0 :=
    (measurable_pi_apply (0 : Fin (2 * 1))).comp measurable_snd
  have ht : Measurable fun y : Sample 1 1 4 => (1 + cos (2 * π * y.2 0)) / 2 :=
    ((continuous_cos.measurable.comp (hc.const_mul (2 * π))).const_add 1).div_const 2
  exact hg.mul ht

lemma testOne_meas : Measurable testOne := probe_meas.comp (measurable_pi_apply 0)

lemma testOne_range (w : Batch 1 1 4 1) : testOne w ∈ Set.Icc (0 : ℝ) 1 := by
  have h := abs_le.mp (abs_cos_le_one (2 * π * (w 0).2 0))
  by_cases ha : (w 0).1 = publicOne
  · have hg : gate (w 0).1 = 1 := by simp [gate, ha]
    simp only [testOne, probe, hg, one_mul, Set.mem_Icc]
    constructor <;> linarith
  · simp [testOne, probe, gate, Set.indicator, ha]

lemma gate_mean : (∫ a, gate a ∂keyLaw 1 1 4) = 1 / 16 := by
  have hc : Fintype.card (Key 1 1 4) = 16 := by
    unfold Key
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card]
    norm_num [Fintype.card_fin]
  unfold gate
  rw [integral_indicator_one (measurableSet_singleton publicOne), measureReal_def, keyLaw,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ publicOne),
    Finset.card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast, hc]
  norm_num

def harmonic (e : Co (2 * 1)) := cos (2 * π * e 0)
def bias := ∫ e, harmonic e ∂nuE 1 rates

lemma harmonic_meas : Measurable harmonic := by
  have h : Measurable fun e : Co (2 * 1) => e 0 :=
    (measurable_pi_apply (0 : Fin (2 * 1))).comp (PiLp.continuous_ofLp 2 _).measurable
  exact continuous_cos.measurable.comp (h.const_mul (2 * π))

lemma bias_pos : 0 < bias := by
  unfold bias nuE
  rw [integral_map (evec_meas 1 rates).aemeasurable harmonic_meas.aestronglyMeasurable]
  change 0 < ∫ z : Zs 1, cos (2 * π * ecoef 1 rates z 0) ∂stdGaussian (Zs 1)
  rw [(gauss_cos_sin (ecoef_law 1 (by decide) rates 0) (2 * π)).1]
  exact exp_pos _

def acceptOne (s : Key 1 1 4) := ∫ w, testOne w ∂iid 1 (mlwe rates s)

lemma probe_formula (s : Key 1 1 4) (d : ℝ)
    (hd : ∀ t : ℝ, cos (2 * π * (phase publicOne s 0 + t)) = d * cos (2 * π * t)) :
    acceptOne s = (1 + d * bias) / 32 := by
  have hprod (a : Key 1 1 4) (e : Co (2 * 1)) :
      probe (emit s (a,e)) = gate a * ((1 + d * harmonic e) / 2) := by
    by_cases ha : a = publicOne
    · subst a
      have hf (x : ℝ) : cos (2 * π * Int.fract x) = cos (2 * π * x) := by
        simpa using cos_fract_sub 1 x 0
      simp only [probe, emit, sample, harmonic, hf, hd]
    · simp [probe, emit, sample, gate, Set.indicator, ha]
  have hi : Integrable harmonic (nuE 1 rates) :=
    (integrable_const (1 : ℝ)).mono' harmonic_meas.aestronglyMeasurable
      (ae_of_all _ fun e => by simpa [harmonic] using abs_cos_le_one (2 * π * e 0))
  have hi' : (∫ e, (1 + d * harmonic e) / 2 ∂nuE 1 rates) = (1 + d * bias) / 2 := by
    rw [integral_div, integral_add (integrable_const (1 : ℝ)) (hi.const_mul d), integral_const_mul]
    simp [bias]
    exact probReal_univ (μ := nuE 1 rates)
  calc
    acceptOne s = ∫ y, probe y ∂mlwe rates s :=
      integral_comp_eval (μ := fun _ : Fin 1 => mlwe rates s) (i := 0) (f := probe)
        probe_meas.aestronglyMeasurable
    _ = ∫ w, gate w.1 * ((1 + d * harmonic w.2) / 2) ∂(keyLaw 1 1 4).prod (nuE 1 rates) := by
      unfold mlwe fromNoise
      rw [integral_map (emit_meas s).aemeasurable probe_meas.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun w => hprod w.1 w.2)
    _ = _ := by
      rw [integral_prod_mul gate (fun e => (1 + d * harmonic e) / 2), gate_mean, hi']
      ring

set_option maxHeartbeats 600000 in
lemma two_phases : phase publicOne secretTwo 0 = 1 / 2 ∧
    phase publicOne (keyX secretTwo) 0 = 0 := by
  have h₁ : (dotCoeff publicOne secretTwo 0).val = 2 := by
    simp only [dotCoeff, Fin.sum_univ_one, Fin.sum_univ_two] <;> decide
  have h₂ : (dotCoeff publicOne (keyX secretTwo) 0).val = 0 := by
    simp only [dotCoeff, Fin.sum_univ_one, Fin.sum_univ_two] <;> decide
  norm_num [phase, h₁, h₂]

lemma two_acceptances : acceptOne secretTwo = (1 - bias) / 32 ∧
    acceptOne (keyX secretTwo) = (1 + bias) / 32 := by
  constructor
  · have h := probe_formula secretTwo (-1) (by
      intro t
      rw [two_phases.1, show 2 * π * (1 / 2 + t) = 2 * π * t + π by ring, cos_add_pi]
      ring)
    simpa [sub_eq_add_neg] using h
  · have h := probe_formula (keyX secretTwo) 1 (by intro t; rw [two_phases.2, zero_add, one_mul])
    simpa using h

/-- Acceptance averaged over the four secrets x^J s with multiplicity. -/
def changedSecretMean : ℝ :=
  (1 / 4) * ∑ J : Fin 4, acceptOne (keyX^[J.val] secretTwo)

lemma changedSecretMean_eq : changedSecretMean = 1 / 32 := by
  have he : keyX (keyX secretTwo) = secretTwo := by
    funext t c
    fin_cases t <;> fin_cases c <;> decide
  unfold changedSecretMean
  rw [Fin.sum_univ_four]
  change 1 / 4 * (acceptOne secretTwo + acceptOne (keyX secretTwo) +
    acceptOne (keyX (keyX secretTwo)) + acceptOne (keyX (keyX (keyX secretTwo)))) = _
  rw [he, two_acceptances.1, two_acceptances.2]
  ring

/-- At zero width and zero phase every coordinate is a boundary point.
Negating the midpoint of the first half gives a point in the second half. -/
lemma zero_width : ¬ RotationIdentity 1 1 (mlwe (fun _ => 0) (0 : Key 1 1 4)) := by
  intro h
  let r : Fin 1 → ℝ := fun _ => 0
  let s : Key 1 1 4 := 0
  obtain ⟨z, hz⟩ := ((block_preserving 1 r s).quasiMeasurePreserving.ae h.boundaries).exists
  let y := U11Z.block r s z 0
  let c : Fin (2 * 1) := 0
  have hzero : y.2 (c - 1) = 0 := by
    change Int.fract (phase (z 0).1 0 (c - 1) + ecoef 1 (fun _ => 0) (z 0).2 (c - 1)) = 0
    simp [phase, dotCoeff, ecoef_expand]
  have he := congrArg (fun v : Fin 1 → Cells 1 1 4 => (v 0).2 c) (hz 1)
  change ⌊(2 : ℝ) ^ 1 * Int.fract (-middle 1 (y.2 (c - 1)))⌋ =
    ⌊(2 : ℝ) ^ 1 * Int.fract (-y.2 (c - 1))⌋ at he
  rw [hzero] at he
  have hmid : middle 1 0 = 1 / 4 := by norm_num [middle, MlweConstants.floorP]
  have hfrac : Int.fract (-(1 / 4 : ℝ)) = 3 / 4 := by
    rw [Int.fract_eq_iff]
    exact ⟨by norm_num, by norm_num, -1, by norm_num⟩
  rw [hmid, hfrac, neg_zero, Int.fract_zero, mul_zero, Int.floor_zero, Int.floor_eq_iff] at he
  norm_num at he

/-- For N = 2, q = 4 and k = m = 1 the simultaneous rotation fixes
acceptance. Averaging the secret instead gives strictly larger acceptance. -/
theorem lemma3a_nonvacuous :
    (∀ j, 0 < rates j) ∧
    RotationIdentity 1 1 (mlwe rates secretTwo) ∧ RotationIdentity 1 1 (uniformLaw 1 1 4) ∧
    Measurable testOne ∧ (∀ w, testOne w ∈ Set.Icc (0 : ℝ) 1) ∧
    (∫ w, Trot testOne w ∂iid 1 (mlwe rates secretTwo)) = acceptOne secretTwo ∧
    (∫ w, Trot testOne w ∂iid 1 (mlwe rates secretTwo)) < changedSecretMean ∧
    changedSecretMean = 1 / 32 ∧
    ¬ RotationIdentity 1 1 (mlwe (fun _ => 0) (0 : Key 1 1 4)) := by
  have hr : ∀ j, 0 < rates j := by intro j; norm_num [rates]
  obtain ⟨_, _, h, hu, _⟩ := lemma3a (m := 1) (by decide) (by decide) (by decide)
    1 rates hr secretTwo
  have ht := h.exactTest testOne testOne_meas testOne_range
  refine ⟨hr, h, hu, testOne_meas, testOne_range, ht, ?_, changedSecretMean_eq, zero_width⟩
  rw [ht, changedSecretMean_eq]
  change acceptOne secretTwo < 1 / 32
  rw [two_acceptances.1]
  linarith [bias_pos]

end U11A
