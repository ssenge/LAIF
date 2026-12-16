import Mathlib
import MlweConstants

/-!
# Lemma 2 (a test from a solver) and Lemma 3 (rotations and slots)

Real arithmetic and probability of Lemmas 2 and 3 of the reduction.

## Statements

* `lemma2a`: Lemma 2(a). In the product model (first factor: the first `m` samples and the advice
  of the solver, second factor: the last `m''` samples), if the solver finds the secret with
  probability at least `δ`, then the test accepts with probability at least
  `0.9 δ`.
* `lemma2b`: Lemma 2(b) for samples with an arbitrary secret, and `lemma2b_uniform`: for uniform
  samples. The test accepts with probability at most `δ / 10` when one slot rate is at least
  `α (2N)^{1/2}`.
* `lemma3a_secret`, `lemma3a_uniform_secret`, `lemma3a_uniform_samples`: Lemma 3(a), rotations of
  the samples: the acceptance probability of the rotated circuit is the average over `J` of the
  acceptance probability with the rotated secret; for a uniform secret, and for uniform samples,
  it equals that of the circuit itself. `lemma3_centres` is the remark before (a).
* `lemma3b_block`, `commute_complex_linear`, `plane_scalar`, `eigenblock_invariant`,
  `eigenblocks_orthogonal`, `orth_invariant`, `slot_cos_injective`: Lemma 3(b), a self-adjoint
  real-linear map commuting with the rotation of a slot block is complex linear there, preserves
  the blocks and their orthogonal complements, and compresses to `½ tr` times the identity on the
  plane.
* Non-vacuity: `lemma2a_content`, `lemma2b_content`, `lemma2b_uniform_content`,
  `lemma3a_content`, `lemma3b_content`; necessity of hypotheses: `lemma2a_needs_solver`,
  `lemma2b_needs_far`, `lemma3b_needs_commute`.

The quantum circuit and its advice enter only through the first factor of the product model and the
event `{guess = secret}` of probability at least `δ` (the definition of a `δ`-solver). No result of
another paper is assumed: Hoeffding's inequality and the Gaussian characteristic function are
taken from Mathlib.

-/

namespace MlweA

open Real MeasureTheory ProbabilityTheory MlweConstants
open scoped NNReal

theorem hoeffding_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (X i))
    (hb : ∀ i ω, |X i ω| ≤ 1) (hind : iIndepFun X μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (1 / (n : ℝ)) * ∑ i, ∫ x, X i x ∂μ + t ≤ (1 / (n : ℝ)) * ∑ i, X i ω} ≤
      exp (-(n * t ^ 2 / 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set Z : Fin n → Ω → ℝ := fun i ω => X i ω - μ[X i] with hZ
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Z i) (1 : ℝ≥0) μ := by
    intro i _
    have := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := X i) (a := -1) (b := 1)
      (hm i).aemeasurable (ae_of_all _ fun ω => abs_le.1 (hb i ω))
    have e : ((‖(1 : ℝ) - -1‖₊ / 2 : ℝ≥0) ^ 2) = 1 := by
      ext; simp; norm_num
    rw [e] at this
    exact this
  have hindZ : iIndepFun Z μ := by
    have := hind.comp (fun i x => x - μ[X i]) (fun i => measurable_id.sub_const _)
    exact this
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ) hindZ hsub
    (ε := n * t) (by positivity)
  have hs : ∑ i : Fin n, ((1 : ℝ≥0) : ℝ) = n := by simp
  have hsum : ∑ _i : Fin n, (1 : ℝ≥0) = n := by simp
  rw [hsum] at h
  have hset : {ω | (1 / (n : ℝ)) * ∑ i, ∫ x, X i x ∂μ + t ≤ (1 / (n : ℝ)) * ∑ i, X i ω} =
      {ω | (n : ℝ) * t ≤ ∑ i ∈ Finset.univ, Z i ω} := by
    ext ω
    have key : ∑ i ∈ Finset.univ, Z i ω = ∑ i, X i ω - ∑ i, ∫ x, X i x ∂μ := by
      simp [hZ, Finset.sum_sub_distrib]
    simp only [Set.mem_ofPred_eq, key]
    have e : (1 / (n : ℝ)) * ∑ i, X i ω - (1 / (n : ℝ)) * ∑ i, ∫ x, X i x ∂μ
        = (1 / (n : ℝ)) * (∑ i, X i ω - ∑ i, ∫ x, X i x ∂μ) := by ring
    constructor
    · intro h
      have h2 : t ≤ (1 / (n : ℝ)) * (∑ i, X i ω - ∑ i, ∫ x, X i x ∂μ) := by linarith
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hn'] at h2
      linarith
    · intro h
      have h2 : t ≤ (1 / (n : ℝ)) * (∑ i, X i ω - ∑ i, ∫ x, X i x ∂μ) := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hn']; linarith
      linarith
  rw [hset]
  refine h.trans (le_of_eq ?_)
  congr 1
  push_cast
  field_simp

theorem hoeffding_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (X i))
    (hb : ∀ i ω, |X i ω| ≤ 1) (hind : iIndepFun X μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (1 / (n : ℝ)) * ∑ i, X i ω ≤ (1 / (n : ℝ)) * ∑ i, ∫ x, X i x ∂μ - t} ≤
      exp (-(n * t ^ 2 / 2)) := by
  have h := hoeffding_upper hn (X := fun i ω => - X i ω) (fun i => (hm i).neg)
    (fun i ω => by simpa using hb i ω)
    (hind.comp (fun _ x => -x) (fun _ => measurable_neg)) ht
  convert h using 3
  ext ω
  simp only [Set.mem_ofPred_eq, integral_neg, Finset.sum_neg_distrib]
  constructor <;> intro h <;> linarith

/-- Core of Lemma 2(a): conditional Hoeffding bound integrated over the first factor. -/
theorem lemma2a_core {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {n : ℕ} (hn : 0 < n) (Y : Ω₁ → Fin n → Ω₂ → ℝ)
    (hYm : ∀ i, Measurable (fun p : Ω₁ × Ω₂ => Y p.1 i p.2))
    (hYb : ∀ ω₁ i ω₂, |Y ω₁ i ω₂| ≤ 1)
    {κ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hκ : 0 ≤ κ)
    (G : Set Ω₁) (hGδ : δ ≤ μ₁.real G)
    (hind : ∀ ω₁ ∈ G, iIndepFun (Y ω₁) μ₂)
    (hmean : ∀ ω₁ ∈ G, κ ≤ (1 / (n : ℝ)) * ∑ i, ∫ y, Y ω₁ i y ∂μ₂)
    (hH : exp (-(n * κ ^ 2 / 8)) ≤ δ / 10) (hGm : MeasurableSet G) :
    0.9 * δ ≤ (μ₁.prod μ₂).real {p | κ / 2 ≤ (1 / (n : ℝ)) * ∑ i, Y p.1 i p.2} := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set S : Set (Ω₁ × Ω₂) := {p | κ / 2 ≤ (1 / (n : ℝ)) * ∑ i, Y p.1 i p.2} with hS
  have hSm : MeasurableSet S := by
    have : Measurable fun p : Ω₁ × Ω₂ => (1 / (n : ℝ)) * ∑ i, Y p.1 i p.2 :=
      (Finset.measurable_sum _ fun i _ => hYm i).const_mul _
    exact measurableSet_le measurable_const this
  have hslice : ∀ ω₁ ∈ G, 1 - δ / 10 ≤ μ₂.real (Prod.mk ω₁ ⁻¹' S) := by
    intro ω₁ hω
    have hl := hoeffding_lower (μ := μ₂) hn (X := Y ω₁)
      (fun i => (hYm i).comp (measurable_const.prodMk measurable_id))
      (fun i y => hYb ω₁ i y) (hind ω₁ hω) (t := κ / 2) (by linarith)
    have hsub : (Prod.mk ω₁ ⁻¹' S)ᶜ ⊆ {y | (1 / (n : ℝ)) * ∑ i, Y ω₁ i y ≤
        (1 / (n : ℝ)) * ∑ i, ∫ x, Y ω₁ i x ∂μ₂ - κ / 2} := by
      intro y hy
      simp only [hS, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hy
      have := hmean ω₁ hω
      simp only [Set.mem_ofPred_eq]
      linarith
    have hm1 : μ₂.real (Prod.mk ω₁ ⁻¹' S)ᶜ ≤ δ / 10 := by
      refine (measureReal_mono hsub).trans (hl.trans ?_)
      convert hH using 3; ring
    have := measureReal_compl (μ := μ₂) (s := Prod.mk ω₁ ⁻¹' S)
      (hSm.preimage (measurable_const.prodMk measurable_id))
    simp at this
    linarith
  have hG' : ENNReal.ofReal δ ≤ μ₁ G := ENNReal.ofReal_le_of_le_toReal hGδ
  have hprod : ENNReal.ofReal (0.9 * δ) ≤ (μ₁.prod μ₂) S := by
    rw [Measure.prod_apply hSm]
    have h1 : ENNReal.ofReal (1 - δ / 10) * μ₁ G ≤ ∫⁻ ω₁ in G, μ₂ (Prod.mk ω₁ ⁻¹' S) ∂μ₁ := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' hGm fun ω hω => ENNReal.ofReal_le_of_le_toReal (hslice ω hω)
    have h2 : ∫⁻ ω₁ in G, μ₂ (Prod.mk ω₁ ⁻¹' S) ∂μ₁ ≤ ∫⁻ ω₁, μ₂ (Prod.mk ω₁ ⁻¹' S) ∂μ₁ :=
      setLIntegral_le_lintegral _ _
    refine le_trans ?_ (h1.trans h2)
    calc ENNReal.ofReal (0.9 * δ) ≤ ENNReal.ofReal ((1 - δ / 10) * δ) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = ENNReal.ofReal (1 - δ / 10) * ENNReal.ofReal δ := ENNReal.ofReal_mul (by linarith)
      _ ≤ ENNReal.ofReal (1 - δ / 10) * μ₁ G := by gcongr
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hprod

/-- Core of Lemma 2(b). -/
theorem lemma2b_core {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {n : ℕ} (hn : 0 < n) (Y : Ω₁ → Fin n → Ω₂ → ℝ)
    (hYm : ∀ i, Measurable (fun p : Ω₁ × Ω₂ => Y p.1 i p.2))
    (hYb : ∀ ω₁ i ω₂, |Y ω₁ i ω₂| ≤ 1)
    {κ δ : ℝ} (hκ : 0 ≤ κ)
    (hind : ∀ ω₁, iIndepFun (Y ω₁) μ₂)
    (hmean : ∀ ω₁, (1 / (n : ℝ)) * ∑ i, ∫ y, Y ω₁ i y ∂μ₂ ≤ κ / 4)
    (hH : exp (-(n * κ ^ 2 / 32)) ≤ δ / 10) (hδ0 : 0 ≤ δ) :
    (μ₁.prod μ₂).real {p | κ / 2 ≤ (1 / (n : ℝ)) * ∑ i, Y p.1 i p.2} ≤ δ / 10 := by
  set S : Set (Ω₁ × Ω₂) := {p | κ / 2 ≤ (1 / (n : ℝ)) * ∑ i, Y p.1 i p.2} with hS
  have hSm : MeasurableSet S := by
    have : Measurable fun p : Ω₁ × Ω₂ => (1 / (n : ℝ)) * ∑ i, Y p.1 i p.2 :=
      (Finset.measurable_sum _ fun i _ => hYm i).const_mul _
    exact measurableSet_le measurable_const this
  have hslice : ∀ ω₁, μ₂.real (Prod.mk ω₁ ⁻¹' S) ≤ δ / 10 := by
    intro ω₁
    have hu := hoeffding_upper (μ := μ₂) hn (X := Y ω₁)
      (fun i => (hYm i).comp (measurable_const.prodMk measurable_id))
      (fun i y => hYb ω₁ i y) (hind ω₁) (t := κ / 4) (by linarith)
    have hsub : Prod.mk ω₁ ⁻¹' S ⊆ {y | (1 / (n : ℝ)) * ∑ i, ∫ x, Y ω₁ i x ∂μ₂ + κ / 4 ≤
        (1 / (n : ℝ)) * ∑ i, Y ω₁ i y} := by
      intro y hy
      simp only [hS, Set.mem_preimage, Set.mem_ofPred_eq] at hy ⊢
      have := hmean ω₁
      linarith
    refine (measureReal_mono hsub).trans (hu.trans ?_)
    convert hH using 3; ring
  have : (μ₁.prod μ₂) S ≤ ENNReal.ofReal (δ / 10) := by
    rw [Measure.prod_apply hSm]
    calc ∫⁻ ω₁, μ₂ (Prod.mk ω₁ ⁻¹' S) ∂μ₁ ≤ ∫⁻ _ω₁, ENNReal.ofReal (δ / 10) ∂μ₁ := by
          refine lintegral_mono fun ω => ?_
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (hslice ω)
      _ = ENNReal.ofReal (δ / 10) := by simp
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) this)

open Complex in
theorem gauss_cos_sin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {e : Ω → ℝ} {v : ℝ≥0} (he : HasLaw e (gaussianReal 0 v) μ) (t : ℝ) :
    ∫ ω, Real.cos (t * e ω) ∂μ = Real.exp (-(v * t ^ 2 / 2)) ∧ ∫ ω, Real.sin (t * e ω) ∂μ = 0 := by
  have h1 := charFun_gaussianReal (μ := 0) (v := v) t
  rw [charFun_apply_real] at h1
  have h2 : ∫ x, cexp (↑t * ↑x * I) ∂(gaussianReal 0 v) = ∫ ω, cexp (↑t * ↑(e ω) * I) ∂μ := by
    have := he.integral_comp (f := fun x : ℝ => cexp (↑t * ↑x * I))
      (by fun_prop)
    exact this.symm
  rw [h2] at h1
  have hm : AEMeasurable e μ := he.aemeasurable
  have hic : Integrable (fun ω => Real.cos (t * e ω)) μ :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_cos.measurable.comp_aemeasurable (hm.const_mul t)).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa using Real.abs_cos_le_one _)
  have his : Integrable (fun ω => Real.sin (t * e ω)) μ :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_sin.measurable.comp_aemeasurable (hm.const_mul t)).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa using Real.abs_sin_le_one _)
  have hsplit : ∀ ω, cexp (↑t * ↑(e ω) * I) =
      ((Real.cos (t * e ω) : ℝ) : ℂ) + ((Real.sin (t * e ω) : ℝ) : ℂ) * I := by
    intro ω
    rw [show (↑t * ↑(e ω) * I : ℂ) = ((t * e ω : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp_rw [hsplit] at h1
  have hadd := integral_add (μ := μ) (f := fun ω => ((Real.cos (t * e ω) : ℝ) : ℂ))
    (g := fun ω => ((Real.sin (t * e ω) : ℝ) : ℂ) * I) (hic.ofReal) (his.ofReal.mul_const I)
  have hc : ∫ ω, ((Real.cos (t * e ω) : ℝ) : ℂ) ∂μ = ((∫ ω, Real.cos (t * e ω) ∂μ : ℝ) : ℂ) :=
    integral_ofReal
  have hs : ∫ ω, ((Real.sin (t * e ω) : ℝ) : ℂ) * I ∂μ =
      ((∫ ω, Real.sin (t * e ω) ∂μ : ℝ) : ℂ) * I := by
    rw [integral_mul_const]; congr 1; exact integral_ofReal
  rw [hadd, hc, hs] at h1
  have hr : cexp (↑t * ↑(0 : ℝ) * I - ↑↑v * ↑t ^ 2 / 2) = ((Real.exp (-(v * t ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hr] at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp [-Complex.ofReal_exp] at hre him
  exact ⟨hre, him⟩

theorem shift_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A e : Ω → ℝ} {v : ℝ≥0} (hA : Measurable A) (hem : Measurable e)
    (he : HasLaw e (gaussianReal 0 v) μ)
    (hind : IndepFun A e μ) (t : ℝ) :
    |∫ ω, Real.cos (t * (A ω + e ω)) ∂μ| ≤ Real.exp (-(v * t ^ 2 / 2)) := by
  obtain ⟨hc, hs⟩ := gauss_cos_sin he t
  have hi1 : IndepFun (fun ω => Real.cos (t * A ω)) (fun ω => Real.cos (t * e ω)) μ :=
    hind.comp (φ := fun x => Real.cos (t * x)) (ψ := fun x => Real.cos (t * x))
      (by fun_prop) (by fun_prop)
  have hi2 : IndepFun (fun ω => Real.sin (t * A ω)) (fun ω => Real.sin (t * e ω)) μ :=
    hind.comp (φ := fun x => Real.sin (t * x)) (ψ := fun x => Real.sin (t * x))
      (by fun_prop) (by fun_prop)
  have bdd : ∀ {f : Ω → ℝ}, Measurable f → (∀ ω, |f ω| ≤ 1) → Integrable f μ :=
    fun hf hb => (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa using hb ω)
  have mc : ∀ g : Ω → ℝ, Measurable g → Integrable (fun ω => Real.cos (t * g ω)) μ :=
    fun g hg => bdd (by fun_prop) fun ω => Real.abs_cos_le_one _
  have ms : ∀ g : Ω → ℝ, Measurable g → Integrable (fun ω => Real.sin (t * g ω)) μ :=
    fun g hg => bdd (by fun_prop) fun ω => Real.abs_sin_le_one _
  have pc : Integrable (fun ω => Real.cos (t * A ω) * Real.cos (t * e ω)) μ :=
    bdd (by fun_prop) fun ω => by
      rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have ps : Integrable (fun ω => Real.sin (t * A ω) * Real.sin (t * e ω)) μ :=
    bdd (by fun_prop) fun ω => by
      rw [abs_mul]; exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
  have e1 : ∫ ω, Real.cos (t * (A ω + e ω)) ∂μ =
      ∫ ω, Real.cos (t * A ω) * Real.cos (t * e ω) ∂μ -
        ∫ ω, Real.sin (t * A ω) * Real.sin (t * e ω) ∂μ := by
    rw [← integral_sub pc ps]
    congr 1; ext ω; rw [mul_add, Real.cos_add]
  have e2 : ∫ ω, Real.cos (t * A ω) * Real.cos (t * e ω) ∂μ =
      (∫ ω, Real.cos (t * A ω) ∂μ) * Real.exp (-(v * t ^ 2 / 2)) := by
    have := hi1.integral_mul_eq_mul_integral (by fun_prop) (by fun_prop)
    simp only [Pi.mul_apply] at this
    rw [this, hc]
  have e3 : ∫ ω, Real.sin (t * A ω) * Real.sin (t * e ω) ∂μ = 0 := by
    have := hi2.integral_mul_eq_mul_integral (by fun_prop) (by fun_prop)
    simp only [Pi.mul_apply] at this
    rw [this, hs, mul_zero]
  rw [e1, e2, e3, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _)]
  have : |∫ ω, Real.cos (t * A ω) ∂μ| ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => Real.cos (t * A ω)) (C := 1)
      (ae_of_all _ fun ω => by simpa using Real.abs_cos_le_one _)
    simpa using this
  exact mul_le_of_le_one_left (Real.exp_pos _).le this

/-! ## Definitions of Lemma 2 -/

/-- `l = ⌈1/(2α)⌉`. -/
noncomputable def lOf (α : ℝ) : ℕ := ⌈1 / (2 * α)⌉₊

/-- `κ₀ = e^{-π l² α²}`. -/
noncomputable def kappa0 (α : ℝ) : ℝ := exp (-π * ((lOf α : ℝ) * α) ^ 2)

/-- `m'' = ⌈32 e^{2π} ln(10/δ)⌉`. -/
noncomputable def mpp (δ : ℝ) : ℕ := ⌈32 * exp (2 * π) * log (10 / δ)⌉₊

/-- The width `w² = (2/N) Σ_j r_j²` of a coefficient of `e ∼ ν_r`, with `N = 2M`. -/
noncomputable def slotWidth (M : ℕ) (r : Fin M → ℝ) : ℝ := 2 / (2 * M) * ∑ j, r j ^ 2

/-- The Gaussian variance `w²/(2π)` of a density proportional to `exp(-π y²/w²)`. -/
noncomputable def gv (w2 : ℝ) : ℝ≥0 := (w2 / (2 * π)).toNNReal

/-- The inner average `(1/N) Σ_c cos 2πl x_c` of the test. -/
noncomputable def cosAvg (l : ℝ) {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ c, Real.cos (2 * π * l * x c)

/-- A density proportional to `exp(-π y²/w²)` is the density of `gaussianReal 0 (gv w2)`. -/
theorem gaussian_density_form {w2 : ℝ} (hw : 0 < w2) (y : ℝ) :
    gaussianPDFReal 0 (gv w2) y = (Real.sqrt (2 * π * (w2 / (2 * π))))⁻¹ * exp (-π * y ^ 2 / w2) := by
  have hv : ((gv w2 : ℝ≥0) : ℝ) = w2 / (2 * π) := by
    unfold gv; rw [Real.coe_toNNReal _ (by positivity)]
  rw [gaussianPDFReal_def, hv]
  have h2 : (-(y - 0) ^ 2 / (2 * (w2 / (2 * π)))) = -π * y ^ 2 / w2 := by
    rw [sub_zero]; field_simp
  beta_reduce
  rw [h2]

theorem mpp_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 0 < mpp δ := by
  unfold mpp
  apply Nat.ceil_pos.2
  have : 0 < log (10 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  positivity

theorem kappa0_ge' {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : exp (-π) ≤ kappa0 α := by
  obtain ⟨a, b⟩ := l_bounds h0 h1
  exact kappa0_ge (by positivity) b

theorem kappa0_pos (α : ℝ) : 0 < kappa0 α := exp_pos _

theorem cosAvg_abs_le (l : ℝ) {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) : |cosAvg l x| ≤ 1 := by
  unfold cosAvg
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_mul, abs_of_pos (by positivity)]
  have : |∑ c, Real.cos (2 * π * l * x c)| ≤ N := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ c, |Real.cos (2 * π * l * x c)| ≤ ∑ _c : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun c _ => Real.abs_cos_le_one _
      _ = N := by simp
  calc 1 / (N : ℝ) * |∑ c, Real.cos (2 * π * l * x c)| ≤ 1 / (N : ℝ) * N :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 1 := by field_simp

theorem cosAvg_measurable (l : ℝ) {N : ℕ} :
    Measurable (fun x : Fin N → ℝ => cosAvg l x) := by
  unfold cosAvg
  fun_prop

theorem gv_exponent {w2 : ℝ} (hw : 0 ≤ w2) (l : ℝ) :
    (gv w2 : ℝ) * (2 * π * l) ^ 2 / 2 = π * l ^ 2 * w2 := by
  have hv : ((gv w2 : ℝ≥0) : ℝ) = w2 / (2 * π) := by
    unfold gv; rw [Real.coe_toNNReal _ (by positivity)]
  rw [hv]; field_simp

/-- The mean of the inner average is the average of the coordinate means. -/
theorem integral_cosAvg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (l : ℝ) {N : ℕ} (X : Fin N → Ω → ℝ) (hX : ∀ c, Measurable (X c)) :
    ∫ y, cosAvg l (fun c => X c y) ∂μ =
      (1 / (N : ℝ)) * ∑ c, ∫ y, Real.cos (2 * π * l * X c y) ∂μ := by
  unfold cosAvg
  rw [integral_const_mul, integral_finsetSum]
  intro c _
  have hm : Measurable fun ω => Real.cos (2 * π * l * X c ω) := by
    have := hX c
    fun_prop
  exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa using Real.abs_cos_le_one _)

/-! ## Lemma 2 -/

theorem Ytest_measurable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] (l : ℝ)
    {N n : ℕ} (A : Ω₁ → Fin n → Fin N → Ω₂ → ℝ) (E : Fin n → Fin N → Ω₂ → ℝ)
    (hAm : ∀ i c, Measurable fun p : Ω₁ × Ω₂ => A p.1 i c p.2) (hEm : ∀ i c, Measurable (E i c))
    (i : Fin n) :
    Measurable (fun p : Ω₁ × Ω₂ => cosAvg l (fun c => A p.1 i c p.2 + E i c p.2)) := by
  have : ∀ c, Measurable fun p : Ω₁ × Ω₂ => A p.1 i c p.2 + E i c p.2 :=
    fun c => (hAm i c).add ((hEm i c).comp measurable_snd)
  exact (cosAvg_measurable l).comp (measurable_pi_iff.2 this)

/-- **Lemma 2(a).** Product model: `Ω₁` carries the first `m` samples and the advice (the solver
outputs the guess `Gs`, the secret is `Sec`), `Ω₂` carries the last `m''` samples. The sample `i`
has noise `E i c` in coordinate `c` (a Gaussian of variance `w²/(2π)`, independent over `i`), and
the offset `A ω i c` (`⟨a_i, s - s'⟩/q` in coordinate `c`), which vanishes when the guess is the
secret. If the solver succeeds with probability at least `δ`, the test accepts with probability at
least `0.9 δ`. -/
theorem lemma2a {Ω₁ Ω₂ σ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {M : ℕ} (hM : 0 < M) (r : Fin M → ℝ) {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hbox : ∀ j, α / Real.sqrt 2 ≤ r j ∧ r j ≤ α)
    (A : Ω₁ → Fin (mpp δ) → Fin (2 * M) → Ω₂ → ℝ) (E : Fin (mpp δ) → Fin (2 * M) → Ω₂ → ℝ)
    (hAm : ∀ i c, Measurable fun p : Ω₁ × Ω₂ => A p.1 i c p.2) (hEm : ∀ i c, Measurable (E i c))
    (hlaw : ∀ i c, HasLaw (E i c) (gaussianReal 0 (gv (slotWidth M r))) μ₂)
    (hEind : iIndepFun (fun i y => fun c => E i c y) μ₂)
    (Sec Gs : Ω₁ → σ) (hGm : MeasurableSet {ω | Gs ω = Sec ω})
    (hsolver : δ ≤ μ₁.real {ω | Gs ω = Sec ω})
    (hA0 : ∀ ω, Gs ω = Sec ω → ∀ i c y, A ω i c y = 0) :
    0.9 * δ ≤ (μ₁.prod μ₂).real {p | kappa0 α / 2 ≤ (1 / (mpp δ : ℝ)) *
      ∑ i, cosAvg (lOf α) (fun c => A p.1 i c p.2 + E i c p.2)} := by
  have hn := mpp_pos hδ0 hδ1
  have hN : 0 < 2 * M := by omega
  have hw : slotWidth M r ≤ α ^ 2 :=
    width_box hM r fun j => ⟨(le_trans (by positivity) (hbox j).1), (hbox j).2⟩
  have hw0 : 0 ≤ slotWidth M r := by
    unfold slotWidth; positivity
  have hκ := kappa0_ge' hα0 hα1
  refine lemma2a_core μ₁ μ₂ hn
    (fun ω i y => cosAvg (lOf α) (fun c => A ω i c y + E i c y))
    (fun i => Ytest_measurable _ A E hAm hEm i)
    (fun ω i y => cosAvg_abs_le _ hN _) hδ0 hδ1 (kappa0_pos α).le {ω | Gs ω = Sec ω} hsolver
    ?_ ?_ ?_ hGm
  · intro ω hω
    have : (fun i y => cosAvg (lOf α) (fun c => A ω i c y + E i c y)) =
        fun i y => cosAvg (lOf α) (fun c => E i c y) := by
      funext i y; simp [hA0 ω hω]
    rw [this]
    exact hEind.comp (fun _ x => cosAvg (lOf α) x) fun _ => cosAvg_measurable _
  · intro ω hω
    have hmeanE : ∀ i, ∫ y, cosAvg (lOf α) (fun c => A ω i c y + E i c y) ∂μ₂ =
        exp (-π * (lOf α : ℝ) ^ 2 * slotWidth M r) := by
      intro i
      have h1 : (fun y => cosAvg (lOf α) (fun c => A ω i c y + E i c y)) =
          fun y => cosAvg (lOf α) (fun c => E i c y) := by
        funext y; simp [hA0 ω hω]
      rw [h1, integral_cosAvg μ₂ _ (fun c => E i c) (hEm i)]
      have h2 : ∀ c, ∫ y, Real.cos (2 * π * (lOf α : ℝ) * E i c y) ∂μ₂ =
          exp (-π * (lOf α : ℝ) ^ 2 * slotWidth M r) := by
        intro c
        rw [(gauss_cos_sin (hlaw i c) (2 * π * lOf α)).1]
        congr 1
        rw [gv_exponent hw0]; ring
      simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (2 * M : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    simp only [hmeanE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnn : (mpp δ : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← mul_assoc, one_div, inv_mul_cancel₀ hnn, one_mul]
    exact mean_box hw
  · have := hoeffding_lemma2 hδ0 hδ1 hκ
    exact this.1

/-- The coordinates of uniform samples have mean zero: `∫₀¹ cos 2πl x dx = 0` for `l ≥ 1`. -/
theorem uniform_cos_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : Ω → ℝ} (hb : HasLaw b (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) {l : ℕ} (hl : 0 < l) :
    ∫ ω, Real.cos (2 * π * l * b ω) ∂μ = 0 := by
  have h : ∫ ω, Real.cos (2 * π * l * b ω) ∂μ =
      ∫ x in Set.Icc (0 : ℝ) 1, Real.cos (2 * π * l * x) :=
    hb.integral_comp (f := fun x : ℝ => Real.cos (2 * π * l * x)) (by fun_prop)
  rw [h, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hl' : (2 * π * l : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hl']
  simp only [integral_cos, mul_zero, mul_one, Real.sin_zero, sub_zero]
  have : (2 * π * l : ℝ) = ((2 * l : ℕ) : ℝ) * π := by push_cast; ring
  rw [this, Real.sin_nat_mul_pi]; simp

/-- **Lemma 2(b), samples with an arbitrary secret.** One slot rate is at least `α (2N)^{1/2}`,
`N = 2M`. For every guess the offset `A ω i c` is independent of the noise `E i c`; the pairs are
independent over `i`. Then the test accepts with probability at most `δ/10`. -/
theorem lemma2b {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {M : ℕ} (hM : 0 < M) (r : Fin M → ℝ) {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (j0 : Fin M) (hfar : α * Real.sqrt (2 * (2 * M)) ≤ r j0)
    (A : Ω₁ → Fin (mpp δ) → Fin (2 * M) → Ω₂ → ℝ) (E : Fin (mpp δ) → Fin (2 * M) → Ω₂ → ℝ)
    (hAm : ∀ i c, Measurable fun p : Ω₁ × Ω₂ => A p.1 i c p.2) (hEm : ∀ i c, Measurable (E i c))
    (hlaw : ∀ i c, HasLaw (E i c) (gaussianReal 0 (gv (slotWidth M r))) μ₂)
    (hind : ∀ ω, iIndepFun (fun i y => ((fun c => A ω i c y), (fun c => E i c y))) μ₂)
    (hAE : ∀ ω i c, IndepFun (fun y => A ω i c y) (fun y => E i c y) μ₂) :
    (μ₁.prod μ₂).real {p | kappa0 α / 2 ≤ (1 / (mpp δ : ℝ)) *
      ∑ i, cosAvg (lOf α) (fun c => A p.1 i c p.2 + E i c p.2)} ≤ δ / 10 := by
  have hn := mpp_pos hδ0 hδ1
  have hN : 0 < 2 * M := by omega
  have hw : 4 * α ^ 2 ≤ slotWidth M r := width_far hM hα0.le r j0 hfar
  have hκ := kappa0_ge' hα0 hα1
  obtain ⟨hl1, -⟩ := l_bounds hα0 hα1
  have hmeas : ∀ ω i c, Measurable (A ω i c) := fun ω i c =>
    (hAm i c).comp (measurable_const.prodMk measurable_id)
  have hfarmean : exp (-π * (lOf α : ℝ) ^ 2 * slotWidth M r) < kappa0 α / 4 :=
    mean_far hl1 hw
  refine lemma2b_core μ₁ μ₂ hn
    (fun ω i y => cosAvg (lOf α) (fun c => A ω i c y + E i c y))
    (fun i => Ytest_measurable _ A E hAm hEm i)
    (fun ω i y => cosAvg_abs_le _ hN _) (kappa0_pos α).le ?_ ?_ ?_ hδ0.le
  · intro ω
    have := (hind ω).comp (fun _ (p : (Fin (2 * M) → ℝ) × (Fin (2 * M) → ℝ)) =>
      cosAvg (lOf α) (fun c => p.1 c + p.2 c)) (fun _ => (cosAvg_measurable _).comp
        (measurable_pi_iff.2 fun c => ((measurable_pi_apply c).comp measurable_fst).add
          ((measurable_pi_apply c).comp measurable_snd)))
    exact this
  · intro ω
    have hmeanE : ∀ i, ∫ y, cosAvg (lOf α) (fun c => A ω i c y + E i c y) ∂μ₂ ≤
        exp (-π * (lOf α : ℝ) ^ 2 * slotWidth M r) := by
      intro i
      rw [integral_cosAvg μ₂ _ (fun c y => A ω i c y + E i c y)
        (fun c => (hmeas ω i c).add (hEm i c))]
      have hw0 : 0 ≤ slotWidth M r := by unfold slotWidth; positivity
      have h2 : ∀ c, ∫ y, Real.cos (2 * π * (lOf α : ℝ) * (A ω i c y + E i c y)) ∂μ₂ ≤
          exp (-π * (lOf α : ℝ) ^ 2 * slotWidth M r) := by
        intro c
        refine (le_abs_self _).trans ((shift_bound (hmeas ω i c) (hEm i c) (hlaw i c)
          (hAE ω i c) (2 * π * lOf α)).trans (le_of_eq ?_))
        congr 1
        rw [gv_exponent hw0]; ring
      calc (1 / ((2 * M : ℕ) : ℝ)) * ∑ c, ∫ y, Real.cos (2 * π * (lOf α : ℝ) *
              (A ω i c y + E i c y)) ∂μ₂
          ≤ (1 / ((2 * M : ℕ) : ℝ)) * ∑ _c : Fin (2 * M), exp (-π * (lOf α : ℝ) ^ 2 * slotWidth M r) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => h2 c) (by positivity)
        _ = exp (-π * (lOf α : ℝ) ^ 2 * slotWidth M r) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have : ((2 * M : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
            field_simp
    have hnn : (mpp δ : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hs : ∑ i, ∫ y, cosAvg (lOf α) (fun c => A ω i c y + E i c y) ∂μ₂ ≤
        ∑ _i : Fin (mpp δ), exp (-π * (lOf α : ℝ) ^ 2 * slotWidth M r) :=
      Finset.sum_le_sum fun i _ => hmeanE i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    calc (1 / (mpp δ : ℝ)) * ∑ i, ∫ y, cosAvg (lOf α) (fun c => A ω i c y + E i c y) ∂μ₂
        ≤ (1 / (mpp δ : ℝ)) * ((mpp δ : ℝ) * exp (-π * (lOf α : ℝ) ^ 2 * slotWidth M r)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = exp (-π * (lOf α : ℝ) ^ 2 * slotWidth M r) := by field_simp
      _ ≤ kappa0 α / 4 := hfarmean.le
  · exact (hoeffding_lemma2 hδ0 hδ1 hκ).2

/-- **Lemma 2(b), uniform samples.** The coordinates `B i c` of the `m''` uniform samples are
independent uniform variables on `[0,1]`; the test accepts with probability at most `δ/10`. -/
theorem lemma2b_uniform {Ω₂ : Type*} [MeasurableSpace Ω₂] (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₂] {N : ℕ} (hN : 0 < N) {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (B : Fin (mpp δ) → Fin N → Ω₂ → ℝ) (hBm : ∀ i c, Measurable (B i c))
    (hlaw : ∀ i c, HasLaw (B i c) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ₂)
    (hBind : iIndepFun (fun i y => fun c => B i c y) μ₂) :
    μ₂.real {y | kappa0 α / 2 ≤ (1 / (mpp δ : ℝ)) *
      ∑ i, cosAvg (lOf α) (fun c => B i c y)} ≤ δ / 10 := by
  have hn := mpp_pos hδ0 hδ1
  have hκ := kappa0_ge' hα0 hα1
  have hlpos : 0 < lOf α := by
    unfold lOf; apply Nat.ceil_pos.2; positivity
  have hmeas : ∀ i, Measurable fun y => cosAvg (lOf α) (fun c => B i c y) := fun i =>
    (cosAvg_measurable _).comp (measurable_pi_iff.2 fun c => hBm i c)
  have hu := hoeffding_upper (μ := μ₂) hn (X := fun i y => cosAvg (lOf α) (fun c => B i c y))
    hmeas (fun i y => cosAvg_abs_le _ hN _)
    (hBind.comp (fun _ x => cosAvg (lOf α) x) fun _ => cosAvg_measurable _)
    (t := kappa0 α / 4) (by have := kappa0_pos α; positivity)
  have hz : ∀ i, ∫ y, cosAvg (lOf α) (fun c => B i c y) ∂μ₂ = 0 := by
    intro i
    rw [integral_cosAvg μ₂ _ (fun c => B i c) (hBm i)]
    simp [uniform_cos_mean (hlaw i _) hlpos]
  have hsub : {y | kappa0 α / 2 ≤ (1 / (mpp δ : ℝ)) * ∑ i, cosAvg (lOf α) (fun c => B i c y)} ⊆
      {y | (1 / (mpp δ : ℝ)) * ∑ i, ∫ x, cosAvg (lOf α) (fun c => B i c x) ∂μ₂ + kappa0 α / 4 ≤
        (1 / (mpp δ : ℝ)) * ∑ i, cosAvg (lOf α) (fun c => B i c y)} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, hz, Finset.sum_const_zero, mul_zero] at hy ⊢
    have := kappa0_pos α
    linarith
  refine (measureReal_mono hsub).trans (hu.trans ?_)
  have e : -((mpp δ : ℝ) * (kappa0 α / 4) ^ 2 / 2) = -((mpp δ : ℝ) * kappa0 α ^ 2 / 32) := by ring
  rw [e]
  exact (hoeffding_lemma2 hδ0 hδ1 hκ).2

/-! ## Lemma 3(a) -/

theorem lemma3a_secret {Ω S : Type*} [MeasurableSpace Ω] {K : ℕ} (hK : 0 < K)
    (D : S → Measure Ω) [∀ s, IsProbabilityMeasure (D s)]
    (R : Fin K → Ω → Ω) (hR : ∀ J, Measurable (R J)) (act : Fin K → S → S)
    (hD : ∀ J s, (D s).map (R J) = D (act J s))
    (τ : Ω → ℝ) (hτ : Measurable τ) (hτ1 : ∀ ω, |τ ω| ≤ 1) (s : S) :
    ∫ ω, (1 / (K : ℝ)) * ∑ J, τ (R J ω) ∂(D s) =
      (1 / (K : ℝ)) * ∑ J, ∫ ω, τ ω ∂(D (act J s)) := by
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← hD J s, integral_map (hR J).aemeasurable hτ.aestronglyMeasurable]
  · intro J _
    exact (integrable_const (1 : ℝ)).mono' ((hτ.comp (hR J)).aestronglyMeasurable)
      (ae_of_all _ fun ω => by simpa using hτ1 _)

theorem lemma3a_uniform_secret {Ω S : Type*} [MeasurableSpace Ω] {K : ℕ} (hK : 0 < K)
    [Fintype S] [Nonempty S]
    (D : S → Measure Ω) [∀ s, IsProbabilityMeasure (D s)]
    (R : Fin K → Ω → Ω) (hR : ∀ J, Measurable (R J)) (act : Fin K → S → S)
    (hD : ∀ J s, (D s).map (R J) = D (act J s)) (hbij : ∀ J, Function.Bijective (act J))
    (τ : Ω → ℝ) (hτ : Measurable τ) (hτ1 : ∀ ω, |τ ω| ≤ 1) :
    (1 / (Fintype.card S : ℝ)) * ∑ s, ∫ ω, (1 / (K : ℝ)) * ∑ J, τ (R J ω) ∂(D s) =
      (1 / (Fintype.card S : ℝ)) * ∑ s, ∫ ω, τ ω ∂(D s) := by
  have hc : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  simp only [lemma3a_secret hK D R hR act hD τ hτ hτ1]
  congr 1
  rw [← Finset.mul_sum, Finset.sum_comm]
  have : ∀ J : Fin K, ∑ s, ∫ ω, τ ω ∂(D (act J s)) = ∑ s, ∫ ω, τ ω ∂(D s) := fun J =>
    Equiv.sum_comp (Equiv.ofBijective _ (hbij J)) (fun s => ∫ ω, τ ω ∂(D s))
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem lemma3a_uniform_samples {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (hK : 0 < K)
    (U : Measure Ω) [IsProbabilityMeasure U]
    (R : Fin K → Ω → Ω) (hR : ∀ J, Measurable (R J)) (hU : ∀ J, U.map (R J) = U)
    (τ : Ω → ℝ) (hτ : Measurable τ) (hτ1 : ∀ ω, |τ ω| ≤ 1) :
    ∫ ω, (1 / (K : ℝ)) * ∑ J, τ (R J ω) ∂U = ∫ ω, τ ω ∂U := by
  have hc : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [integral_const_mul, integral_finsetSum]
  · have : ∀ J : Fin K, ∫ ω, τ (R J ω) ∂U = ∫ ω, τ ω ∂U := fun J => by
      conv_rhs => rw [← hU J]
      exact (integral_map (hR J).aemeasurable hτ.aestronglyMeasurable).symm
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro J _
    exact (integrable_const (1 : ℝ)).mono' ((hτ.comp (hR J)).aestronglyMeasurable)
      (ae_of_all _ fun ω => by simpa using hτ1 _)

/-! ## Lemma 3(b) -/

open Complex in
/-- A real-linear map commuting with multiplication by `e^{iθ}`, `sin θ ≠ 0`, is complex linear. -/
theorem commute_complex_linear {F : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F]
    [IsScalarTower ℝ ℂ F] (Γ : F →ₗ[ℝ] F) {θ : ℝ} (hθ : Real.sin θ ≠ 0)
    (hcomm : ∀ v, Γ (Complex.exp (θ * I) • v) = Complex.exp (θ * I) • Γ v) :
    ∀ (c : ℂ) v, Γ (c • v) = c • Γ v := by
  have hu : ∀ w : F, Complex.exp (θ * I) • w = Real.cos θ • w + Real.sin θ • (I • w) := by
    intro w
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, add_smul, mul_smul,
      ← algebraMap_smul ℂ (Real.cos θ) w, ← algebraMap_smul ℂ (Real.sin θ) (I • w)]
    simp [Complex.coe_algebraMap]
  have hI : ∀ v, Γ (I • v) = I • Γ v := by
    intro v
    have h1 := hcomm v
    rw [hu, hu, map_add, map_smul, map_smul] at h1
    have h2 : Real.sin θ • Γ (I • v) = Real.sin θ • (I • Γ v) := by
      have := add_left_cancel h1
      exact this
    exact smul_right_injective F hθ h2
  intro c v
  have hc : c • v = c.re • v + c.im • (I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, ← algebraMap_smul ℂ c.re v, ← algebraMap_smul ℂ c.im (I • v)]
    simp [Complex.coe_algebraMap]
  have hc' : c • Γ v = c.re • Γ v + c.im • (I • Γ v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, ← algebraMap_smul ℂ c.re (Γ v), ← algebraMap_smul ℂ c.im (I • Γ v)]
    simp [Complex.coe_algebraMap]
  rw [hc, map_add, map_smul, map_smul, hI, hc']

open Complex in
/-- A complex-linear self-adjoint map of the plane `ℂ` (real inner product `Re(z̄ w)`) is a real
multiple `g` of the identity, with `2 g` the trace in the orthonormal basis `1, i`. -/
theorem plane_scalar (Γ : ℂ →ₗ[ℝ] ℂ) (hC : ∀ (c z : ℂ), Γ (c • z) = c • Γ z)
    (hsa : ∀ z w, (starRingEnd ℂ (Γ z) * w).re = (starRingEnd ℂ z * Γ w).re) :
    ∃ g : ℝ, (∀ z, Γ z = g * z) ∧
      2 * g = (starRingEnd ℂ (Γ 1) * 1).re + (starRingEnd ℂ (Γ I) * I).re := by
  have hz : ∀ z, Γ z = Γ 1 * z := fun z => by
    have := hC z 1
    simpa [mul_comm] using this
  have him : (Γ 1).im = 0 := by
    have h := hsa 1 I
    rw [hz I] at h
    simp at h
    linarith
  refine ⟨(Γ 1).re, fun z => ?_, ?_⟩
  · rw [hz z]; congr 1; apply Complex.ext <;> simp [him]
  · rw [hz I]
    simp [him]; ring

open Complex in
/-- The compression of a block map to the plane: complex linear, self-adjoint, hence a real scalar
`g` with `2 g` the trace. Block `G × ℂ` (`G` the part `P_jV`, `ℂ` the plane `P_j R^N`), `BG` the
inner product on `G`, rotation by `e^{iθ}` with `sin θ ≠ 0`. -/
theorem lemma3b_block {G : Type*} [AddCommGroup G] [Module ℂ G] [Module ℝ G]
    [IsScalarTower ℝ ℂ G] (BG : G → G → ℝ) (hBG : ∀ g, BG g 0 = 0 ∧ BG 0 g = 0)
    (Γ : (G × ℂ) →ₗ[ℝ] (G × ℂ)) {θ : ℝ} (hθ : Real.sin θ ≠ 0)
    (hcomm : ∀ v, Γ (Complex.exp (θ * I) • v) = Complex.exp (θ * I) • Γ v)
    (hsa : ∀ x y : G × ℂ, BG (Γ x).1 y.1 + (starRingEnd ℂ (Γ x).2 * y.2).re =
      BG x.1 (Γ y).1 + (starRingEnd ℂ x.2 * (Γ y).2).re) :
    (∀ (c : ℂ) v, Γ (c • v) = c • Γ v) ∧
    ∃ g : ℝ, (∀ z : ℂ, (Γ (0, z)).2 = g * z) ∧
      2 * g = (starRingEnd ℂ (Γ (0, 1)).2 * 1).re + (starRingEnd ℂ (Γ (0, I)).2 * I).re := by
  have hC := commute_complex_linear Γ hθ hcomm
  let γ : ℂ →ₗ[ℝ] ℂ := (LinearMap.snd ℝ G ℂ).comp (Γ.comp (LinearMap.inr ℝ G ℂ))
  have hγ : ∀ z, γ z = (Γ (0, z)).2 := fun z => rfl
  obtain ⟨g, hg, htr⟩ := plane_scalar γ
    (fun c z => by
      rw [hγ, hγ]
      have := hC c (0, z)
      simpa using congrArg Prod.snd this)
    (fun z w => by
      have := hsa (0, z) (0, w)
      simp only [hγ]
      rw [(hBG _).1, (hBG _).2, zero_add, zero_add] at this
      exact this)
  exact ⟨hC, g, fun z => by rw [← hγ]; exact hg z, by simpa [hγ] using htr⟩

open Complex in
/-- `Γ` commuting with `R` preserves the block `R² - 2cR + 1 = 0`. -/
theorem eigenblock_invariant {E : Type*} [AddCommGroup E] [Module ℝ E] (R Γ : E →ₗ[ℝ] E)
    (hRΓ : ∀ v, R (Γ v) = Γ (R v)) (c : ℝ) {v : E}
    (hv : R (R v) - (2 * c) • R v + v = 0) :
    R (R (Γ v)) - (2 * c) • R (Γ v) + Γ v = 0 := by
  have := congrArg Γ hv
  simp only [map_add, map_sub, map_smul, map_zero] at this
  simpa only [hRΓ] using this

open Complex in
/-- Blocks of distinct rotation angles are orthogonal, for an isometry `R`. -/
theorem eigenblocks_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E →ₗ[ℝ] E) (hR : ∀ v w, inner ℝ (R v) (R w) = inner ℝ v w) {c c' : ℝ} (hc : c ≠ c')
    {v w : E} (hv : R (R v) - (2 * c) • R v + v = 0) (hw : R (R w) - (2 * c') • R w + w = 0) :
    inner ℝ v w = 0 := by
  have h1 := congrArg (fun x => inner ℝ x (R w)) hv
  have h2 := congrArg (fun x => inner ℝ x (R v)) hw
  simp only [inner_add_left, inner_sub_left, inner_smul_left, inner_zero_left, hR] at h1 h2
  simp only [conj_trivial] at h1 h2
  have e1 : inner ℝ (R w) v = inner ℝ v (R w) := real_inner_comm _ _
  have e2 : inner ℝ w (R v) = inner ℝ (R v) w := real_inner_comm _ _
  have e3 : inner ℝ w v = inner ℝ v w := real_inner_comm _ _
  rw [e1, e2, e3] at h2
  have h3 : (2 * (c' - c)) * inner ℝ v w = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd (by linarith : c = c') hc
  · exact h

open Complex in
/-- A self-adjoint map preserving a subspace preserves its orthogonal complement. -/
theorem orth_invariant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Γ : E →ₗ[ℝ] E) (hs : ∀ v w, inner ℝ (Γ v) w = inner ℝ v (Γ w)) (K : Submodule ℝ E)
    (hK : ∀ v ∈ K, Γ v ∈ K) : ∀ v ∈ Kᗮ, Γ v ∈ Kᗮ := by
  intro v hv k hk
  rw [← hs]
  exact hv _ (hK k hk)

/-! ## Non-vacuity and necessity of the hypotheses -/

/-- The Gaussian noise of `m''` samples with `2M` coordinates each. -/
noncomputable def gaussModel (δ : ℝ) (M : ℕ) (r : Fin M → ℝ) :
    Measure (Fin (mpp δ) → Fin (2 * M) → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 (gv (slotWidth M r))

instance (δ : ℝ) (M : ℕ) (r : Fin M → ℝ) : IsProbabilityMeasure (gaussModel δ M r) := by
  unfold gaussModel; infer_instance

theorem gaussModel_law (δ : ℝ) (M : ℕ) (r : Fin M → ℝ) (i : Fin (mpp δ)) (c : Fin (2 * M)) :
    HasLaw (fun y : Fin (mpp δ) → Fin (2 * M) → ℝ => y i c)
      (gaussianReal 0 (gv (slotWidth M r))) (gaussModel δ M r) := by
  have h1 : MeasurePreserving (fun y : Fin (mpp δ) → Fin (2 * M) → ℝ => y i) (gaussModel δ M r)
      (Measure.pi fun _ : Fin (2 * M) => gaussianReal 0 (gv (slotWidth M r))) :=
    measurePreserving_eval _ i
  have h2 : MeasurePreserving (fun z : Fin (2 * M) → ℝ => z c)
      (Measure.pi fun _ : Fin (2 * M) => gaussianReal 0 (gv (slotWidth M r)))
      (gaussianReal 0 (gv (slotWidth M r))) := measurePreserving_eval _ c
  exact ⟨(h2.comp h1).measurable.aemeasurable, (h2.comp h1).map_eq⟩

theorem gaussModel_indep (δ : ℝ) (M : ℕ) (r : Fin M → ℝ) :
    iIndepFun (fun (i : Fin (mpp δ)) (y : Fin (mpp δ) → Fin (2 * M) → ℝ) => fun c => y i c)
      (gaussModel δ M r) := by
  have := iIndepFun_pi (μ := fun _ : Fin (mpp δ) =>
      Measure.pi fun _ : Fin (2 * M) => gaussianReal 0 (gv (slotWidth M r)))
    (X := fun _ => (id : (Fin (2 * M) → ℝ) → (Fin (2 * M) → ℝ))) (fun _ => aemeasurable_id)
  exact this

theorem lOf_half : lOf (1 / 2) = 1 := by
  unfold lOf; norm_num

/-- Non-vacuity of Lemma 2(a): the hypotheses hold together in the Gaussian product model with
`α = 1/2`, `δ = 1`, `M = 1`, a solver that is always right, and the conclusion holds. -/
theorem lemma2a_content :
    0.9 * (1 : ℝ) ≤ ((Measure.dirac ()).prod (gaussModel 1 1 (fun _ => (1 / 2 : ℝ)))).real
      {p | kappa0 (1 / 2) / 2 ≤ (1 / (mpp 1 : ℝ)) *
        ∑ i, cosAvg (lOf (1 / 2))
          (fun c => (fun (_ : Unit) (_ : Fin (mpp 1)) (_ : Fin (2 * 1))
            (_ : Fin (mpp 1) → Fin (2 * 1) → ℝ) => (0 : ℝ)) p.1 i c p.2 + p.2 i c)} := by
  refine lemma2a (Measure.dirac ()) (gaussModel 1 1 (fun _ => (1 / 2 : ℝ))) (M := 1)
    (by norm_num) (fun _ => 1 / 2) (α := 1 / 2) (δ := 1) (by norm_num) (by norm_num)
    (by norm_num) le_rfl ?_ (fun _ _ _ _ => 0) (fun i c y => y i c)
    (fun i c => measurable_const) (fun i c => ?_) (fun i c => gaussModel_law _ _ _ i c)
    (gaussModel_indep _ _ _) (σ := Unit) (fun _ => ()) (fun _ => ()) ?_ ?_ (fun _ _ _ _ _ => rfl)
  · intro j
    constructor
    · have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
      rw [div_le_iff₀ (by positivity)]; nlinarith
    · exact le_rfl
  · exact (measurable_pi_apply c).comp (measurable_pi_apply i)
  · simp
  · simp

/-- The conclusion of Lemma 2(a) fails without the solver hypothesis: if the guess is always wrong
(here the offset is `1/2` in every coordinate, `l = 1`) the acceptance probability is at most
`1/10 < 0.9`. -/
theorem lemma2a_needs_solver :
    ((Measure.dirac ()).prod (gaussModel 1 1 (fun _ => (1 / 2 : ℝ)))).real
      {p | kappa0 (1 / 2) / 2 ≤ (1 / (mpp 1 : ℝ)) *
        ∑ i, cosAvg (lOf (1 / 2)) (fun c => (1 / 2 : ℝ) + p.2 i c)} ≤ 1 / 10 := by
  have hn := mpp_pos (δ := 1) one_pos le_rfl
  have hN : 0 < 2 * 1 := by norm_num
  have hl : ((lOf (1 / 2) : ℕ) : ℝ) = 1 := by rw [lOf_half]; simp
  have := lemma2b_core (Measure.dirac ()) (gaussModel 1 1 (fun _ => (1 / 2 : ℝ))) hn
    (fun (_ : Unit) i y => cosAvg (lOf (1 / 2)) (fun c => (1 / 2 : ℝ) + y i c))
    (fun i => (cosAvg_measurable _).comp (measurable_pi_iff.2 fun c =>
      measurable_const.add ((measurable_pi_apply c).comp ((measurable_pi_apply i).comp measurable_snd))))
    (fun _ i y => cosAvg_abs_le _ hN _) (κ := kappa0 (1 / 2)) (δ := 1) (kappa0_pos _).le
    (fun _ => (gaussModel_indep 1 1 _).comp
      (fun _ (x : Fin (2 * 1) → ℝ) => cosAvg (lOf (1 / 2)) (fun c => (1 / 2 : ℝ) + x c))
      (fun _ => (cosAvg_measurable _).comp (measurable_pi_iff.2 fun c =>
        measurable_const.add (measurable_pi_apply c))))
    ?_ ?_ zero_le_one
  · simpa using this
  · intro _
    have hz : ∀ i : Fin (mpp 1), ∫ y, cosAvg (lOf (1 / 2)) (fun c => (1 / 2 : ℝ) + y i c)
        ∂(gaussModel 1 1 (fun _ => (1 / 2 : ℝ))) ≤ 0 := by
      intro i
      have h := integral_cosAvg (gaussModel 1 1 (fun _ => (1 / 2 : ℝ)))
        ((lOf (1 / 2) : ℕ) : ℝ)
        (fun (c : Fin (2 * 1)) (y : Fin (mpp 1) → Fin (2 * 1) → ℝ) => (1 / 2 : ℝ) + y i c)
        (fun c => measurable_const.add ((measurable_pi_apply c).comp (measurable_pi_apply i)))
      rw [h]
      have hc : ∀ c, ∫ y, Real.cos (2 * π * ((lOf (1 / 2) : ℕ) : ℝ) * ((1 / 2 : ℝ) + y i c))
          ∂(gaussModel 1 1 (fun _ => (1 / 2 : ℝ))) ≤ 0 := by
        intro c
        have e : ∀ y : Fin (mpp 1) → Fin (2 * 1) → ℝ,
            Real.cos (2 * π * ((lOf (1 / 2) : ℕ) : ℝ) * ((1 / 2 : ℝ) + y i c)) =
              -Real.cos (2 * π * (y i c)) := by
          intro y
          rw [hl]
          have : 2 * π * 1 * ((1 / 2 : ℝ) + y i c) = 2 * π * y i c + π := by ring
          rw [this, Real.cos_add_pi]
        simp_rw [e]
        rw [integral_neg]
        have := (gauss_cos_sin (gaussModel_law 1 1 (fun _ => (1 / 2 : ℝ)) i c) (2 * π)).1
        rw [show (fun y : Fin (mpp 1) → Fin (2 * 1) → ℝ => Real.cos (2 * π * y i c)) =
          fun y => Real.cos (2 * π * y i c) from rfl, this]
        simp [(Real.exp_pos _).le]
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
      exact Finset.sum_nonpos fun c _ => hc c
    have hs : ∑ i, ∫ y, cosAvg (lOf (1 / 2)) (fun c => (1 / 2 : ℝ) + y i c)
        ∂(gaussModel 1 1 (fun _ => (1 / 2 : ℝ))) ≤ 0 := Finset.sum_nonpos fun i _ => hz i
    have := kappa0_pos (1 / 2)
    have : (1 / (mpp 1 : ℝ)) * ∑ i, ∫ y, cosAvg (lOf (1 / 2)) (fun c => (1 / 2 : ℝ) + y i c)
        ∂(gaussModel 1 1 (fun _ => (1 / 2 : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
    linarith
  · exact (hoeffding_lemma2 (δ := 1) one_pos le_rfl (kappa0_ge' (α := 1 / 2) (by norm_num)
      (by norm_num))).2

/-- Non-vacuity of Lemma 2(b): all hypotheses hold in the Gaussian product model with one slot
rate far above the box (`α = 1/2`, `M = 1`, `r = 1 = α (2N)^{1/2}`, `δ = 1`). -/
theorem lemma2b_content :
    ((Measure.dirac ()).prod (gaussModel 1 1 (fun _ => (1 : ℝ)))).real
      {p | kappa0 (1 / 2) / 2 ≤ (1 / (mpp 1 : ℝ)) *
        ∑ i, cosAvg (lOf (1 / 2))
          (fun c => (fun (_ : Unit) (_ : Fin (mpp 1)) (_ : Fin (2 * 1))
            (_ : Fin (mpp 1) → Fin (2 * 1) → ℝ) => (0 : ℝ)) p.1 i c p.2 + p.2 i c)} ≤ 1 / 10 := by
  refine lemma2b (Measure.dirac ()) (gaussModel 1 1 (fun _ => (1 : ℝ))) (M := 1) (by norm_num)
    (fun _ => 1) (α := 1 / 2) (δ := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (0 : Fin 1) ?_ (fun _ _ _ _ => 0) (fun i c y => y i c) (fun i c => measurable_const)
    (fun i c => (measurable_pi_apply c).comp (measurable_pi_apply i))
    (fun i c => gaussModel_law _ _ _ i c) (fun _ => ?_) (fun _ i c => ?_)
  · have : Real.sqrt (2 * (2 * ((1 : ℕ) : ℝ))) = 2 := by
      rw [show (2 * (2 * ((1 : ℕ) : ℝ))) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]; norm_num
  · exact (gaussModel_indep 1 1 _).comp
      (fun _ (x : Fin (2 * 1) → ℝ) => ((fun _ => (0 : ℝ)), x))
      (fun _ => measurable_const.prodMk measurable_id)
  · exact indepFun_const_left _ _

/-- The conclusion of Lemma 2(b) fails without the far-rate hypothesis: at the box rates the
acceptance probability is at least `0.9`, so it is not at most `1/10`. -/
theorem lemma2b_needs_far : ¬ ((Measure.dirac ()).prod (gaussModel 1 1 (fun _ => (1 / 2 : ℝ)))).real
      {p | kappa0 (1 / 2) / 2 ≤ (1 / (mpp 1 : ℝ)) *
        ∑ i, cosAvg (lOf (1 / 2))
          (fun c => (fun (_ : Unit) (_ : Fin (mpp 1)) (_ : Fin (2 * 1))
            (_ : Fin (mpp 1) → Fin (2 * 1) → ℝ) => (0 : ℝ)) p.1 i c p.2 + p.2 i c)} ≤ 1 / 10 := by
  have := lemma2a_content
  intro h
  linarith

/-- The uniform measure on `[0,1]`. -/
noncomputable def unifI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unifI := ⟨by simp [unifI]⟩

/-- The uniform samples: `m''` vectors of `N` independent uniform coordinates. -/
noncomputable def unifModel (δ : ℝ) (N : ℕ) : Measure (Fin (mpp δ) → Fin N → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => unifI

instance (δ : ℝ) (N : ℕ) : IsProbabilityMeasure (unifModel δ N) := by
  unfold unifModel; infer_instance

/-- Non-vacuity of Lemma 2(b) for uniform samples: the hypotheses hold in the product model, and
the acceptance probability is at most `1/10` (`α = 1/2`, `δ = 1`, `N = 2`). -/
theorem lemma2b_uniform_content :
    (unifModel 1 2).real {y | kappa0 (1 / 2) / 2 ≤ (1 / (mpp 1 : ℝ)) *
      ∑ i, cosAvg (lOf (1 / 2)) (fun c => y i c)} ≤ 1 / 10 := by
  refine lemma2b_uniform (unifModel 1 2) (by norm_num) (α := 1 / 2) (δ := 1) (by norm_num)
    (by norm_num) one_pos le_rfl (fun i c y => y i c)
    (fun i c => (measurable_pi_apply c).comp (measurable_pi_apply i)) (fun i c => ?_) ?_
  · have h1 : MeasurePreserving (fun y : Fin (mpp 1) → Fin 2 → ℝ => y i) (unifModel 1 2)
        (Measure.pi fun _ : Fin 2 => unifI) := measurePreserving_eval _ i
    have h2 : MeasurePreserving (fun z : Fin 2 → ℝ => z c) (Measure.pi fun _ : Fin 2 => unifI)
        unifI := measurePreserving_eval _ c
    exact ⟨(h2.comp h1).measurable.aemeasurable, (h2.comp h1).map_eq⟩
  · exact iIndepFun_pi (μ := fun _ : Fin (mpp 1) => Measure.pi fun _ : Fin 2 => unifI)
      (X := fun _ => (id : (Fin 2 → ℝ) → (Fin 2 → ℝ))) (fun _ => aemeasurable_id)

/-! ## Contents of Lemma 3 -/

/-- Non-vacuity of Lemma 3(a): two rotations of the two-point sample space, with a circuit that
accepts one point. `T_rot` accepts with probability `1/2` for every secret, although `T` accepts
with probability `0` or `1`. -/
theorem lemma3a_content (s : Bool) :
    ∫ ω, (1 / ((2 : ℕ) : ℝ)) * ∑ J : Fin 2,
      (fun b : Bool => if b then (1 : ℝ) else 0) ((fun J : Fin 2 => if J = 0 then id else not) J ω)
      ∂(Measure.dirac s) = 1 / 2 ∧
    (∫ ω, (fun b : Bool => if b then (1 : ℝ) else 0) ω ∂(Measure.dirac s)) ≠ 1 / 2 := by
  constructor
  · rw [integral_dirac]
    rw [Fin.sum_univ_two]
    cases s <;> norm_num
  · rw [integral_dirac]
    cases s <;> norm_num

/-- Non-vacuity of Lemma 3(b): the identity of `ℂ × ℂ` satisfies the hypotheses (rotation by `π/2`),
and the compression to the plane is the scalar `1`. -/
theorem lemma3b_content :
    ∃ g : ℝ, g = 1 ∧ ∀ z : ℂ, ((LinearMap.id : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ) (0, z)).2 = g * z := by
  obtain ⟨-, g, hg, -⟩ := lemma3b_block (G := ℂ) (fun z w => (starRingEnd ℂ z * w).re)
    (fun g => by simp) (LinearMap.id : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ) (θ := π / 2) (by simp)
    (fun v => rfl) (fun x y => rfl)
  refine ⟨g, ?_, hg⟩
  have := hg 1
  simpa using this.symm

/-- The hypothesis that `Γ` commutes with the rotation is needed in Lemma 3(b): complex conjugation
of the plane is self-adjoint but is not a scalar. -/
theorem lemma3b_needs_commute : ¬ ∃ g : ℝ, ∀ z : ℂ, starRingEnd ℂ z = g * z := by
  rintro ⟨g, hg⟩
  have h1 := hg 1
  have h2 := hg Complex.I
  simp at h1 h2
  rw [← h1] at h2
  have := congrArg Complex.im h2
  simp at this
  norm_num at this

/-- Lemma 3, the remark before (a): off the grid, the centre of the cell of `-b` is minus the
centre of the cell of `b`, and truncating again gives the truncation of `-b`. -/
theorem lemma3_centres (p : ℕ) (b : ℝ) (hb : ∀ z : ℤ, 2 ^ p * b ≠ z) :
    floorP p (-b) + 1 / 2 ^ (p + 1) = -(floorP p b + 1 / 2 ^ (p + 1)) ∧
      floorP p (-(floorP p b + 1 / 2 ^ (p + 1))) = floorP p (-b) :=
  ⟨centre_neg p b hb, centre_trunc p b hb⟩

/-- Lemma 3(b), distinct slots have distinct rotation angles, so `cos` separates them. -/
theorem slot_cos_injective {N j j' : ℕ} (hN : 0 < N) (hj : 2 * j + 1 < N) (hj' : 2 * j' + 1 < N)
    (h : Real.cos (π * (2 * j + 1) / N) = Real.cos (π * (2 * j' + 1) / N)) : j = j' := by
  obtain ⟨a1, a2⟩ := angles hj
  obtain ⟨b1, b2⟩ := angles hj'
  have := Real.injOn_cos ⟨a1.le, a2.le⟩ ⟨b1.le, b2.le⟩ h
  exact angles_injective hN this


end MlweA

#print axioms MlweA.lemma2a
#print axioms MlweA.lemma2b
#print axioms MlweA.lemma2b_uniform
#print axioms MlweA.lemma3a_secret
#print axioms MlweA.lemma3a_uniform_secret
#print axioms MlweA.lemma3a_uniform_samples
#print axioms MlweA.lemma3b_block
#print axioms MlweA.lemma2a_content
#print axioms MlweA.lemma2a_needs_solver
#print axioms MlweA.lemma2b_content
#print axioms MlweA.lemma2b_needs_far
#print axioms MlweA.lemma2b_uniform_content
#print axioms MlweA.lemma3a_content
#print axioms MlweA.lemma3b_content
#print axioms MlweA.lemma3b_needs_commute
#print axioms MlweA.lemma3_centres
#print axioms MlweA.eigenblocks_orthogonal
#print axioms MlweA.orth_invariant
#print axioms MlweA.slot_cos_injective
