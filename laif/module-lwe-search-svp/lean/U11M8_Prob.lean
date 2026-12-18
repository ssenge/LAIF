import Mathlib
import U11M8_Det

/-!
# Median of means: per-batch second-moment bound and cross-batch concentration

This module establishes the two probabilistic ingredients of [1, Lemma 21.5]:
1. `batch_mean_good`: for a batch of `b ≥ 5 v / ε^2` vectors whose joint law is within statistical
   distance `1 / 8` of the `b`-fold product of the law of `Z` (with `E ‖Z‖^2 ≤ v`), the batch mean
   lies farther than `(9 / 10) * ε` from `E Z` with probability at most `1 / 4 + 1 / 8`.
2. `mom_error`: for `m` independent batch means each within `(9 / 10) * ε` of `z` with probability
   at least `5 / 8`, the median of means lies farther than `3 * ε` from `z` with probability at
   most `exp (-m / 32)`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Classical
open scoped NNReal ENNReal

namespace U11M8

/-- Under the `b`-fold product measure `μ^{⊗ b}` on `Fin b → Euc d`, the squared deviation of the
batch mean from `∫ y, y ∂μ` is integrable and has expectation at most `(∫ y, ‖y‖^2 ∂μ) / b`. -/
lemma batchMean_sq_integrable_and_le {d b : ℕ} (hb : 0 < b) {μ : Measure (Euc d)}
    [IsProbabilityMeasure μ] (hμ : MemLp (id : Euc d → Euc d) 2 μ) :
    let μb : Measure (Fin b → Euc d) := Measure.pi (fun _ : Fin b => μ)
    let z₀ : Euc d := ∫ y, y ∂μ
    Integrable (fun x : Fin b → Euc d => ‖batchMean x - z₀‖ ^ 2) μb ∧
      ∫ x, ‖batchMean x - z₀‖ ^ 2 ∂μb ≤ (∫ y, ‖y‖ ^ 2 ∂μ) / (b : ℝ) := by
  intro μb z₀
  have : IsProbabilityMeasure μb := by dsimp only [μb]; infer_instance
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hproj_memLp : ∀ r : Fin d, MemLp (fun y : Euc d => y r) 2 μ :=
    fun r => MemLp.eval_piLp hμ r
  have hproj_int : ∀ r : Fin d, Integrable (fun y : Euc d => y r) μ :=
    fun r => (hproj_memLp r).integrable one_le_two
  have hz₀_coord : ∀ r : Fin d, z₀ r = ∫ y, y r ∂μ :=
    fun r => eval_integral_piLp (f := id) hproj_int r
  have heval : ∀ i : Fin b, MeasurePreserving (fun x : Fin b → Euc d => x i) μb μ :=
    fun i => measurePreserving_eval (fun _ : Fin b => μ) i
  have hcoord_memLp : ∀ (r : Fin d) (i : Fin b), MemLp (fun x : Fin b → Euc d => x i r) 2 μb :=
    fun r i => (hproj_memLp r).comp_measurePreserving (heval i)
  have hcoord_int : ∀ (r : Fin d) (i : Fin b), ∫ x, x i r ∂μb = ∫ y, y r ∂μ := by
    intro r i
    have hmap : μb.map (fun x : Fin b → Euc d => x i) = μ := (heval i).map_eq
    calc ∫ x, x i r ∂μb
        = ∫ y, y r ∂(μb.map (fun x : Fin b → Euc d => x i)) := by
          symm
          exact integral_map (measurable_pi_apply i).aemeasurable
            (hmap.symm ▸ (hproj_memLp r).aestronglyMeasurable)
      _ = ∫ y, y r ∂μ := by rw [hmap]
  have hXr_memLp : ∀ r : Fin d, MemLp (fun x : Fin b → Euc d => batchMean x r) 2 μb := by
    intro r
    have hEq : (fun x : Fin b → Euc d => batchMean x r) =
        fun x => (b : ℝ)⁻¹ * ∑ i : Fin b, x i r := by
      ext x
      exact batchMean_apply x r
    rw [hEq]
    exact (memLp_finsetSum (Finset.univ : Finset (Fin b)) fun i _ => hcoord_memLp r i).const_mul _
  have hcoord_sq_int : ∀ r : Fin d,
      Integrable (fun x : Fin b → Euc d => ((batchMean x - z₀) r) ^ 2) μb := by
    intro r
    have hEq : (fun x : Fin b → Euc d => (batchMean x - z₀) r) =
        (fun x : Fin b → Euc d => batchMean x r) - (fun _ => z₀ r) := by
      ext x
      simp only [Pi.sub_apply, PiLp.sub_apply]
    have hsub : MemLp (fun x : Fin b → Euc d => (batchMean x - z₀) r) 2 μb := by
      rw [hEq]
      exact (hXr_memLp r).sub (memLp_const (z₀ r))
    exact hsub.integrable_sq
  have hnorm_int : Integrable (fun x : Fin b → Euc d => ‖batchMean x - z₀‖ ^ 2) μb := by
    have hEq : (fun x : Fin b → Euc d => ‖batchMean x - z₀‖ ^ 2) =
        fun x => ∑ r : Fin d, ((batchMean x - z₀) r) ^ 2 := by
      ext x
      exact EuclideanSpace.real_norm_sq_eq _
    rw [hEq]
    exact integrable_finsetSum (Finset.univ : Finset (Fin d)) fun r _ => hcoord_sq_int r
  have hcoord_var : ∀ r : Fin d,
      ∫ x, ((batchMean x - z₀) r) ^ 2 ∂μb = (b : ℝ)⁻¹ * Var[fun y : Euc d => y r; μ] := by
    intro r
    have hXr_eq : (fun x : Fin b → Euc d => batchMean x r) =
        fun x => (b : ℝ)⁻¹ * ∑ i : Fin b, x i r := by
      ext x
      exact batchMean_apply x r
    have hXr_mean : ∫ x, batchMean x r ∂μb = z₀ r := by
      rw [hXr_eq, integral_const_mul,
        integral_finsetSum (Finset.univ : Finset (Fin b)) fun i _ =>
          (hcoord_memLp r i).integrable one_le_two]
      simp_rw [hcoord_int r]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hz₀_coord r,
        ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
    have hvar_int : Var[fun x : Fin b → Euc d => batchMean x r; μb] =
        ∫ x, ((batchMean x - z₀) r) ^ 2 ∂μb := by
      rw [variance_eq_integral (hXr_memLp r).aemeasurable]
      congr 1
      ext x
      rw [hXr_mean, PiLp.sub_apply]
    rw [← hvar_int, hXr_eq, variance_const_mul]
    have hsum_fn : (fun x : Fin b → Euc d => ∑ i : Fin b, x i r) =
        ∑ i : Fin b, fun x : Fin b → Euc d => x i r := by
      ext x
      simp
    have hvar_sum : Var[fun x : Fin b → Euc d => ∑ i : Fin b, x i r; μb] =
        ∑ _i : Fin b, Var[fun y : Euc d => y r; μ] := by
      rw [hsum_fn]
      exact variance_sum_pi (μ := fun _ : Fin b => μ) (X := fun _ y => y r)
        (fun _ => hproj_memLp r)
    rw [hvar_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sq, mul_assoc, ← mul_assoc (b : ℝ)⁻¹ (b : ℝ), inv_mul_cancel₀ hb0, one_mul]
  have hvar_le : ∀ r : Fin d, Var[fun y : Euc d => y r; μ] ≤ ∫ y, (y r) ^ 2 ∂μ := by
    intro r
    rw [variance_eq_sub (hproj_memLp r)]
    simp_rw [Pi.pow_apply]
    exact sub_le_self _ (sq_nonneg _)
  refine ⟨hnorm_int, ?_⟩
  calc ∫ x, ‖batchMean x - z₀‖ ^ 2 ∂μb
      = ∫ x, ∑ r : Fin d, ((batchMean x - z₀) r) ^ 2 ∂μb := by
        simp_rw [EuclideanSpace.real_norm_sq_eq]
    _ = ∑ r : Fin d, ∫ x, ((batchMean x - z₀) r) ^ 2 ∂μb :=
        integral_finsetSum (Finset.univ : Finset (Fin d)) fun r _ => hcoord_sq_int r
    _ = ∑ r : Fin d, (b : ℝ)⁻¹ * Var[fun y : Euc d => y r; μ] :=
        Finset.sum_congr rfl fun r _ => hcoord_var r
    _ ≤ ∑ r : Fin d, (b : ℝ)⁻¹ * ∫ y, (y r) ^ 2 ∂μ :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hvar_le r) (by positivity)
    _ = (b : ℝ)⁻¹ * ∑ r : Fin d, ∫ y, (y r) ^ 2 ∂μ := by
        rw [← Finset.mul_sum]
    _ = (b : ℝ)⁻¹ * ∫ y, ∑ r : Fin d, (y r) ^ 2 ∂μ := by
        rw [integral_finsetSum (Finset.univ : Finset (Fin d)) fun r _ => (hproj_memLp r).integrable_sq]
    _ = (b : ℝ)⁻¹ * ∫ y, ‖y‖ ^ 2 ∂μ := by
        simp_rw [EuclideanSpace.real_norm_sq_eq]
    _ = (∫ y, ‖y‖ ^ 2 ∂μ) / (b : ℝ) := by
        rw [div_eq_inv_mul]

/-- Per-batch error bound in law form [1, Lemma 21.5]: for a probability measure `μ` on `Euc d`
with `∫ y, ‖y‖^2 ∂μ ≤ v`, batch size `b ≥ 5 v / ε^2`, and a batch probability measure `ν` within
statistical distance `1 / 8` of `μ^{⊗ b}`, the probability under `ν` that the batch mean is farther
than `(9 / 10) * ε` from `∫ y, y ∂μ` is at most `1 / 4 + 1 / 8`. -/
theorem batch_mean_good_law {d b : ℕ} {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε)
    (hb : 5 * v / ε ^ 2 ≤ (b : ℝ))
    {μ : Measure (Euc d)} [IsProbabilityMeasure μ]
    (hμ : MemLp (id : Euc d → Euc d) 2 μ) (hμsq : ∫ y, ‖y‖ ^ 2 ∂μ ≤ v)
    {ν : Measure (Fin b → Euc d)} [IsProbabilityMeasure ν]
    (hν : ∀ A : Set (Fin b → Euc d), MeasurableSet A →
      |ν.real A - (Measure.pi fun _ : Fin b => μ).real A| ≤ 1 / 8) :
    ν.real {x : Fin b → Euc d | (9 / 10 : ℝ) * ε < ‖batchMean x - ∫ y, y ∂μ‖} ≤
      1 / 4 + 1 / 8 := by
  set μb : Measure (Fin b → Euc d) := Measure.pi (fun _ : Fin b => μ)
  have : IsProbabilityMeasure μb := by dsimp only [μb]; infer_instance
  set z₀ : Euc d := ∫ y, y ∂μ
  have hb_real_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le (by positivity) hb
  have hb_pos : 0 < b := Nat.cast_pos.mp hb_real_pos
  have ⟨hint, hsq_le⟩ := batchMean_sq_integrable_and_le hb_pos hμ
  have hvb : v / (b : ℝ) ≤ ε ^ 2 / 5 := by
    have hε2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
    have h1 : 5 * v ≤ (b : ℝ) * ε ^ 2 := (div_le_iff₀ hε2).mp hb
    rw [div_le_div_iff₀ hb_real_pos (by norm_num : (0 : ℝ) < 5)]
    rw [mul_comm v 5, mul_comm (ε ^ 2)]
    exact h1
  have hI_le : ∫ x, ‖batchMean x - z₀‖ ^ 2 ∂μb ≤ ε ^ 2 / 5 := by
    calc ∫ x, ‖batchMean x - z₀‖ ^ 2 ∂μb
        ≤ (∫ y, ‖y‖ ^ 2 ∂μ) / (b : ℝ) := hsq_le
      _ ≤ v / (b : ℝ) := div_le_div_of_nonneg_right hμsq hb_real_pos.le
      _ ≤ ε ^ 2 / 5 := hvb
  set A : Set (Fin b → Euc d) := {x | (9 / 10 : ℝ) * ε < ‖batchMean x - z₀‖}
  set c : ℝ := ((9 / 10 : ℝ) * ε) ^ 2
  have hsub : A ⊆ {x | c ≤ ‖batchMean x - z₀‖ ^ 2} := by
    intro x hx
    change (9 / 10 : ℝ) * ε < ‖batchMean x - z₀‖ at hx
    change ((9 / 10 : ℝ) * ε) ^ 2 ≤ ‖batchMean x - z₀‖ ^ 2
    exact pow_le_pow_left₀ (by positivity) hx.le 2
  have hsecondMoment : c * μb.real {x | c ≤ ‖batchMean x - z₀‖ ^ 2} ≤
      ∫ x, ‖batchMean x - z₀‖ ^ 2 ∂μb :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hint c
  have hc_pos : 0 < c := sq_pos_of_pos (by positivity)
  have hμb_mul : c * μb.real A ≤ ε ^ 2 / 5 := by
    calc c * μb.real A
        ≤ c * μb.real {x | c ≤ ‖batchMean x - z₀‖ ^ 2} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc_pos.le
      _ ≤ ∫ x, ‖batchMean x - z₀‖ ^ 2 ∂μb := hsecondMoment
      _ ≤ ε ^ 2 / 5 := hI_le
  have hμb_le : μb.real A ≤ 1 / 4 := by
    have hε2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
    have hc_eq : c = (81 / 100 : ℝ) * ε ^ 2 := by
      simp only [c]
      ring
    rw [hc_eq] at hμb_mul
    have h1 : (81 / 100 : ℝ) * μb.real A ≤ 1 / 5 := by
      have h2 : (81 / 100 : ℝ) * μb.real A * ε ^ 2 ≤ (1 / 5 : ℝ) * ε ^ 2 := by
        calc (81 / 100 : ℝ) * μb.real A * ε ^ 2
            = (81 / 100 : ℝ) * ε ^ 2 * μb.real A := by ring
          _ ≤ ε ^ 2 / 5 := hμb_mul
          _ = (1 / 5 : ℝ) * ε ^ 2 := by ring
      exact le_of_mul_le_mul_right h2 hε2
    linarith
  have hA_meas : MeasurableSet A := by
    have hcont : Continuous (fun x : Fin b → Euc d => ‖batchMean x - z₀‖) :=
      (continuous_batchMean.sub continuous_const).norm
    exact measurableSet_Ioi.preimage hcont.measurable
  have htv : ν.real A - μb.real A ≤ 1 / 8 := (abs_le.mp (hν A hA_meas)).2
  linarith

/-- Per-batch error bound [1, Lemma 21.5]: for a random vector `Z : Ω → Euc d` with `E ‖Z‖^2 ≤ v`,
batch size `b ≥ 5 v / ε^2`, and a batch probability measure `ν` on `Fin b → Euc d` within
statistical distance `1 / 8` of `(P.map Z)^{⊗ b}`, the probability under `ν` that the batch mean is
farther than `(9 / 10) * ε` from `E Z` is at most `1 / 4 + 1 / 8`. -/
theorem batch_mean_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d b : ℕ} {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) (hb : 5 * v / ε ^ 2 ≤ (b : ℝ))
    {Z : Ω → Euc d} (hZ : MemLp Z 2 P) (hZsq : ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ v)
    {ν : Measure (Fin b → Euc d)} [IsProbabilityMeasure ν]
    (hν : ∀ A : Set (Fin b → Euc d), MeasurableSet A →
      |ν.real A - (Measure.pi fun _ : Fin b => P.map Z).real A| ≤ 1 / 8) :
    ν.real {x : Fin b → Euc d | (9 / 10 : ℝ) * ε < ‖batchMean x - ∫ ω, Z ω ∂P‖} ≤
      1 / 4 + 1 / 8 := by
  have hZm : AEMeasurable Z P := hZ.aestronglyMeasurable.aemeasurable
  have hμ : MemLp (id : Euc d → Euc d) 2 (P.map Z) :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable hZm).2 hZ
  have hmean : ∫ y, y ∂(P.map Z) = ∫ ω, Z ω ∂P :=
    integral_map hZm continuous_id.aestronglyMeasurable
  have hsq : ∫ y, ‖y‖ ^ 2 ∂(P.map Z) = ∫ ω, ‖Z ω‖ ^ 2 ∂P :=
    integral_map hZm
      ((continuous_norm : Continuous fun y : Euc d => ‖y‖).pow 2).aestronglyMeasurable
  rw [← hmean]
  exact batch_mean_good_law hv hε hb hμ (hsq.le.trans hZsq) hν

/-- Complementary form of `batch_mean_good`: under the hypotheses of `batch_mean_good`, the batch
mean lies within distance `(9 / 10) * ε` of `E Z` with probability at least `5 / 8`. -/
theorem batch_mean_good_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d b : ℕ} {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε)
    (hb : 5 * v / ε ^ 2 ≤ (b : ℝ)) {Z : Ω → Euc d} (hZ : MemLp Z 2 P)
    (hZsq : ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ v) {ν : Measure (Fin b → Euc d)} [IsProbabilityMeasure ν]
    (hν : ∀ A : Set (Fin b → Euc d), MeasurableSet A →
      |ν.real A - (Measure.pi fun _ : Fin b => P.map Z).real A| ≤ 1 / 8) :
    (5 / 8 : ℝ) ≤
      ν.real {x : Fin b → Euc d | ‖batchMean x - ∫ ω, Z ω ∂P‖ ≤ (9 / 10 : ℝ) * ε} := by
  set A : Set (Fin b → Euc d) :=
    {x | (9 / 10 : ℝ) * ε < ‖batchMean x - ∫ ω, Z ω ∂P‖}
  have hA_meas : MeasurableSet A := by
    have hcont : Continuous (fun x : Fin b → Euc d => ‖batchMean x - ∫ ω, Z ω ∂P‖) :=
      (continuous_batchMean.sub continuous_const).norm
    exact measurableSet_Ioi.preimage hcont.measurable
  have hcompl :
      {x : Fin b → Euc d | ‖batchMean x - ∫ ω, Z ω ∂P‖ ≤ (9 / 10 : ℝ) * ε} = Aᶜ := by
    ext x
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  rw [hcompl, measureReal_compl hA_meas, probReal_univ]
  have hbad : ν.real A ≤ 1 / 4 + 1 / 8 := batch_mean_good hv hε hb hZ hZsq hν
  linarith

/-- Concentration of the median of means for independent batch means [1, Lemma 21.5]: if `a 0, ...,
a (m - 1)` are mutually independent and each lies within `(9 / 10) * ε` of `z` with probability at
least `5 / 8`, then `medOfMeans ε (fun k => a k ω)` exceeds distance `3 * ε` from `z` with
probability at most `Real.exp (-(m : ℝ) / 32)`. -/
theorem mom_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {a : Fin m → Ω → Euc d} {z : Euc d}
    (hmeas : ∀ k, Measurable (a k))
    (hindep : iIndepFun a P)
    (hgood : ∀ k : Fin m, (5 / 8 : ℝ) ≤ P.real {ω | ‖a k ω - z‖ ≤ (9 / 10 : ℝ) * ε}) :
    P.real {ω | 3 * ε < ‖medOfMeans ε (fun k => a k ω) - z‖} ≤ Real.exp (-(m : ℝ) / 32) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hset_bad : MeasurableSet {x : Euc d | (9 / 10 : ℝ) * ε < ‖x - z‖} := by
    have hcont : Continuous (fun x : Euc d => ‖x - z‖) :=
      (continuous_id.sub continuous_const).norm
    exact measurableSet_Ioi.preimage hcont.measurable
  let badInd : Euc d → ℝ :=
    ({x : Euc d | (9 / 10 : ℝ) * ε < ‖x - z‖}).indicator (fun _ => (1 : ℝ))
  have hbadInd_meas : Measurable badInd := measurable_const.indicator hset_bad
  let B : Fin m → Ω → ℝ := fun k => badInd ∘ a k
  have hB_meas : ∀ k : Fin m, Measurable (B k) := fun k => hbadInd_meas.comp (hmeas k)
  have hB_indep : iIndepFun B P := hindep.comp (fun _ => badInd) (fun _ => hbadInd_meas)
  let g : Fin m → ℝ → ℝ := fun k t => t - P[B k]
  let Y : Fin m → Ω → ℝ := fun k ω => B k ω - P[B k]
  have hY_indep : iIndepFun Y P :=
    hB_indep.comp g (fun _ => measurable_id.sub measurable_const)
  let c0 : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
  have hc0_val : (c0 : ℝ) = 1 / 4 := by
    simp only [c0, sub_zero, nnnorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    norm_num
  have hY_subG : ∀ k : Fin m, HasSubgaussianMGF (Y k) c0 P := by
    intro k
    refine hasSubgaussianMGF_of_mem_Icc (a := 0) (b := 1) (hB_meas k).aemeasurable
      (ae_of_all P fun ω => ?_)
    change badInd (a k ω) ∈ Set.Icc (0 : ℝ) 1
    dsimp only [badInd]
    by_cases hmem : a k ω ∈ {x : Euc d | (9 / 10 : ℝ) * ε < ‖x - z‖}
    · rw [Set.indicator_of_mem hmem]
      exact ⟨by norm_num, le_rfl⟩
    · rw [Set.indicator_of_notMem hmem]
      exact ⟨le_rfl, by norm_num⟩
  have hB_exp : ∀ k : Fin m, P[B k] ≤ 3 / 8 := by
    intro k
    let Ek : Set Ω := {ω | (9 / 10 : ℝ) * ε < ‖a k ω - z‖}
    have hEk_meas : MeasurableSet Ek := hset_bad.preimage (hmeas k)
    have hBk_eq : B k = Ek.indicator 1 := by
      ext ω
      change badInd (a k ω) = Ek.indicator 1 ω
      dsimp only [badInd]
      by_cases hω : (9 / 10 : ℝ) * ε < ‖a k ω - z‖
      · have h1 : a k ω ∈ {x : Euc d | (9 / 10 : ℝ) * ε < ‖x - z‖} := hω
        have h2 : ω ∈ Ek := hω
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        rfl
      · have h1 : a k ω ∉ {x : Euc d | (9 / 10 : ℝ) * ε < ‖x - z‖} := hω
        have h2 : ω ∉ Ek := hω
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    have hint : P[B k] = P.real Ek := by
      rw [hBk_eq, integral_indicator_one hEk_meas]
    have hcompl : {ω | ‖a k ω - z‖ ≤ (9 / 10 : ℝ) * ε} = Ekᶜ := by
      ext ω
      simp only [Ek, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    have hg := hgood k
    rw [hcompl, measureReal_compl hEk_meas, probReal_univ] at hg
    linarith
  have hsub : {ω | 3 * ε < ‖medOfMeans ε (fun k => a k ω) - z‖} ⊆
      {ω | (m : ℝ) / 8 ≤ ∑ k : Fin m, Y k ω} := by
    intro ω hω
    change 3 * ε < ‖medOfMeans ε (fun k => a k ω) - z‖ at hω
    change (m : ℝ) / 8 ≤ ∑ k : Fin m, (B k ω - P[B k])
    set G : Finset (Fin m) :=
      Finset.univ.filter (fun k : Fin m => ‖a k ω - z‖ ≤ (9 / 10 : ℝ) * ε)
    set Bad : Finset (Fin m) :=
      Finset.univ.filter (fun k : Fin m => ¬ ‖a k ω - z‖ ≤ (9 / 10 : ℝ) * ε)
    have hG_le : 2 * G.card ≤ m := by
      by_contra hlt
      push Not at hlt
      have hdet := mom_deterministic hε (fun k => a k ω) z hlt
      linarith
    have hpart : G.card + Bad.card = m := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (p := fun k : Fin m => ‖a k ω - z‖ ≤ (9 / 10 : ℝ) * ε)
      simpa [G, Bad] using h
    have hBad_ge : m ≤ 2 * Bad.card := by omega
    have hsumB : ∑ k : Fin m, B k ω = (Bad.card : ℝ) := by
      have hterm : ∀ k : Fin m,
          B k ω = if ¬ ‖a k ω - z‖ ≤ (9 / 10 : ℝ) * ε then (1 : ℝ) else 0 := by
        intro k
        change badInd (a k ω) = _
        dsimp only [badInd]
        by_cases hlt : (9 / 10 : ℝ) * ε < ‖a k ω - z‖
        · have h1 : a k ω ∈ {x : Euc d | (9 / 10 : ℝ) * ε < ‖x - z‖} := hlt
          rw [Set.indicator_of_mem h1, ite_eq_left (not_le.mpr hlt)]
        · have h1 : a k ω ∉ {x : Euc d | (9 / 10 : ℝ) * ε < ‖x - z‖} := hlt
          rw [Set.indicator_of_notMem h1, ite_eq_right (not_not.mpr (not_lt.mp hlt))]
      simp_rw [hterm, Finset.sum_boole]
      exact congrArg (fun S : Finset (Fin m) => (S.card : ℝ)) (by ext k; simp [Bad])
    have hsumB_ge : (m : ℝ) / 2 ≤ ∑ k : Fin m, B k ω := by
      rw [hsumB]
      have hcast : (m : ℝ) ≤ (2 * Bad.card : ℕ) := Nat.cast_le.mpr hBad_ge
      push_cast at hcast
      linarith
    have hsumE_le : ∑ k : Fin m, P[B k] ≤ (m : ℝ) * (3 / 8) := by
      calc ∑ k : Fin m, P[B k]
          ≤ ∑ _k : Fin m, (3 / 8 : ℝ) := Finset.sum_le_sum fun k _ => hB_exp k
        _ = (m : ℝ) * (3 / 8) := by simp
    rw [Finset.sum_sub_distrib]
    linarith
  have hsubG_tail :=
    HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep (c := fun _ : Fin m => c0)
      (s := Finset.univ) (fun k _ => hY_subG k) (ε := (m : ℝ) / 8) (by positivity)
  refine (measureReal_mono hsub).trans (hsubG_tail.trans_eq ?_)
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, hc0_val]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp
  ring

/-- For `p > 0`, the choice `m = momNumBatches p = ⌈32 ln(1 / p)⌉` satisfies
`exp (-m / 32) ≤ p`. -/
lemma exp_neg_momNumBatches_le {p : ℝ} (hp0 : 0 < p) :
    Real.exp (-(momNumBatches p : ℝ) / 32) ≤ p := by
  have hceil : 32 * Real.log (1 / p) ≤ (momNumBatches p : ℝ) := Nat.le_ceil _
  have hlog : Real.log (1 / p) = -Real.log p := by rw [one_div, Real.log_inv]
  have hexp : -(momNumBatches p : ℝ) / 32 ≤ Real.log p := by linarith
  calc Real.exp (-(momNumBatches p : ℝ) / 32)
      ≤ Real.exp (Real.log p) := Real.exp_le_exp.mpr hexp
    _ = p := Real.exp_log hp0

/-- Concentration of the median of means with `m = ⌈32 ln(1 / p)⌉` batches [1, Lemma 21.5]: under
the independence and per-batch assumptions of `mom_error`, the failure probability is at most `p`.
-/
theorem mom_error_le_p {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {ε p : ℝ} (hε : 0 ≤ ε) (hp0 : 0 < p)
    {a : Fin (momNumBatches p) → Ω → Euc d} {z : Euc d}
    (hmeas : ∀ k, Measurable (a k))
    (hindep : iIndepFun a P)
    (hgood : ∀ k : Fin (momNumBatches p),
      (5 / 8 : ℝ) ≤ P.real {ω | ‖a k ω - z‖ ≤ (9 / 10 : ℝ) * ε}) :
    P.real {ω | 3 * ε < ‖medOfMeans ε (fun k => a k ω) - z‖} ≤ p :=
  (mom_error hε hmeas hindep hgood).trans (exp_neg_momNumBatches_le hp0)

end U11M8
