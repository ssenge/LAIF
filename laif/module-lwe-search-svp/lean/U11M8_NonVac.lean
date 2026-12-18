import Mathlib
import U11M8_Main

/-!
# Concrete instantiation and boundary counterexample for [1, Lemma 21.5]

This module provides:
1. `lemma215_nonvacuous`: a concrete instantiation of `U11M8.lemma215` in dimension `d = 1` with a
   symmetric `±1` random variable, `v = 1`, `ε = 1`, `p = exp (-1)`, `b = 5`, and `m = 32`.
2. `batch_mean_good_fails_small_eps`: an explicit counterexample showing that the per-batch tail
   bound `1 / 4 + 1 / 8` of `U11M8.batch_mean_good` fails when `b = 1`, `v = 1`, and `ε = 1 / 10`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Classical
open scoped ENNReal

namespace U11M8

/-- Fair coin probability measure on `Bool`, assigning mass `1 / 2` to `true` and `false`. -/
def fairCoin : Measure Bool :=
  ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false

instance : IsProbabilityMeasure fairCoin := by
  constructor
  dsimp only [fairCoin]
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ true),
    Measure.dirac_apply_of_mem (Set.mem_univ false),
    mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [h1, ENNReal.ofReal_one]

/-- Each singleton of `Bool` has mass `1 / 2` under `fairCoin`. -/
lemma fairCoin_real_singleton (b : Bool) : fairCoin.real {b} = 1 / 2 := by
  have h : fairCoin {b} = ENNReal.ofReal (1 / 2) := by
    cases b
    · dsimp only [fairCoin]
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply true {false}, Set.indicator_of_notMem (by simp),
        Measure.dirac_apply_of_mem (Set.mem_singleton false),
        mul_zero, zero_add, mul_one]
    · dsimp only [fairCoin]
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_singleton true),
        Measure.dirac_apply false {true}, Set.indicator_of_notMem (by simp),
        mul_one, mul_zero, add_zero]
  rw [Measure.real, h, ENNReal.toReal_ofReal (by norm_num)]

/-- Symmetric `±1` random vector in `Euc 1`. -/
def signRV : Bool → Euc 1 :=
  fun b => if b then EuclideanSpace.single 0 (1 : ℝ) else EuclideanSpace.single 0 (-1 : ℝ)

/-- Every value of `signRV` has unit squared norm. -/
lemma signRV_norm_sq (b : Bool) : ‖signRV b‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  cases b
  · have h : signRV false 0 = -1 := by
      simp [signRV, EuclideanSpace.single, PiLp.single_eq_same]
    rw [h]
    norm_num
  · have h : signRV true 0 = 1 := by
      simp [signRV, EuclideanSpace.single, PiLp.single_eq_same]
    rw [h]
    norm_num

/-- Every value of `signRV` has unit norm. -/
lemma signRV_norm (b : Bool) : ‖signRV b‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [signRV_norm_sq, one_pow])

/-- Measurability of `signRV`. -/
lemma measurable_signRV : Measurable signRV :=
  Measurable.of_discrete

/-- `signRV` belongs to `L^2(fairCoin)`. -/
lemma memLp_signRV : MemLp signRV 2 fairCoin :=
  MemLp.of_bound measurable_signRV.aestronglyMeasurable 1
    (ae_of_all _ fun b => (signRV_norm b).le)

/-- The expectation of `signRV` under `fairCoin` is `0`. -/
lemma integral_signRV : ∫ b, signRV b ∂fairCoin = 0 := by
  rw [integral_fintype (memLp_signRV.integrable one_le_two), Fintype.sum_bool]
  apply PiLp.ext
  intro i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have h1 : (fairCoin.real {true} • signRV true) 0 = (1 / 2 : ℝ) := by
    rw [PiLp.smul_apply, fairCoin_real_singleton, smul_eq_mul]
    have hs : signRV true 0 = 1 := by
      simp [signRV, EuclideanSpace.single, PiLp.single_eq_same]
    rw [hs]
    norm_num
  have h2 : (fairCoin.real {false} • signRV false) 0 = -(1 / 2 : ℝ) := by
    rw [PiLp.smul_apply, fairCoin_real_singleton, smul_eq_mul]
    have hs : signRV false 0 = -1 := by
      simp [signRV, EuclideanSpace.single, PiLp.single_eq_same]
    rw [hs]
    norm_num
  rw [PiLp.add_apply, h1, h2, PiLp.zero_apply]
  norm_num

/-- The second moment of `signRV` under `fairCoin` is `1`. -/
lemma integral_signRV_norm_sq : ∫ b, ‖signRV b‖ ^ 2 ∂fairCoin = 1 := by
  simp_rw [signRV_norm_sq]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- At `v = 1` and `ε = 1`, the batch size is `5`. -/
lemma momBatchSize_one_one : momBatchSize 1 1 = 5 := by
  unfold momBatchSize
  have h : (5 * (1 : ℝ) / (1 : ℝ) ^ 2) = ((5 : ℕ) : ℝ) := by norm_num
  rw [h]
  exact Nat.ceil_natCast 5

/-- At `p = exp (-1)`, the number of batches is `32`. -/
lemma momNumBatches_exp_neg_one : momNumBatches (Real.exp (-1)) = 32 := by
  unfold momNumBatches
  have h : 32 * Real.log (1 / Real.exp (-1)) = ((32 : ℕ) : ℝ) := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    norm_num
  rw [h]
  exact Nat.ceil_natCast 32

/-- Concrete instance of `lemma215` [1, Lemma 21.5]: in `Euc 1`, with `Z = signRV`
under `fairCoin`, `v = 1`, `ε = 1`, `p = exp (-1)`, batch size `b = 5`, and `m = 32` independent
exact product batches, all hypotheses of `lemma215` hold and the tail probability is at most
`exp (-1)`. -/
theorem lemma215_nonvacuous :
    momBatchSize 1 1 = 5 ∧
    momNumBatches (Real.exp (-1)) = 32 ∧
    (Measure.pi fun _ : Fin (momNumBatches (Real.exp (-1))) =>
      Measure.pi fun _ : Fin (momBatchSize 1 1) => fairCoin.map signRV).real
      {x | 3 < ‖medOfMeans 1 (fun k => batchMean (x k))‖} ≤ Real.exp (-1) := by
  refine ⟨momBatchSize_one_one, momNumBatches_exp_neg_one, ?_⟩
  have hmain :=
    lemma215_iid (P := fairCoin) (Z := signRV)
      (v := 1) (ε := 1) (p := Real.exp (-1))
      (by norm_num) (by norm_num) (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by norm_num))
      memLp_signRV (integral_signRV_norm_sq.le)
      (Measure.pi fun _ : Fin (momBatchSize 1 1) => fairCoin.map signRV)
      (fun A _ => by rw [sub_self, abs_zero]; norm_num)
  have hsetEq :
      ({x : Fin (momNumBatches (Real.exp (-1))) → Fin (momBatchSize 1 1) → Euc 1 |
          3 < ‖medOfMeans 1 (fun k => batchMean (x k))‖} :
        Set (Fin (momNumBatches (Real.exp (-1))) → Fin (momBatchSize 1 1) → Euc 1)) =
      {x | 3 * 1 < ‖medOfMeans 1 (fun k => batchMean (x k)) - ∫ ω, signRV ω ∂fairCoin‖} := by
    ext x
    simp only [Set.mem_ofPred_eq, integral_signRV, sub_zero, mul_one]
  rw [hsetEq]
  exact hmain

/-- Failing case for `batch_mean_good` when `ε` is too small relative to `v / b`: for `d = 1`,
`Z = signRV` under `fairCoin`, `v = 1`, `b = 1`, `ε = 1 / 10`, and exact batch law
`ν = (fairCoin.map signRV)^{⊗ 1}`, all hypotheses of `batch_mean_good` other than
`5 v / ε^2 ≤ b` hold, yet the per-batch failure probability equals `1 > 1 / 4 + 1 / 8`. -/
theorem batch_mean_good_fails_small_eps :
    let ν : Measure (Fin 1 → Euc 1) := Measure.pi fun _ : Fin 1 => fairCoin.map signRV
    (∫ b, ‖signRV b‖ ^ 2 ∂fairCoin ≤ (1 : ℝ)) ∧
    (∀ A : Set (Fin 1 → Euc 1), MeasurableSet A →
      |ν.real A - (Measure.pi fun _ : Fin 1 => fairCoin.map signRV).real A| ≤ 1 / 8) ∧
    (1 / 4 + 1 / 8 : ℝ) <
      ν.real {x : Fin 1 → Euc 1 |
        (9 / 10 : ℝ) * (1 / 10) < ‖batchMean x - ∫ b, signRV b ∂fairCoin‖} := by
  dsimp only
  refine ⟨integral_signRV_norm_sq.le, fun A _ => by rw [sub_self, abs_zero]; norm_num, ?_⟩
  set ν : Measure (Fin 1 → Euc 1) := Measure.pi fun _ : Fin 1 => fairCoin.map signRV
  set S : Set (Euc 1) := {y | (9 / 10 : ℝ) * (1 / 10) < ‖y‖}
  have hS : MeasurableSet S := measurableSet_Ioi.preimage continuous_norm.measurable
  have hset :
      {x : Fin 1 → Euc 1 |
        (9 / 10 : ℝ) * (1 / 10) < ‖batchMean x - ∫ b, signRV b ∂fairCoin‖} =
      (fun x : Fin 1 → Euc 1 => x 0) ⁻¹' S := by
    ext x
    have hmean : batchMean x = x 0 := by
      simp [batchMean, Fin.sum_univ_one]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, integral_signRV, sub_zero, hmean]
  have hprob : ν.real ((fun x : Fin 1 → Euc 1 => x 0) ⁻¹' S) = 1 := by
    have hmap : ν.map (fun x : Fin 1 → Euc 1 => x 0) = fairCoin.map signRV :=
      (measurePreserving_eval (fun _ : Fin 1 => fairCoin.map signRV) (0 : Fin 1)).map_eq
    rw [← map_measureReal_apply (measurable_pi_apply (0 : Fin 1)) hS, hmap,
      map_measureReal_apply measurable_signRV hS]
    have huniv : signRV ⁻¹' S = Set.univ := by
      ext b
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, signRV_norm, Set.mem_univ, iff_true]
      norm_num
    rw [huniv, probReal_univ]
  rw [hset, hprob]
  norm_num

end U11M8
