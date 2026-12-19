import Mathlib
import U11N3_Main

/-!
# Concrete instances and counterexamples for `momfail_of_lemma215`

This module establishes:
1. `exactModel_momfail_pos` and `exactModel_momfail_zero`: a concrete one-slot real model
   (`S = 1`, `F = ℝ`) with zero-variance exact-mean estimates where all hypotheses of
   `momfail_of_lemma215` hold for every `p ∈ (0, 1)`, yielding `MoMFailAll` at every `p ∈ (0, 1)`
   and at `p = 0`.
2. `M0_mom_of_lemma215`: instantiation of `momfail_of_lemma215` on `U11Q.M0`, recovering
   `U11Q.M0.MoMFailAll 1 1 p U11Q.Θ0 U11Q.A0 I` for every `p ≥ 0`.
3. `biasedModel_fails_momfail`: a one-slot model whose estimates are biased by `2 * θ0 / 400`
   (violating `hmean` while `hvar`, `hbatch`, and `hindep` hold), for which `MoMFailAll` fails for
   every `p < 1`.
4. `singleDrawModel_bad_mass_above_p`: a one-slot model where all batches equal a single draw,
   giving failure probability equal to the bad-event mass `1 / 800`, strictly above `p = 1 / 1600`.
5. `constBatchModel_fails_without_hbatch`: a one-slot model with `33` independent batches where
   each batch repeats a single `±1` draw (`hvar`, `hmean`, and `hindep` all hold, while `hbatch`
   fails), for which `MoMFailAll` fails for every `p < 1`.
-/

noncomputable section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace U11N3

/-! ### Two-dimensional Euclidean helpers -/

/-- The vector `(a, b)` in `U11M8.Euc 2`. -/
def vec2 (a b : ℝ) : U11M8.Euc 2 :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then a else b)

lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl
lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

lemma vec2_norm_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, vec2_zero, vec2_one]

lemma vec2_neg (a b : ℝ) : -vec2 a b = vec2 (-a) (-b) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- First coordinate projection `U11M8.Euc 2 → ℝ`. -/
def toTh2 (y : U11M8.Euc 2) : ℝ := y 0

/-- Second coordinate projection `U11M8.Euc 2 → ℝ`. -/
def toA2 (y : U11M8.Euc 2) : ℝ := y 1

lemma toTh2_lip (y z : U11M8.Euc 2) : |toTh2 y - toTh2 z| ≤ ‖y - z‖ := by
  have h := PiLp.norm_apply_le (y - z) (0 : Fin 2)
  simpa only [toTh2, PiLp.sub_apply, Real.norm_eq_abs] using h

lemma toA2_lip (y z : U11M8.Euc 2) : ‖toA2 y - toA2 z‖ ≤ ‖y - z‖ := by
  have h := PiLp.norm_apply_le (y - z) (1 : Fin 2)
  simpa only [toA2, PiLp.sub_apply] using h

lemma fin1_eq_zero (x : Fin 1 → ℝ) (h : x 0 = 0) : x = 0 := by
  funext j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  exact h

lemma tn_fin1_zero : U11Q.tn (S := 1) (F := ℝ) (0 : Fin 1 → ℝ) = 0 := by
  apply le_antisymm
  · rw [U11Q.tn_le_iff]
    intro j
    simp
  · exact U11Q.tn_nonneg _

/-! ### Instance 1: `S = 1`, `F = ℝ`, exact-mean zero-variance model (`p = 0`) -/

/-- Concrete one-slot real model with fair-coin `W = Bool` and exact constant estimates `Θ' = 1`,
`A' = 0`. -/
def exactModel : U11Q.DecoderModel 1 ℝ where
  W := Bool
  T := Unit
  Err := Unit
  μ := fun _ => 1 / 2
  ν := fun _ => 1
  lam := fun _ _ _ => 1
  ev := fun _ => 0
  th := fun _ _ _ _ _ => 1
  A := fun _ _ _ _ _ => 0
  dec := fun _ _ => 0
  μ_nonneg := fun _ => by norm_num
  μ_sum := by rw [Fintype.sum_bool]; norm_num
  ν_nonneg := fun _ => zero_le_one
  ν_sum := by simp
  lam_nonneg := fun _ _ _ => zero_le_one
  lam_sum := by simp

/-- Constant segment invariants `Θ = 1`, `A = 0` for `exactModel`. -/
def exactΘ : ℕ → Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ _ => 1
def exactA : ℕ → Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ _ => 0

/-- `StageBatches` for `exactModel` with zero-variance random vector `Z = (1, 0)`. -/
def exactBatches (p : ℝ) (I : ℕ) (hp0 : 0 < p) (hp1 : p < 1) :
    StageBatches (d := 2) exactModel 1 2 (1 / 1200) p I where
  scale := 1
  scale_pos := one_pos
  toTh := toTh2
  toA := toA2
  toTh_lip := toTh2_lip
  toA_lip := toA2_lip
  refW := fun _ _ _ _ y => jointWeight exactModel () y
  refW_nonneg := fun _ _ _ _ y => jointWeight_nonneg exactModel () y
  refW_sum := fun _ _ _ _ => jointWeight_sum exactModel ()
  Z := fun _ _ _ _ _ => vec2 1 0
  batches := fun _ _ _ _ _ _ _ => vec2 1 0
  batchLaw := fun _ _ _ _ _ => Measure.dirac (fun _ => vec2 1 0)
  batchLaw_prob := fun _ _ _ _ _ => inferInstance
  th_eq := fun _ _ _ _ _ _ _ _ _ => by
    have hp'0 : 0 < p / ((1 : ℕ) : ℝ) := by simpa using hp0
    have hp'1 : p / ((1 : ℕ) : ℝ) < 1 := by simpa using hp1
    have hb : 0 < U11M8.momBatchSize 2 (1 / 1200) := momBatchSize_pos (by norm_num) (by norm_num)
    have hm : 0 < U11M8.momNumBatches (p / ((1 : ℕ) : ℝ)) := momNumBatches_pos hp'0 hp'1
    simp only [exactModel, batchMean_const hb, medOfMeans_const hm (by norm_num : (0 : ℝ) ≤ 1 / 1200),
      toTh2, vec2_zero, inv_one, one_mul]
  A_eq := fun _ _ _ _ _ _ _ _ _ => by
    have hp'0 : 0 < p / ((1 : ℕ) : ℝ) := by simpa using hp0
    have hp'1 : p / ((1 : ℕ) : ℝ) < 1 := by simpa using hp1
    have hb : 0 < U11M8.momBatchSize 2 (1 / 1200) := momBatchSize_pos (by norm_num) (by norm_num)
    have hm : 0 < U11M8.momNumBatches (p / ((1 : ℕ) : ℝ)) := momNumBatches_pos hp'0 hp'1
    simp only [exactModel, batchMean_const hb, medOfMeans_const hm (by norm_num : (0 : ℝ) ≤ 1 / 1200),
      toA2, vec2_one, inv_one, one_smul]

/-- All hypotheses of `momfail_of_lemma215` hold for `exactModel` at every `p ∈ (0, 1)`. -/
theorem exactModel_momfail_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (I : ℕ) :
    exactModel.MoMFailAll 1 1 p exactΘ exactA I := by
  let B := exactBatches p I hp0 hp1
  have hmeanZ : ∀ e i j x, B.meanZ e i j x = vec2 1 0 := by
    intro e i j x
    unfold StageBatches.meanZ
    simp only [B, exactBatches, ← Finset.sum_smul, jointWeight_sum exactModel (), one_smul]
  refine momfail_of_lemma215 B (by norm_num) (by norm_num) hp0 hp1
    (by dsimp only [B, exactBatches]; norm_num)
    ?_ ?_ ?_ ?_
  · intro e _ i _ j x _ _
    unfold StageBatches.secondMomentZ
    simp only [B, exactBatches, vec2_norm_sq]
    rw [← Finset.sum_mul, jointWeight_sum exactModel ()]
    norm_num
  · intro e _ i _ j x _ _
    rw [hmeanZ e i j x]
    simp [B, exactBatches, toTh2, toA2, vec2_zero, vec2_one, exactΘ, exactA]
  · intro e _ i _ j x _ _ k A _
    have hlaw : finLaw (B.refW e i j x) (B.Z e i j x) = Measure.dirac (vec2 1 0) :=
      finLaw_const (B.refW_nonneg e i j x) (B.refW_sum e i j x) (vec2 1 0)
    have hpi : (Measure.pi fun _ : Fin (U11M8.momBatchSize 2 (1 / 1200)) =>
        finLaw (B.refW e i j x) (B.Z e i j x)) = Measure.dirac (fun _ => vec2 1 0) := by
      simp_rw [hlaw]
      exact pi_dirac (fun _ => vec2 1 0)
    rw [hpi]
    change |(Measure.dirac (fun _ => vec2 1 0)).real A -
        (Measure.dirac (fun _ => vec2 1 0)).real A| ≤ 1 / 8
    rw [sub_self, abs_zero]
    norm_num
  · intro e _ i _ j x _ hreach
    have hfw_nn := fiberWeight_nonneg (jointWeight_nonneg exactModel e) (atState exactModel 1 e i x)
    have hfw_sum := fiberWeight_sum hreach
    have hlhs : finLaw (fiberWeight (jointWeight exactModel e) (atState exactModel 1 e i x))
        (B.batches e i j x) = Measure.dirac (fun _ _ => vec2 1 0) :=
      finLaw_const hfw_nn hfw_sum (fun _ _ => vec2 1 0)
    rw [hlhs]
    exact (pi_dirac (fun _ _ => vec2 1 0)).symm

/-- Taking `p → 0+` in `exactModel_momfail_pos` gives `MoMFailAll` with `p = 0`. -/
theorem exactModel_momfail_zero (I : ℕ) :
    exactModel.MoMFailAll 1 1 0 exactΘ exactA I :=
  MoMFailAll_zero_of_forall_pos fun p hp0 hp1 => exactModel_momfail_pos p hp0 hp1 I

/-! ### Instance 2: `U11Q.M0` via `momfail_of_lemma215` -/

/-- `StageBatches` for `U11Q.M0` with constant exact-mean random vector `Z = (1, 0)`. -/
def M0Batches (p : ℝ) (I : ℕ) (hp0 : 0 < p) (hp1 : p < 1) :
    StageBatches (d := 2) U11Q.M0 1 2 (1 / 1200) p I where
  scale := 1
  scale_pos := one_pos
  toTh := toTh2
  toA := toA2
  toTh_lip := toTh2_lip
  toA_lip := toA2_lip
  refW := fun _ _ _ _ y => jointWeight U11Q.M0 () y
  refW_nonneg := fun _ _ _ _ y => jointWeight_nonneg U11Q.M0 () y
  refW_sum := fun _ _ _ _ => jointWeight_sum U11Q.M0 ()
  Z := fun _ _ _ _ _ => vec2 1 0
  batches := fun _ _ _ _ _ _ _ => vec2 1 0
  batchLaw := fun _ _ _ _ _ => Measure.dirac (fun _ => vec2 1 0)
  batchLaw_prob := fun _ _ _ _ _ => inferInstance
  th_eq := fun _ _ _ _ _ _ _ _ _ => by
    have hp'0 : 0 < p / ((1 : ℕ) : ℝ) := by simpa using hp0
    have hp'1 : p / ((1 : ℕ) : ℝ) < 1 := by simpa using hp1
    have hb : 0 < U11M8.momBatchSize 2 (1 / 1200) := momBatchSize_pos (by norm_num) (by norm_num)
    have hm : 0 < U11M8.momNumBatches (p / ((1 : ℕ) : ℝ)) := momNumBatches_pos hp'0 hp'1
    simp only [U11Q.M0, batchMean_const hb, medOfMeans_const hm (by norm_num : (0 : ℝ) ≤ 1 / 1200),
      toTh2, vec2_zero, inv_one, one_mul]
  A_eq := fun _ _ _ _ _ _ _ _ _ => by
    have hp'0 : 0 < p / ((1 : ℕ) : ℝ) := by simpa using hp0
    have hp'1 : p / ((1 : ℕ) : ℝ) < 1 := by simpa using hp1
    have hb : 0 < U11M8.momBatchSize 2 (1 / 1200) := momBatchSize_pos (by norm_num) (by norm_num)
    have hm : 0 < U11M8.momNumBatches (p / ((1 : ℕ) : ℝ)) := momNumBatches_pos hp'0 hp'1
    simp only [U11Q.M0, batchMean_const hb, medOfMeans_const hm (by norm_num : (0 : ℝ) ≤ 1 / 1200),
      toA2, vec2_one, inv_one, one_smul]

lemma M0_reachable_eq_zero (e : U11Q.M0.Err) (i : ℕ) (x : Fin 1 → ℝ)
    (hreach : Reachable U11Q.M0 1 e i x) : x = 0 := by
  by_contra hne
  have hzero : U11Q.prob (jointWeight U11Q.M0 e) (atState U11Q.M0 1 e i x) = 0 := by
    unfold U11Q.prob
    refine Finset.sum_eq_zero fun y _ => ?_
    have hxi : U11Q.M0.xi 1 y.1 (e, y.2) i = 0 := U11Q.xi0 i
    have hnot : ¬ atState U11Q.M0 1 e i x y := by
      unfold atState
      rw [hxi]
      exact Ne.symm hne
    simp [U11Q.ind, hnot]
  unfold Reachable at hreach
  rw [hzero] at hreach
  exact lt_irrefl (0 : ℝ) hreach

/-- `U11Q.M0` satisfies all hypotheses of `momfail_of_lemma215` for every `p ∈ (0, 1)`. -/
theorem M0_mom_pos_of_lemma215 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (I : ℕ) :
    U11Q.M0.MoMFailAll 1 1 p U11Q.Θ0 U11Q.A0 I := by
  let B := M0Batches p I hp0 hp1
  have hmeanZ : ∀ e i j x, B.meanZ e i j x = vec2 1 0 := by
    intro e i j x
    unfold StageBatches.meanZ
    simp only [B, M0Batches, ← Finset.sum_smul, jointWeight_sum U11Q.M0 (), one_smul]
  refine momfail_of_lemma215 B (by norm_num) (by norm_num) hp0 hp1
    (by dsimp only [B, M0Batches]; norm_num)
    ?_ ?_ ?_ ?_
  · intro e _ i _ j x _ _
    unfold StageBatches.secondMomentZ
    simp only [B, M0Batches, vec2_norm_sq]
    rw [← Finset.sum_mul, jointWeight_sum U11Q.M0 ()]
    norm_num
  · intro e _ i _ j x _ hreach
    have hx0 : x = 0 := M0_reachable_eq_zero e i x hreach
    subst hx0
    rw [hmeanZ e i j 0]
    simp [B, M0Batches, toTh2, toA2, vec2_zero, vec2_one, U11Q.Θ0, U11Q.A0, U11Q.ubar, U11Q.M0]
  · intro e _ i _ j x _ _ k A _
    have hlaw : finLaw (B.refW e i j x) (B.Z e i j x) = Measure.dirac (vec2 1 0) :=
      finLaw_const (B.refW_nonneg e i j x) (B.refW_sum e i j x) (vec2 1 0)
    have hpi : (Measure.pi fun _ : Fin (U11M8.momBatchSize 2 (1 / 1200)) =>
        finLaw (B.refW e i j x) (B.Z e i j x)) = Measure.dirac (fun _ => vec2 1 0) := by
      simp_rw [hlaw]
      exact pi_dirac (fun _ => vec2 1 0)
    rw [hpi]
    change |(Measure.dirac (fun _ => vec2 1 0)).real A -
        (Measure.dirac (fun _ => vec2 1 0)).real A| ≤ 1 / 8
    rw [sub_self, abs_zero]
    norm_num
  · intro e _ i _ j x _ hreach
    have hfw_nn := fiberWeight_nonneg (jointWeight_nonneg U11Q.M0 e) (atState U11Q.M0 1 e i x)
    have hfw_sum := fiberWeight_sum hreach
    have hlhs : finLaw (fiberWeight (jointWeight U11Q.M0 e) (atState U11Q.M0 1 e i x))
        (B.batches e i j x) = Measure.dirac (fun _ _ => vec2 1 0) :=
      finLaw_const hfw_nn hfw_sum (fun _ _ => vec2 1 0)
    rw [hlhs]
    exact (pi_dirac (fun _ _ => vec2 1 0)).symm

/-- Recovery of `U11Q.M0_mom` for all `p ≥ 0` from `momfail_of_lemma215`. -/
theorem M0_mom_of_lemma215 (p : ℝ) (hp : 0 ≤ p) (I : ℕ) :
    U11Q.M0.MoMFailAll 1 1 p U11Q.Θ0 U11Q.A0 I :=
  MoMFailAll_mono hp (MoMFailAll_zero_of_forall_pos fun q hq0 hq1 => M0_mom_pos_of_lemma215 q hq0 hq1 I)

/-! ### Failing case 1: estimates biased by `2 * θ0 / 400` (`hmean` false) -/

/-- One-slot model whose `Θ'` estimate is biased by `2 * θ0 / 400 = 1 / 200` relative to `Θ = 1`.
-/
def biasedModel : U11Q.DecoderModel 1 ℝ where
  W := Unit
  T := Unit
  Err := Unit
  μ := fun _ => 1
  ν := fun _ => 1
  lam := fun _ _ _ => 1
  ev := fun _ => 0
  th := fun _ _ _ _ _ => 1 + 2 * (1 / 400)
  A := fun _ _ _ _ _ => 0
  dec := fun _ _ => 0
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  ν_nonneg := fun _ => zero_le_one
  ν_sum := by simp
  lam_nonneg := fun _ _ _ => zero_le_one
  lam_sum := by simp

/-- Counterexample for dropping `hmean`: with estimates biased by `2 * θ0 / 400` (`θ0 = 1`),
`biasedModel.MoMFailAll 1 1 p exactΘ exactA 1` fails for every `p < 1`. -/
theorem biasedModel_fails_momfail {p : ℝ} (hp : p < 1) :
    ¬ biasedModel.MoMFailAll 1 1 p exactΘ exactA 1 := by
  intro hM
  have he : U11Q.tn (biasedModel.ev ()) ≤ (1 : ℝ) := by
    change U11Q.tn (S := 1) (F := ℝ) (0 : Fin 1 → ℝ) ≤ 1
    rw [tn_fin1_zero]
    norm_num
  have hx : U11Q.tn (biasedModel.ev () - (0 : Fin 1 → ℝ)) ≤ U11Q.dd 1 0 := by
    have hsub : biasedModel.ev () - (0 : Fin 1 → ℝ) = 0 := by simp [biasedModel]
    rw [hsub, tn_fin1_zero]
    simp [U11Q.dd]
  have hbound := hM () he 0 Nat.zero_lt_one 0 hx
  have hxi : ∀ y : biasedModel.W × biasedModel.T,
      U11Q.xiO 1 (fun i j y => biasedModel.th i j y.1 () y.2)
        (fun i j y => biasedModel.A i j y.1 () y.2) y 0 = 0 := fun _ => rfl
  have hnotclose : ∀ y : biasedModel.W × biasedModel.T,
      ¬ U11Q.CloseO 1 1 exactΘ exactA (biasedModel.ev ())
        (fun i j y => biasedModel.th i j y.1 () y.2)
        (fun i j y => biasedModel.A i j y.1 () y.2) y 0 0 := by
    intro y hc
    have h1 := hc.1
    simp only [biasedModel, exactΘ] at h1
    norm_num at h1
  have hlhs :
      U11Q.prob (fun y : biasedModel.W × biasedModel.T => biasedModel.μ y.1 * biasedModel.lam y.1 () y.2)
        (fun y => U11Q.xiO 1 (fun i j y => biasedModel.th i j y.1 () y.2)
            (fun i j y => biasedModel.A i j y.1 () y.2) y 0 = 0 ∧
          ∃ j, ¬ U11Q.CloseO 1 1 exactΘ exactA (biasedModel.ev ())
            (fun i j y => biasedModel.th i j y.1 () y.2)
            (fun i j y => biasedModel.A i j y.1 () y.2) y 0 j) = 1 := by
    unfold U11Q.prob
    have hterm : ∀ y : biasedModel.W × biasedModel.T,
        biasedModel.μ y.1 * biasedModel.lam y.1 () y.2 *
          U11Q.ind (U11Q.xiO 1 (fun i j y => biasedModel.th i j y.1 () y.2)
              (fun i j y => biasedModel.A i j y.1 () y.2) y 0 = 0 ∧
            ∃ j, ¬ U11Q.CloseO 1 1 exactΘ exactA (biasedModel.ev ())
              (fun i j y => biasedModel.th i j y.1 () y.2)
              (fun i j y => biasedModel.A i j y.1 () y.2) y 0 j) =
          jointWeight biasedModel () y := by
      intro y
      have hcond : U11Q.xiO 1 (fun i j y => biasedModel.th i j y.1 () y.2)
          (fun i j y => biasedModel.A i j y.1 () y.2) y 0 = 0 ∧
          ∃ j, ¬ U11Q.CloseO 1 1 exactΘ exactA (biasedModel.ev ())
            (fun i j y => biasedModel.th i j y.1 () y.2)
            (fun i j y => biasedModel.A i j y.1 () y.2) y 0 j :=
        ⟨hxi y, ⟨0, hnotclose y⟩⟩
      unfold U11Q.ind jointWeight
      rw [if_pos hcond, mul_one]
    simp_rw [hterm]
    exact jointWeight_sum biasedModel ()
  have hrhs :
      U11Q.prob (fun y : biasedModel.W × biasedModel.T => biasedModel.μ y.1 * biasedModel.lam y.1 () y.2)
        (fun y => U11Q.xiO 1 (fun i j y => biasedModel.th i j y.1 () y.2)
            (fun i j y => biasedModel.A i j y.1 () y.2) y 0 = 0) = 1 := by
    unfold U11Q.prob
    have hterm : ∀ y : biasedModel.W × biasedModel.T,
        biasedModel.μ y.1 * biasedModel.lam y.1 () y.2 *
          U11Q.ind (U11Q.xiO 1 (fun i j y => biasedModel.th i j y.1 () y.2)
              (fun i j y => biasedModel.A i j y.1 () y.2) y 0 = 0) =
          jointWeight biasedModel () y := by
      intro y
      simp only [U11Q.ind, hxi y, ↓reduceIte, mul_one, jointWeight]
    simp_rw [hterm]
    exact jointWeight_sum biasedModel ()
  rw [hlhs, hrhs, mul_one] at hbound
  linarith

/-! ### Failing case 2a: all batches equal to one draw (failure probability equals bad-event mass) -/

/-- One-slot model where all batches repeat a single Bernoulli draw `Z` taking value `0` with
probability `799 / 800` and `1` with probability `1 / 800` (mean `1 / 800`, second moment
`1 / 800 ≤ 1`). -/
def singleDrawModel : U11Q.DecoderModel 1 ℝ where
  W := Bool
  T := Unit
  Err := Unit
  μ := fun b => if b then 799 / 800 else 1 / 800
  ν := fun _ => 1
  lam := fun _ _ _ => 1
  ev := fun _ => 0
  th := fun _ _ b _ _ => if b then 0 else 1
  A := fun _ _ _ _ _ => 0
  dec := fun _ _ => 0
  μ_nonneg := fun b => by cases b <;> norm_num
  μ_sum := by rw [Fintype.sum_bool]; norm_num
  ν_nonneg := fun _ => zero_le_one
  ν_sum := by simp
  lam_nonneg := fun _ _ _ => zero_le_one
  lam_sum := by simp

/-- True mean invariants `Θ = 1 / 800`, `A = 0` for `singleDrawModel`. -/
def singleDrawΘ : ℕ → Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ _ => 1 / 800
def singleDrawA : ℕ → Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ _ => 0

/-- Single-draw random vector `Z` in `Euc 2` with mean `(1 / 800, 0)` and second moment
`1 / 800 ≤ 1`. -/
def singleDrawZ (y : singleDrawModel.W × singleDrawModel.T) : U11M8.Euc 2 :=
  if (y.1 : Bool) = true then vec2 0 0 else vec2 1 0

/-- When all batches equal the single draw `singleDrawZ`, `hvar` and `hmean` hold, the bad event
has mass `1 / 800`, the stage failure probability equals `1 / 800`, and `MoMFailAll` fails for
`p = 1 / 1600 < 1 / 800`. -/
theorem singleDrawModel_bad_mass_above_p :
    (∑ y : singleDrawModel.W × singleDrawModel.T,
      jointWeight singleDrawModel () y * ‖singleDrawZ y‖ ^ 2 ≤ (1 : ℝ)) ∧
    (toTh2 (∑ y : singleDrawModel.W × singleDrawModel.T,
      jointWeight singleDrawModel () y • singleDrawZ y) = 1 / 800) ∧
    (U11Q.prob (jointWeight singleDrawModel ())
      (fun y => (1 / 400 : ℝ) < |toTh2 (singleDrawZ y) - 1 / 800|) = 1 / 800) ∧
    ¬ singleDrawModel.MoMFailAll 1 1 (1 / 1600) singleDrawΘ singleDrawA 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (∑ y : Bool × Unit,
      jointWeight singleDrawModel () y * ‖singleDrawZ y‖ ^ 2) ≤ (1 : ℝ)
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, Fintype.sum_bool, jointWeight, singleDrawModel, singleDrawZ,
      ↓reduceIte, Bool.false_eq_true, vec2_norm_sq]
    norm_num
  · have hsum :
        (∑ y : singleDrawModel.W × singleDrawModel.T,
          jointWeight singleDrawModel () y • singleDrawZ y) =
        (799 / 800 : ℝ) • vec2 0 0 + (1 / 800 : ℝ) • vec2 1 0 := by
      change (∑ y : Bool × Unit,
        jointWeight singleDrawModel () y • singleDrawZ y) = _
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_unique, Fintype.sum_bool, jointWeight, singleDrawModel, singleDrawZ,
        ↓reduceIte, Bool.false_eq_true, mul_one]
    rw [hsum]
    simp only [toTh2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero]
    norm_num
  · unfold U11Q.prob
    change (∑ y : Bool × Unit,
      jointWeight singleDrawModel () y *
        U11Q.ind ((1 / 400 : ℝ) < |toTh2 (singleDrawZ y) - 1 / 800|)) = 1 / 800
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, Fintype.sum_bool, jointWeight, singleDrawModel, singleDrawZ,
      ↓reduceIte, Bool.false_eq_true, toTh2, vec2_zero, mul_one]
    have hgood : ¬ ((1 / 400 : ℝ) < |(0 : ℝ) - 1 / 800|) := by norm_num
    have hbad : (1 / 400 : ℝ) < |(1 : ℝ) - 1 / 800| := by norm_num
    simp only [U11Q.ind, hgood, hbad, ↓reduceIte]
    norm_num
  · intro hM
    have he : U11Q.tn (singleDrawModel.ev ()) ≤ (1 : ℝ) := by
      change U11Q.tn (S := 1) (F := ℝ) (0 : Fin 1 → ℝ) ≤ 1
      rw [tn_fin1_zero]
      norm_num
    have hx : U11Q.tn (singleDrawModel.ev () - (0 : Fin 1 → ℝ)) ≤ U11Q.dd 1 0 := by
      have hsub : singleDrawModel.ev () - (0 : Fin 1 → ℝ) = 0 := by simp [singleDrawModel]
      rw [hsub, tn_fin1_zero]
      simp [U11Q.dd]
    have hbound := hM () he 0 Nat.zero_lt_one 0 hx
    have hclose_true :
        U11Q.CloseO 1 1 singleDrawΘ singleDrawA (singleDrawModel.ev ())
          (fun i j (y : singleDrawModel.W × singleDrawModel.T) => singleDrawModel.th i j y.1 () y.2)
          (fun i j (y : singleDrawModel.W × singleDrawModel.T) => singleDrawModel.A i j y.1 () y.2)
          ((true : singleDrawModel.W), (() : singleDrawModel.T)) 0 0 := by
      unfold U11Q.CloseO U11Q.Close
      simp only [singleDrawModel, singleDrawΘ, singleDrawA, ↓reduceIte, sub_self, norm_zero]
      norm_num
    have hclose_false :
        ¬ U11Q.CloseO 1 1 singleDrawΘ singleDrawA (singleDrawModel.ev ())
          (fun i j (y : singleDrawModel.W × singleDrawModel.T) => singleDrawModel.th i j y.1 () y.2)
          (fun i j (y : singleDrawModel.W × singleDrawModel.T) => singleDrawModel.A i j y.1 () y.2)
          ((false : singleDrawModel.W), (() : singleDrawModel.T)) 0 0 := by
      intro hc
      have h1 := hc.1
      simp only [singleDrawModel, singleDrawΘ, Bool.false_eq_true, ↓reduceIte] at h1
      norm_num at h1
    have hlhs :
        U11Q.prob (fun y : singleDrawModel.W × singleDrawModel.T =>
            singleDrawModel.μ y.1 * singleDrawModel.lam y.1 () y.2)
          (fun y => U11Q.xiO 1 (fun i j y => singleDrawModel.th i j y.1 () y.2)
              (fun i j y => singleDrawModel.A i j y.1 () y.2) y 0 = 0 ∧
            ∃ j, ¬ U11Q.CloseO 1 1 singleDrawΘ singleDrawA (singleDrawModel.ev ())
              (fun i j y => singleDrawModel.th i j y.1 () y.2)
              (fun i j y => singleDrawModel.A i j y.1 () y.2) y 0 j) = 1 / 800 := by
      unfold U11Q.prob
      have hnot_t : ¬ (U11Q.xiO 1 (fun i j (y : singleDrawModel.W × singleDrawModel.T) =>
              singleDrawModel.th i j y.1 () y.2)
            (fun i j (y : singleDrawModel.W × singleDrawModel.T) =>
              singleDrawModel.A i j y.1 () y.2)
            ((true : singleDrawModel.W), (() : singleDrawModel.T)) 0 = 0 ∧
          ∃ j, ¬ U11Q.CloseO 1 1 singleDrawΘ singleDrawA (singleDrawModel.ev ())
            (fun i j (y : singleDrawModel.W × singleDrawModel.T) =>
              singleDrawModel.th i j y.1 () y.2)
            (fun i j (y : singleDrawModel.W × singleDrawModel.T) =>
              singleDrawModel.A i j y.1 () y.2)
            ((true : singleDrawModel.W), (() : singleDrawModel.T)) 0 j) := by
        rintro ⟨-, j, hj⟩
        have hj0 : j = 0 := Subsingleton.elim j 0
        subst hj0
        exact hj hclose_true
      have hyes_f : U11Q.xiO 1 (fun i j (y : singleDrawModel.W × singleDrawModel.T) =>
              singleDrawModel.th i j y.1 () y.2)
            (fun i j (y : singleDrawModel.W × singleDrawModel.T) =>
              singleDrawModel.A i j y.1 () y.2)
            ((false : singleDrawModel.W), (() : singleDrawModel.T)) 0 = 0 ∧
          ∃ j, ¬ U11Q.CloseO 1 1 singleDrawΘ singleDrawA (singleDrawModel.ev ())
            (fun i j (y : singleDrawModel.W × singleDrawModel.T) =>
              singleDrawModel.th i j y.1 () y.2)
            (fun i j (y : singleDrawModel.W × singleDrawModel.T) =>
              singleDrawModel.A i j y.1 () y.2)
            ((false : singleDrawModel.W), (() : singleDrawModel.T)) 0 j :=
        ⟨rfl, ⟨0, hclose_false⟩⟩
      have hterm : ∀ y : singleDrawModel.W × singleDrawModel.T,
          singleDrawModel.μ y.1 * singleDrawModel.lam y.1 () y.2 *
            U11Q.ind (U11Q.xiO 1 (fun i j y => singleDrawModel.th i j y.1 () y.2)
                (fun i j y => singleDrawModel.A i j y.1 () y.2) y 0 = 0 ∧
              ∃ j, ¬ U11Q.CloseO 1 1 singleDrawΘ singleDrawA (singleDrawModel.ev ())
                (fun i j y => singleDrawModel.th i j y.1 () y.2)
                (fun i j y => singleDrawModel.A i j y.1 () y.2) y 0 j) =
            cond (y.1 : Bool) (0 : ℝ) (1 / 800) := by
        rintro ⟨b, u⟩
        have hu : u = (() : singleDrawModel.T) := rfl
        subst hu
        by_cases hb : (b : Bool) = true
        · have hbe : b = (true : singleDrawModel.W) := hb
          subst hbe
          unfold U11Q.ind
          rw [if_neg hnot_t]
          exact mul_zero _
        · have hbe : b = (false : singleDrawModel.W) := Bool.eq_false_iff.mpr hb
          subst hbe
          unfold U11Q.ind
          rw [if_pos hyes_f]
          change singleDrawModel.μ false * singleDrawModel.lam false () () * 1 = 1 / 800
          simp only [singleDrawModel, Bool.false_eq_true, ↓reduceIte, mul_one]
      simp_rw [hterm]
      change (∑ y : Bool × Unit, cond y.1 (0 : ℝ) (1 / 800)) = 1 / 800
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_unique, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, zero_add]
    have hrhs :
        U11Q.prob (fun y : singleDrawModel.W × singleDrawModel.T =>
            singleDrawModel.μ y.1 * singleDrawModel.lam y.1 () y.2)
          (fun y => U11Q.xiO 1 (fun i j y => singleDrawModel.th i j y.1 () y.2)
              (fun i j y => singleDrawModel.A i j y.1 () y.2) y 0 = 0) = 1 := by
      unfold U11Q.prob
      have hterm : ∀ y : singleDrawModel.W × singleDrawModel.T,
          singleDrawModel.μ y.1 * singleDrawModel.lam y.1 () y.2 *
            U11Q.ind (U11Q.xiO 1 (fun i j y => singleDrawModel.th i j y.1 () y.2)
                (fun i j y => singleDrawModel.A i j y.1 () y.2) y 0 = 0) =
            jointWeight singleDrawModel () y := by
        intro y
        have h0 : U11Q.xiO 1 (fun i j y => singleDrawModel.th i j y.1 () y.2)
            (fun i j y => singleDrawModel.A i j y.1 () y.2) y 0 = 0 := rfl
        simp only [U11Q.ind, h0, ↓reduceIte, mul_one, jointWeight]
      simp_rw [hterm]
      exact jointWeight_sum singleDrawModel ()
    rw [hlhs, hrhs] at hbound
    norm_num at hbound

/-! ### Failing case 2b: independent batches, each repeating one draw (only `hbatch` fails) -/

/-- Parameter `p33 = exp (-33 / 32)` giving an odd batch count `momNumBatches p33 = 33`. -/
def p33 : ℝ := Real.exp (-(33 : ℝ) / 32)

lemma p33_pos : 0 < p33 := Real.exp_pos _

lemma p33_lt_one : p33 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

lemma momNumBatches_p33 : U11M8.momNumBatches (p33 / ((1 : ℕ) : ℝ)) = 33 := by
  unfold U11M8.momNumBatches p33
  have h : 32 * Real.log (1 / (Real.exp (-(33 : ℝ) / 32) / ((1 : ℕ) : ℝ))) = ((33 : ℕ) : ℝ) := by
    rw [Nat.cast_one, div_one, one_div, ← Real.exp_neg, Real.log_exp]
    norm_num
  rw [h]
  exact Nat.ceil_natCast 33

/-- Symmetric `±1` vector in `Euc 2`. -/
def signVec2 (b : Bool) : U11M8.Euc 2 :=
  if b then vec2 1 0 else vec2 (-1) 0

lemma signVec2_norm_sq (b : Bool) : ‖signVec2 b‖ ^ 2 = 1 := by
  cases b <;> simp [signVec2, vec2_norm_sq]

lemma signVec2_not (b : Bool) : signVec2 (!b) = -signVec2 b := by
  cases b <;> simp [signVec2, vec2_neg]

/-- One-slot model with `33` independent batches where each batch repeats a single `±1` draw. -/
def constBatchModel : U11Q.DecoderModel 1 ℝ where
  W := Fin (U11M8.momNumBatches (p33 / ((1 : ℕ) : ℝ))) → Bool
  T := Unit
  Err := Unit
  μ := fun _ => (1 / 2 : ℝ) ^ (U11M8.momNumBatches (p33 / ((1 : ℕ) : ℝ)))
  ν := fun _ => 1
  lam := fun _ _ _ => 1
  ev := fun _ => 0
  th := fun _ _ w _ _ => toTh2 (U11M8.medOfMeans (1 / 1200) (fun k => signVec2 (w k)))
  A := fun _ _ w _ _ => toA2 (U11M8.medOfMeans (1 / 1200) (fun k => signVec2 (w k)))
  dec := fun _ _ => 0
  μ_nonneg := fun _ => by positivity
  μ_sum := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [← mul_pow]
    norm_num
  ν_nonneg := fun _ => zero_le_one
  ν_sum := by simp
  lam_nonneg := fun _ _ _ => zero_le_one
  lam_sum := by simp

/-- Zero mean invariants for `constBatchModel`. -/
def constBatchΘ : ℕ → Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ _ => 0
def constBatchA : ℕ → Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ _ => 0

/-- `StageBatches` for `constBatchModel`: batches are independent across `k`, each repeating a
single fair `±1` draw `signVec2 (y.1 k)`. -/
def constBatchBatches : StageBatches (d := 2) constBatchModel 1 1 (1 / 1200) p33 1 where
  scale := 1
  scale_pos := one_pos
  toTh := toTh2
  toA := toA2
  toTh_lip := toTh2_lip
  toA_lip := toA2_lip
  refW := fun _ _ _ _ y => jointWeight constBatchModel () y
  refW_nonneg := fun _ _ _ _ y => jointWeight_nonneg constBatchModel () y
  refW_sum := fun _ _ _ _ => jointWeight_sum constBatchModel ()
  Z := fun _ _ _ _ y => signVec2 (y.1 ⟨0, by rw [momNumBatches_p33]; omega⟩)
  batches := fun _ _ _ _ y k _ => signVec2 (y.1 k)
  batchLaw := fun _ _ _ _ _ =>
    finLaw (fun _ : Bool => (1 / 2 : ℝ)) (fun b _ => signVec2 b)
  batchLaw_prob := fun _ _ _ _ _ =>
    finLaw_isProbabilityMeasure (fun _ => by norm_num) (by rw [Fintype.sum_bool]; norm_num) _
  th_eq := fun _ _ _ _ _ _ _ _ _ => by
    have hb : 0 < U11M8.momBatchSize 1 (1 / 1200) := momBatchSize_pos (by norm_num) (by norm_num)
    simp only [constBatchModel, batchMean_const hb, inv_one, one_mul]
  A_eq := fun _ _ _ _ _ _ _ _ _ => by
    have hb : 0 < U11M8.momBatchSize 1 (1 / 1200) := momBatchSize_pos (by norm_num) (by norm_num)
    simp only [constBatchModel, batchMean_const hb, inv_one, one_smul]

/-- For an odd number of `±1` batch means, `medOfMeans (1 / 1200)` always picks a `±1` vector,
hence has `|toTh2 ...| = 1`. -/
lemma medOfMeans_signVec2_odd_aux {m : ℕ} (hm : m % 2 = 1) (w : Fin m → Bool) :
    |toTh2 (U11M8.medOfMeans (1 / 1200) (fun k => signVec2 (w k)))| = 1 := by
  let a : Fin m → U11M8.Euc 2 := fun k => signVec2 (w k)
  change |toTh2 (U11M8.medOfMeans (1 / 1200) a)| = 1
  set ST : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => w k = true)
  set SF : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => w k = false)
  have hpart : ST.card + SF.card = m := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun k : Fin m => w k = true)
    have hSF : Finset.univ.filter (fun k : Fin m => ¬ w k = true) = SF := by
      ext k
      simp [SF]
    rw [hSF, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hball : ∀ k : Fin m,
      Finset.univ.filter (fun j : Fin m => ‖a k - a j‖ ≤ 2 * (1 / 1200)) =
        if w k = true then ST else SF := by
    intro k
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hkj : w k = w j
    · have ha : a k = a j := by simp [a, hkj]
      have hle : ‖a k - a j‖ ≤ 2 * (1 / 1200 : ℝ) := by rw [ha, sub_self, norm_zero]; norm_num
      cases hk : w k
      · simp only [Bool.false_eq_true, ↓reduceIte, SF, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact iff_of_true hle (hkj.symm.trans hk)
      · simp only [↓reduceIte, ST, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_of_true hle (hkj.symm.trans hk)
    · have hge : (2 : ℝ) ≤ ‖a k - a j‖ := by
        have hlip := toTh2_lip (a k) (a j)
        have hdiff : |toTh2 (a k) - toTh2 (a j)| = 2 := by
          cases hk : w k <;> cases hj : w j
          · exact absurd (hk.trans hj.symm) hkj
          · simp only [a, hk, hj, signVec2, toTh2, vec2_zero, ↓reduceIte, Bool.false_eq_true]; norm_num
          · simp only [a, hk, hj, signVec2, toTh2, vec2_zero, ↓reduceIte, Bool.false_eq_true]; norm_num
          · exact absurd (hk.trans hj.symm) hkj
        linarith
      have hnotle : ¬ ‖a k - a j‖ ≤ 2 * (1 / 1200 : ℝ) := by linarith
      cases hk : w k
      · have hj : w j = true := by cases h : w j <;> simp_all
        simp only [Bool.false_eq_true, ↓reduceIte, SF, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact iff_of_false hnotle (by simp [hj])
      · have hj : w j = false := by cases h : w j <;> simp_all
        simp only [↓reduceIte, ST, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_of_false hnotle (by simp [hj])
  have hex : ∃ k : Fin m, U11M8.isMoMCandidate (1 / 1200) a k := by
    by_cases hT : m < 2 * ST.card
    · have hpos : 0 < ST.card := by omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      have hwk : w k = true := (Finset.mem_filter.mp hk).2
      refine ⟨k, ?_⟩
      unfold U11M8.isMoMCandidate
      simp only [hball k, hwk, ↓reduceIte]
      exact hT
    · have hF : m < 2 * SF.card := by omega
      have hpos : 0 < SF.card := by omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      have hwk : w k = false := (Finset.mem_filter.mp hk).2
      refine ⟨k, ?_⟩
      unfold U11M8.isMoMCandidate
      simp only [hball k, hwk, Bool.false_eq_true, ↓reduceIte]
      exact hF
  rw [U11M8.medOfMeans, dite_eq_left hex]
  set k₀ := Fin.find (U11M8.isMoMCandidate (1 / 1200) a) hex
  cases hwk₀ : w k₀
  · simp only [a, hwk₀, signVec2, Bool.false_eq_true, ↓reduceIte, toTh2, vec2_zero]
    norm_num
  · simp only [a, hwk₀, signVec2, ↓reduceIte, toTh2, vec2_zero]
    norm_num

lemma medOfMeans_signVec2_odd (w : Fin (U11M8.momNumBatches (p33 / ((1 : ℕ) : ℝ))) → Bool) :
    |toTh2 (U11M8.medOfMeans (1 / 1200) (fun k => signVec2 (w k)))| = 1 :=
  medOfMeans_signVec2_odd_aux (by rw [momNumBatches_p33]) w

/-- Counterexample showing `hbatch` cannot be dropped even when batches are independent: for
`constBatchModel` with `33` independent constant-within-batch draws, `hvar`, `hmean`, and `hindep`
all hold, `hbatch` fails (with TV discrepancy at least `1 / 4 > 1 / 8`), and `MoMFailAll` fails
for every `p < 1` (in particular at `p = p33`). -/
theorem constBatchModel_fails_without_hbatch :
    (constBatchBatches.secondMomentZ () 0 0 0 ≤ (1 : ℝ)) ∧
    (toTh2 (constBatchBatches.meanZ () 0 0 0) = 0 ∧
      toA2 (constBatchBatches.meanZ () 0 0 0) = 0) ∧
    (finLaw (fiberWeight (jointWeight constBatchModel ()) (atState constBatchModel 1 () 0 0))
        (constBatchBatches.batches () 0 0 0) =
      Measure.pi (constBatchBatches.batchLaw () 0 0 0)) ∧
    (∃ A : Set (Fin (U11M8.momBatchSize 1 (1 / 1200)) → U11M8.Euc 2), MeasurableSet A ∧
      1 / 8 < |(constBatchBatches.batchLaw () 0 0 0 ⟨0, by rw [momNumBatches_p33]; omega⟩).real A -
        (Measure.pi fun _ : Fin (U11M8.momBatchSize 1 (1 / 1200)) =>
          finLaw (constBatchBatches.refW () 0 0 0) (constBatchBatches.Z () 0 0 0)).real A|) ∧
    (∀ p < 1, ¬ constBatchModel.MoMFailAll 1 1 p constBatchΘ constBatchA 1) := by
  set m : ℕ := U11M8.momNumBatches (p33 / ((1 : ℕ) : ℝ))
  have hm33 : m = 33 := momNumBatches_p33
  set k0 : Fin m := ⟨0, by omega⟩
  have hmarginal_prob : ∀ P : Bool → Prop,
      U11Q.prob (jointWeight constBatchModel ()) (fun y => P (y.1 k0)) =
        U11Q.prob (fun _ : Bool => (1 / 2 : ℝ)) P := by
    intro P
    unfold U11Q.prob jointWeight
    change (∑ y : (Fin m → Bool) × Unit,
      constBatchModel.μ y.1 * constBatchModel.lam y.1 () y.2 * U11Q.ind (P (y.1 k0))) =
      ∑ b : Bool, (1 / 2 : ℝ) * U11Q.ind (P b)
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, constBatchModel, mul_one]
    change (∑ w : Fin m → Bool, (1 / 2 : ℝ) ^ m * U11Q.ind (P (w k0))) =
      ∑ b : Bool, (1 / 2 : ℝ) * U11Q.ind (P b)
    have hprod_eq : ∀ w : Fin m → Bool,
        (1 / 2 : ℝ) ^ m * U11Q.ind (P (w k0)) =
          ∏ k : Fin m, ((1 / 2 : ℝ) * if k = k0 then U11Q.ind (P (w k)) else 1) := by
      intro w
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Finset.prod_eq_single k0]
      · simp
      · intro k _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ k0) h
    rw [Finset.sum_congr rfl fun w _ => hprod_eq w]
    have hpi := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool))
      (fun k b => (1 / 2 : ℝ) * if k = k0 then U11Q.ind (P b) else 1)
    rw [Fintype.piFinset_univ] at hpi
    rw [← hpi, Finset.prod_eq_single k0]
    · simp
    · intro k _ hne
      simp only [hne, ↓reduceIte, mul_one, Fintype.sum_bool]
      norm_num
    · intro h
      exact absurd (Finset.mem_univ k0) h
  have hmarginal_Z :
      finLaw (constBatchBatches.refW () 0 0 0) (constBatchBatches.Z () 0 0 0) =
        finLaw (fun _ : Bool => (1 / 2 : ℝ)) signVec2 := by
    ext S hS
    rw [finLaw_apply (constBatchBatches.refW_nonneg () 0 0 0) _ hS,
      finLaw_apply (fun _ => by norm_num) signVec2 hS]
    congr 1
    exact hmarginal_prob (fun b => signVec2 b ∈ S)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold StageBatches.secondMomentZ
    simp only [constBatchBatches, signVec2_norm_sq, mul_one]
    rw [jointWeight_sum constBatchModel ()]
  · have hmean0 : constBatchBatches.meanZ () 0 0 0 = 0 := by
      unfold StageBatches.meanZ
      simp only [constBatchBatches, jointWeight]
      change (∑ y : (Fin m → Bool) × Unit,
        (constBatchModel.μ y.1 * constBatchModel.lam y.1 () y.2) • signVec2 (y.1 k0)) = 0
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_unique, constBatchModel, mul_one]
      change (∑ w : Fin m → Bool, ((1 / 2 : ℝ) ^ m) • signVec2 (w k0)) = 0
      let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
        { toFun := fun w k => if k = k0 then !(w k) else w k
          invFun := fun w k => if k = k0 then !(w k) else w k
          left_inv := fun w => by funext k; dsimp only; split_ifs <;> simp
          right_inv := fun w => by funext k; dsimp only; split_ifs <;> simp }
      set S : U11M8.Euc 2 := ∑ w : Fin m → Bool, ((1 / 2 : ℝ) ^ m) • signVec2 (w k0)
      have hneg : S = -S := by
        calc S = ∑ w : Fin m → Bool, ((1 / 2 : ℝ) ^ m) • signVec2 (flip w k0) :=
              (Equiv.sum_comp flip (fun w : Fin m → Bool =>
                ((1 / 2 : ℝ) ^ m) • signVec2 (w k0))).symm
          _ = ∑ w : Fin m → Bool, -(((1 / 2 : ℝ) ^ m) • signVec2 (w k0)) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              have hf : flip w k0 = !(w k0) := by simp [flip]
              rw [hf, signVec2_not, smul_neg]
          _ = -S := by rw [Finset.sum_neg_distrib]
      have hadd : (2 : ℝ) • S = 0 := by
        rw [two_smul ℝ]
        nth_rw 2 [hneg]
        exact add_neg_cancel S
      exact (smul_eq_zero.mp hadd).resolve_left (by norm_num)
    rw [hmean0]
    exact ⟨rfl, rfl⟩
  · have hat_all : ∀ y : constBatchModel.W × constBatchModel.T,
        atState constBatchModel 1 () 0 0 y := fun _ => rfl
    have hprob1 : U11Q.prob (jointWeight constBatchModel ()) (atState constBatchModel 1 () 0 0) = 1 := by
      unfold U11Q.prob
      simp only [hat_all, U11Q.ind, ↓reduceIte, mul_one]
      exact jointWeight_sum constBatchModel ()
    have hfw_eq : fiberWeight (jointWeight constBatchModel ()) (atState constBatchModel 1 () 0 0) =
        jointWeight constBatchModel () := by
      funext y
      unfold fiberWeight
      simp only [hat_all y, ↓reduceIte, hprob1, div_one]
    rw [hfw_eq]
    let e : (constBatchModel.W × constBatchModel.T) ≃ (Fin m → Bool) := Equiv.prodPUnit _
    refine finLaw_pi_of_prod e (jointWeight constBatchModel ())
      (fun _ _ => (1 / 2 : ℝ)) (fun _ _ => by norm_num)
      (fun _ => by rw [Fintype.sum_bool]; norm_num) ?_
      (constBatchBatches.batches () 0 0 0)
      (fun _ b _ => signVec2 b) (fun _ _ => rfl)
    intro y
    unfold jointWeight
    simp [constBatchModel, m, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · set b : ℕ := U11M8.momBatchSize 1 (1 / 1200)
    have hb2 : 2 ≤ b := by
      have h : (2 : ℝ) ≤ 5 * (1 : ℝ) / (1 / 1200 : ℝ) ^ 2 := by norm_num
      have hceil : 5 * (1 : ℝ) / (1 / 1200 : ℝ) ^ 2 ≤ (b : ℝ) := Nat.le_ceil _
      exact_mod_cast h.trans hceil
    set i0 : Fin b := ⟨0, by omega⟩
    set i1 : Fin b := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      norm_num [i0, i1] at this
    set E1 : Set (U11M8.Euc 2) := {v | v 0 = 1}
    have hE1 : MeasurableSet E1 :=
      (measurableSet_singleton (1 : ℝ)).preimage
        (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)).measurable
    set s : Fin b → Set (U11M8.Euc 2) := fun l => if l = i0 ∨ l = i1 then E1 else Set.univ
    have hs : ∀ l : Fin b, MeasurableSet (s l) := by
      intro l
      dsimp only [s]
      split_ifs
      · exact hE1
      · exact MeasurableSet.univ
    set A : Set (Fin b → U11M8.Euc 2) := Set.univ.pi s
    have hA : MeasurableSet A := MeasurableSet.univ_pi hs
    refine ⟨A, hA, ?_⟩
    have hbatch_real : ∀ k,
        (constBatchBatches.batchLaw () 0 0 0 k).real A = 1 / 2 := by
      intro k
      dsimp only [constBatchBatches]
      rw [finLaw_real_apply (fun _ => by norm_num) _ hA]
      unfold U11Q.prob
      rw [Fintype.sum_bool]
      have ht : (fun _ : Fin (U11M8.momBatchSize 1 (1 / 1200)) => signVec2 true) ∈ A := by
        intro l _
        dsimp only [s]
        split_ifs
        · rfl
        · trivial
      have hf : (fun _ : Fin (U11M8.momBatchSize 1 (1 / 1200)) => signVec2 false) ∉ A := by
        intro hmem
        have h0 : signVec2 false ∈ E1 := by
          have := hmem i0 (Set.mem_univ i0)
          simpa [s] using this
        have hval : (-1 : ℝ) = 1 := h0
        norm_num at hval
      have h1 : (1 / 2 : ℝ) *
          U11Q.ind ((fun _ : Fin (U11M8.momBatchSize 1 (1 / 1200)) => signVec2 true) ∈ A) = 1 / 2 := by
        simp only [U11Q.ind, ht, ↓reduceIte, mul_one]
      have h2 : (1 / 2 : ℝ) *
          U11Q.ind ((fun _ : Fin (U11M8.momBatchSize 1 (1 / 1200)) => signVec2 false) ∈ A) = 0 := by
        simp only [U11Q.ind, hf, ↓reduceIte, mul_zero]
      exact (congrArg₂ (· + ·) h1 h2).trans (by norm_num)
    have hZ_E1 :
        finLaw (fun _ : Bool => (1 / 2 : ℝ)) signVec2 E1 = ENNReal.ofReal (1 / 2) := by
      rw [finLaw_apply (fun _ => by norm_num) signVec2 hE1]
      congr 1
      unfold U11Q.prob
      rw [Fintype.sum_bool]
      have ht : signVec2 true ∈ E1 := rfl
      have hf : signVec2 false ∉ E1 := by
        intro h0
        have hval : (-1 : ℝ) = 1 := h0
        norm_num at hval
      simp only [U11Q.ind, ht, hf, ↓reduceIte]
      norm_num
    have : IsProbabilityMeasure (finLaw (fun _ : Bool => (1 / 2 : ℝ)) signVec2) :=
      finLaw_isProbabilityMeasure (fun _ => by norm_num) (by rw [Fintype.sum_bool]; norm_num) _
    have hiid_real :
        (Measure.pi fun _ : Fin b =>
          finLaw (constBatchBatches.refW () 0 0 0) (constBatchBatches.Z () 0 0 0)).real A = 1 / 4 := by
      simp_rw [hmarginal_Z]
      dsimp only [A]
      rw [Measure.real, Measure.pi_pi]
      have hprod :
          (∏ l : Fin b, finLaw (fun _ : Bool => (1 / 2 : ℝ)) signVec2 (s l)) =
            ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
        have hsplit : (Finset.univ : Finset (Fin b)) = insert i0 (insert i1 (Finset.univ.erase i0 |>.erase i1)) := by
          ext l
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
          by_cases h0 : l = i0 <;> by_cases h1 : l = i1 <;> simp [h0, h1]
        have hnot1 : i0 ∉ insert i1 ((Finset.univ.erase i0).erase i1) := by
          simp [hi01]
        have hnot2 : i1 ∉ (Finset.univ.erase i0).erase i1 := by
          simp
        rw [hsplit, Finset.prod_insert hnot1, Finset.prod_insert hnot2]
        have hrest :
            ∏ l ∈ (Finset.univ.erase i0).erase i1,
              finLaw (fun _ : Bool => (1 / 2 : ℝ)) signVec2 (s l) = 1 := by
          refine Finset.prod_eq_one fun l hl => ?_
          have hne1 : l ≠ i1 := (Finset.mem_erase.mp hl).1
          have hne0 : l ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          have hsl : s l = Set.univ := by simp [s, hne0, hne1]
          rw [hsl, measure_univ]
        rw [hrest, mul_one]
        have hs0 : s i0 = E1 := by simp [s]
        have hs1 : s i1 = E1 := by simp [s]
        rw [hs0, hs1, hZ_E1]
      rw [hprod, ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [hbatch_real, hiid_real]
    norm_num
  · intro p hp hM
    have he : U11Q.tn (constBatchModel.ev ()) ≤ (1 : ℝ) := by
      change U11Q.tn (S := 1) (F := ℝ) (0 : Fin 1 → ℝ) ≤ 1
      rw [tn_fin1_zero]
      norm_num
    have hx : U11Q.tn (constBatchModel.ev () - (0 : Fin 1 → ℝ)) ≤ U11Q.dd 1 0 := by
      have hsub : constBatchModel.ev () - (0 : Fin 1 → ℝ) = 0 := by simp [constBatchModel]
      rw [hsub, tn_fin1_zero]
      simp [U11Q.dd]
    have hbound := hM () he 0 Nat.zero_lt_one 0 hx
    have hnotclose : ∀ y : constBatchModel.W × constBatchModel.T,
        ¬ U11Q.CloseO 1 1 constBatchΘ constBatchA (constBatchModel.ev ())
          (fun i j y => constBatchModel.th i j y.1 () y.2)
          (fun i j y => constBatchModel.A i j y.1 () y.2) y 0 0 := by
      intro y hc
      have h1 := hc.1
      simp only [constBatchModel, constBatchΘ, sub_zero] at h1
      rw [medOfMeans_signVec2_odd y.1] at h1
      norm_num at h1
    have hlhs :
        U11Q.prob (fun y : constBatchModel.W × constBatchModel.T =>
            constBatchModel.μ y.1 * constBatchModel.lam y.1 () y.2)
          (fun y => U11Q.xiO 1 (fun i j y => constBatchModel.th i j y.1 () y.2)
              (fun i j y => constBatchModel.A i j y.1 () y.2) y 0 = 0 ∧
            ∃ j, ¬ U11Q.CloseO 1 1 constBatchΘ constBatchA (constBatchModel.ev ())
              (fun i j y => constBatchModel.th i j y.1 () y.2)
              (fun i j y => constBatchModel.A i j y.1 () y.2) y 0 j) = 1 := by
      unfold U11Q.prob
      have hterm : ∀ y : constBatchModel.W × constBatchModel.T,
          constBatchModel.μ y.1 * constBatchModel.lam y.1 () y.2 *
            U11Q.ind (U11Q.xiO 1 (fun i j y => constBatchModel.th i j y.1 () y.2)
                (fun i j y => constBatchModel.A i j y.1 () y.2) y 0 = 0 ∧
              ∃ j, ¬ U11Q.CloseO 1 1 constBatchΘ constBatchA (constBatchModel.ev ())
                (fun i j y => constBatchModel.th i j y.1 () y.2)
                (fun i j y => constBatchModel.A i j y.1 () y.2) y 0 j) =
            jointWeight constBatchModel () y := by
        intro y
        have hcond : U11Q.xiO 1 (fun i j y => constBatchModel.th i j y.1 () y.2)
            (fun i j y => constBatchModel.A i j y.1 () y.2) y 0 = 0 ∧
          ∃ j, ¬ U11Q.CloseO 1 1 constBatchΘ constBatchA (constBatchModel.ev ())
            (fun i j y => constBatchModel.th i j y.1 () y.2)
            (fun i j y => constBatchModel.A i j y.1 () y.2) y 0 j :=
          ⟨rfl, ⟨0, hnotclose y⟩⟩
        simp [U11Q.ind, hcond, jointWeight]
      simp_rw [hterm]
      exact jointWeight_sum constBatchModel ()
    have hrhs :
        U11Q.prob (fun y : constBatchModel.W × constBatchModel.T =>
            constBatchModel.μ y.1 * constBatchModel.lam y.1 () y.2)
          (fun y => U11Q.xiO 1 (fun i j y => constBatchModel.th i j y.1 () y.2)
              (fun i j y => constBatchModel.A i j y.1 () y.2) y 0 = 0) = 1 := by
      unfold U11Q.prob
      have hterm : ∀ y : constBatchModel.W × constBatchModel.T,
          constBatchModel.μ y.1 * constBatchModel.lam y.1 () y.2 *
            U11Q.ind (U11Q.xiO 1 (fun i j y => constBatchModel.th i j y.1 () y.2)
                (fun i j y => constBatchModel.A i j y.1 () y.2) y 0 = 0) =
            jointWeight constBatchModel () y := by
        intro y
        have h0 : U11Q.xiO 1 (fun i j y => constBatchModel.th i j y.1 () y.2)
            (fun i j y => constBatchModel.A i j y.1 () y.2) y 0 = 0 := rfl
        simp [U11Q.ind, h0, jointWeight]
      simp_rw [hterm]
      exact jointWeight_sum constBatchModel ()
    rw [hlhs, hrhs, mul_one] at hbound
    linarith

end U11N3
