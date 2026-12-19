import Mathlib
import U11M8_Main
import U11M3_SD
import U11Q_Det
import U11Q_Main
import U11N3_Iface
import U11N3_FinProb

/-!
# Median of means for the decoder stages (`MoMFailAll` from Lemma 21.5)

This module proves `momfail_of_lemma215`, deriving the finite-space stagewise bound
`M.MoMFailAll θ0 d0 p Θs As I` (and `I_MoMFail M θ0 d0 p Θs As I`) from `U11M8.lemma215`.

The conditional-on-`ξ_i = x` batch independence is formulated as an equality between the conditional
fibre pushforward law `finLaw (fiberWeight (jointWeight M e) (atState M d0 e i x)) (B.batches e i j x)`
and the product measure `Measure.pi (B.batchLaw e i j x)`. This formulation requires no
`MeasurableSpace` instance on the finite types `M.W` and `M.T`, is directly verifiable on finite
models via `U11Q.fiber_prob`, and is also derived automatically by `hindep_of_stageSplit` and
`momfail_of_stageSplit` from a product decomposition of `M.W` and `M.T` into earlier stages and
independent stage batches.
-/

noncomputable section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace U11N3

section JointAndFibre

variable {S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint weight `μ(a) * lam(a, e, τ)` on `M.W × M.T` for a fixed error `e`. -/
def jointWeight (M : U11Q.DecoderModel S F) (e : M.Err) (y : M.W × M.T) : ℝ :=
  M.μ y.1 * M.lam y.1 e y.2

lemma jointWeight_nonneg (M : U11Q.DecoderModel S F) (e : M.Err) (y : M.W × M.T) :
    0 ≤ jointWeight M e y :=
  mul_nonneg (M.μ_nonneg _) (M.lam_nonneg _ _ _)

lemma jointWeight_sum (M : U11Q.DecoderModel S F) (e : M.Err) :
    ∑ y : M.W × M.T, jointWeight M e y = 1 := by
  unfold jointWeight
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, M.lam_sum, mul_one]
  exact M.μ_sum

/-- Event on `M.W × M.T` that stage `i` starts at state `x` for error `e`. -/
def atState [NeZero S] (M : U11Q.DecoderModel S F) (d0 : ℝ) (e : M.Err) (i : ℕ)
    (x : Fin S → F) (y : M.W × M.T) : Prop :=
  M.xi d0 y.1 (e, y.2) i = x

/-- State `x` is reachable with positive probability at stage `i` for error `e`. -/
def Reachable [NeZero S] (M : U11Q.DecoderModel S F) (d0 : ℝ) (e : M.Err) (i : ℕ)
    (x : Fin S → F) : Prop :=
  0 < U11Q.prob (jointWeight M e) (atState M d0 e i x)

end JointAndFibre

/-- Data presented by each stage and slot of a finite decoder model `M` to the median-of-means
estimator [1, Definition 21.4, Lemma 21.5]. For each error `e`, stage `i`, slot `j`, and
conditioning state `x`:
- `Z e i j x : M.W × M.T → U11M8.Euc d` is the reference single-copy random vector under the
  finite probability weights `refW e i j x`;
- `batches e i j x` extracts the `momNumBatches (p / S)` batches of `momBatchSize v ε` vectors in
  `U11M8.Euc d` from a run `(a, τ) : M.W × M.T`;
- `batchLaw e i j x k` is the probability measure of batch `k`;
- `toTh` and `toA` are `1`-Lipschitz readouts converting the median-of-means vector in `Euc d`
  (divided by `scale > 0`) to `M.th` and `M.A` on the fibre `ξ_i = x`. -/
structure StageBatches {S d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    (M : U11Q.DecoderModel S F) (d0 v ε p : ℝ) (I : ℕ) where
  /-- Positive scalar factor relating `E Z` to the segment invariants `(Θs, As)`. -/
  scale : ℝ
  scale_pos : 0 < scale
  /-- Readout of the scalar estimate `Θ'` from `U11M8.Euc d`. -/
  toTh : U11M8.Euc d → ℝ
  /-- Readout of the slot-vector estimate `A'` from `U11M8.Euc d`. -/
  toA : U11M8.Euc d → F
  toTh_lip : ∀ y z : U11M8.Euc d, |toTh y - toTh z| ≤ ‖y - z‖
  toA_lip : ∀ y z : U11M8.Euc d, ‖toA y - toA z‖ ≤ ‖y - z‖
  /-- Reference finite probability weights on `M.W × M.T` for the ideal single-copy law of `Z`. -/
  refW : M.Err → ℕ → Fin S → (Fin S → F) → (M.W × M.T) → ℝ
  refW_nonneg : ∀ e i j x y, 0 ≤ refW e i j x y
  refW_sum : ∀ e i j x, ∑ y, refW e i j x y = 1
  /-- Reference single-copy random vector per `(e, i, j, x)`. -/
  Z : M.Err → ℕ → Fin S → (Fin S → F) → (M.W × M.T) → U11M8.Euc d
  /-- The `momNumBatches (p / S)` batches of `momBatchSize v ε` vectors per `(e, i, j, x)`. -/
  batches : M.Err → ℕ → Fin S → (Fin S → F) → (M.W × M.T) →
    Fin (U11M8.momNumBatches (p / (S : ℝ))) → Fin (U11M8.momBatchSize v ε) → U11M8.Euc d
  /-- Per-batch probability laws on `Fin (momBatchSize v ε) → Euc d`. -/
  batchLaw : M.Err → ℕ → Fin S → (Fin S → F) →
    Fin (U11M8.momNumBatches (p / (S : ℝ))) →
    Measure (Fin (U11M8.momBatchSize v ε) → U11M8.Euc d)
  batchLaw_prob : ∀ e i j x k, IsProbabilityMeasure (batchLaw e i j x k)
  /-- On the fibre `ξ_i = x`, `M.th i j` is the rescaled `toTh` readout of `medOfMeans`. -/
  th_eq : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x,
    U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
    ∀ y : M.W × M.T, atState M d0 e i x y →
      M.th i j y.1 e y.2 =
        scale⁻¹ * toTh (U11M8.medOfMeans ε (fun k => U11M8.batchMean (batches e i j x y k)))
  /-- On the fibre `ξ_i = x`, `M.A i j` is the rescaled `toA` readout of `medOfMeans`. -/
  A_eq : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x,
    U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
    ∀ y : M.W × M.T, atState M d0 e i x y →
      M.A i j y.1 e y.2 =
        scale⁻¹ • toA (U11M8.medOfMeans ε (fun k => U11M8.batchMean (batches e i j x y k)))

namespace StageBatches

variable {S d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
variable {M : U11Q.DecoderModel S F} {d0 v ε p : ℝ} {I : ℕ}

/-- Expectation `E Z` under the reference weights `B.refW e i j x`. -/
def meanZ (B : StageBatches (d := d) M d0 v ε p I) (e : M.Err) (i : ℕ) (j : Fin S)
    (x : Fin S → F) : U11M8.Euc d :=
  ∑ y : M.W × M.T, B.refW e i j x y • B.Z e i j x y

/-- Second moment `E ‖Z‖^2` under the reference weights `B.refW e i j x`. -/
def secondMomentZ (B : StageBatches (d := d) M d0 v ε p I) (e : M.Err) (i : ℕ) (j : Fin S)
    (x : Fin S → F) : ℝ :=
  ∑ y : M.W × M.T, B.refW e i j x y * ‖B.Z e i j x y‖ ^ 2

end StageBatches

/-- Per-slot median-of-means error bound (`U11Q.MoMFailSlot`) with failure parameter `p / S`
derived from `U11M8.lemma215`. -/
theorem momfail_slot_of_lemma215 {S d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NeZero S] {M : U11Q.DecoderModel S F} {θ0 d0 v ε p : ℝ} {I : ℕ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    (B : StageBatches (d := d) M d0 v ε p I)
    (hv : 0 < v) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1)
    (hε3 : 3 * ε ≤ B.scale * (θ0 / 400))
    {e : M.Err} (he : U11Q.tn (M.ev e) ≤ d0)
    (hvar : ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x → B.secondMomentZ e i j x ≤ v)
    (hmean : ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x →
      B.toTh (B.meanZ e i j x) = B.scale * Θs i j (U11Q.ubar d0 (M.ev e) x i) ∧
      B.toA (B.meanZ e i j x) = B.scale • As i j (U11Q.ubar d0 (M.ev e) x i))
    (hbatch : ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x →
      ∀ k : Fin (U11M8.momNumBatches (p / (S : ℝ))),
        ∀ A : Set (Fin (U11M8.momBatchSize v ε) → U11M8.Euc d), MeasurableSet A →
          |(B.batchLaw e i j x k).real A -
            (Measure.pi fun _ : Fin (U11M8.momBatchSize v ε) =>
              finLaw (B.refW e i j x) (B.Z e i j x)).real A| ≤ 1 / 8)
    (hindep : ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x →
      finLaw (fiberWeight (jointWeight M e) (atState M d0 e i x)) (B.batches e i j x) =
        Measure.pi (B.batchLaw e i j x)) :
    U11Q.MoMFailSlot (jointWeight M e) θ0 d0 (p / (S : ℝ)) Θs As (M.ev e)
      (fun i j y => M.th i j y.1 e y.2) (fun i j y => M.A i j y.1 e y.2) I := by
  set p' : ℝ := p / (S : ℝ)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne S)
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne S)
  have hp0' : 0 < p' := div_pos hp0 hS_pos
  have hp1' : p' < 1 := by
    have hle : p' ≤ p := div_le_self hp0.le hS_ge1
    linarith
  have hw : ∀ y : M.W × M.T, 0 ≤ jointWeight M e y := jointWeight_nonneg M e
  intro i hi j x hx
  by_cases hreach : Reachable M d0 e i x
  · have hprob_eq :
        U11Q.prob (jointWeight M e)
          (fun y => U11Q.xiO d0 (fun i j y => M.th i j y.1 e y.2)
              (fun i j y => M.A i j y.1 e y.2) y i = x ∧
            ¬ U11Q.CloseO θ0 d0 Θs As (M.ev e)
              (fun i j y => M.th i j y.1 e y.2) (fun i j y => M.A i j y.1 e y.2) y i j) =
        U11Q.prob (fiberWeight (jointWeight M e) (atState M d0 e i x))
          (fun y => ¬ U11Q.CloseO θ0 d0 Θs As (M.ev e)
              (fun i j y => M.th i j y.1 e y.2) (fun i j y => M.A i j y.1 e y.2) y i j) *
          U11Q.prob (jointWeight M e) (atState M d0 e i x) :=
      prob_and_eq_mul_fiberWeight (jointWeight M e) hreach _
    change U11Q.prob (jointWeight M e)
        (fun y => U11Q.xiO d0 (fun i j y => M.th i j y.1 e y.2)
            (fun i j y => M.A i j y.1 e y.2) y i = x ∧
          ¬ U11Q.CloseO θ0 d0 Θs As (M.ev e)
            (fun i j y => M.th i j y.1 e y.2) (fun i j y => M.A i j y.1 e y.2) y i j) ≤
      p' * U11Q.prob (jointWeight M e) (atState M d0 e i x)
    rw [hprob_eq]
    refine mul_le_mul_of_nonneg_right ?_ (U11Q.prob_nonneg hw _)
    set z₀ : U11M8.Euc d := B.meanZ e i j x
    set BadSet : Set (Fin (U11M8.momNumBatches p') → Fin (U11M8.momBatchSize v ε) → U11M8.Euc d) :=
      {X | 3 * ε < ‖U11M8.medOfMeans ε (fun k => U11M8.batchMean (X k)) - z₀‖}
    have hbad_meas : MeasurableSet BadSet := by
      have hm1 : Measurable
          (fun X : Fin (U11M8.momNumBatches p') → Fin (U11M8.momBatchSize v ε) → U11M8.Euc d =>
            fun k => U11M8.batchMean (X k)) :=
        measurable_pi_iff.mpr fun k => U11M8.measurable_batchMean.comp (measurable_pi_apply k)
      have hcont : Continuous (fun z : U11M8.Euc d => ‖z - z₀‖) :=
        (continuous_id.sub continuous_const).norm
      have hm2 : Measurable
          (fun X : Fin (U11M8.momNumBatches p') → Fin (U11M8.momBatchSize v ε) → U11M8.Euc d =>
            ‖U11M8.medOfMeans ε (fun k => U11M8.batchMean (X k)) - z₀‖) :=
        hcont.measurable.comp ((U11M8.measurable_medOfMeans ε).comp hm1)
      exact measurableSet_Ioi.preimage hm2
    have himp : ∀ y : M.W × M.T, atState M d0 e i x y →
        ¬ U11Q.CloseO θ0 d0 Θs As (M.ev e)
            (fun i j y => M.th i j y.1 e y.2) (fun i j y => M.A i j y.1 e y.2) y i j →
        B.batches e i j x y ∈ BadSet := by
      intro y hy hnc
      by_contra hnotbad
      apply hnc
      have hdist :
          ‖U11M8.medOfMeans ε (fun k => U11M8.batchMean (B.batches e i j x y k)) - z₀‖ ≤
            3 * ε := not_lt.mp hnotbad
      set mom : U11M8.Euc d :=
        U11M8.medOfMeans ε (fun k => U11M8.batchMean (B.batches e i j x y k))
      obtain ⟨hmean_th, hmean_A⟩ := hmean i hi j x hx hreach
      have hsc_pos : 0 < B.scale := B.scale_pos
      have hsc_ne : B.scale ≠ 0 := hsc_pos.ne'
      have hdiv_le : B.scale⁻¹ * (3 * ε) ≤ θ0 / 400 := by
        rw [inv_mul_le_iff₀ hsc_pos]
        exact hε3
      unfold U11Q.CloseO U11Q.Close
      have hxi_eq : U11Q.xiSeq d0 (fun i j => M.th i j y.1 e y.2)
          (fun i j => M.A i j y.1 e y.2) i = x := hy
      rw [hxi_eq]
      constructor
      · dsimp only
        rw [B.th_eq e he i hi j x hx y hy]
        have hΘ_eq : Θs i j (U11Q.ubar d0 (M.ev e) x i) = B.scale⁻¹ * B.toTh z₀ := by
          rw [hmean_th, inv_mul_cancel_left₀ hsc_ne]
        rw [hΘ_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hsc_pos)]
        calc B.scale⁻¹ * |B.toTh mom - B.toTh z₀|
            ≤ B.scale⁻¹ * ‖mom - z₀‖ :=
              mul_le_mul_of_nonneg_left (B.toTh_lip mom z₀) (inv_nonneg.mpr hsc_pos.le)
          _ ≤ B.scale⁻¹ * (3 * ε) :=
              mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hsc_pos.le)
          _ ≤ θ0 / 400 := hdiv_le
      · dsimp only
        rw [B.A_eq e he i hi j x hx y hy]
        have hA_eq : As i j (U11Q.ubar d0 (M.ev e) x i) = B.scale⁻¹ • B.toA z₀ := by
          rw [hmean_A, inv_smul_smul₀ hsc_ne]
        rw [hA_eq, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsc_pos.le)]
        calc B.scale⁻¹ * ‖B.toA mom - B.toA z₀‖
            ≤ B.scale⁻¹ * ‖mom - z₀‖ :=
              mul_le_mul_of_nonneg_left (B.toA_lip mom z₀) (inv_nonneg.mpr hsc_pos.le)
          _ ≤ B.scale⁻¹ * (3 * ε) :=
              mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hsc_pos.le)
          _ ≤ θ0 / 400 := hdiv_le
    have hstep1 :
        U11Q.prob (fiberWeight (jointWeight M e) (atState M d0 e i x))
          (fun y => ¬ U11Q.CloseO θ0 d0 Θs As (M.ev e)
              (fun i j y => M.th i j y.1 e y.2) (fun i j y => M.A i j y.1 e y.2) y i j) ≤
        U11Q.prob (fiberWeight (jointWeight M e) (atState M d0 e i x))
          (fun y => B.batches e i j x y ∈ BadSet) :=
      prob_fiberWeight_mono_on hw himp
    have hstep2 :
        U11Q.prob (fiberWeight (jointWeight M e) (atState M d0 e i x))
          (fun y => B.batches e i j x y ∈ BadSet) =
        (Measure.pi (B.batchLaw e i j x)).real BadSet := by
      rw [← finLaw_real_apply (fiberWeight_nonneg hw _) (B.batches e i j x) hbad_meas,
        hindep i hi j x hx hreach]
    rw [hstep2] at hstep1
    refine hstep1.trans ?_
    let : MeasurableSpace (M.W × M.T) := ⊤
    have : DiscreteMeasurableSpace (M.W × M.T) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    let P : Measure (M.W × M.T) := finMeasure (B.refW e i j x)
    have : IsProbabilityMeasure P :=
      finMeasure_isProbabilityMeasure (B.refW_nonneg e i j x) (B.refW_sum e i j x)
    have : ∀ k, IsProbabilityMeasure (B.batchLaw e i j x k) := B.batchLaw_prob e i j x
    have hZ_memLp : MemLp (B.Z e i j x) 2 P := MemLp.of_discrete
    have hZ_sq : ∫ y, ‖B.Z e i j x y‖ ^ 2 ∂P ≤ v := by
      rw [integral_norm_sq_finMeasure (B.refW_nonneg e i j x) (B.refW_sum e i j x)]
      exact hvar i hi j x hx hreach
    have hZ_mean : ∫ y, B.Z e i j x y ∂P = z₀ :=
      integral_finMeasure (B.refW_nonneg e i j x) (B.refW_sum e i j x) (B.Z e i j x)
    have hZ_map : P.map (B.Z e i j x) = finLaw (B.refW e i j x) (B.Z e i j x) :=
      finMeasure_map_eq_finLaw (B.refW e i j x) (B.Z e i j x)
    have hν : ∀ k, ∀ A : Set (Fin (U11M8.momBatchSize v ε) → U11M8.Euc d), MeasurableSet A →
        |(B.batchLaw e i j x k).real A -
          (Measure.pi fun _ : Fin (U11M8.momBatchSize v ε) => P.map (B.Z e i j x)).real A| ≤
          1 / 8 := by
      intro k A hA
      rw [hZ_map]
      exact hbatch i hi j x hx hreach k A hA
    have h215 := U11M8.lemma215 (P := P) hv hε hp0' hp1' hZ_memLp hZ_sq (B.batchLaw e i j x) hν
    rw [hZ_mean] at h215
    exact h215
  · have hzero : U11Q.prob (jointWeight M e) (atState M d0 e i x) = 0 :=
      le_antisymm (not_lt.mp hreach) (U11Q.prob_nonneg hw _)
    have hlhs_le :
        U11Q.prob (jointWeight M e)
          (fun y => U11Q.xiO d0 (fun i j y => M.th i j y.1 e y.2)
              (fun i j y => M.A i j y.1 e y.2) y i = x ∧
            ¬ U11Q.CloseO θ0 d0 Θs As (M.ev e)
              (fun i j y => M.th i j y.1 e y.2) (fun i j y => M.A i j y.1 e y.2) y i j) ≤ 0 := by
      calc _ ≤ U11Q.prob (jointWeight M e) (atState M d0 e i x) :=
            U11Q.prob_mono hw (fun _ h => h.1)
        _ = 0 := hzero
    change U11Q.prob (jointWeight M e)
        (fun y => atState M d0 e i x y ∧
          ¬ U11Q.CloseO θ0 d0 Θs As (M.ev e)
            (fun i j y => M.th i j y.1 e y.2) (fun i j y => M.A i j y.1 e y.2) y i j) ≤
      p' * U11Q.prob (jointWeight M e) (atState M d0 e i x)
    rw [hzero, mul_zero]
    exact hlhs_le

/-- **Stagewise median-of-means bound for finite decoder models (`MoMFailAll` from Lemma 21.5).**
Combines the per-slot bound `momfail_slot_of_lemma215` (with parameter `p / S`) and the union over
the `S` slots (`U11Q.MoMFail_of_slot`) to establish `M.MoMFailAll θ0 d0 p Θs As I` (equivalently
`I_MoMFail M θ0 d0 p Θs As I`). -/
theorem momfail_of_lemma215 {S d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NeZero S] {M : U11Q.DecoderModel S F} {θ0 d0 v ε p : ℝ} {I : ℕ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    (B : StageBatches (d := d) M d0 v ε p I)
    (hv : 0 < v) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1)
    (hε3 : 3 * ε ≤ B.scale * (θ0 / 400))
    (hvar : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x → B.secondMomentZ e i j x ≤ v)
    (hmean : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x →
      B.toTh (B.meanZ e i j x) = B.scale * Θs i j (U11Q.ubar d0 (M.ev e) x i) ∧
      B.toA (B.meanZ e i j x) = B.scale • As i j (U11Q.ubar d0 (M.ev e) x i))
    (hbatch : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x →
      ∀ k : Fin (U11M8.momNumBatches (p / (S : ℝ))),
        ∀ A : Set (Fin (U11M8.momBatchSize v ε) → U11M8.Euc d), MeasurableSet A →
          |(B.batchLaw e i j x k).real A -
            (Measure.pi fun _ : Fin (U11M8.momBatchSize v ε) =>
              finLaw (B.refW e i j x) (B.Z e i j x)).real A| ≤ 1 / 8)
    (hindep : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x →
      finLaw (fiberWeight (jointWeight M e) (atState M d0 e i x)) (B.batches e i j x) =
        Measure.pi (B.batchLaw e i j x)) :
    M.MoMFailAll θ0 d0 p Θs As I := by
  intro e he
  have hslot := momfail_slot_of_lemma215 B hv hε hp0 hp1 hε3 he
    (hvar e he) (hmean e he) (hbatch e he) (hindep e he)
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne S)
  have hstage := U11Q.MoMFail_of_slot (jointWeight_nonneg M e) hslot
  rwa [mul_div_cancel₀ p hS_ne] at hstage

/-- Interface form of `momfail_of_lemma215` producing `I_MoMFail`. -/
theorem i_momfail_of_lemma215 {S d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NeZero S] {M : U11Q.DecoderModel S F} {θ0 d0 v ε p : ℝ} {I : ℕ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    (B : StageBatches (d := d) M d0 v ε p I)
    (hv : 0 < v) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1)
    (hε3 : 3 * ε ≤ B.scale * (θ0 / 400))
    (hvar : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x → B.secondMomentZ e i j x ≤ v)
    (hmean : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x →
      B.toTh (B.meanZ e i j x) = B.scale * Θs i j (U11Q.ubar d0 (M.ev e) x i) ∧
      B.toA (B.meanZ e i j x) = B.scale • As i j (U11Q.ubar d0 (M.ev e) x i))
    (hbatch : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x →
      ∀ k : Fin (U11M8.momNumBatches (p / (S : ℝ))),
        ∀ A : Set (Fin (U11M8.momBatchSize v ε) → U11M8.Euc d), MeasurableSet A →
          |(B.batchLaw e i j x k).real A -
            (Measure.pi fun _ : Fin (U11M8.momBatchSize v ε) =>
              finLaw (B.refW e i j x) (B.Z e i j x)).real A| ≤ 1 / 8)
    (hindep : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x →
      finLaw (fiberWeight (jointWeight M e) (atState M d0 e i x)) (B.batches e i j x) =
        Measure.pi (B.batchLaw e i j x)) :
    I_MoMFail M θ0 d0 p Θs As I :=
  momfail_of_lemma215 B hv hε hp0 hp1 hε3 hvar hmean hbatch hindep

/-- Statistical-distance (`U11M3.sdM`) variant of `momfail_of_lemma215`: converts per-batch bounds
`U11M3.sdM (B.batchLaw e i j x k) (Measure.pi ...) ≤ 1 / 8` to the measurable-set form via
`U11M3.abs_le_sdM`. -/
theorem momfail_of_lemma215_sdM {S d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NeZero S] {M : U11Q.DecoderModel S F} {θ0 d0 v ε p : ℝ} {I : ℕ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    (B : StageBatches (d := d) M d0 v ε p I)
    (hv : 0 < v) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1)
    (hε3 : 3 * ε ≤ B.scale * (θ0 / 400))
    (hvar : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x → B.secondMomentZ e i j x ≤ v)
    (hmean : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x →
      B.toTh (B.meanZ e i j x) = B.scale * Θs i j (U11Q.ubar d0 (M.ev e) x i) ∧
      B.toA (B.meanZ e i j x) = B.scale • As i j (U11Q.ubar d0 (M.ev e) x i))
    (hsd : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x →
      ∀ k : Fin (U11M8.momNumBatches (p / (S : ℝ))),
        U11M3.sdM (B.batchLaw e i j x k)
          (Measure.pi fun _ : Fin (U11M8.momBatchSize v ε) =>
            finLaw (B.refW e i j x) (B.Z e i j x)) ≤ 1 / 8)
    (hindep : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x →
      finLaw (fiberWeight (jointWeight M e) (atState M d0 e i x)) (B.batches e i j x) =
        Measure.pi (B.batchLaw e i j x)) :
    M.MoMFailAll θ0 d0 p Θs As I := by
  refine momfail_of_lemma215 B hv hε hp0 hp1 hε3 hvar hmean ?_ hindep
  intro e he i hi j x hx hreach k A hA
  have : IsProbabilityMeasure (B.batchLaw e i j x k) := B.batchLaw_prob e i j x k
  have : IsProbabilityMeasure (finLaw (B.refW e i j x) (B.Z e i j x)) :=
    finLaw_isProbabilityMeasure (B.refW_nonneg e i j x) (B.refW_sum e i j x) (B.Z e i j x)
  exact (U11M3.abs_le_sdM _ _ hA).trans (hsd e he i hi j x hx hreach k)

/-! ### Deriving conditional batch independence from a product stage decomposition -/

/-- Product decomposition of `M.W` and `M.T` at a given error `e`, stage `i`, and slot `j` into
earlier-stage coordinates `(WBefore, TBefore)` (which determine `ξ_i`) and `m = momNumBatches (p / S)`
independent batch coordinates `(WBatch, TBatch)` whose conditional laws depend on the earlier stages
only through `ξ_i`. -/
structure StageSplit {S d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    {M : U11Q.DecoderModel S F} {d0 v ε p : ℝ} {I : ℕ}
    (B : StageBatches (d := d) M d0 v ε p I) (e : M.Err) (i : ℕ) (j : Fin S) where
  WBefore : Type
  WBatch : Type
  TBefore : Type
  TBatch : Type
  [fWB : Fintype WBefore]
  [fWBa : Fintype WBatch]
  [fTB : Fintype TBefore]
  [fTBa : Fintype TBatch]
  eW : M.W ≃ WBefore × (Fin (U11M8.momNumBatches (p / (S : ℝ))) → WBatch)
  eT : M.T ≃ TBefore × (Fin (U11M8.momNumBatches (p / (S : ℝ))) → TBatch)
  μBefore : WBefore → ℝ
  μBatch : Fin (U11M8.momNumBatches (p / (S : ℝ))) → WBatch → ℝ
  μBatch_nonneg : ∀ k w, 0 ≤ μBatch k w
  μBatch_sum : ∀ k, ∑ w, μBatch k w = 1
  μ_prod : ∀ a : M.W, M.μ a = μBefore (eW a).1 * ∏ k, μBatch k ((eW a).2 k)
  xiBefore : WBefore × TBefore → (Fin S → F)
  xi_eq : ∀ y : M.W × M.T, M.xi d0 y.1 (e, y.2) i = xiBefore ((eW y.1).1, (eT y.2).1)
  lamBefore : WBefore → TBefore → ℝ
  lamBatch : (Fin S → F) → Fin (U11M8.momNumBatches (p / (S : ℝ))) → WBatch → TBatch → ℝ
  lamBatch_nonneg : ∀ x k w τ, 0 ≤ lamBatch x k w τ
  lamBatch_sum : ∀ x k w, ∑ τ, lamBatch x k w τ = 1
  lam_prod : ∀ (a : M.W) (τ : M.T),
    M.lam a e τ =
      lamBefore (eW a).1 (eT τ).1 *
        ∏ k, lamBatch (xiBefore ((eW a).1, (eT τ).1)) k ((eW a).2 k) ((eT τ).2 k)
  batchFn : (Fin S → F) → Fin (U11M8.momNumBatches (p / (S : ℝ))) →
    WBatch × TBatch → Fin (U11M8.momBatchSize v ε) → U11M8.Euc d
  batches_eq : ∀ x (y : M.W × M.T), atState M d0 e i x y →
    ∀ k, B.batches e i j x y k = batchFn x k ((eW y.1).2 k, (eT y.2).2 k)
  batchLaw_eq : ∀ x k,
    B.batchLaw e i j x k =
      finLaw (fun u : WBatch × TBatch => μBatch k u.1 * lamBatch x k u.1 u.2) (batchFn x k)

attribute [instance] StageSplit.fWB StageSplit.fWBa StageSplit.fTB StageSplit.fTBa

/-- A product stage decomposition `StageSplit` implies conditional independence of the stage
batches on every reachable fibre `ξ_i = x`. -/
theorem hindep_of_stageSplit {S d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NeZero S] {M : U11Q.DecoderModel S F} {d0 v ε p : ℝ} {I : ℕ}
    {B : StageBatches (d := d) M d0 v ε p I} {e : M.Err} {i : ℕ} {j : Fin S}
    (sp : StageSplit B e i j) {x : Fin S → F} (hreach : Reachable M d0 e i x) :
    finLaw (fiberWeight (jointWeight M e) (atState M d0 e i x)) (B.batches e i j x) =
      Measure.pi (B.batchLaw e i j x) := by
  let m : ℕ := U11M8.momNumBatches (p / (S : ℝ))
  let eqv : (M.W × M.T) ≃ (sp.WBefore × sp.TBefore) × (Fin m → sp.WBatch × sp.TBatch) :=
    { toFun := fun y => (((sp.eW y.1).1, (sp.eT y.2).1), fun k => ((sp.eW y.1).2 k, (sp.eT y.2).2 k))
      invFun := fun z =>
        (sp.eW.symm (z.1.1, fun k => (z.2 k).1), sp.eT.symm (z.1.2, fun k => (z.2 k).2))
      left_inv := fun ⟨a, τ⟩ => by
        simp only [Prod.mk.injEq]
        exact ⟨sp.eW.symm_apply_apply a, sp.eT.symm_apply_apply τ⟩
      right_inv := fun ⟨⟨wb, tb⟩, f⟩ => by
        simp only [sp.eW.apply_symm_apply, sp.eT.apply_symm_apply] }
  let w1 : sp.WBefore × sp.TBefore → ℝ := fun u => sp.μBefore u.1 * sp.lamBefore u.1 u.2
  let wk : (Fin S → F) → Fin m → sp.WBatch × sp.TBatch → ℝ :=
    fun x' k u => sp.μBatch k u.1 * sp.lamBatch x' k u.1 u.2
  let w2 : (Fin S → F) → (Fin m → sp.WBatch × sp.TBatch) → ℝ :=
    fun x' v => ∏ k : Fin m, wk x' k (v k)
  have hwk_nn : ∀ x' k u, 0 ≤ wk x' k u :=
    fun x' k u => mul_nonneg (sp.μBatch_nonneg k u.1) (sp.lamBatch_nonneg x' k u.1 u.2)
  have hwk_sum : ∀ x' k, ∑ u : sp.WBatch × sp.TBatch, wk x' k u = 1 := by
    intro x' k
    dsimp only [wk]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sp.lamBatch_sum, mul_one]
    exact sp.μBatch_sum k
  have hw2_nn : ∀ x' v, 0 ≤ w2 x' v :=
    fun x' v => Finset.prod_nonneg fun k _ => hwk_nn x' k (v k)
  have hw2_sum : ∀ x', ∑ v : Fin m → sp.WBatch × sp.TBatch, w2 x' v = 1 := by
    intro x'
    dsimp only [w2]
    have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (sp.WBatch × sp.TBatch)))
      (fun k u => wk x' k u)
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    simp [hwk_sum x']
  have hw_fac : ∀ y : M.W × M.T,
      jointWeight M e y = w1 (eqv y).1 * w2 (sp.xiBefore (eqv y).1) (eqv y).2 := by
    intro y
    unfold jointWeight
    rw [sp.μ_prod y.1, sp.lam_prod y.1 y.2]
    dsimp only [m, w1, w2, wk, eqv, Equiv.coe_fn_mk]
    rw [Finset.prod_mul_distrib]
    ring
  have hat_eq : atState M d0 e i x = fun y => sp.xiBefore (eqv y).1 = x := by
    funext y
    exact propext (by unfold atState; rw [sp.xi_eq y]; rfl)
  have hreach' : 0 < U11Q.prob (jointWeight M e) (fun y => sp.xiBefore (eqv y).1 = x) := by
    rwa [← hat_eq]
  have hstep1 :
      finLaw (fiberWeight (jointWeight M e) (atState M d0 e i x)) (B.batches e i j x) =
        finLaw (w2 x) (fun v k => sp.batchFn x k (v k)) := by
    rw [hat_eq]
    refine finLaw_fiber_of_prod eqv (jointWeight M e) w1 w2 sp.xiBefore
      (jointWeight_nonneg M e) hw2_nn hw_fac hw2_sum x hreach'
      (B.batches e i j x) (fun v k => sp.batchFn x k (v k)) ?_
    intro y hy
    have hy' : atState M d0 e i x y := by rwa [hat_eq]
    funext k
    exact sp.batches_eq x y hy' k
  have hstep2 :
      finLaw (w2 x) (fun v k => sp.batchFn x k (v k)) =
        Measure.pi (fun k => finLaw (wk x k) (sp.batchFn x k)) :=
    finLaw_pi_of_prod (Equiv.refl _) (w2 x) (wk x) (hwk_nn x) (hwk_sum x)
      (fun _ => rfl) (fun v k => sp.batchFn x k (v k)) (sp.batchFn x) (fun _ _ => rfl)
  rw [hstep1, hstep2]
  congr 1
  funext k
  exact (sp.batchLaw_eq x k).symm

/-- Stagewise median-of-means bound from `U11M8.lemma215` when each stage and slot admits a
product stage decomposition `StageSplit`. -/
theorem momfail_of_stageSplit {S d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NeZero S] {M : U11Q.DecoderModel S F} {θ0 d0 v ε p : ℝ} {I : ℕ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F}
    (B : StageBatches (d := d) M d0 v ε p I)
    (hv : 0 < v) (hε : 0 < ε) (hp0 : 0 < p) (hp1 : p < 1)
    (hε3 : 3 * ε ≤ B.scale * (θ0 / 400))
    (hsplit : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j, Nonempty (StageSplit B e i j))
    (hvar : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x → B.secondMomentZ e i j x ≤ v)
    (hmean : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x →
      B.toTh (B.meanZ e i j x) = B.scale * Θs i j (U11Q.ubar d0 (M.ev e) x i) ∧
      B.toA (B.meanZ e i j x) = B.scale • As i j (U11Q.ubar d0 (M.ev e) x i))
    (hbatch : ∀ e, U11Q.tn (M.ev e) ≤ d0 → ∀ i < I, ∀ j x, U11Q.tn (M.ev e - x) ≤ U11Q.dd d0 i →
      Reachable M d0 e i x →
      ∀ k : Fin (U11M8.momNumBatches (p / (S : ℝ))),
        ∀ A : Set (Fin (U11M8.momBatchSize v ε) → U11M8.Euc d), MeasurableSet A →
          |(B.batchLaw e i j x k).real A -
            (Measure.pi fun _ : Fin (U11M8.momBatchSize v ε) =>
              finLaw (B.refW e i j x) (B.Z e i j x)).real A| ≤ 1 / 8) :
    M.MoMFailAll θ0 d0 p Θs As I := by
  refine momfail_of_lemma215 B hv hε hp0 hp1 hε3 hvar hmean hbatch ?_
  intro e he i hi j x _ hreach
  obtain ⟨sp⟩ := hsplit e he i hi j
  exact hindep_of_stageSplit sp hreach

/-! ### Monotonicity and zero-failure limit -/

/-- `MoMFailAll` is monotone in the failure probability parameter `p`. -/
theorem MoMFailAll_mono {S : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NeZero S]
    {M : U11Q.DecoderModel S F} {θ0 d0 p₁ p₂ : ℝ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F} {I : ℕ}
    (hp : p₁ ≤ p₂) (h : M.MoMFailAll θ0 d0 p₁ Θs As I) :
    M.MoMFailAll θ0 d0 p₂ Θs As I := by
  intro e he i hi x hx
  have h1 := h e he i hi x hx
  have hnn : 0 ≤ U11Q.prob (jointWeight M e) (atState M d0 e i x) :=
    U11Q.prob_nonneg (jointWeight_nonneg M e) _
  exact h1.trans (mul_le_mul_of_nonneg_right hp hnn)

/-- If `M.MoMFailAll θ0 d0 p Θs As I` holds for every `p ∈ (0, 1)`, then it also holds at `p = 0`.
-/
theorem MoMFailAll_zero_of_forall_pos {S : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NeZero S] {M : U11Q.DecoderModel S F} {θ0 d0 : ℝ}
    {Θs : ℕ → Fin S → (Fin S → F) → ℝ} {As : ℕ → Fin S → (Fin S → F) → F} {I : ℕ}
    (h : ∀ p : ℝ, 0 < p → p < 1 → M.MoMFailAll θ0 d0 p Θs As I) :
    M.MoMFailAll θ0 d0 0 Θs As I := by
  intro e he i hi x hx
  set A : ℝ := U11Q.prob (fun y : M.W × M.T => M.μ y.1 * M.lam y.1 e y.2)
    (fun y => U11Q.xiO d0 (fun i j y => M.th i j y.1 e y.2)
        (fun i j y => M.A i j y.1 e y.2) y i = x ∧
      ∃ j, ¬ U11Q.CloseO θ0 d0 Θs As (M.ev e)
        (fun i j y => M.th i j y.1 e y.2) (fun i j y => M.A i j y.1 e y.2) y i j)
  set B : ℝ := U11Q.prob (fun y : M.W × M.T => M.μ y.1 * M.lam y.1 e y.2)
    (fun y => U11Q.xiO d0 (fun i j y => M.th i j y.1 e y.2)
        (fun i j y => M.A i j y.1 e y.2) y i = x)
  rw [zero_mul]
  by_contra hlt
  have hpos : 0 < A := lt_of_not_ge hlt
  have hB_nn : 0 ≤ B := U11Q.prob_nonneg (jointWeight_nonneg M e) _
  set p₀ : ℝ := min (1 / 2) (A / (2 * (B + 1)))
  have hp0 : 0 < p₀ := lt_min (by norm_num) (div_pos hpos (by linarith))
  have hp1 : p₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hle : A ≤ p₀ * B := h p₀ hp0 hp1 e he i hi x hx
  have hp0_le : p₀ ≤ A / (2 * (B + 1)) := min_le_right _ _
  have hmul : p₀ * B ≤ A / 2 := by
    calc p₀ * B ≤ (A / (2 * (B + 1))) * B := mul_le_mul_of_nonneg_right hp0_le hB_nn
      _ = (A / 2) * (B / (B + 1)) := by rw [div_mul_eq_mul_div₀, div_mul_div_comm]
      _ ≤ (A / 2) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [div_le_one (by linarith)]
        linarith
      _ = A / 2 := mul_one _
  linarith

end U11N3
