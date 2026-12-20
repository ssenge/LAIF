import Mathlib
import U11N18_NonVac
import U11N23_Main

/-!
# Concrete examples on `ℤ` and `exExpOffset`, and failing cases

Instantiates the Algorithm 21.11 constructions of `U11N23_Enc`, `U11N23_Rej`, `U11N23_Batch`, and
`U11N23_Main` on concrete instances:

* `slotDataZ16` and `dataZ16`: concrete `SlotData` and `U11N23.Data` over the `ℤ` lattice
  `U11N15.latZ`, `U11N18.familyZ16`, and `U11N18.EF_Z16` (`U11N18.exExpOffset`), using a two-point
  experiment space (`Bool`) with exact acceptance probability `1 / 2` and nonzero rejecting matrix;
* `nonvac_slotBatches_Z16` and `nonvac_nearMoMStmt_Z16`: examples for `slotBatches_valid`,
  `slotBatches_nearMoM`, `nearMoMStmt_of_data`, and `nearMoM_of_data` on `dataZ16`;
* `nonvac_enc_nontrivial`: non-triviality of `pack1`/`toΘ`/`toW`, `pack2`/`toG`, and `frobE` on
  nonzero inputs;
* `nonvac_rejSample_sharp`: sharpness of `rejSample_prob` and `rejSample_prob_sub_le` at `T = 1`
  with acceptance probability `1 / 2`.

The examples at `N = 2` are components (single fields and earlier structures); none of them is an
instance of `U11N25.ClosedSolverInst2`, and for one sample (`m_exp = 1`) `SolverAdv` requires `N_slot ≥ 3`.

Also proves five explicit failing cases showing that none of the validity conditions can be
dropped:
* `failing_rejSample_acc_zero`: acceptance probability `0` violates the rejection-sampling bound;
* `failing_nearMoM_second_moment`: exceeding the second-moment bound `v1` violates `NearMoMValid`;
* `failing_nearMoM_unbiased`: biased expectation violates both `NearMoMValid` and `I_NearMoM`;
* `failing_nearMoM_batch_sd`: per-batch statistical distance `1 > 1 / 8` violates `NearMoMValid`;
* `failing_nearMoM_not_indep`: perfectly correlated batches violate independence in `NearMoMValid`.
-/

noncomputable section

open Finset Classical MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace U11N23

/-! ## Concrete `SlotData` and `U11N23.Data` on `ℤ` (`U11N18.familyZ16` / `exExpOffset`) -/

private lemma theta0_two_one_pos : 0 < U11G.theta0 2 1 := by
  unfold U11G.theta0
  have hh := U11N14.hh_pos_of_two_le (N := 2) le_rfl
  positivity

private lemma fairCoin_prob_true :
    U11Q.prob (fun _ : Bool => (1 / 2 : ℝ)) (fun b : Bool => b = true) = 1 / 2 := by
  unfold U11Q.prob
  simp [U11Q.ind]

private lemma fairCoin_fiberWeight (b : Bool) :
    U11N3.fiberWeight (fun _ : Bool => (1 / 2 : ℝ)) (fun x : Bool => x = true) b =
      if b = true then 1 else 0 := by
  unfold U11N3.fiberWeight
  rw [fairCoin_prob_true]
  cases b <;> norm_num

private lemma fairCoin_term {M : Type*} [AddCommGroup M] [Module ℝ M] (o : M) (x : Bool) :
    U11N3.fiberWeight (fun _ : Bool => (1 / 2 : ℝ)) (fun x : Bool => x = true) x •
      (if x then (0 : M) else o) = 0 := by
  rw [fairCoin_fiberWeight]
  cases x <;> simp

/-- Concrete `SlotData` for `U11N18.exExpOffset u0` (`n = 16`, `N = 2`, `θ0 = theta0 2 1`,
`σplus = 1`, `ε0 = 1 / 4`, `K0 = 1`), using a two-point experiment space `Bool` with exact
acceptance probability `1 / 2` and nonzero rejecting matrix `1`. -/
def slotDataZ16 (u0 : U11G.VS 16) :
    SlotData (U11N18.exExpOffset u0) (U11N18.exExpOffset_DerivF u0)
      (U11N18.exExpOffset_EGE u0) (U11N18.exExpOffset_KG u0)
      (U11G.theta0 2 1) 1 (1 / 4) :=
  exactSlotData (U11N18.exExpOffset u0) (U11N18.exExpOffset_DerivF u0)
    (U11N18.exExpOffset_EGE u0) (U11N18.exExpOffset_KG u0)
    (U11G.theta0 2 1) 1 (1 / 4)
    1 one_pos
    Unit (fun _ => 1) (fun _ => zero_le_one) (by simp)
    (fun _ => 0) (fun _ => ⟨le_rfl, (U11N14.hh_pos_of_two_le (N := 2) le_rfl).le⟩)
    (by
      rw [U11N18.exExpOffset_slotModel_Θ u0]
      have ht0 : (U11N11.slotModel_of_experiment (U11N18.exExpOffset u0)
          (U11N18.exExpOffset_DerivF u0) (U11N18.exExpOffset_EGE u0)
          (U11N18.exExpOffset_KG u0)).t 0 = 0 :=
        U11M6.gamma_const_tr_zero (U11N18.exExpOffset u0) 0 1 (fun _ => rfl)
      simp [ht0])
    (by
      rw [U11N18.exExpOffset_slotModel_W u0]
      have hg0 : U11M6.gammaOp (U11N18.exExpOffset u0) 0 = 0 :=
        U11M6.gamma_const (U11N18.exExpOffset u0) 0 1 (fun _ => rfl)
      simp [hg0])
    Bool (fun _ _ => 1 / 2) (fun _ _ => by norm_num) (fun _ => by simp only [Fintype.sum_bool]; norm_num)
    (fun _ b => b) (fun _ b => if b then 0 else 1)
    (fun _ => le_of_eq fairCoin_prob_true.symm)
    (fun _ => by
      have hg0 : U11M6.gammaOp (U11N18.exExpOffset u0) 0 = 0 :=
        U11M6.gamma_const (U11N18.exExpOffset u0) 0 1 (fun _ => rfl)
      rw [hg0]
      refine Finset.sum_eq_zero fun x _ => ?_
      first
        | exact fairCoin_term 1 x
        | convert fairCoin_term (1 : U11G.ES 16 2 →L[ℝ] U11G.ES 16 2) x using 2
        | (cases x <;> simp [fairCoin_fiberWeight]))
    (fun _ => by
      refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ => ?_)) zero_le_one
      cases x <;> simp only [fairCoin_fiberWeight] <;> simp [frobE_zero])
    (fun _ => Unit) (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => by simp)
    (fun _ _ => 0)
    (fun b => by
      rw [U11N18.GmOfExp_const (U11N18.exExpOffset u0) 1 1 (fun _ => rfl) b]
      have hm0 : U11N18.matLam (U11N18.exExpOffset u0)
          (U11N4.NearOrthModel.mu (N := 2) b) 0 = 0 := by
        ext i k
        rw [U11N18.matLam_apply,
          U11N18.gammaLam_const (U11N18.exExpOffset u0) _ 0 1 (fun _ => rfl)]
        simp
      simp [hm0])
    (fun _ => Bool) (fun _ _ _ => 1 / 2) (fun _ _ _ => by norm_num)
    (fun _ _ => by simp only [Fintype.sum_bool]; norm_num)
    (fun _ _ b => b) (fun _ _ b => if b then 0 else 1)
    (fun _ _ => le_of_eq fairCoin_prob_true.symm)
    (fun b _ => by
      rw [U11N18.gammaLam_const (U11N18.exExpOffset u0) _ 0 1 (fun _ => rfl)]
      refine (Finset.sum_eq_zero fun x _ => ?_).trans ?_
      · first
          | exact fairCoin_term 1 x
          | convert fairCoin_term (1 : U11G.ES 16 2 →L[ℝ] U11G.ES 16 2) x using 2
          | (cases x <;> simp [fairCoin_fiberWeight])
      · simp)
    (fun _ _ => by
      refine le_trans (le_of_eq (Finset.sum_eq_zero fun x _ => ?_)) zero_le_one
      cases x <;> simp only [fairCoin_fiberWeight] <;> simp [frobE_zero])

/-- Concrete `U11N23.Data` over the `ℤ` lattice `U11N15.latZ` and `U11N18.familyZ16` /
`U11N18.EF_Z16`. -/
def dataZ16 :
    Data U11N15.Pz U11N15.latZ 1 (U11N12.qIdeal U11N15.latZ 1) 1 16 2 1 where
  F := U11N18.familyZ16
  EF := U11N18.EF_Z16
  hD := fun _ _ _ j u => U11N18.exExpOffset_DerivF (u j)
  hEGE := fun _ _ _ j u => U11N18.exExpOffset_EGE (u j)
  hKG := fun _ _ _ j u => U11N18.exExpOffset_KG (u j)
  σplus := 1
  hn_slot := by norm_num
  hN_slot := le_rfl
  hθ0 := theta0_two_one_pos
  hε0 := by unfold U11N18.familyZ16; norm_num
  hε1 := by unfold U11N18.familyZ16; norm_num
  hJ := fun _ _ _ j u _ _ μ _ => U11N18.exExpOffset_Jμ_norm_le (u j) μ
  slotData := fun _ _ _ j u _ _ => slotDataZ16 (u j)

/-! ## Examples -/

/-- Example for `slotBatches_valid` and `slotBatches_nearMoM` on
`U11N18.exExpOffset u0` with exact acceptance probability `1 / 2`. -/
theorem nonvac_slotBatches_Z16 (u0 : U11G.VS 16) :
    U11N18.NearMoMValid
      (slotBatches (by norm_num) le_rfl theta0_two_one_pos (slotDataZ16 u0))
      (U11N11.slotModel_of_experiment (U11N18.exExpOffset u0)
        (U11N18.exExpOffset_DerivF u0) (U11N18.exExpOffset_EGE u0)
        (U11N18.exExpOffset_KG u0)).Θ
      (U11N11.slotModel_of_experiment (U11N18.exExpOffset u0)
        (U11N18.exExpOffset_DerivF u0) (U11N18.exExpOffset_EGE u0)
        (U11N18.exExpOffset_KG u0)).W
      (U11N18.GmOfExp (U11N18.exExpOffset u0) 1) ∧
    U11N4.I_NearMoM
      (U11N18.nearOrthModelOf (U11N18.exExpOffset u0)
        (U11N18.exExpOffset_DerivF u0) (U11N18.exExpOffset_EGE u0)
        (U11N18.exExpOffset_KG u0) (U11G.theta0 2 1) 1 (1 / 4)
        (slotBatches (by norm_num) le_rfl theta0_two_one_pos (slotDataZ16 u0))).wt
      (U11N18.nearOrthModelOf (U11N18.exExpOffset u0)
        (U11N18.exExpOffset_DerivF u0) (U11N18.exExpOffset_EGE u0)
        (U11N18.exExpOffset_KG u0) (U11G.theta0 2 1) 1 (1 / 4)
        (slotBatches (by norm_num) le_rfl theta0_two_one_pos (slotDataZ16 u0))).Good
      (1 / 4) :=
  ⟨slotBatches_valid (by norm_num) le_rfl theta0_two_one_pos
      (fun μ _ => U11N18.exExpOffset_Jμ_norm_le u0 μ) (slotDataZ16 u0),
    slotBatches_nearMoM (by norm_num) le_rfl theta0_two_one_pos (by norm_num) (by norm_num)
      (fun μ _ => U11N18.exExpOffset_Jμ_norm_le u0 μ) (slotDataZ16 u0)⟩

/-- Example for `nearMoMStmt_of_data` and `nearMoM_of_data` on `dataZ16` over the `ℤ` lattice. -/
theorem nonvac_nearMoMStmt_Z16 :
    NearMoMStmt dataZ16 ∧
    ∀ r S i j u, i < dataZ16.F.I → U11Q.tn u ≤ 1 →
      U11N4.I_NearMoM
        (U11N18.nearOrthModelOf (dataZ16.EF r S i j u)
          (dataZ16.hD r S i j u) (dataZ16.hEGE r S i j u) (dataZ16.hKG r S i j u)
          dataZ16.F.θ0 dataZ16.σplus dataZ16.F.ε0 (nearBatches dataZ16 r S i j u)).wt
        (U11N18.nearOrthModelOf (dataZ16.EF r S i j u)
          (dataZ16.hD r S i j u) (dataZ16.hEGE r S i j u) (dataZ16.hKG r S i j u)
          dataZ16.F.θ0 dataZ16.σplus dataZ16.F.ε0 (nearBatches dataZ16 r S i j u)).Good
        dataZ16.F.ε0 :=
  ⟨nearMoMStmt_of_data dataZ16, nearMoM_of_data dataZ16⟩

/-- Non-triviality of the canonical encodings `pack1`, `pack2`, and `frobE` on nonzero inputs in
dimension `n = 16`, `N = 2`. -/
theorem nonvac_enc_nontrivial :
    let W0 : U11G.ES 16 2 →L[ℝ] U11G.VS 16 := ContinuousLinearMap.adjoint (U11N18.K0CLM 16 2)
    toΘ (pack1 (1 : ℝ) W0) = 1 ∧
    toW (pack1 (1 : ℝ) W0) = W0 ∧
    toG (pack2 (1 : U11N4.Mat 16)) = (1 : U11N4.Mat 16) ∧
    ‖pack2 (1 : U11N4.Mat 16)‖ ^ 2 = 16 ∧
    frobE (1 : U11G.ES 16 2 →L[ℝ] U11G.ES 16 2) ^ 2 = 18 := by
  intro W0
  refine ⟨toΘ_pack1 1 W0, toW_pack1 1 W0, toG_pack2 1, ?_, ?_⟩
  · rw [pack2_norm_sq, frobM_sq]
    have hrow : ∀ i : Fin 16, ∑ k : Fin 16, ((1 : U11N4.Mat 16) i k) ^ 2 = 1 := fun i => by
      have hterm : ∀ k : Fin 16, ((1 : U11N4.Mat 16) i k) ^ 2 = if i = k then 1 else 0 := fun k => by
        rw [Matrix.one_apply]; split_ifs <;> norm_num
      simp_rw [hterm]
      simp
    simp [hrow]
  · rw [frobE_sq]
    have h1 : ∀ j : Fin 16 ⊕ Fin 2,
        ‖(1 : U11G.ES 16 2 →L[ℝ] U11G.ES 16 2) (esProdBasis 16 2 j)‖ ^ 2 = 1 := fun j => by
      simp [(esProdBasis 16 2).orthonormal.1 j]
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    norm_num

/-- Sharpness of `rejSample_prob` and `rejSample_prob_sub_le` at `T = 1` on a fair coin: the
rejection-sampled probability of `true` is `1 / 2`, attaining exact distance `(1 / 2) ^ 1` from
the conditional probability `1`. -/
theorem nonvac_rejSample_sharp :
    |U11Q.prob (prodWeight 1 (fun _ : Bool => (1 / 2 : ℝ)))
        (fun xs => rejSample 1 false (fun t => (xs t, xs t)) = true) -
      U11Q.prob (U11N3.fiberWeight (fun _ : Bool => (1 / 2 : ℝ)) (fun b : Bool => b = true))
        (fun b => b = true)| = (1 / 2 : ℝ) ^ 1 := by
  have h1 := rejSample_prob 1 (fun _ : Bool => (1 / 2 : ℝ)) (fun _ => by norm_num)
    (by simp only [Fintype.sum_bool]; norm_num) (fun b => b) (fun b => b) false
    (by rw [fairCoin_prob_true]; norm_num) (fun b => b = true)
  have hcond :
      U11Q.prob (U11N3.fiberWeight (fun _ : Bool => (1 / 2 : ℝ)) (fun b : Bool => b = true))
        (fun b => b = true) = 1 := by
    unfold U11Q.prob
    simp only [Fintype.sum_bool]
    simp only [fairCoin_fiberWeight, U11Q.ind] <;> simp
  have hprob :
      U11Q.prob (prodWeight 1 (fun _ : Bool => (1 / 2 : ℝ)))
        (fun xs => rejSample 1 false (fun t => (xs t, xs t)) = true) = 1 / 2 := by
    rw [h1, fairCoin_prob_true, hcond]
    simp only [U11Q.ind, Bool.false_eq_true, ite_false]
    norm_num
  rw [hprob, hcond]
  norm_num

/-! ## Failing cases demonstrating necessity of the validity conditions -/

/-- Failing case 1: when acceptance probability is `0 < 1 / 2` (`acc ≡ false`), `rejSample T false`
always outputs `false`, so its probability of returning `true` is `0`, violating the `(1 / 2) ^ T`
bound against target probability `1` for every `T ≥ 1`. -/
theorem failing_rejSample_acc_zero {T : ℕ} (hT : 1 ≤ T) :
    (1 / 2 : ℝ) ^ T <
      |U11Q.prob (prodWeight T (fun _ : Bool => (1 / 2 : ℝ)))
          (fun xs => rejSample T false (fun t => (xs t, false)) = true) - 1| := by
  have hrej : ∀ (k : ℕ) (xs : Fin k → Bool),
      rejSample k false (fun t => (xs t, false)) = false := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro xs
      simp [rejSample, ih (fun i => xs i.succ)]
  have hprob :
      U11Q.prob (prodWeight T (fun _ : Bool => (1 / 2 : ℝ)))
        (fun xs => rejSample T false (fun t => (xs t, false)) = true) = 0 := by
    unfold U11Q.prob
    simp [hrej, U11Q.ind]
  rw [hprob]
  have hpow : (1 / 2 : ℝ) ^ T ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hT
  norm_num at hpow ⊢
  linarith

/-- Failing case 2: violating the Step-1 second-moment bound (`‖Z1‖ = 2`, `v1 = 1`) causes
`U11N18.NearMoMValid` to fail. -/
theorem failing_nearMoM_second_moment :
    let B : U11N18.NearMoMBatches 16 2 (U11G.theta0 2 1)
        (U11N18.varpiOf 2 (U11G.theta0 2 1)) (1 / 4) :=
      { trivialNearBatches (by norm_num) le_rfl theta0_two_one_pos with
        Z1 := fun _ => pack1 (2 : ℝ) 0 }
    ¬ U11N18.NearMoMValid B
      (U11N11.slotModel_of_experiment (U11N18.exExpOffset 0)
        (U11N18.exExpOffset_DerivF 0) (U11N18.exExpOffset_EGE 0)
        (U11N18.exExpOffset_KG 0)).Θ
      (U11N11.slotModel_of_experiment (U11N18.exExpOffset 0)
        (U11N18.exExpOffset_DerivF 0) (U11N18.exExpOffset_EGE 0)
        (U11N18.exExpOffset_KG 0)).W
      (U11N18.GmOfExp (U11N18.exExpOffset 0) 1) := by
  intro B hV
  have hvar := hV.1
  have hnorm : ‖pack1 (2 : ℝ) (0 : U11G.ES 16 2 →L[ℝ] U11G.VS 16)‖ ^ 2 = 4 := by
    rw [pack1_norm_sq]
    have hf0 : U11G.frob (0 : U11G.ES 16 2 →L[ℝ] U11G.VS 16) = 0 := by
      have h : U11G.frob (0 : U11G.ES 16 2 →L[ℝ] U11G.VS 16) ^ 2 = 0 := by
        rw [U11AD.frobG_sq_eq_sum (esProdBasis 16 2)]
        simp
      exact (pow_eq_zero_iff two_ne_zero).mp h
    rw [hf0]
    norm_num
  change ∑ _ : Unit, (1 : ℝ) *
      ‖pack1 (2 : ℝ) (0 : U11G.ES 16 2 →L[ℝ] U11G.VS 16)‖ ^ 2 ≤ 1 at hvar
  rw [Fintype.sum_unique, hnorm] at hvar
  norm_num at hvar

/-- Failing case 3: shifting the Step-1 reference and batch outputs to `pack1 1 0` (biased against
`seg.Θ = 0`) violates both `U11N18.NearMoMValid` and `U11N4.I_NearMoM` on `exExpOffset 0`. -/
theorem failing_nearMoM_unbiased :
    let B : U11N18.NearMoMBatches 16 2 (U11G.theta0 2 1)
        (U11N18.varpiOf 2 (U11G.theta0 2 1)) (1 / 4) :=
      { trivialNearBatches (by norm_num) le_rfl theta0_two_one_pos with
        Z1 := fun _ => pack1 (1 : ℝ) 0
        batches1 := fun _ _ _ => pack1 (1 : ℝ) 0
        batchLaw1 := fun _ => Measure.dirac (fun _ => pack1 (1 : ℝ) 0)
        batchLaw1_prob := fun _ => ⟨Measure.dirac_apply_of_mem (Set.mem_univ _)⟩ }
    let NM := U11N18.nearOrthModelOf (U11N18.exExpOffset 0)
      (U11N18.exExpOffset_DerivF 0) (U11N18.exExpOffset_EGE 0) (U11N18.exExpOffset_KG 0)
      (U11G.theta0 2 1) 1 (1 / 4) B
    ¬ U11N18.NearMoMValid B NM.seg.Θ NM.seg.W NM.Gm ∧
    ¬ U11N4.I_NearMoM NM.wt NM.Good (1 / 4) := by
  intro B NM
  have hnotV : ¬ U11N18.NearMoMValid B NM.seg.Θ NM.seg.W NM.Gm := by
    rintro ⟨_, ⟨hmeanΘ, _⟩, _⟩
    have hΘ : NM.seg.Θ = 0 := U11N18.exExpOffset_slotModel_Θ 0
    rw [hΘ] at hmeanΘ
    change toΘ (∑ _ : Unit, (1 : ℝ) •
        pack1 (1 : ℝ) (0 : U11G.ES 16 2 →L[ℝ] U11G.VS 16)) = 1 * 0 at hmeanΘ
    rw [Fintype.sum_unique, one_smul, toΘ_pack1] at hmeanΘ
    norm_num at hmeanΘ
  have hnotI : ¬ U11N4.I_NearMoM NM.wt NM.Good (1 / 4) := by
    intro hI
    have hnotG : ¬ NM.Good () := by
      rintro ⟨h1, _, _⟩
      have hΘ : NM.seg.Θ = 0 := U11N18.exExpOffset_slotModel_Θ 0
      have hθ0_eq : NM.θ0 = U11G.theta0 2 1 := by
        unfold U11N4.NearOrthModel.θ0
        exact U11N18.theta0_varpiOf (N := 2) le_rfl theta0_two_one_pos
      have hhb : 0 < U11M8.momBatchSize B.v1 B.ε1 := U11N3.momBatchSize_pos B.hv1 B.hε1
      have hhm : 0 < U11M8.momNumBatches ((1 / 4 : ℝ) / 3) :=
        U11N3.momNumBatches_pos (by norm_num) (by norm_num)
      have hΘ' : NM.Θ' () = 1 := by
        change (1 : ℝ)⁻¹ * toΘ (U11M8.medOfMeans B.ε1
          (fun _ => U11M8.batchMean (fun _ => pack1 (1 : ℝ) 0))) = 1
        simp_rw [U11N3.batchMean_const hhb]
        rw [U11N3.medOfMeans_const hhm B.hε1.le, toΘ_pack1]
        norm_num
      rw [hΘ', hΘ, hθ0_eq, sub_zero, abs_one] at h1
      have hhh : (1 : ℝ) ≤ U11G.hh 2 := U11N4.one_le_hh (by norm_num)
      have hθle : U11G.theta0 2 1 ≤ 1 := by
        unfold U11G.theta0
        have h2h : (2 : ℝ) ≤ 2 * U11G.hh 2 := by linarith
        have hdiv : 1 / (2 * U11G.hh 2) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) h2h
        have hnn : 0 ≤ 1 / (2 * U11G.hh 2) := by positivity
        nlinarith
      unfold U11F.eps2 at h1
      norm_num at h1
      linarith
    unfold U11N4.I_NearMoM at hI
    change ∑ ω : Unit, (if NM.Good ω then (0 : ℝ) else 1) ≤ 1 / 4 at hI
    rw [Fintype.sum_unique] at hI
    simp only [hnotG, ite_false] at hI
    norm_num at hI
  exact ⟨hnotV, hnotI⟩

/-- Failing case 4: when `batchLaw1` is concentrated on `pack1 1 0` while the reference law is
concentrated on `0`, the per-batch statistical distance is `1 > 1 / 8`, so `NearMoMValid` fails. -/
theorem failing_nearMoM_batch_sd :
    let B : U11N18.NearMoMBatches 16 2 (U11G.theta0 2 1)
        (U11N18.varpiOf 2 (U11G.theta0 2 1)) (1 / 4) :=
      { trivialNearBatches (by norm_num) le_rfl theta0_two_one_pos with
        batches1 := fun _ _ _ => pack1 (1 : ℝ) 0
        batchLaw1 := fun _ => Measure.dirac (fun _ => pack1 (1 : ℝ) 0)
        batchLaw1_prob := fun _ => ⟨Measure.dirac_apply_of_mem (Set.mem_univ _)⟩ }
    ¬ U11N18.NearMoMValid B
      (U11N11.slotModel_of_experiment (U11N18.exExpOffset 0)
        (U11N18.exExpOffset_DerivF 0) (U11N18.exExpOffset_EGE 0)
        (U11N18.exExpOffset_KG 0)).Θ
      (U11N11.slotModel_of_experiment (U11N18.exExpOffset 0)
        (U11N18.exExpOffset_DerivF 0) (U11N18.exExpOffset_EGE 0)
        (U11N18.exExpOffset_KG 0)).W
      (U11N18.GmOfExp (U11N18.exExpOffset 0) 1) := by
  intro B hV
  have hsd := hV.2.2.1
  have hm : 0 < U11M8.momNumBatches ((1 / 4 : ℝ) / 3) :=
    U11N3.momNumBatches_pos (by norm_num) (by norm_num)
  have hb : 0 < U11M8.momBatchSize B.v1 B.ε1 := U11N3.momBatchSize_pos B.hv1 B.hε1
  set z0 : Fin (U11M8.momBatchSize B.v1 B.ε1) → U11M8.Euc (d1 16 2) := fun _ => 0
  set z1 : Fin (U11M8.momBatchSize B.v1 B.ε1) → U11M8.Euc (d1 16 2) := fun _ => pack1 (1 : ℝ) 0
  have hne : z1 ≠ z0 := by
    intro h
    have h0 := congrArg (fun f => toΘ (f ⟨0, hb⟩)) h
    simp [z0, z1, toΘ_pack1, toΘ_zero] at h0
  have hA : MeasurableSet ({z0} : Set _) := measurableSet_singleton z0
  have h1 := hsd ⟨0, hm⟩ {z0} hA
  have href : U11N3.finLaw B.refW1 B.Z1 = Measure.dirac (0 : U11M8.Euc (d1 16 2)) :=
    U11N3.finLaw_const B.refW1_nonneg B.refW1_sum 0
  have hpi :
      (Measure.pi fun _ : Fin (U11M8.momBatchSize B.v1 B.ε1) => U11N3.finLaw B.refW1 B.Z1) =
        Measure.dirac z0 := by
    simp_rw [href]
    exact U11N3.pi_dirac z0
  rw [hpi] at h1
  change |(Measure.dirac z1).real {z0} - (Measure.dirac z0).real {z0}| ≤ 1 / 8 at h1
  have hd0 : (Measure.dirac z0).real {z0} = 1 := by
    rw [Measure.real, Measure.dirac_apply' z0 hA, Set.indicator_of_mem (Set.mem_singleton z0),
      Pi.one_apply, ENNReal.toReal_one]
  have hd1 : (Measure.dirac z1).real {z0} = 0 := by
    rw [Measure.real, Measure.dirac_apply' z1 hA,
      Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff] using hne), ENNReal.toReal_zero]
  rw [hd0, hd1] at h1
  norm_num at h1

private lemma two_le_momNumBatches_one_twelfth :
    2 ≤ U11M8.momNumBatches ((1 / 4 : ℝ) / 3) := by
  unfold U11M8.momNumBatches
  have hexp1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have h := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have hexp2 : Real.exp (1 / 2) ≤ 2 := by
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ Real.exp (-1 / 2) * Real.exp (1 / 2) :=
      mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le
    rw [← Real.exp_add] at hmul
    norm_num at hmul
    linarith
  have hlog : (1 / 2 : ℝ) < Real.log (1 / ((1 / 4 : ℝ) / 3)) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith
  have h16 : (1 : ℝ) < 32 * Real.log (1 / ((1 / 4 : ℝ) / 3)) := by linarith
  have hlt : 1 < Nat.ceil (32 * Real.log (1 / ((1 / 4 : ℝ) / 3))) :=
    Nat.lt_ceil.mpr (by simpa using h16)
  omega

/-- Failing case 5: when all batches share the same fair-coin draw `ω : Bool` (perfectly correlated
instead of independent), `finLaw B.wt B.batches1 ≠ Measure.pi B.batchLaw1`, so `NearMoMValid`
fails. -/
theorem failing_nearMoM_not_indep :
    let b1 : ℕ := U11M8.momBatchSize 1 (ε1Of 16 (U11G.theta0 2 1))
    let c0 : Fin b1 → U11M8.Euc (d1 16 2) := fun _ => 0
    let c1 : Fin b1 → U11M8.Euc (d1 16 2) := fun _ => pack1 (1 : ℝ) 0
    let B : U11N18.NearMoMBatches 16 2 (U11G.theta0 2 1)
        (U11N18.varpiOf 2 (U11G.theta0 2 1)) (1 / 4) :=
      { Ω := Bool
        fin := inferInstance
        wt := fun _ => 1 / 2
        wt_nonneg := fun _ => by norm_num
        wt_sum := by simp only [Fintype.sum_bool]; norm_num
        d1 := d1 16 2
        v1 := 1
        ε1 := ε1Of 16 (U11G.theta0 2 1)
        scale1 := 1
        hv1 := one_pos
        hε1 := ε1Of_pos (by norm_num) theta0_two_one_pos
        scale1_pos := one_pos
        hε1_bd := three_mul_ε1Of_le
        toΘ := toΘ
        toW := toW
        toΘ_lip := toΘ_lip
        toW_lip := toW_lip
        refW1 := fun _ => 1 / 2
        refW1_nonneg := fun _ => by norm_num
        refW1_sum := by simp only [Fintype.sum_bool]; norm_num
        Z1 := fun _ => 0
        batches1 := fun b _ => if b then c0 else c1
        batchLaw1 := fun _ => U11N3.finLaw (fun _ : Bool => (1 / 2 : ℝ)) (fun b => if b then c0 else c1)
        batchLaw1_prob := fun _ =>
          U11N3.finLaw_isProbabilityMeasure (fun _ => by norm_num)
            (by simp only [Fintype.sum_bool]; norm_num) _
        d2 := d2 16
        v2 := 1
        ε2 := ε2Of 16 2 (U11G.theta0 2 1)
        scale2 := 1
        hv2 := one_pos
        hε2 := ε2Of_pos (by norm_num) le_rfl theta0_two_one_pos
        scale2_pos := one_pos
        hε2_bd := three_mul_ε2Of_le
        toG := toG
        toG_lip := toG_lip
        refW2 := fun _ _ => 1 / 2
        refW2_nonneg := fun _ _ => by norm_num
        refW2_sum := fun _ => by simp only [Fintype.sum_bool]; norm_num
        Z2 := fun _ _ => 0
        batches2 := fun _ _ _ _ => 0
        batchLaw2 := fun _ _ => Measure.dirac (fun _ => 0)
        batchLaw2_prob := fun _ _ => inferInstance }
    ¬ U11N18.NearMoMValid B
      (U11N11.slotModel_of_experiment (U11N18.exExpOffset 0)
        (U11N18.exExpOffset_DerivF 0) (U11N18.exExpOffset_EGE 0)
        (U11N18.exExpOffset_KG 0)).Θ
      (U11N11.slotModel_of_experiment (U11N18.exExpOffset 0)
        (U11N18.exExpOffset_DerivF 0) (U11N18.exExpOffset_EGE 0)
        (U11N18.exExpOffset_KG 0)).W
      (U11N18.GmOfExp (U11N18.exExpOffset 0) 1) := by
  intro b1 c0 c1 B hV
  have hindep := hV.2.2.2.1
  have hm2 : 2 ≤ U11M8.momNumBatches ((1 / 4 : ℝ) / 3) := two_le_momNumBatches_one_twelfth
  have hb1 : 0 < b1 := U11N3.momBatchSize_pos one_pos (ε1Of_pos (by norm_num) theta0_two_one_pos)
  have hc_ne : c1 ≠ c0 := by
    intro h
    have h0 := congrArg (fun f => toΘ (f ⟨0, hb1⟩)) h
    simp [c0, c1, toΘ_pack1, toΘ_zero] at h0
  set k0 : Fin (U11M8.momNumBatches ((1 / 4 : ℝ) / 3)) := ⟨0, by omega⟩
  set k1 : Fin (U11M8.momNumBatches ((1 / 4 : ℝ) / 3)) := ⟨1, by omega⟩
  have hk_ne : k0 ≠ k1 := by
    intro h
    have := congrArg Fin.val h
    simp [k0, k1] at this
  let s : Fin (U11M8.momNumBatches ((1 / 4 : ℝ) / 3)) → Set (Fin b1 → U11M8.Euc (d1 16 2)) :=
    fun k => if k = k0 ∨ k = k1 then {c0} else Set.univ
  have hs_meas : ∀ k, MeasurableSet (s k) := fun k => by
    dsimp only [s]
    split_ifs
    · exact measurableSet_singleton c0
    · exact MeasurableSet.univ
  have hrect : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs_meas
  have heval := congrArg (fun μ : Measure _ => μ.real (Set.univ.pi s)) hindep
  have hlhs : (U11N3.finLaw B.wt B.batches1).real (Set.univ.pi s) = 1 / 2 := by
    rw [U11N3.finLaw_real_apply B.wt_nonneg B.batches1 hrect]
    unfold U11Q.prob
    have ht : B.batches1 true ∈ Set.univ.pi s := by
      intro k _
      by_cases hk : k = k0 ∨ k = k1
      · simp [s, B, hk]
      · simp [s, B, hk]
    have hf : B.batches1 false ∉ Set.univ.pi s := by
      intro hmem
      have hk0 := hmem k0 (Set.mem_univ k0)
      simp [s, B, hc_ne] at hk0
    have hsum : ∑ ω : B.Ω, B.wt ω * U11Q.ind (B.batches1 ω ∈ Set.univ.pi s) =
        (1 / 2 : ℝ) * U11Q.ind (B.batches1 true ∈ Set.univ.pi s) +
          (1 / 2 : ℝ) * U11Q.ind (B.batches1 false ∈ Set.univ.pi s) := by
      change ∑ ω : Bool, (1 / 2 : ℝ) * U11Q.ind (B.batches1 ω ∈ Set.univ.pi s) = _
      exact Fintype.sum_bool _
    rw [hsum]
    simp only [U11Q.ind, ht, hf, ite_true, ite_false]
    norm_num
  have hrhs : (Measure.pi B.batchLaw1).real (Set.univ.pi s) = 1 / 4 := by
    have : ∀ k, IsProbabilityMeasure (B.batchLaw1 k) := B.batchLaw1_prob
    rw [Measure.real, Measure.pi_pi]
    have hfac : ∀ k, B.batchLaw1 k (s k) =
        ENNReal.ofReal (if k = k0 ∨ k = k1 then (1 / 2 : ℝ) else 1) := fun k => by
      change U11N3.finLaw (fun _ : Bool => (1 / 2 : ℝ)) (fun b => if b then c0 else c1) (s k) = _
      have hw : ∀ _ : Bool, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
      rw [U11N3.finLaw_apply hw _ (hs_meas k)]
      congr 1
      unfold U11Q.prob
      by_cases hk : k = k0 ∨ k = k1
      · simp [s, hk, U11Q.ind, hc_ne]
      · simp only [s, hk, ite_false, Set.mem_univ, U11Q.ind, ite_true, Fintype.sum_bool]
        norm_num
    simp_rw [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => by split_ifs <;> norm_num),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun k _ => by split_ifs <;> norm_num)]
    have hprod : ∏ k : Fin (U11M8.momNumBatches ((1 / 4 : ℝ) / 3)),
        (if k = k0 ∨ k = k1 then (1 / 2 : ℝ) else 1) = 1 / 4 := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => k = k0 ∨ k = k1)]
      have hfilt : Finset.univ.filter (fun k => k = k0 ∨ k = k1) = {k0, k1} := by
        ext k
        simp
      have h1 : ∏ k ∈ Finset.univ.filter (fun k => k = k0 ∨ k = k1),
          (if k = k0 ∨ k = k1 then (1 / 2 : ℝ) else 1) = 1 / 4 := by
        rw [hfilt, Finset.prod_pair hk_ne]
        simp only [show k0 = k0 ∨ k0 = k1 from Or.inl rfl,
          show k1 = k0 ∨ k1 = k1 from Or.inr rfl, ite_true]
        norm_num
      have h2 : ∏ k ∈ Finset.univ.filter (fun k => ¬ (k = k0 ∨ k = k1)),
          (if k = k0 ∨ k = k1 then (1 / 2 : ℝ) else 1) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hnk : ¬ (k = k0 ∨ k = k1) := (Finset.mem_filter.mp hk).2
        simp [hnk]
      rw [h1, h2, mul_one]
    exact hprod
  rw [hlhs, hrhs] at heval
  norm_num at heval

end U11N23

end
