import Mathlib
import U11N14_Fields
import U11N13_NonVac
import U11N2_NonVac

/-!
# Concrete non-vacuity instance and failing cases

Constructs a concrete decoder-round instance `nonvacData14` on `U11M3.stdLat` backed by
`U11N12.qIdeal`, `U11N12.zeroDecStd`, a symmetric three-error finite model `sym3Model`, and
offset-matching smooth slot models `smoothSegOf`, verifying all four derivations (`hF23b_of`,
`hBab_of`, `hMoM_of`, `hL213e_of`) together with `U11N13.failLe_of_roundData`.

Also constructs explicit failing cases where each structural hypothesis is violated and the
corresponding interface predicate fails:
* `failing_Fact23b_without_moment` (violation of `SlotConcLink`);
* `failing_Babai_without_gs_bound` (violation of `√S_cnt / m0 ≤ B`);
* `failing_MoM_without_unbiased_mean` (violation of `MoMLink`);
* `failing_Lemma213e_without_smooth` (violation of smoothness).
-/

noncomputable section

open Finset Classical MeasureTheory Real
open scoped ENNReal

namespace U11N14

/-! ## Symmetric three-error model on `ℝ^16` -/

/-- Symmetric three-error finite decoder model on one slot in `ℝ^16`: kept error `0` at `0` with
mass `U11N13.D0Std`, and bucket errors `1, 2` at `±e0_16` each with mass `(1 - U11N13.D0Std) / 2`. -/
@[reducible] def sym3Model : U11Q.DecoderModel 1 (U11G.VS 16) where
  W := Unit
  T := Unit
  Err := Fin 3
  μ := fun _ => 1
  ν := fun e => if e = 0 then U11N13.D0Std else (1 - U11N13.D0Std) / 2
  lam := fun _ _ _ => 1
  ev := fun e _ => if e = 0 then 0 else if e = 1 then U11N13.e0_16 else -U11N13.e0_16
  th := fun _ _ _ _ _ => 0
  A := fun _ _ _ _ _ => 0
  dec := fun _ x j => 0 - U11N1.np U11N13.b16 (0 - x j)
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  ν_nonneg := fun e => by
    by_cases h : e = 0
    · simp only [h, ite_true]
      exact U11N13.D0Std_nonneg
    · simp only [h, ite_false]
      linarith [U11N13.D0Std_le_one]
  ν_sum := by
    rw [Fin.sum_univ_three]
    have h1 : (1 : Fin 3) ≠ 0 := by decide
    have h2 : (2 : Fin 3) ≠ 0 := by decide
    simp only [h1, h2, ite_true, ite_false]
    ring
  lam_nonneg := fun _ _ _ => zero_le_one
  lam_sum := fun _ _ => by simp

lemma sym3Model_ev0 (j : Fin 1) : sym3Model.ev 0 j = 0 := by
  simp

/-- Error width for the slot-concentration witness of `sym3Model` at `d0 = 1000`, `N = 2`, `d = 1`,
`C1 = 2`, `κ = 20`. -/
def sErrNV : ℝ := 1000 / (2 * Real.sqrt ((2 * 1 : ℕ) : ℝ) * 20)

lemma sErrNV_ge_three : (3 : ℝ) ≤ sErrNV := by
  unfold sErrNV
  have h21 : ((2 * 1 : ℕ) : ℝ) = 2 := by norm_num
  rw [h21]
  have hsq2 : Real.sqrt 2 ≤ 2 := by
    calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hden_pos : 0 < 2 * Real.sqrt 2 * 20 := by positivity
  rw [le_div_iff₀ hden_pos]
  linarith

lemma sErrNV_pos : 0 < sErrNV := lt_of_lt_of_le (by norm_num) sErrNV_ge_three

/-- Concrete `SlotConcLink` witness for `sym3Model` at `f0 = 1/4` and `d0 = 1000`. -/
def sym3SlotConcLink : SlotConcLink sym3Model (1 / 4) 1000 where
  E := ℝ
  N_err := 2
  d_err := 1
  hN_err := le_rfl
  hd_err := le_rfl
  C1_err := 2
  κ_err := 20
  s_err := sErrNV
  hC1_err := le_rfl
  hκ_err := by norm_num
  hk_err := by
    have hlog : Real.log (40 * ((2 : ℕ) : ℝ) / (1 / 4 : ℝ)) ≤
        40 * ((2 : ℕ) : ℝ) / (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    norm_num at hlog ⊢
    linarith
  hs_err := rfl
  x := fun e => if e = 0 then (0 : ℝ) else if e = 1 then 1 else -1
  Sl := fun _ => U11E.lineSlot
  hev := fun e => by
    refine U11N2.tn_le_tripleNorm (S := 1) (N := 2) (d := 1) (by norm_num)
      (fun _ => U11E.lineSlot) (sym3Model.ev e) _ fun j => ?_
    rw [U11N2.lineSlot_slotSq, Real.sqrt_sq_eq_abs]
    by_cases h0 : e = 0
    · simp [sym3Model, h0]
    · by_cases h1 : e = 1
      · simp [sym3Model, h1, U11N13.norm_e0_16]
      · simp [sym3Model, h0, h1, U11N13.norm_e0_16]
  hF := by
    intro y
    rw [Fin.sum_univ_three]
    have h1 : (1 : Fin 3) ≠ 0 := by decide
    have h2 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    simp only [sym3Model, ite_true, h1, h2, h21, ite_false, Real.inner_apply]
    have e0 : 2 * Real.pi / sErrNV * (0 * y) = 0 := by ring
    have e1 : 2 * Real.pi / sErrNV * (1 * y) = 2 * Real.pi / sErrNV * y := by ring
    have e2 : 2 * Real.pi / sErrNV * (-1 * y) = -(2 * Real.pi / sErrNV * y) := by ring
    rw [e0, e1, e2, Real.exp_zero, mul_one]
    have hsum : U11N13.D0Std +
        (1 - U11N13.D0Std) / 2 * Real.exp (2 * Real.pi / sErrNV * y) +
        (1 - U11N13.D0Std) / 2 * Real.exp (-(2 * Real.pi / sErrNV * y)) =
        U11N13.D0Std + (1 - U11N13.D0Std) * Real.cosh (2 * Real.pi / sErrNV * y) := by
      rw [Real.cosh_eq]
      ring
    rw [hsum]
    have hcosh : Real.cosh (2 * Real.pi / sErrNV * y) ≤ Real.exp (Real.pi * ‖y‖ ^ 2) := by
      refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
      have hny : ‖y‖ ^ 2 = y ^ 2 := by simp
      rw [hny]
      have hs_sq_pos : 0 < sErrNV ^ 2 := sq_pos_of_pos sErrNV_pos
      have hs_sq_ge : (9 : ℝ) ≤ sErrNV ^ 2 := by nlinarith [sErrNV_ge_three]
      have hgoal : (2 * Real.pi / sErrNV * y) ^ 2 / 2 =
          (2 * Real.pi ^ 2 * y ^ 2) / sErrNV ^ 2 := by ring
      rw [hgoal, div_le_iff₀ hs_sq_pos]
      have hcoeff : 2 * Real.pi ^ 2 ≤ Real.pi * sErrNV ^ 2 := by
        calc 2 * Real.pi ^ 2 = Real.pi * (2 * Real.pi) := by ring
          _ ≤ Real.pi * sErrNV ^ 2 :=
            mul_le_mul_of_nonneg_left (by linarith [Real.pi_lt_four]) Real.pi_pos.le
      have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg y)
      linarith
    have hone : (1 : ℝ) ≤ Real.exp (Real.pi * ‖y‖ ^ 2) :=
      Real.one_le_exp (mul_nonneg Real.pi_pos.le (sq_nonneg _))
    have hd0 : 0 ≤ U11N13.D0Std := U11N13.D0Std_nonneg
    have hd1 : 0 ≤ 1 - U11N13.D0Std := by linarith [U11N13.D0Std_le_one]
    have ha : U11N13.D0Std ≤ U11N13.D0Std * Real.exp (Real.pi * ‖y‖ ^ 2) := by nlinarith
    have hb : (1 - U11N13.D0Std) * Real.cosh (2 * Real.pi / sErrNV * y) ≤
        (1 - U11N13.D0Std) * Real.exp (Real.pi * ‖y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcosh hd1
    linarith

/-- Concrete `RoundLinkNP` witness connecting `sym3Model` to `U11N12.zeroDecStd` under `qIdeal`. -/
def sym3RoundLinkNP :
    RoundLinkNP (d := 1) (U11N12.qIdeal U11M3.stdLat 1) sym3Model
      (fun _ => U11N12.zeroDecStd) 1 1000 10 where
  b := U11N13.b16
  hb := U11N13.hb16
  cos := fun _ _ => 0
  ev_cos := fun e _ => by
    by_cases h0 : e = 0
    · simp [sym3Model, h0]
    · by_cases h1 : e = 1
      · simp only [sym3Model, h0, h1, ite_false, ite_true, sub_zero]
        exact Submodule.subset_span ⟨(0 : Fin 1), rfl⟩
      · simp only [sym3Model, h0, h1, ite_false, sub_zero]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨(0 : Fin 1), rfl⟩)
  dec_def := fun _ _ _ => rfl
  bucket := fun e => e ≠ 0
  bucket_th := fun _ _ _ _ _ _ => le_rfl
  bucket_dec := fun e he h => by
    have h0 := congrFun h 0
    change (0 : U11G.VS 16) - U11N1.np U11N13.b16 (0 - 0) =
      (if e = 0 then 0 else if e = 1 then U11N13.e0_16 else -U11N13.e0_16) at h0
    simp only [sub_zero, U11N13.np16_zero, he, ite_false] at h0
    by_cases h1 : e = 1
    · simp only [h1, ite_true] at h0
      exact U11N13.e0_16_ne_zero h0.symm
    · simp only [h1, ite_false] at h0
      exact (neg_ne_zero.mpr U11N13.e0_16_ne_zero) h0.symm
  gv := fun _ => 0
  s_pos := one_pos
  gv_mem := fun _ _ => AddSubgroup.zero_mem _
  gv_inj := fun e e' he he' _ => by
    have h1 : e = 0 := not_ne_iff.mp he
    have h2 : e' = 0 := not_ne_iff.mp he'
    exact h1.trans h2.symm
  nu_ge := fun e he => by
    have h0 : e = 0 := not_ne_iff.mp he
    subst h0
    change U11N13.D0Std ≤ sym3Model.ν 0
    simp
  bucket_mass := by
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 : ¬ ((0 : Fin 3) ≠ 0) := not_not.mpr rfl
    have h1 : (1 : Fin 3) ≠ 0 := by decide
    have h2 : (2 : Fin 3) ≠ 0 := by decide
    rw [ite_eq_left h0, ite_eq_right (not_not.mpr h1), ite_eq_right (not_not.mpr h2),
      ite_eq_right h0, ite_eq_left h1, ite_eq_left h2]
    change 1 - (U11N13.D0Std + 0 + 0) ≤
      0 + (if (1 : Fin 3) = 0 then U11N13.D0Std else (1 - U11N13.D0Std) / 2) +
        (if (2 : Fin 3) = 0 then U11N13.D0Std else (1 - U11N13.D0Std) / 2)
    rw [ite_eq_right h1, ite_eq_right h2]
    linarith
  dec_succ := fun _ e _ => by
    rw [Finset.univ_unique, Finset.sum_singleton]
    change (1 : ℝ) * U11Q.ind _ ≤ U11N12.zeroDecStd.p 0
    rw [one_mul, U11N13.zeroDecStd_p_zero]
    exact U11Q.ind_le_one _

/-! ## Concrete `MoMLink` witness for `sym3Model` -/

/-- Per-stage median-of-means failure parameter for `nonvacData14`:
`(1 / 4) / (5 * (10 + 1) * 200)`. -/
def pMomNV : ℝ := (1 / 4 : ℝ) / (5 * (((10 : ℕ) : ℝ) + 1) * ((200 : ℕ) : ℝ))

lemma pMomNV_pos : 0 < pMomNV := by unfold pMomNV; norm_num
lemma pMomNV_lt_one : pMomNV < 1 := by unfold pMomNV; norm_num

/-- Median-of-means accuracy parameter `θ0 / 1200` for `nonvacData14`. -/
def epsMomNV : ℝ := U11G.theta0 2 1 / 1200

lemma epsMomNV_pos : 0 < epsMomNV := by
  unfold epsMomNV
  have := U11N4.theta0_pos
  positivity

/-- Zero-vector stage batches for `sym3Model` matching zero segment invariants. -/
def sym3StageBatches :
    U11N3.StageBatches (d := 1) sym3Model 1000 1 epsMomNV pMomNV 10 where
  scale := 1
  scale_pos := one_pos
  toTh := fun y => y 0
  toA := fun _ => 0
  toTh_lip := fun y z => by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) (0 : Fin 1)
  toA_lip := fun y z => by simp [norm_nonneg]
  refW := fun e _ _ _ y => U11N3.jointWeight sym3Model e y
  refW_nonneg := fun e _ _ _ y => U11N3.jointWeight_nonneg sym3Model e y
  refW_sum := fun e _ _ _ => U11N3.jointWeight_sum sym3Model e
  Z := fun _ _ _ _ _ => (0 : U11M8.Euc 1)
  batches := fun _ _ _ _ _ _ _ => (0 : U11M8.Euc 1)
  batchLaw := fun _ _ _ _ _ => Measure.dirac (fun _ => (0 : U11M8.Euc 1))
  batchLaw_prob := fun _ _ _ _ _ => inferInstance
  th_eq := fun _ _ _ _ _ _ _ _ _ => by
    have hp'0 : 0 < pMomNV / ((1 : ℕ) : ℝ) := by simpa using pMomNV_pos
    have hp'1 : pMomNV / ((1 : ℕ) : ℝ) < 1 := by simpa using pMomNV_lt_one
    have hb : 0 < U11M8.momBatchSize 1 epsMomNV := U11N3.momBatchSize_pos one_pos epsMomNV_pos
    have hm : 0 < U11M8.momNumBatches (pMomNV / ((1 : ℕ) : ℝ)) := U11N3.momNumBatches_pos hp'0 hp'1
    simp only [U11N3.batchMean_const hb, U11N3.medOfMeans_const hm epsMomNV_pos.le,
      PiLp.zero_apply, inv_one, one_mul]
  A_eq := fun _ _ _ _ _ _ _ _ _ => by simp

/-- Product stage decomposition for `sym3StageBatches` (singleton `W` and `T`). -/
def sym3StageSplit (e : sym3Model.Err) (i : ℕ) (j : Fin 1) :
    U11N3.StageSplit sym3StageBatches e i j where
  WBefore := Unit
  WBatch := Unit
  TBefore := Unit
  TBatch := Unit
  eW :=
    { toFun := fun _ => ((), fun _ => ())
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun ⟨(), _⟩ => Prod.ext rfl (funext fun _ => rfl) }
  eT :=
    { toFun := fun _ => ((), fun _ => ())
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun ⟨(), _⟩ => Prod.ext rfl (funext fun _ => rfl) }
  μBefore := fun _ => 1
  μBatch := fun _ _ => 1
  μBatch_nonneg := fun _ _ => zero_le_one
  μBatch_sum := fun _ => by simp
  μ_prod := fun _ => by simp
  xiBefore := fun _ => 0
  xi_eq := fun _ => U11N7.xiSeq_zero 1000 _ _ (fun _ _ => le_rfl) i
  lamBefore := fun _ _ => 1
  lamBatch := fun _ _ _ _ => 1
  lamBatch_nonneg := fun _ _ _ _ => zero_le_one
  lamBatch_sum := fun _ _ _ => by simp
  lam_prod := fun _ _ => by simp
  batchFn := fun _ _ _ _ => (0 : U11M8.Euc 1)
  batches_eq := fun _ _ _ _ => rfl
  batchLaw_eq := fun _ _ => by
    change Measure.dirac (fun _ => (0 : U11M8.Euc 1)) =
      U11N3.finLaw (fun _ : Unit × Unit => (1 : ℝ) * 1) (fun _ _ => (0 : U11M8.Euc 1))
    exact (U11N3.finLaw_const (fun _ => by norm_num) (by simp)
      (fun _ => (0 : U11M8.Euc 1))).symm

/-- Concrete `MoMLink` witness for `sym3Model` with zero segment invariants. -/
def sym3MoMLink :
    MoMLink sym3Model (U11G.theta0 2 1) 1000 pMomNV
      (fun _ _ _ => 0) (fun _ _ _ => 0) 10 where
  d_mom := 1
  v_mom := 1
  ε_mom := epsMomNV
  B := sym3StageBatches
  hv := one_pos
  hε := epsMomNV_pos
  hε3 := by
    change 3 * (U11G.theta0 2 1 / 1200) ≤ 1 * (U11G.theta0 2 1 / 400)
    linarith
  hsplit := fun e _ i _ j => ⟨sym3StageSplit e i j⟩
  hvar := fun _ _ _ _ _ _ _ _ => by
    simp [U11N3.StageBatches.secondMomentZ, sym3StageBatches]
  hmean := fun _ _ _ _ _ _ _ _ => by
    simp [U11N3.StageBatches.meanZ, sym3StageBatches]
  hbatch := fun e _ i _ j x _ _ k A _ => by
    have hlaw : U11N3.finLaw (sym3StageBatches.refW e i j x) (sym3StageBatches.Z e i j x) =
        Measure.dirac (0 : U11M8.Euc 1) :=
      U11N3.finLaw_const (sym3StageBatches.refW_nonneg e i j x)
        (sym3StageBatches.refW_sum e i j x) (0 : U11M8.Euc 1)
    have hpi : (Measure.pi fun _ : Fin (U11M8.momBatchSize 1 epsMomNV) =>
        U11N3.finLaw (sym3StageBatches.refW e i j x) (sym3StageBatches.Z e i j x)) =
        Measure.dirac (fun _ => (0 : U11M8.Euc 1)) := by
      simp_rw [hlaw]
      exact U11N3.pi_dirac (fun _ => (0 : U11M8.Euc 1))
    rw [hpi]
    change |(Measure.dirac (fun _ => (0 : U11M8.Euc 1))).real A -
        (Measure.dirac (fun _ => (0 : U11M8.Euc 1))).real A| ≤ 1 / 8
    rw [sub_self, abs_zero]
    norm_num

/-! ## Smooth slot models for arbitrary offsets in `ℝ^16` -/

/-- Canonical embedding `v ↦ (v, 0)` of `VS 16` into `ES 16 2`. -/
def inl16 : U11G.VS 16 →L[ℝ] U11G.ES 16 2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (U11G.VS 16) (U11G.RN 2)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ (U11G.VS 16) (U11G.RN 2)

lemma inl16_apply (v : U11G.VS 16) : inl16 v = WithLp.toLp 2 (v, (0 : U11G.RN 2)) := rfl

lemma adjoint_inl16_apply (x : U11G.ES 16 2) :
    ContinuousLinearMap.adjoint inl16 x = (WithLp.ofLp x).1 := by
  refine ext_inner_left ℝ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inl16_apply, WithLp.prod_inner_apply]
  simp

/-- Unit slot vector `(0, eEx)` in `ES 16 2`. -/
def e0_16E : U11G.ES 16 2 := WithLp.toLp 2 ((0 : U11G.VS 16), U11G.eEx)

lemma projE_inl16 (u0 : U11G.VS 16) : U11G.projE (inl16 u0) = 0 := by
  unfold U11G.projE
  rw [Submodule.starProjection_apply_eq_zero_iff]
  intro w hw
  obtain ⟨y, rfl⟩ := hw
  simp [U11G.embR, inl16_apply, WithLp.prod_inner_apply]

lemma inner_inl16_e0 (u0 : U11G.VS 16) : inner ℝ (inl16 u0) e0_16E = 0 := by
  simp [inl16_apply, e0_16E, WithLp.prod_inner_apply]

lemma inner_e0_e0 : inner ℝ e0_16E e0_16E = 1 := by
  rw [WithLp.prod_inner_apply]
  simp [e0_16E, U11G.eEx]

/-- Symmetric off-diagonal rank-two operator pairing `e0_16E` and `inl16 u0`. -/
def offDiag16 (u0 : U11G.VS 16) : U11G.ES 16 2 →L[ℝ] U11G.ES 16 2 :=
  (innerSL ℝ e0_16E).smulRight (inl16 u0) + (innerSL ℝ (inl16 u0)).smulRight e0_16E

lemma offDiag16_sa (u0 : U11G.VS 16) : IsSelfAdjoint (offDiag16 u0) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, offDiag16, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (inl16 u0) x, real_inner_comm e0_16E x]
  ring

lemma projE_comp_offDiag16 (u0 : U11G.VS 16) :
    U11G.projE ∘L offDiag16 u0 = (innerSL ℝ (inl16 u0)).smulRight e0_16E := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, offDiag16, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_add, map_smul,
    projE_inl16, smul_zero, zero_add]
  exact congrArg (inner ℝ (inl16 u0) x • ·) U11G.projE_e0

lemma projE_comp_offDiag16_comp_projE (u0 : U11G.VS 16) :
    U11G.projE ∘L offDiag16 u0 ∘L U11G.projE = 0 := by
  ext x
  have h1 : (U11G.projE ∘L offDiag16 u0 ∘L U11G.projE) x =
      inner ℝ (inl16 u0) (U11G.projE x) • e0_16E := by
    change (U11G.projE ∘L offDiag16 u0) (U11G.projE x) = _
    rw [projE_comp_offDiag16]
    simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [h1]
  have h2 : inner ℝ (inl16 u0) (U11G.projE x) = 0 := by
    have hmem : U11G.projE x ∈ U11G.plane 16 2 :=
      Submodule.starProjection_apply_mem (U11G.plane 16 2) x
    obtain ⟨y, hy⟩ := hmem
    rw [← hy]
    simp [U11G.embR, inl16_apply, WithLp.prod_inner_apply]
  rw [h2, zero_smul]
  rfl

lemma trE_add (T₁ T₂ : U11G.ES 16 2 →L[ℝ] U11G.ES 16 2) :
    U11G.trE (T₁ + T₂) = U11G.trE T₁ + U11G.trE T₂ :=
  map_add (LinearMap.trace ℝ (U11G.ES 16 2)) T₁.toLinearMap T₂.toLinearMap

lemma trE_projE_comp_offDiag16 (u0 : U11G.VS 16) :
    U11G.trE (U11G.projE ∘L offDiag16 u0) = 0 := by
  rw [projE_comp_offDiag16]
  unfold U11G.trE
  have hlm : ((innerSL ℝ (inl16 u0)).smulRight e0_16E).toLinearMap =
      (innerSL ℝ (inl16 u0)).toLinearMap.smulRight e0_16E := by
    ext x
    simp [LinearMap.smulRight_apply]
  rw [hlm, LinearMap.trace_smulRight]
  exact inner_inl16_e0 u0

/-- Smooth, full-span slot model in dimension `16` with `N = 2` and arbitrary offset `u0`. -/
def smoothSegOf (u0 : U11G.VS 16) : U11G.SlotModel 16 2 where
  Ei := U11G.projE
  Pi := ContinuousLinearMap.id ℝ (U11G.VS 16)
  e := U11G.eEx
  u0 := u0
  K := inl16
  J := fun _ => 0
  Γ := fun μ => ((1 / U11G.hh 2) / 2) • U11G.projE +
      (((1 / U11G.hh 2) / 2) * Real.exp (-μ)) • offDiag16 u0
  t := fun _ => 1 / U11G.hh 2
  lnF := fun μ => (1 / U11G.hh 2) * μ
  lnF0 := fun μ => (1 / U11G.hh 2) * μ
  spanX := ⊤
  Smooth := True
  Ei_sa := U11G.projE_sa
  Ei_idem := U11G.projE_idem
  Ei_tr := U11G.trE_projE
  Pi_sa := U11G.id_sa
  Pi_idem := by ext; simp
  Ei_e := U11G.projE_e0
  e_norm := U11G.eEx_norm
  Γ_sa := fun μ => by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    have h1 : ∀ x y, inner ℝ (U11G.projE x) y = inner ℝ x (U11G.projE y) :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp U11G.projE_sa
    have h2 : ∀ x y, inner ℝ (offDiag16 u0 x) y = inner ℝ x (offDiag16 u0 y) :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (offDiag16_sa u0)
    intro x y
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, h1, h2]
  Γ_cont := by
    have hsc : ContinuousOn (fun μ : ℝ => ((1 / U11G.hh 2) / 2) * Real.exp (-μ))
        (Set.Icc 0 (U11G.hh 2)) :=
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
    exact continuousOn_const.add (hsc.smul continuousOn_const)
  J_cont := continuousOn_const
  t_def := fun μ => by
    rw [ContinuousLinearMap.comp_add, trE_add]
    have h2 : U11G.trE (U11G.projE ∘L
        ((((1 / U11G.hh 2) / 2) * Real.exp (-μ)) • offDiag16 u0)) = 0 := by
      rw [ContinuousLinearMap.comp_smul, U11G.trE_smul, trE_projE_comp_offDiag16, mul_zero]
    rw [h2, add_zero]
    exact (U11G.t_const (1 / U11G.hh 2)).symm
  EGE := fun μ _ => by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      U11G.projE_idem, U11G.projE_idem, projE_comp_offDiag16_comp_projE]
    ext x
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply, smul_zero, add_zero]
    exact congrArg (· • U11G.projE x) (by ring)
  KG := fun μ _ => by
    have hpe : U11G.projE e0_16E = e0_16E := U11G.projE_e0
    have hoff : offDiag16 u0 e0_16E = inl16 u0 := by
      unfold offDiag16
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, innerSL_apply_apply,
        inner_e0_e0, inner_inl16_e0, one_smul, zero_smul, add_zero]
    change ContinuousLinearMap.adjoint inl16
        ((((1 / U11G.hh 2) / 2) • U11G.projE +
          (((1 / U11G.hh 2) / 2) * Real.exp (-μ)) • offDiag16 u0) e0_16E) =
      ((1 / 2 : ℝ) * (1 / U11G.hh 2) * Real.exp (-μ)) • u0 +
        ContinuousLinearMap.adjoint (0 : U11G.VS 16 →L[ℝ] U11G.ES 16 2)
          ((((1 / U11G.hh 2) / 2) • U11G.projE +
            (((1 / U11G.hh 2) / 2) * Real.exp (-μ)) • offDiag16 u0) e0_16E)
    have h0 : ContinuousLinearMap.adjoint (0 : U11G.VS 16 →L[ℝ] U11G.ES 16 2)
        ((((1 / U11G.hh 2) / 2) • U11G.projE +
          (((1 / U11G.hh 2) / 2) * Real.exp (-μ)) • offDiag16 u0) e0_16E) = 0 := by
      simp
    rw [h0, add_zero]
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, hpe, hoff, map_add, map_smul, map_smul,
      adjoint_inl16_apply, adjoint_inl16_apply]
    simp only [e0_16E, inl16_apply, WithLp.ofLp_toLp, smul_zero, zero_add]
    exact congrArg (· • u0) (by ring)
  lnF_deriv := fun μ _ => by
    simpa using ((hasDerivAt_id μ).const_mul (1 / U11G.hh 2)).hasDerivWithinAt

lemma smoothSegOf_slotEmb_u0 (u0 : U11G.VS 16) :
    U11AD.slotEmb (smoothSegOf u0) ((smoothSegOf u0).Pi (smoothSegOf u0).u0) = u0 := by
  unfold U11AD.slotEmb
  change (Real.sqrt (((2 : ℕ) : ℝ) / 2) • ContinuousLinearMap.id ℝ (U11G.VS 16))
      ((ContinuousLinearMap.id ℝ (U11G.VS 16)) u0) = u0
  rw [show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.sqrt_one, one_smul]
  rfl

lemma smoothSegOf_b (u0 : U11G.VS 16) : (smoothSegOf u0).Prop209b 1 U11N4.epsNV := by
  intro μ _ w _
  have hJ : (smoothSegOf u0).J μ w = 0 := by simp [smoothSegOf]
  rw [hJ, map_zero, norm_zero]
  have := U11N4.epsNV_pos
  positivity

lemma smoothSegOf_c (u0 : U11G.VS 16) : (smoothSegOf u0).Prop209c 1 U11N4.epsNV := by
  intro _ μ _
  change |(1 / U11G.hh 2) * μ - (1 / U11G.hh 2) * μ| ≤ 3 * 1 * U11N4.epsNV
  rw [sub_self, abs_zero]
  have := U11N4.epsNV_pos
  positivity

lemma smoothSegOf_gap (u0 : U11G.VS 16) :
    (1 : ℝ) ≤ |(smoothSegOf u0).lnF0 (U11G.hh 2) - (smoothSegOf u0).lnF0 0| := by
  have h := U11G.hh2_ge
  have hne : U11G.hh 2 ≠ 0 := by positivity
  change (1 : ℝ) ≤ |(1 / U11G.hh 2) * U11G.hh 2 - (1 / U11G.hh 2) * 0|
  rw [mul_zero, sub_zero, one_div_mul_cancel hne]
  simp

/-- Algorithm 21.11 model wrapping `smoothSegOf u0`. -/
def smoothModelOf (u0 : U11G.VS 16) : U11N4.NearOrthModel 16 2 :=
  U11N4.mkModel (smoothSegOf u0) U11N4.GmA (U11N4.lnFendA (1 / U11G.hh 2))
    (smoothSegOf u0).Θ (smoothSegOf u0).W U11N4.GmA

/-! ## Joint concrete `DecoderRoundData` verifying all four field derivations -/

/-- Base decoder-round data on `U11M3.stdLat` backed by `sym3Model`, `U11N12.zeroDecStd`,
and smooth/non-smooth segment invariants controlled by `2 ≤ r`. -/
def nonvacData14Base :
    U11N12.DecoderRoundData U11M3.P0 U11M3.stdLat 1
      (U11N12.qIdeal U11M3.stdLat 1) 1 (U11G.VS 16) where
  step := id
  sOf := fun _ => 1
  rMin := 1
  hi := 10
  N := 1
  I := 10
  N1 := 200
  θ0 := U11G.theta0 2 1
  d0 := 1000
  B := 1
  q0 := 1 / 40
  f0 := 1 / 4
  ε0 := 1 / 4
  M := fun _ _ => sym3Model
  UOf := fun _ _ _ => U11N12.zeroDecStd
  Θs := fun r _ _ _ u => if 2 ≤ r then (smoothSegOf (u 0)).Θ else 0
  As := fun r _ _ _ u => if 2 ≤ r then U11AD.slotEmb (smoothSegOf (u 0)) (smoothSegOf (u 0)).A else 0
  nearP := fun _ => 1
  nearP_nonneg := fun _ => zero_le_one
  nearP_le_one := fun _ => le_rfl

/-- Algorithm 21.11 model family matching `nonvacData14Base`: smooth on `2 ≤ r`, non-smooth
otherwise. -/
def nonvacNM14 :
    (r : ℝ) → (S : U11M3.Sampler U11M3.stdLat) → ℕ → Fin 1 →
      (Fin 1 → U11G.VS 16) → U11N4.NearOrthModel 16 2 :=
  fun r _ _ j u => if 2 ≤ r then smoothModelOf (u j) else U11N13.goodModelOf (u j)

/-- Concrete decoder-round data equipped with `U11N13.segNearP` from `nonvacNM14`. -/
def nonvacData14 :
    U11N12.DecoderRoundData U11M3.P0 U11M3.stdLat 1
      (U11N12.qIdeal U11M3.stdLat 1) 1 (U11G.VS 16) :=
  U11N13.withNearP nonvacData14Base nonvacNM14

/-- Joint non-vacuity lemma: on the concrete instance `nonvacData14` backed by `sym3Model` and
`nonvacNM14`, all four structural derivations `hF23b_of`, `hBab_of`, `hMoM_of`, and `hL213e_of`
(together with `U11N13.failLe_of_roundData`) apply and yield the corresponding interface
predicates. -/
theorem nonvac_four_fields (S : U11M3.Sampler U11M3.stdLat) :
    U11N12.I_Fact23b (nonvacData14.M 1 S) nonvacData14.d0 nonvacData14.q0 ∧
    U11N12.I_Babai (nonvacData14.M 1 S) nonvacData14.B ∧
    U11N12.I_MoMFail (nonvacData14.M 1 S) nonvacData14.θ0 nonvacData14.d0
      (nonvacData14.ε0 / (5 * ((nonvacData14.I : ℝ) + 1) * (nonvacData14.N1 : ℝ)))
      (nonvacData14.Θs 1 S) (nonvacData14.As 1 S) nonvacData14.I ∧
    U11N12.I_Lemma213e nonvacData14.θ0 (nonvacData14.Θs 2 S) (nonvacData14.As 2 S) ∧
    U11N12.I_FailLe (nonvacData14.M 1 S)
      (fun a => (U11N12.qIdeal U11M3.stdLat 1).law (nonvacData14.UOf 1 S a))
      (U11M7.groupG U11M3.stdLat 1) (nonvacData14.sOf 1) nonvacData14.d0 nonvacData14.I := by
  have hN1 : 2 * Real.log (5 / nonvacData14.ε0) / nonvacData14.f0 ≤ (nonvacData14.N1 : ℝ) := by
    have hlog : Real.log (5 / (1 / 4 : ℝ)) ≤ 5 / (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    change 2 * Real.log (5 / (1 / 4 : ℝ)) / (1 / 4 : ℝ) ≤ ((200 : ℕ) : ℝ)
    norm_num at hlog ⊢
    linarith
  have hF23b : U11N12.I_Fact23b (nonvacData14.M 1 S) nonvacData14.d0 nonvacData14.q0 :=
    hF23b_of nonvacData14 1 S (by norm_num [nonvacData14, nonvacData14Base, U11N13.withNearP])
      (by norm_num [nonvacData14, nonvacData14Base, U11N13.withNearP])
      (by norm_num [nonvacData14, nonvacData14Base, U11N13.withNearP])
      (by norm_num [nonvacData14, nonvacData14Base, U11N13.withNearP])
      ⟨sym3SlotConcLink⟩
  have hBab : U11N12.I_Babai (nonvacData14.M 1 S) nonvacData14.B :=
    hBab_of (d := 1) nonvacData14 1 S one_pos sym3RoundLinkNP one_pos
      (fun i => by simp [sym3RoundLinkNP, U11N13.gs_b16, U11N13.norm_e0_16])
      (by simp [nonvacData14, nonvacData14Base, U11N13.withNearP])
  have hMoM : U11N12.I_MoMFail (nonvacData14.M 1 S) nonvacData14.θ0 nonvacData14.d0
      (nonvacData14.ε0 / (5 * ((nonvacData14.I : ℝ) + 1) * (nonvacData14.N1 : ℝ)))
      (nonvacData14.Θs 1 S) (nonvacData14.As 1 S) nonvacData14.I := by
    have h21 : ¬ ((2 : ℝ) ≤ 1) := by norm_num
    have hΘ1 : nonvacData14.Θs 1 S = fun _ _ _ => 0 := by
      funext _ _ _; simp [nonvacData14, nonvacData14Base, U11N13.withNearP, h21]
    have hA1 : nonvacData14.As 1 S = fun _ _ _ => 0 := by
      funext _ _ _; simp [nonvacData14, nonvacData14Base, U11N13.withNearP, h21]
    refine hMoM_of nonvacData14 1 S
      (by norm_num [nonvacData14, nonvacData14Base, U11N13.withNearP])
      (by norm_num [nonvacData14, nonvacData14Base, U11N13.withNearP])
      (by norm_num [nonvacData14, nonvacData14Base, U11N13.withNearP])
      (by norm_num [nonvacData14, nonvacData14Base, U11N13.withNearP])
      hN1 ?_
    rw [hΘ1, hA1]
    exact ⟨sym3MoMLink⟩
  have hL213e : U11N12.I_Lemma213e nonvacData14.θ0 (nonvacData14.Θs 2 S) (nonvacData14.As 2 S) := by
    have h22 : (2 : ℝ) ≤ 2 := le_rfl
    refine hL213e_of (C := 100000) (m' := 1) (ε' := U11N4.epsNV)
      nonvacData14 nonvacNM14 2 S le_rfl (by norm_num) le_rfl (by norm_num) one_pos
      U11N4.epsNV_pos
      (fun _ _ _ _ => by simp [nonvacNM14, smoothModelOf, U11N4.mkModel])
      (fun _ _ _ _ => by
        simp only [nonvacNM14, h22, ite_true, smoothModelOf, U11N4.mkModel]
        exact le_rfl)
      (fun _ j u _ => by
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [nonvacNM14, smoothModelOf, U11N4.mkModel, nonvacData14, nonvacData14Base,
            U11N13.withNearP]
        · simp [nonvacNM14, smoothModelOf, U11N4.mkModel, nonvacData14, nonvacData14Base,
            U11N13.withNearP]
        · simp [nonvacNM14, smoothModelOf, U11N4.mkModel, nonvacData14, nonvacData14Base,
            U11N13.withNearP]
        · simp only [nonvacNM14, h22, ite_true, smoothModelOf, U11N4.mkModel]
          exact smoothSegOf_slotEmb_u0 (u 0))
      (fun _ j u _ => by
        simp only [nonvacNM14, h22, ite_true, smoothModelOf, U11N4.mkModel]
        exact smoothSegOf_b (u j))
      (fun _ j u _ => by
        simp only [nonvacNM14, h22, ite_true, smoothModelOf, U11N4.mkModel]
        exact smoothSegOf_c (u j))
      (fun _ _ _ _ => by simp [nonvacNM14, smoothModelOf, U11N4.mkModel, smoothSegOf])
      (fun _ _ _ _ => by simp [nonvacNM14, smoothModelOf, U11N4.mkModel, smoothSegOf])
      (fun _ j u _ => by
        simp only [nonvacNM14, h22, ite_true, smoothModelOf, U11N4.mkModel]
        exact smoothSegOf_gap (u j))
  have hFail : U11N12.I_FailLe (nonvacData14.M 1 S)
      (fun a => (U11N12.qIdeal U11M3.stdLat 1).law (nonvacData14.UOf 1 S a))
      (U11M7.groupG U11M3.stdLat 1) (nonvacData14.sOf 1) nonvacData14.d0 nonvacData14.I :=
    U11N13.failLe_of_roundData (d := 1) nonvacData14 1 S one_pos ⟨sym3RoundLinkNP.toRoundLink⟩
  exact ⟨hF23b, hBab, hMoM, hL213e, hFail⟩

/-! ## Failing cases: violating each structural hypothesis refutes the conclusion -/

/-- One-error model in `ℝ^16` with deterministic large error `100 • e0_16`. -/
@[reducible] def bigErrModel16 : U11Q.DecoderModel 1 (U11G.VS 16) where
  W := Unit
  T := Unit
  Err := Unit
  μ := fun _ => 1
  ν := fun _ => 1
  lam := fun _ _ _ => 1
  ev := fun _ _ => (100 : ℝ) • U11N13.e0_16
  th := fun _ _ _ _ _ => 0
  A := fun _ _ _ _ _ => 0
  dec := fun _ _ _ => 0
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  ν_nonneg := fun _ => zero_le_one
  ν_sum := by simp
  lam_nonneg := fun _ _ _ => zero_le_one
  lam_sum := by simp

/-- Failing case for `hF23b_of`: `bigErrModel16` violates `I_Fact23b` at `d0 = 1, q0 = 1/10`, and
therefore admits no `SlotConcLink` witness at `f0 = 1, d0 = 1`. -/
theorem failing_Fact23b_without_moment :
    ¬ U11N12.I_Fact23b bigErrModel16 1 (1 / 10) ∧
    ¬ Nonempty (SlotConcLink bigErrModel16 1 1) := by
  have hnot : ¬ U11N12.I_Fact23b bigErrModel16 1 (1 / 10) := by
    intro h
    unfold U11N12.I_Fact23b U11Q.DecoderModel.Fact23b at h
    rw [Finset.univ_unique, Finset.sum_singleton] at h
    have hgt : (1 : ℝ) < U11Q.tn (bigErrModel16.ev ()) := by
      have h0 := U11Q.norm_le_tn (bigErrModel16.ev ()) (0 : Fin 1)
      have hn : ‖bigErrModel16.ev () 0‖ = 100 := by
        change ‖(100 : ℝ) • U11N13.e0_16‖ = 100
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), U11N13.norm_e0_16, mul_one]
      linarith
    have hind : U11Q.ind ((1 : ℝ) < U11Q.tn (bigErrModel16.ev ())) = 1 := by
      unfold U11Q.ind
      rw [ite_eq_left hgt]
    change (1 : ℝ) * U11Q.ind ((1 : ℝ) < U11Q.tn (bigErrModel16.ev ())) ≤ 1 / 10 at h
    rw [hind, mul_one] at h
    norm_num at h
  refine ⟨hnot, fun ⟨L⟩ => hnot ?_⟩
  let := L.instNACG
  let := L.instIPS
  exact U11N2.fact23b_of_slot_concentration bigErrModel16 L.x L.N_err L.d_err L.hN_err L.hd_err
    L.C1_err L.κ_err 1 1 L.s_err L.hC1_err L.hκ_err one_pos le_rfl one_pos L.hk_err L.hs_err
    L.Sl L.hev L.hF

/-- Failing case for `hBab_of`: on `sym3Model` with `b16 = (e0_16)` (orthogonalized norm `m0 = 1`),
taking `B = 1/2` violates `√1 / m0 ≤ B`, and `I_Babai sym3Model (1/2)` fails at `e = 0` and
`x = (3/4) • e0_16`. -/
theorem failing_Babai_without_gs_bound :
    ¬ (Real.sqrt ((1 : ℕ) : ℝ) / 1 ≤ (1 / 2 : ℝ)) ∧
    ¬ U11N12.I_Babai sym3Model (1 / 2) := by
  refine ⟨by norm_num, fun hBab => ?_⟩
  let x : Fin 1 → U11G.VS 16 := fun _ => (3 / 4 : ℝ) • U11N13.e0_16
  have hen : U11Q.en (sym3Model.ev 0 - x) < 1 / (2 * (1 / 2 : ℝ)) := by
    unfold U11Q.en
    rw [Fin.sum_univ_one]
    have hsub : ‖(sym3Model.ev 0 - x) 0‖ = 3 / 4 := by
      rw [Pi.sub_apply, sym3Model_ev0]
      change ‖(0 : U11G.VS 16) - (3 / 4 : ℝ) • U11N13.e0_16‖ = 3 / 4
      rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num),
        U11N13.norm_e0_16, mul_one]
    rw [hsub]
    simp only [Nat.cast_one, div_one]
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  have heq := congrFun (hBab 0 x hen) 0
  have hnp : U11N1.np U11N13.b16 (0 - (3 / 4 : ℝ) • U11N13.e0_16) = -U11N13.e0_16 := by
    have hlat : -U11N13.e0_16 ∈ MlweJ.lat U11N13.b16 :=
      Submodule.neg_mem _ (Submodule.subset_span ⟨(0 : Fin 1), rfl⟩)
    refine (U11N1.np_spec U11N13.b16 U11N13.hb16).2.2 _ hlat _ fun i => ?_
    rw [U11N13.gs_b16, U11N13.norm_e0_16]
    have hdiff : (0 : U11G.VS 16) - (3 / 4 : ℝ) • U11N13.e0_16 - (-U11N13.e0_16) =
        (1 / 4 : ℝ) • U11N13.e0_16 := by
      calc (0 : U11G.VS 16) - (3 / 4 : ℝ) • U11N13.e0_16 - (-U11N13.e0_16)
          = (-(3 / 4 : ℝ)) • U11N13.e0_16 + (1 : ℝ) • U11N13.e0_16 := by
            rw [zero_sub, sub_neg_eq_add, neg_smul, one_smul]
        _ = (-(3 / 4 : ℝ) + 1) • U11N13.e0_16 := (add_smul _ _ _).symm
        _ = (1 / 4 : ℝ) • U11N13.e0_16 := by congr 1; norm_num
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), U11N13.norm_e0_16, mul_one]
    norm_num
  rw [sym3Model_ev0] at heq
  change (0 : U11G.VS 16) - U11N1.np U11N13.b16 (0 - (3 / 4 : ℝ) • U11N13.e0_16) = 0 at heq
  rw [hnp, zero_sub, neg_neg] at heq
  exact U11N13.e0_16_ne_zero heq

/-- One-point biased model in `ℝ^16` outputting `th = 1` against true invariant `Θs = 0`. -/
@[reducible] def biasedModel16 : U11Q.DecoderModel 1 (U11G.VS 16) where
  W := Unit
  T := Unit
  Err := Unit
  μ := fun _ => 1
  ν := fun _ => 1
  lam := fun _ _ _ => 1
  ev := fun _ _ => 0
  th := fun _ _ _ _ _ => 1
  A := fun _ _ _ _ _ => 0
  dec := fun _ _ _ => 0
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  ν_nonneg := fun _ => zero_le_one
  ν_sum := by simp
  lam_nonneg := fun _ _ _ => zero_le_one
  lam_sum := by simp

/-- Failing case for `hMoM_of`: `biasedModel16` violates `I_MoMFail` at `p = 1/2`, and therefore
admits no `MoMLink` witness. -/
theorem failing_MoM_without_unbiased_mean :
    ¬ U11N12.I_MoMFail biasedModel16 1 1 (1 / 2) (fun _ _ _ => 0) (fun _ _ _ => 0) 1 ∧
    ¬ Nonempty (MoMLink biasedModel16 1 1 (1 / 2) (fun _ _ _ => 0) (fun _ _ _ => 0) 1) := by
  have hnot : ¬ U11N12.I_MoMFail biasedModel16 1 1 (1 / 2) (fun _ _ _ => 0) (fun _ _ _ => 0) 1 := by
    intro h
    have h0 := h () (by rw [U11Q.tn_le_iff]; intro _; simp) 0 Nat.zero_lt_one 0
      (by rw [U11Q.tn_le_iff]; intro _; simp [U11Q.dd])
    unfold U11Q.prob at h0
    have huniq : ∀ f : Unit × Unit → ℝ, ∑ y : Unit × Unit, f y = f ((), ()) := fun f => by
      rw [Fintype.sum_prod_type]
      simp
    rw [huniq, huniq] at h0
    have hxi : U11Q.xiO 1 (fun i j (y : Unit × Unit) => biasedModel16.th i j y.1 () y.2)
        (fun i j (y : Unit × Unit) => biasedModel16.A i j y.1 () y.2) ((), ()) 0 = 0 := rfl
    have hnc : ¬ U11Q.CloseO 1 1 (fun _ _ _ => 0) (fun _ _ _ => 0) (biasedModel16.ev ())
        (fun i j (y : Unit × Unit) => biasedModel16.th i j y.1 () y.2)
        (fun i j (y : Unit × Unit) => biasedModel16.A i j y.1 () y.2) ((), ()) 0 0 := by
      rintro ⟨h1, _⟩
      change |(1 : ℝ) - 0| ≤ 1 / 400 at h1
      norm_num at h1
    have hind1 : U11Q.ind (U11Q.xiO 1
        (fun i j (y : Unit × Unit) => biasedModel16.th i j y.1 () y.2)
        (fun i j (y : Unit × Unit) => biasedModel16.A i j y.1 () y.2) ((), ()) 0 = 0 ∧
        ∃ j : Fin 1, ¬ U11Q.CloseO 1 1 (fun _ _ _ => 0) (fun _ _ _ => 0) (biasedModel16.ev ())
          (fun i j (y : Unit × Unit) => biasedModel16.th i j y.1 () y.2)
          (fun i j (y : Unit × Unit) => biasedModel16.A i j y.1 () y.2) ((), ()) 0 j) = 1 := by
      unfold U11Q.ind
      rw [ite_eq_left ⟨hxi, ⟨0, hnc⟩⟩]
    have hind2 : U11Q.ind (U11Q.xiO 1
        (fun i j (y : Unit × Unit) => biasedModel16.th i j y.1 () y.2)
        (fun i j (y : Unit × Unit) => biasedModel16.A i j y.1 () y.2) ((), ()) 0 = 0) = 1 := by
      unfold U11Q.ind
      rw [ite_eq_left hxi]
    change ((1 : ℝ) * 1) * U11Q.ind _ ≤ (1 / 2 : ℝ) * (((1 : ℝ) * 1) * U11Q.ind _) at h0
    rw [hind1, hind2] at h0
    norm_num at h0
  refine ⟨hnot, fun ⟨L⟩ => hnot ?_⟩
  exact U11N3.momfail_of_stageSplit L.B L.hv L.hε (by norm_num) (by norm_num)
    L.hε3 L.hsplit L.hvar L.hmean L.hbatch

/-- Failing case for `hL213e_of`: without smoothness (`U11N2.exModelNS` has `Prop209b`,
`Prop209c`, full span, and the gap, but `¬ Smooth`), `I_Lemma213e` fails for the zero invariants. -/
theorem failing_Lemma213e_without_smooth :
    ¬ U11N2.exModelNS.Smooth ∧
    ¬ U11N12.I_Lemma213e (U11G.theta0 2 1)
      (fun _ (_ : Fin 1) (_ : Fin 1 → U11G.VS 16) => (0 : ℝ))
      (fun _ (_ : Fin 1) (_ : Fin 1 → U11G.VS 16) => (0 : U11G.VS 16)) := by
  refine ⟨U11N2.lemma213e_fails_without_smooth.2.2.2.2.1, fun h => ?_⟩
  have hdec := h 0 0 0 (by rw [U11Q.tn_le_iff]; intro _; simp)
  have hpos := U11N4.theta0_pos
  linarith [hdec.1]

end U11N14

end
