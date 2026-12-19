import Mathlib
import U11N13_FailLe
import U11N13_NearR2
import U11N12_NonVac
import U11N4_NonVac

/-!
# Concrete non-vacuity instances and failing case

Constructs a joint instance `nonvacData` on `U11M3.stdLat` backed by `U11N12.qIdeal`,
`U11N12.zeroDecStd`, and the Algorithm 21.11 models `goodModelOf` (extending `U11N4.goodModel`
to arbitrary offsets), verifying both `failLe_of_roundData` and `R2_of_nearProb` on a reachable
non-decodable segment. Also constructs `failing_decoder_exceeds_model`, where the realized
decoder `U11N12.halfDecStd` has failure probability strictly exceeding that of `zeroModel`,
refuting both `U11N12.I_FailLe` and `I_RoundDataLink`.
-/

noncomputable section

open Finset Classical

namespace U11N13

/-! ## Lattice basis and nearest-plane rounding in `ℝ^16` -/

/-- First standard basis vector in `ℝ^16`. -/
def e0_16 : U11G.VS 16 := EuclideanSpace.single (0 : Fin 16) (1 : ℝ)

lemma norm_e0_16 : ‖e0_16‖ = 1 := by
  simp [e0_16]

lemma e0_16_ne_zero : e0_16 ≠ 0 := by
  intro h
  have := norm_e0_16
  rw [h, norm_zero] at this
  norm_num at this

/-- One-vector basis `(e0_16)` in `ℝ^16`. -/
def b16 : Fin 1 → U11G.VS 16 := fun _ => e0_16

lemma hb16 : LinearIndependent ℝ b16 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_one] at hg
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hnorm : ‖g 0 • b16 0‖ = 0 := by rw [hg, norm_zero]
  change ‖g 0 • e0_16‖ = 0 at hnorm
  rw [norm_smul, norm_e0_16, mul_one, Real.norm_eq_abs, abs_eq_zero] at hnorm
  exact hnorm

lemma gs_b16 (i : Fin 1) : InnerProductSpace.gramSchmidt ℝ b16 i = e0_16 := by
  rw [InnerProductSpace.gramSchmidt_def]
  have : Finset.Iio i = ∅ := by
    ext j
    simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt]
    exact le_of_eq (Subsingleton.elim _ _)
  simp [this, b16]

lemma np16_zero : U11N1.np b16 0 = 0 := by
  have hNP := U11N12.adapt_NP b16 hb16
  exact hNP.2.2 0 (Submodule.zero_mem _) 0 fun i => by
    rw [gs_b16, norm_e0_16, sub_zero, norm_zero]
    norm_num

/-! ## Concrete model and `RoundLink` on `U11M3.stdLat` -/

/-- Discrete Gaussian mass at `0` on `groupG stdLat 1` at width `1`. -/
def D0Std : ℝ := (U11M2.dGauss 1 (U11M7.groupG U11M3.stdLat 1) 0).toReal

lemma D0Std_nonneg : 0 ≤ D0Std := ENNReal.toReal_nonneg

lemma D0Std_le_one : D0Std ≤ 1 := by
  let : DiscreteTopology (U11M7.groupG U11M3.stdLat 1) :=
    U11M7.scaledDual_discrete U11M3.stdLat.isLat_L 1 one_pos
  have h1 := U11N7.dGauss_le_one (G := U11M7.groupG U11M3.stdLat 1) (s := 1) one_pos
    ⟨0, AddSubgroup.zero_mem _⟩
  simpa [D0Std] using ENNReal.toReal_mono ENNReal.one_ne_top h1

lemma zeroDecStd_p_zero : U11N12.zeroDecStd.p 0 = 1 := by
  simp [U11M2.Decoder.p, U11N12.zeroDecStd]

/-- Finite decoder model on one slot in `ℝ^16`: kept error `false` at `0` with mass `D0Std`,
and bucket error `true` at `e0_16` with mass `1 - D0Std`. -/
@[reducible] def nonvacModel : U11Q.DecoderModel 1 (U11G.VS 16) where
  W := Unit
  T := Unit
  Err := Bool
  μ := fun _ => 1
  ν := fun b => if b then 1 - D0Std else D0Std
  lam := fun _ _ _ => 1
  ev := fun b _ => if b then e0_16 else 0
  th := fun _ _ _ _ _ => 0
  A := fun _ _ _ _ _ => 0
  dec := fun _ x j => 0 - U11N1.np b16 (0 - x j)
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  ν_nonneg := fun b => by
    cases b
    · simpa using D0Std_nonneg
    · simp only [ite_true]; linarith [D0Std_le_one]
  ν_sum := by
    rw [Fintype.sum_bool]
    simp
  lam_nonneg := fun _ _ _ => zero_le_one
  lam_sum := fun _ _ => by simp

/-- Concrete `RoundLink` connecting `nonvacModel` to `U11N12.zeroDecStd` under `qIdeal`. -/
def nonvacRoundLink :
    RoundLink (d := 1) (U11N12.qIdeal U11M3.stdLat 1) nonvacModel
      (fun _ => U11N12.zeroDecStd) 1 1 1 where
  b := b16
  np := U11N1.np b16
  hNP := U11N12.adapt_NP b16 hb16
  cos := fun _ _ => 0
  ev_cos := fun e _ => by
    cases e
    · change (if (false : Bool) then e0_16 else 0) - 0 ∈ MlweJ.lat b16
      simp
    · change (if (true : Bool) then e0_16 else 0) - 0 ∈ MlweJ.lat b16
      simp only [ite_true, sub_zero]
      exact Submodule.subset_span ⟨(0 : Fin 1), rfl⟩
  dec_def := fun _ _ _ => rfl
  bucket := fun b => b = true
  bucket_th := fun _ _ _ _ _ _ => le_rfl
  bucket_dec := fun e he h => by
    subst he
    have h0 := congrFun h 0
    change (0 : U11G.VS 16) - U11N1.np b16 (0 - 0) = if (true : Bool) then e0_16 else 0 at h0
    simp only [sub_zero, np16_zero, ite_true] at h0
    exact e0_16_ne_zero h0.symm
  gv := fun _ => 0
  s_pos := one_pos
  gv_mem := fun _ _ => AddSubgroup.zero_mem _
  gv_inj := fun e e' he he' _ => by
    cases e <;> cases e'
    · rfl
    · exact absurd rfl he'
    · exact absurd rfl he
    · rfl
  nu_ge := fun e he => by
    cases e
    · change D0Std ≤ if (false : Bool) then 1 - D0Std else D0Std
      simp
    · exact absurd rfl he
  bucket_mass := by
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_bool, Fintype.sum_bool]
    rw [ite_eq_right (not_not.mpr (rfl : true = true)),
      ite_eq_left (Bool.false_ne_true : ¬(false = true)),
      ite_eq_left (rfl : true = true),
      ite_eq_right (Bool.false_ne_true : ¬(false = true)),
      zero_add, add_zero]
    change 1 - D0Std ≤ if (true : Bool) then 1 - D0Std else D0Std
    simp
  dec_succ := fun _ e _ => by
    rw [Finset.univ_unique, Finset.sum_singleton]
    change (1 : ℝ) * U11Q.ind _ ≤ U11N12.zeroDecStd.p 0
    rw [one_mul, zeroDecStd_p_zero]
    exact U11Q.ind_le_one _

/-! ## Concrete Algorithm 21.11 family and joint `DecoderRoundData` -/

/-- Non-decodable slot segment in dimension `16` with `N = 2` and arbitrary offset `u0`. -/
def segAOf (u0 : U11G.VS 16) : U11G.SlotModel 16 2 :=
  { U11N4.segA with
    u0 := u0
    KG := fun μ _ => by
      change ContinuousLinearMap.adjoint (0 : U11G.VS 16 →L[ℝ] U11G.ES 16 2)
          (((0 / 2 : ℝ) • U11G.projE) (WithLp.toLp 2 ((0 : U11G.VS 16), U11G.eEx))) =
        ((1 / 2 : ℝ) * 0 * Real.exp (-μ)) • (ContinuousLinearMap.id ℝ (U11G.VS 16)) u0 +
          ContinuousLinearMap.adjoint (0 : U11G.VS 16 →L[ℝ] U11G.ES 16 2)
            (((0 / 2 : ℝ) • U11G.projE) (WithLp.toLp 2 ((0 : U11G.VS 16), U11G.eEx)))
      simp }

lemma segAOf_Θ (u0 : U11G.VS 16) : (segAOf u0).Θ = 0 := U11N4.segA_Θ

lemma segAOf_A (u0 : U11G.VS 16) : (segAOf u0).A = 0 := by
  simp [U11G.SlotModel.A, segAOf, U11N4.segA, U11G.exModel]

lemma segAOf_slotEmb_A (u0 : U11G.VS 16) :
    U11AD.slotEmb (segAOf u0) (segAOf u0).A = 0 := by
  rw [segAOf_A, map_zero]

lemma segAOf_slotEmb_u0 (u0 : U11G.VS 16) :
    U11AD.slotEmb (segAOf u0) ((segAOf u0).Pi (segAOf u0).u0) = u0 := by
  unfold U11AD.slotEmb
  change (Real.sqrt (((2 : ℕ) : ℝ) / 2) • ContinuousLinearMap.id ℝ (U11G.VS 16))
      ((ContinuousLinearMap.id ℝ (U11G.VS 16)) u0) = u0
  rw [show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.sqrt_one, one_smul]
  rfl

/-- Exact Algorithm 21.11 model for `segAOf u0`. -/
def goodModelOf (u0 : U11G.VS 16) : U11N4.NearOrthModel 16 2 :=
  U11N4.mkModel (segAOf u0) U11N4.GmA (U11N4.lnFendA (1 / U11G.hh 2))
    (segAOf u0).Θ (segAOf u0).W U11N4.GmA

/-- Base decoder-round data on `U11M3.stdLat` prior to equipping `nearP`. -/
def nonvacDataBase :
    U11N12.DecoderRoundData U11M3.P0 U11M3.stdLat 1
      (U11N12.qIdeal U11M3.stdLat 1) 1 (U11G.VS 16) where
  step := id
  sOf := fun _ => 1
  rMin := 1
  hi := 10
  N := 1
  I := 1
  N1 := 1
  θ0 := U11G.theta0 2 1
  d0 := 1
  B := 1
  q0 := 0
  f0 := 1 / 4
  ε0 := 1 / 4
  M := fun _ _ => nonvacModel
  UOf := fun _ _ _ => U11N12.zeroDecStd
  Θs := fun _ _ _ _ _ => 0
  As := fun _ _ _ _ _ => 0
  nearP := fun _ => 1
  nearP_nonneg := fun _ => zero_le_one
  nearP_le_one := fun _ => le_rfl

/-- Algorithm 21.11 model family for `nonvacDataBase`. -/
def nonvacNM :
    (r : ℝ) → (S : U11M3.Sampler U11M3.stdLat) → ℕ → Fin 1 →
      (Fin 1 → U11G.VS 16) → U11N4.NearOrthModel 16 2 :=
  fun _ _ _ j u => goodModelOf (u j)

/-- Concrete decoder-round data equipped with `segNearP` from `nonvacNM`. -/
def nonvacData :
    U11N12.DecoderRoundData U11M3.P0 U11M3.stdLat 1
      (U11N12.qIdeal U11M3.stdLat 1) 1 (U11G.VS 16) :=
  withNearP nonvacDataBase nonvacNM

/-- A concrete reachable segment outcome of `decoderRoundSys nonvacData`. -/
def gNonvac : (U11N12.decoderRoundSys nonvacData).SegT :=
  ⟨1, U11M3.exactS U11M3.stdLat, ((), fun _ => (true, ()))⟩

lemma tn_nonvacModel_true : U11Q.tn (nonvacModel.ev true) = 1 := by
  apply le_antisymm
  · rw [U11Q.tn_le_iff]
    intro j
    change ‖if (true : Bool) then e0_16 else 0‖ ≤ 1
    simp [norm_e0_16]
  · have h := U11Q.norm_le_tn (nonvacModel.ev true) (0 : Fin 1)
    change ‖if (true : Bool) then e0_16 else 0‖ ≤ _ at h
    simpa [norm_e0_16] using h

lemma nonvacModel_ret_true : nonvacModel.Ret 1 1 () (true, ()) := by
  refine ⟨?_, ?_⟩
  · unfold U11Q.DecoderModel.Fl
    have hxi : nonvacModel.xi 1 () (true, ()) 1 = 0 :=
      U11N7.xiSeq_zero 1 _ _ (fun _ _ => le_rfl) 1
    rw [hxi]
    intro h
    have h0 := congrFun h 0
    change (0 : U11G.VS 16) - U11N1.np b16 (0 - 0) = if (true : Bool) then e0_16 else 0 at h0
    simp only [sub_zero, np16_zero, ite_true] at h0
    exact e0_16_ne_zero h0.symm
  · unfold U11Q.DecoderModel.Big
    rw [tn_nonvacModel_true]
    norm_num

lemma nonvacModel_segND_true :
    nonvacModel.SegND (U11G.theta0 2 1) 1 1 (fun _ _ _ => 0) (fun _ _ _ => 0) () (true, ()) := by
  refine ⟨0, Nat.zero_lt_one, ?_, ?_, fun i' hi' => absurd hi' (Nat.not_lt_zero i'), 0, ?_, ?_⟩
  · have hxi : U11Q.xiSeq 1 (fun i j => nonvacModel.th i j () true ())
        (fun i j => nonvacModel.A i j () true ()) 0 = 0 := rfl
    rw [hxi, sub_zero, tn_nonvacModel_true]
    norm_num [U11Q.dd]
  · have hxi : U11Q.xiSeq 1 (fun i j => nonvacModel.th i j () true ())
        (fun i j => nonvacModel.A i j () true ()) 1 = 0 :=
      U11N7.xiSeq_zero 1 _ _ (fun _ _ => le_rfl) 1
    rw [hxi, sub_zero, tn_nonvacModel_true]
    norm_num [U11Q.dd]
  · have hxi : U11Q.xiSeq 1 (fun i j => nonvacModel.th i j () true ())
        (fun i j => nonvacModel.A i j () true ()) 1 = 0 :=
      U11N7.xiSeq_zero 1 _ _ (fun _ _ => le_rfl) 1
    rw [hxi, sub_zero]
    change U11Q.dd 1 1 < ‖if (true : Bool) then e0_16 else 0‖
    simp only [ite_true, norm_e0_16, U11Q.dd]
    norm_num
  · rintro ⟨h1, _⟩
    have hpos := U11N4.theta0_pos
    linarith

/-- Joint non-vacuity instance for `failLe_of_roundData` and `R2_of_nearProb`: on `nonvacData`,
every round satisfies `U11N12.I_FailLe`, `U11N12.I_R2` holds at `ε0 = 1/4`, and `gNonvac` is an
actual reachable non-decodable segment with `1 - 1/4 <= nearP gNonvac`. -/
theorem nonvac_failLe_and_R2 :
    (∀ r S, U11N12.I_FailLe (nonvacData.M r S)
      (fun a => (U11N12.qIdeal U11M3.stdLat 1).law (nonvacData.UOf r S a))
      (U11M7.groupG U11M3.stdLat 1) (nonvacData.sOf r) nonvacData.d0 nonvacData.I) ∧
    U11N12.I_R2 (U11N12.decoderRoundSys nonvacData) (1 / 4) ∧
    (U11N12.decoderRoundSys nonvacData).result 1 (U11M3.exactS U11M3.stdLat)
      ((), fun _ => (true, ())) = .inr gNonvac ∧
    (U11N12.decoderRoundSys nonvacData).segBad gNonvac ∧
    1 - 1 / 4 ≤ (U11N12.decoderRoundSys nonvacData).nearP gNonvac := by
  have hFail : ∀ r S, U11N12.I_FailLe (nonvacData.M r S)
      (fun a => (U11N12.qIdeal U11M3.stdLat 1).law (nonvacData.UOf r S a))
      (U11M7.groupG U11M3.stdLat 1) (nonvacData.sOf r) nonvacData.d0 nonvacData.I :=
    fun r S => failLe_of_roundData (d := 1) nonvacData r S one_pos ⟨nonvacRoundLink⟩
  have hR2 : U11N12.I_R2 (U11N12.decoderRoundSys nonvacData) (1 / 4) := by
    refine R2_of_nearProb (m' := 1) (ε' := U11N4.epsNV) (C := 100000) (ρ := 1) (σmin := 1)
      nonvacData nonvacNM one_pos (by norm_num) (withNearP_eq nonvacDataBase nonvacNM)
      le_rfl le_rfl (by norm_num)
      (fun _ _ _ _ _ _ _ => one_pos)
      one_pos U11N4.epsNV_pos.le le_rfl
      (fun _ _ _ _ _ _ _ => le_rfl)
      (fun _ _ _ j u _ _ => ⟨rfl, segAOf_Θ (u j), segAOf_slotEmb_A (u j), segAOf_slotEmb_u0 (u j)⟩)
      (fun _ _ _ _ _ _ _ => le_rfl)
      (fun _ _ _ _ _ _ _ => le_rfl)
      (fun _ _ _ _ _ _ _ => U11N4.segA_gap)
      (fun _ _ _ _ _ _ _ => U11N4.segA_b)
      (fun _ _ _ _ _ _ _ _ b => U11N4.trace_GmA b)
      (fun _ _ _ _ _ _ _ _ b => by
        simp [nonvacNM, goodModelOf, U11N4.mkModel, U11N4.lnFendA, segAOf, U11N4.segA,
          U11G.exModel]
        have := U11N4.epsNV_pos
        positivity)
      (fun _ _ _ _ _ _ _ _ b w hw => by
        dsimp only [nonvacNM, goodModelOf, U11N4.mkModel]
        have hw0 : w = 0 := by
          simpa [nonvacNM, goodModelOf, U11N4.mkModel, segAOf, U11N4.segA] using hw
        subst hw0
        have h0 : U11N4.vecM (U11N4.GmA b) 0 = 0 := by ext k; simp [U11N4.vecM]
        rw [h0]
        simp)
      (fun _ _ _ j u _ _ => by
        unfold U11N4.I_NearMoM
        have hG : ∀ ω : (goodModelOf (u j)).Ω, (goodModelOf (u j)).Good ω := fun ω =>
          U11N4.good_of_exact (goodModelOf (u j)) ω rfl rfl (fun _ => rfl) one_pos
        simp only [nonvacNM, hG, ite_true, Finset.sum_const_zero]
        norm_num)
  have hres : (U11N12.decoderRoundSys nonvacData).result 1 (U11M3.exactS U11M3.stdLat)
      ((), fun _ => (true, ())) = .inr gNonvac := by
    have hex : ∃ _k : Fin nonvacData.N1,
        (nonvacData.M 1 (U11M3.exactS U11M3.stdLat)).Ret nonvacData.d0 nonvacData.I ()
          (true, ()) :=
      ⟨(0 : Fin 1), nonvacModel_ret_true⟩
    dsimp only [U11N12.decoderRoundSys]
    exact ite_eq_left hex
  have hbad : (U11N12.decoderRoundSys nonvacData).segBad gNonvac := by
    intro k _
    exact nonvacModel_segND_true
  exact ⟨hFail, hR2, hres, hbad, hR2 gNonvac hbad⟩

/-! ## Failing case: decoder failure probability exceeds model failure probability -/

/-- One-error finite decoder model whose single error is `0`, so its failure probability is `0`. -/
@[reducible] def zeroModel : U11Q.DecoderModel 1 (U11G.VS 16) where
  W := Unit
  T := Unit
  Err := Unit
  μ := fun _ => 1
  ν := fun _ => 1
  lam := fun _ _ _ => 1
  ev := fun _ _ => 0
  th := fun _ _ _ _ _ => 0
  A := fun _ _ _ _ _ => 0
  dec := fun _ x j => 0 - U11N1.np b16 (0 - x j)
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  ν_nonneg := fun _ => zero_le_one
  ν_sum := by simp
  lam_nonneg := fun _ _ _ => zero_le_one
  lam_sum := fun _ _ => by simp

lemma zeroModel_fail : zeroModel.fail 1 1 () = 0 := by
  unfold U11Q.DecoderModel.fail
  refine Finset.sum_eq_zero fun z _ => ?_
  have hnot : ¬ zeroModel.Fl 1 1 () z := by
    unfold U11Q.DecoderModel.Fl
    have hxi : zeroModel.xi 1 () z 1 = 0 :=
      U11N7.xiSeq_zero 1 _ _ (fun _ _ => le_rfl) 1
    rw [hxi]
    intro h
    apply h
    funext j
    change (0 : U11G.VS 16) - U11N1.np b16 (0 - 0) = 0
    rw [sub_zero, np16_zero, sub_zero]
  simp [U11Q.ind, hnot]

/-- Failing case for `I_FailLe`: the realized decoder `U11N12.halfDecStd` has failure probability
at least `1/2`, strictly exceeding `zeroModel.fail 1 1 () = 0`, so neither `U11N12.I_FailLe` nor
`I_RoundDataLink` can hold. -/
theorem failing_decoder_exceeds_model :
    zeroModel.fail 1 1 () <
      ((U11N12.qIdeal U11M3.stdLat 1).law U11N12.halfDecStd).f
        (U11M7.groupG U11M3.stdLat 1) 1 ∧
    ¬ U11N12.I_FailLe zeroModel
        (fun _ => (U11N12.qIdeal U11M3.stdLat 1).law U11N12.halfDecStd)
        (U11M7.groupG U11M3.stdLat 1) 1 1 1 ∧
    ∀ d : ℕ, ¬ I_RoundDataLink (d := d) (U11N12.qIdeal U11M3.stdLat 1)
        zeroModel (fun _ => U11N12.halfDecStd) 1 1 1 := by
  have hlt : zeroModel.fail 1 1 () <
      ((U11N12.qIdeal U11M3.stdLat 1).law U11N12.halfDecStd).f
        (U11M7.groupG U11M3.stdLat 1) 1 := by
    rw [zeroModel_fail]
    change 0 < U11N12.halfDecStd.f (U11M7.groupG U11M3.stdLat 1) 1
    unfold U11M2.Decoder.f
    linarith [U11N12.halfDecStd_S_pos_le.2]
  have hnotI : ¬ U11N12.I_FailLe zeroModel
      (fun _ => (U11N12.qIdeal U11M3.stdLat 1).law U11N12.halfDecStd)
      (U11M7.groupG U11M3.stdLat 1) 1 1 1 := by
    intro hI
    linarith [hI ()]
  exact ⟨hlt, hnotI, fun d hL => hnotI (failLe_of_roundLink zeroModel _ one_pos hL)⟩

end U11N13

end
