import Mathlib
import U11N35_Acc
import U11N20_Main

/-!
# A solver experiment with nonzero offset, `N = 2` and five samples

`expU v` is a `U11N22.SolverExp2 16 2` with slot offset `v` for `‖v‖ ≤ 1`, the acceptance
function `1/2 + 1/2 ∏ G(c (r_i + A v_i))` (not constant), `P_i = id`, the sample lattice
`(1/6) ℤ^16`, the smoothing sublattice `0`, and five samples. All fields are verified.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3 U11M6
open scoped RealInnerProductSpace ENNReal

namespace U11N35

/-! ## Bounds for `q` -/

lemma qf_pos (s : ℝ) : 0 < qf s := by unfold qf; have := Real.exp_pos (-(π * s ^ 2)); linarith

lemma qf_le_one (s : ℝ) : qf s ≤ 1 := by
  unfold qf
  have : Real.exp (-(π * s ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, sq_nonneg s])
  linarith

lemma qf_anti {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : qf t ≤ qf s := by
  unfold qf
  have : Real.exp (-(π * t ^ 2)) ≤ Real.exp (-(π * s ^ 2)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, mul_le_mul hst hst hs (hs.trans hst)])
  linarith

/-- `e^{-1/2}` and its powers. -/
lemma x_bounds : 0.6 ≤ Real.exp (-(π * alp ^ 2)) ∧ Real.exp (-(π * alp ^ 2)) ≤ 0.61 := by
  rw [pi_mul_alp_sq]
  have hx : Real.exp (-(1 / 2 : ℝ)) ^ 2 = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hp := Real.exp_pos (-(1 / 2 : ℝ))
  have hlo : (Real.exp 1)⁻¹ ≤ 0.3721 := by
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num; linarith
  have hhi : 0.36 ≤ (Real.exp 1)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    norm_num; linarith
  constructor <;> nlinarith

lemma x4_eq : Real.exp (-(π * (2 * alp) ^ 2)) = Real.exp (-(π * alp ^ 2)) ^ 4 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma qf_alp_ge : 4 / 5 ≤ qf alp := by
  unfold qf; have := x_bounds.1; linarith

lemma qf_alp_le : qf alp ≤ 0.81 := by
  unfold qf; have := x_bounds.2; linarith

lemma qf_two_alp_le : qf (2 * alp) ≤ 0.57 := by
  unfold qf
  rw [x4_eq]
  have h := x_bounds
  have h4 : Real.exp (-(π * alp ^ 2)) ^ 4 ≤ 0.61 ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h.2 4
  norm_num at h4
  linarith

lemma delta_pos : 0 < δ0 := by unfold δ0; have := qf_pos alp; positivity

lemma nine_delta : (0.9 : ℝ) * δ0 = qf alp ^ 10 := by
  unfold δ0
  first | ring | (norm_num; done) | (norm_num <;> ring)

lemma delta_le_one : δ0 ≤ 1 := by
  have h := qf_alp_le
  have h0 := qf_pos alp
  have : qf alp ^ 10 ≤ 0.81 ^ 10 := pow_le_pow_left₀ h0.le h 10
  unfold δ0
  rw [div_le_one (by norm_num)]
  norm_num at this ⊢
  linarith

lemma aT_bd (r : Fin 2 → ℝ) : 0 ≤ aT r ∧ aT r ≤ 1 := by
  have h1 : ∀ s, 0 ≤ qf s ^ 10 ∧ qf s ^ 10 ≤ 1 := fun s =>
    ⟨pow_nonneg (qf_pos s).le _, pow_le_one₀ (qf_pos s).le (qf_le_one s)⟩
  unfold aT
  split_ifs with h h2
  · exact h1 _
  · rw [nine_delta]; exact h1 _
  · exact ⟨le_rfl, zero_le_one⟩

lemma sqrt_two_two : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
  rw [show (2 * ((2 : ℕ) : ℝ)) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

lemma aT_box (r : Fin 2 → ℝ) (hr : ∀ j, alp / Real.sqrt 2 ≤ r j ∧ r j ≤ alp) :
    0.9 * δ0 ≤ aT r := by
  have h0 : 0 ≤ r 0 := le_trans (by have := alp_pos; positivity) (hr 0).1
  unfold aT
  split_ifs with h h2
  · rw [nine_delta]
    exact pow_le_pow_left₀ (qf_pos alp).le (qf_anti h0 (hr 0).2) 10
  · exact le_rfl

lemma aT_far (r : Fin 2 → ℝ) (hr : ∃ j, alp * Real.sqrt (2 * ((2 : ℕ) : ℝ)) ≤ r j) :
    aT r ≤ δ0 / 10 := by
  rw [sqrt_two_two] at hr
  have hdel : 0 < δ0 := delta_pos
  unfold aT
  split_ifs with h h2
  · have h2a : alp * 2 ≤ r 0 := by
      obtain ⟨j, hj⟩ := hr
      fin_cases j
      · exact hj
      · rw [h]; exact hj
    have hq : qf (r 0) ≤ qf (2 * alp) := qf_anti (by linarith [alp_pos]) (by linarith)
    have hq10 : qf (r 0) ^ 10 ≤ qf (2 * alp) ^ 10 := pow_le_pow_left₀ (qf_pos _).le hq 10
    have hb : qf (2 * alp) ^ 10 ≤ 0.57 ^ 10 :=
      pow_le_pow_left₀ (qf_pos _).le qf_two_alp_le 10
    have ha : (4 / 5 : ℝ) ^ 10 ≤ qf alp ^ 10 := pow_le_pow_left₀ (by norm_num) qf_alp_ge 10
    have hdd : δ0 / 10 = qf alp ^ 10 / 9 := by
      unfold δ0
      first | ring | (norm_num; done) | (norm_num <;> ring)
    rw [hdd]
    norm_num at hb ha ⊢
    linarith
  · exfalso
    obtain ⟨j, hj⟩ := hr
    have h3 := (h2 j).2
    have := alp_pos
    linarith
  · linarith

lemma aT_adv_box : ∀ r : Fin 2 → ℝ, (∀ j, alp / Real.sqrt 2 ≤ r j ∧ r j ≤ alp) →
    0.9 * δ0 ≤ aT r := aT_box

lemma ubF_norm_le (u0 : VS 16) (hu : ‖u0‖ ≤ 1) {μ : ℝ} (hμ : 0 ≤ μ) : ‖ubF u0 μ‖ ^ 2 ≤ 1 := by
  rw [ubF_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-μ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : Real.exp (-μ) * ‖u0‖ ≤ 1 := by
    nlinarith [Real.exp_pos (-μ), norm_nonneg u0]
  exact pow_le_one₀ (by positivity) h2

lemma aT_const (s : ℝ) : aT (fun _ => s) = qf s ^ 10 := by simp [aT]

lemma phiTest_bd (x : Fin 5 → R2) : 1 / 2 ≤ phiTest x ∧ phiTest x ≤ 1 := by
  have h0 : 0 ≤ ∏ i, Gf (x i) := Finset.prod_nonneg fun i _ => Gf_nonneg _
  have h1 : ∏ i, Gf (x i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => Gf_nonneg _) (fun i _ => Gf_le_one _)
  unfold phiTest
  constructor <;> linarith

lemma Phi0Fn_eq (u0 : VS 16) (y : Fin 5 → VS 16 × RN 2) :
    Phi0Fn u0 y = phiTest (fun i => tauE u0 (y i)) := by
  unfold Phi0Fn phiTest tauE
  simp [Gf_wrap]

/-! ## The offset -/

/-- The offset used for `v`: `v` itself when `‖v‖ ≤ 1`, and `0` otherwise. -/
def uOf (v : VS 16) : VS 16 := if ‖v‖ ≤ 1 then v else 0

lemma norm_uOf_le (v : VS 16) : ‖uOf v‖ ≤ 1 := by
  unfold uOf; split_ifs with h
  · exact h
  · simp

lemma uOf_of_le {v : VS 16} (h : ‖v‖ ≤ 1) : uOf v = v := if_pos h

/-! ## The solver experiment -/

/-- The solver experiment with offset `u0`, `‖u0‖ ≤ 1`. -/
def solverE (u0 : VS 16) (hu : ‖u0‖ ≤ 1) : U11N19.SolverExp 16 2 where
  E := expE u0
  slotOffset := u0
  hu0_slot := by
    change Real.sqrt (((2 : ℕ) : ℝ) / 2) • (ContinuousLinearMap.id ℝ (VS 16) u0) = u0
    rw [show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.sqrt_one, one_smul]
    rfl
  α := alp
  hα0 := alp_pos
  hα1 := alp_lt_one
  δ := δ0
  hδ0 := delta_pos
  hδ1 := delta_le_one
  activeCoord := 0
  χ := chiF
  hχ_pos := fun μ _ j => by unfold chiF; have := cc_pos; positivity
  hχ_zero := fun j => by simp [chiF, cc]
  hχ_active := fun μ _ => by simp [chiF, cc, mul_comm]
  a_T := aT
  ha_T_bd := aT_bd
  slotData := slotDataE u0
  hslotData_ip := fun _ _ _ => rfl
  hslotData_m_le := fun μ hμ _ => ubF_norm_le u0 hu hμ.1
  hlnF0_eq := fun _ _ => rfl
  SampleSp := R2
  measSampleSp := inferInstance
  ν_samp := volume.restrict S0
  pa := fun _ => 0
  bt := fun s => s
  hpa_meas := measurable_const
  hbt_meas := measurable_id
  b_X := bEx
  hb_X := bEx_li
  q_scale := 6
  hq_scale := by norm_num
  hb_eq := fun i => rfl
  K_exp := fun μ l => (Dtot u0 μ l)⁻¹
  K_noise := fun μ => (Ntot u0 μ)⁻¹
  hP_exp := fun μ _ l => (inferInstance : IsProbabilityMeasure (Pexp u0 μ l))
  hP_noise := fun μ _ => (inferInstance : IsProbabilityMeasure (Qnoise u0 μ))
  toSample := tauE u0
  φ_test := phiTest
  hφ_meas := measurable_phiTest
  hφ_bd := phiTest_bd
  hΦ0_eq := fun y => Phi0Fn_eq u0 y
  hFLam_acc := fun μ _ l => by
    change U11N18.FLam (expE u0) μ l = accProb (m := 5) (Pexp u0 μ l) phiTest
    rw [FLam_eq, accProb_phiTest, integral_Gf_Pexp]
  hF0_acc := fun μ _ => by
    change (1 + aT ((slotDataE u0 μ).rate (chiF μ))) / 2 = accProb (m := 5) (Qnoise u0 μ) phiTest
    have hr : (slotDataE u0 μ).rate (chiF μ) = fun _ => srate u0 μ := funext (rate_eq u0 μ)
    rw [accProb_noise, hr, aT_const]
    ring
  σ_lo := 6
  σ_hi := 6
  hσ_lo := by norm_num
  hσ_range := ⟨le_rfl, le_rfl⟩
  sampErr := 0
  hsampErr := le_rfl
  X_smooth := ⊥
  hX_smooth_le := le_rfl
  hspanX_eq := by simp [expE]

lemma eEx_zero : eEx 0 = 1 := by simp [eEx]
lemma eEx_one : eEx 1 = 0 := by simp [eEx]

/-- The extended solver experiment with offset `v`. -/
def expU (v : VS 16) : U11N22.SolverExp2 16 2 where
  toSolverExp := solverE (uOf v) (norm_uOf_le v)
  m_exp := 5
  hm_exp := rfl
  ε_smooth := 1 / 12
  hε_smooth0 := by norm_num
  hε_smooth12 := by norm_num
  B1 := 0
  hB1 := le_rfl
  rX := 0
  bX := Fin.elim0
  hbX := linearIndependent_empty_type
  hX_smooth_basis := by simp [solverE]
  hbX_gs := fun i => Fin.elim0 i
  hbX_window := by
    rw [mul_zero]
    show (0 : ℝ) ≤ 6 / 2
    norm_num
  halign := fun μ _ => by
    show eEx 0 • ubF (uOf v) μ + eEx 1 • rotK 16 hk16 (ubF (uOf v) μ) =
      ContinuousLinearMap.id ℝ (VS 16) (ubF (uOf v) μ)
    rw [eEx_zero, eEx_one]
    simp
  eCoord := toES 16 2 (0, (expE (uOf v)).e)
  heCoord := by simp [U11M6.toES]
  hnoiseGen := U11N22.hnoise_of_N_eq_two (expE (uOf v))
  hEi_gen := (expE (uOf v)).hEi

/-! ## The required theorems -/

theorem expU_offset (v : VS 16) (hv : ‖v‖ ≤ 1) : (expU v).slotOffset = v :=
  uOf_of_le hv

theorem expU_solverAdv (v : VS 16) (hv : ‖v‖ ≤ 1) :
    U11N19.SolverAdv (expU v).toSolverExp :=
  ⟨aT_box, aT_far⟩

theorem expU_gapParam (v : VS 16) :
    ∃ θ0 : ℝ, 0 < θ0 ∧ U11N20.GapParam (expU v).δ (U11N18.varpiOf 2 θ0) :=
  U11N20.gapParam_satisfiable le_rfl delta_pos delta_le_one

theorem expU_uniform : ∃ (m_exp : ℕ) (ε_smooth σplus BX : ℝ), ∀ v : VS 16, ‖v‖ ≤ 1 →
    (expU v).m_exp = m_exp ∧ (expU v).ε_smooth = ε_smooth ∧
    (∀ k : Fin 16, ‖InnerProductSpace.gramSchmidt ℝ (expU v).b_X k‖ ≤ BX) ∧
    Real.sqrt (Real.log (2.001 / ε_smooth) / Real.pi) * BX ≤ (expU v).σ_lo / 2 ∧
    Real.sqrt (Real.log (2.001 / ε_smooth) / Real.pi) * BX ≤ σplus / 2 := by
  have ho : Orthonormal ℝ bEx := EuclideanSpace.orthonormal_single
  have hgs : InnerProductSpace.gramSchmidt ℝ bEx = bEx :=
    InnerProductSpace.gramSchmidt_of_orthogonal ℝ fun i j hij => ho.2 hij
  have hlog : Real.sqrt (Real.log (2.001 / (1 / 12)) / Real.pi) * 1 ≤ 6 / 2 := by
    rw [mul_one]
    have h1 : Real.log (2.001 / (1 / 12)) ≤ 2.001 / (1 / 12) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (2.001 / (1 / 12)) / Real.pi ≤ 9 := by
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    calc Real.sqrt (Real.log (2.001 / (1 / 12)) / Real.pi) ≤ Real.sqrt 9 := Real.sqrt_le_sqrt h2
      _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      _ = 6 / 2 := by norm_num
  refine ⟨5, 1 / 12, 6, 1, fun v _ => ⟨rfl, rfl, fun k => ?_, hlog, hlog⟩⟩
  show ‖InnerProductSpace.gramSchmidt ℝ bEx k‖ ≤ 1
  rw [hgs, ho.1 k]

end U11N35

end
