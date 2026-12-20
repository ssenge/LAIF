import Mathlib
import U11N38_K2

/-!
# The experiments `solverEK` and `expUK` with lattice scale `K + 6`

`expUK K ε v` is a `U11N22.SolverExp2 16 2` with slot offset `v` for `‖v‖ ≤ 1`, the acceptance
function `1/2 + 1/2 ∏ G(c (r_i + A v_i))`, the sample lattice `(1/s) ℤ^16` with `s = K + 6`, the width
`σ0 = s`, five samples, and smoothing level `ε` for every `0 < ε ≤ 1/12`. The orthogonalized basis
of the sample lattice has norm bound `1`, so the smoothness window holds whenever
`√(ln(2.001/ε)/π) ≤ s/2`.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3 U11M6
open scoped RealInnerProductSpace ENNReal

namespace U11N35

/-- The solver experiment with offset `u0`, `‖u0‖ ≤ 1`. -/
def solverEK (K : ℕ) (u0 : VS 16) (hu : ‖u0‖ ≤ 1) : U11N19.SolverExp 16 2 where
  E := (expEK K) u0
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
  q_scale := sK K
  hq_scale := sK_pos K
  hb_eq := fun i => rfl
  K_exp := fun μ l => ((DtotK K) u0 μ l)⁻¹
  K_noise := fun μ => (Ntot u0 μ)⁻¹
  hP_exp := fun μ _ l => (inferInstance : IsProbabilityMeasure ((PexpK K) u0 μ l))
  hP_noise := fun μ _ => (inferInstance : IsProbabilityMeasure (Qnoise u0 μ))
  toSample := tauE u0
  φ_test := phiTest
  hφ_meas := measurable_phiTest
  hφ_bd := phiTest_bd
  hΦ0_eq := fun y => Phi0Fn_eq u0 y
  hFLam_acc := fun μ _ l => by
    change U11N18.FLam ((expEK K) u0) μ l = accProb (m := 5) ((PexpK K) u0 μ l) phiTest
    rw [(FLam_eqK K), accProb_phiTest, (integral_Gf_PexpK K)]
  hF0_acc := fun μ _ => by
    change (1 + aT ((slotDataE u0 μ).rate (chiF μ))) / 2 = accProb (m := 5) (Qnoise u0 μ) phiTest
    have hr : (slotDataE u0 μ).rate (chiF μ) = fun _ => srate u0 μ := funext (rate_eq u0 μ)
    rw [accProb_noise, hr, aT_const]
    ring
  σ_lo := sK K
  σ_hi := sK K
  hσ_lo := sK_pos K
  hσ_range := ⟨le_rfl, le_rfl⟩
  sampErr := 0
  hsampErr := le_rfl
  X_smooth := ⊥
  hX_smooth_le := le_rfl
  hspanX_eq := by simp [expEK]

/-- The extended solver experiment with offset `v`. -/
def expUK (K : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε12 : ε ≤ 1 / 12) (v : VS 16) : U11N22.SolverExp2 16 2 where
  toSolverExp := (solverEK K) (uOf v) (norm_uOf_le v)
  m_exp := 5
  hm_exp := rfl
  ε_smooth := ε
  hε_smooth0 := hε0
  hε_smooth12 := hε12
  B1 := 0
  hB1 := le_rfl
  rX := 0
  bX := Fin.elim0
  hbX := linearIndependent_empty_type
  hX_smooth_basis := by simp [solverEK]
  hbX_gs := fun i => Fin.elim0 i
  hbX_window := by
    rw [mul_zero]
    show (0 : ℝ) ≤ sK K / 2
    have := sK_pos K
    positivity
  halign := fun μ _ => by
    show eEx 0 • ubF (uOf v) μ + eEx 1 • rotK 16 hk16 (ubF (uOf v) μ) =
      ContinuousLinearMap.id ℝ (VS 16) (ubF (uOf v) μ)
    rw [eEx_zero, eEx_one]
    simp
  eCoord := toES 16 2 (0, ((expEK K) (uOf v)).e)
  heCoord := by simp [U11M6.toES]
  hnoiseGen := U11N22.hnoise_of_N_eq_two ((expEK K) (uOf v))
  hEi_gen := ((expEK K) (uOf v)).hEi


theorem expUK_offset (K : ℕ) (ε : ℝ) (h0 : 0 < ε) (h12 : ε ≤ 1 / 12) (v : VS 16)
    (hv : ‖v‖ ≤ 1) : (expUK K ε h0 h12 v).slotOffset = v :=
  uOf_of_le hv

theorem expUK_solverAdv (K : ℕ) (ε : ℝ) (h0 : 0 < ε) (h12 : ε ≤ 1 / 12) (v : VS 16) :
    U11N19.SolverAdv (expUK K ε h0 h12 v).toSolverExp :=
  ⟨aT_box, aT_far⟩

theorem expUK_delta (K : ℕ) (ε : ℝ) (h0 : 0 < ε) (h12 : ε ≤ 1 / 12) (v : VS 16) :
    (expUK K ε h0 h12 v).δ = δ0 := rfl

theorem expUK_sigma (K : ℕ) (ε : ℝ) (h0 : 0 < ε) (h12 : ε ≤ 1 / 12) (v : VS 16) :
    (expUK K ε h0 h12 v).σ_lo = sK K ∧ (expUK K ε h0 h12 v).E.σ0 = sK K := ⟨rfl, rfl⟩

theorem expUK_uniform (K : ℕ) (ε : ℝ) (h0 : 0 < ε) (h12 : ε ≤ 1 / 12)
    (hK : Real.sqrt (Real.log (2.001 / ε) / Real.pi) ≤ sK K / 2) (v : VS 16) :
    (expUK K ε h0 h12 v).m_exp = 5 ∧ (expUK K ε h0 h12 v).ε_smooth = ε ∧
    (∀ k : Fin 16, ‖InnerProductSpace.gramSchmidt ℝ (expUK K ε h0 h12 v).b_X k‖ ≤ 1) ∧
    Real.sqrt (Real.log (2.001 / ε) / Real.pi) * 1 ≤ (expUK K ε h0 h12 v).σ_lo / 2 := by
  have ho : Orthonormal ℝ bEx := EuclideanSpace.orthonormal_single
  have hgs : InnerProductSpace.gramSchmidt ℝ bEx = bEx :=
    InnerProductSpace.gramSchmidt_of_orthogonal ℝ fun i j hij => ho.2 hij
  refine ⟨rfl, rfl, fun k => ?_, ?_⟩
  · show ‖InnerProductSpace.gramSchmidt ℝ bEx k‖ ≤ 1
    rw [hgs, ho.1 k]
  · rw [mul_one]
    exact hK

end U11N35

end
