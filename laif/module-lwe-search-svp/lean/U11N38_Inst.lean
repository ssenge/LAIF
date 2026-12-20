import Mathlib
import U11N29_Main
import U11N25_Main
import U11N26_Main
import U11N38_Mom
import U11N38_Slot
import U11N38_Par
import U11N38_Round

/-!
# An explicit `ClosedSolverInst2` at `c = 32`

The instance has the lattice `ℤ^16`, `R = 2^15`, one slot, `n_slot = 16`, `N_slot = 2`, the
experiments `expUK` with lattice scale `s = KOf + 6`, five samples, smoothing level `epsC`, the round
family `Fb` with threshold `thetaC` and `ε1 = 1/2`.
-/

noncomputable section

open MeasureTheory U11NV U11N29

namespace U11N38

variable {Q : U11M7.QInterface lat16 R_val}

lemma hLam_expUK (v : U11G.VS 16) :
    U11N18.hLam (U11N35.expUK KOf epsC epsC_pos epsC_le v).E (U11N35.sK KOf) = 0 := by
  show max 0 (Real.log (U11N35.sK KOf / U11N35.sK KOf)) = 0
  rw [div_self (U11N35.sK_pos KOf).ne', Real.log_one]
  exact max_self 0

/-- Sampler data of every slot experiment of `SFK`. -/
def sbK (hAll : Lemma194All Q) : SlotFn hAll SFK thetaC (U11N35.sK KOf) :=
  fun r S i j u _ _ =>
    Classical.choice (slotData_nonempty (SFK r S i j u).E _ _ _ thetaC (U11N35.sK KOf)
      (Fa hAll SFK thetaC).ε0 le_rfl (hLam_expUK (u j)))

/-- An explicit closed solver instance at `c = 32`. -/
def inst (hT : U11N12.Fact23bTail) (hAll : Lemma194All Q) :
    U11N25.ClosedSolverInst2 1 1 32 par16 where
  X := lat16
  R := R_val
  Q := Q
  S_cnt := 1
  n_slot := par16.n
  N_slot := 2
  d_lat := par16.n
  F0 := Fb hAll SFK thetaC thetaC_pos (U11N35.sK KOf) (sbK hAll)
  SF := SFK
  hOffset := fun r S i j u hu =>
    U11N35.expUK_offset KOf epsC epsC_pos epsC_le (u j) ((U11Q.norm_le_tn u j).trans hu)
  S0 := U11M3.exactS lat16
  r0 := 2 * (par16.q : ℝ)
  ε1 := 1 / 2
  σplus := U11N35.sK KOf
  m_exp := 5
  ε_smooth := epsC
  hr0 := (roundFamily_fields hT hAll SFK).hr0
  hε1 := (roundFamily_fields hT hAll SFK).hε1
  hε0_def := (roundFamily_fields hT hAll SFK).hε0_def
  hS0 := (roundFamily_fields hT hAll SFK).hS0
  hstep_eq := (roundFamily_fields hT hAll SFK).hstep_eq
  hrMin_eq := (roundFamily_fields hT hAll SFK).hrMin_eq
  hθ0 := thetaC_pos
  hd0 := (roundFamily_fields hT hAll SFK).hd0
  hB := (roundFamily_fields hT hAll SFK).hB
  hf0 := (roundFamily_fields hT hAll SFK).hf0
  hf0_003 := (roundFamily_fields hT hAll SFK).hf0_003
  hε0 := (roundFamily_fields hT hAll SFK).hε0
  hε1_bd := (roundFamily_fields hT hAll SFK).hε1_bd
  hIB := (roundFamily_fields hT hAll SFK).hIB
  hN1 := (roundFamily_fields hT hAll SFK).hN1
  hq0 := (roundFamily_fields hT hAll SFK).hq0
  hdim := (roundFamily_fields hT hAll SFK).hdim
  hf0N := (roundFamily_fields hT hAll SFK).hf0N
  hspos := (roundFamily_fields hT hAll SFK).hspos
  hlo := (roundFamily_fields hT hAll SFK).hlo
  hDiscr_step := (roundFamily_fields hT hAll SFK).hDiscr_step
  hDiscr_sqrt2 := (roundFamily_fields hT hAll SFK).hDiscr_sqrt2
  hSlotSpec := (roundFamily_fields hT hAll SFK).hSlotSpec
  hgs_lb := (roundFamily_fields hT hAll SFK).hgs_lb
  hMomSpec := fun r _ S _ => ⟨momSpecOfθ thetaC thetaC_pos (Θfam SFK r S) (Afam SFK r S)⟩
  hn_slot := (roundFamily_fields hT hAll SFK).hn_slot
  hN_slot := (roundFamily_fields hT hAll SFK).hN_slot
  h2N_slot := (roundFamily_fields hT hAll SFK).h2N_slot
  hm_exp := by norm_num
  hε_sm0 := epsC_pos
  hε_sm1 := epsC_lt_one
  hε_sm_half := epsC_spec.2.2.1
  hε_sm_third := epsC_third
  hε_small := epsC_spec.2.2.2
  hσplus := U11N35.sK_pos KOf
  slotBatch := sbK hAll
  hnearP := hnearP_Fb hAll SFK thetaC thetaC_pos (U11N35.sK KOf) (sbK hAll)
  hSF_m := fun _ _ _ _ _ _ => rfl
  hSF_ε := fun _ _ _ _ _ _ => rfl
  hAdv := fun r S i j u _ =>
    U11N35.expUK_solverAdv KOf epsC epsC_pos epsC_le (u j)
  hGapParam := fun r S i j u _ => gapParam_thetaC
  BX := 1
  hBX0 := zero_le_one
  hBX_gs := fun r S i j u _ k =>
    (U11N35.expUK_uniform KOf epsC epsC_pos epsC_le KOf_window (u j)).2.2.1 k
  hBX_lo := fun r S i j u _ =>
    (U11N35.expUK_uniform KOf epsC epsC_pos epsC_le KOf_window (u j)).2.2.2
  hBX_end := by
    rw [mul_one]
    exact KOf_window

/-- The decoder-side hypothesis of the instance. -/
theorem inst_chosen3 (hT : U11N12.Fact23bTail) (hAll : Lemma194All Q) :
    U11N26.Chosen3 (inst hT hAll) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Existence of an instance at `c = 32`.** For every quantum interface `Q` of Theorem 19.6(b)
for `lat16` and `R = 2^15` satisfying the realization statement `Lemma194All Q`, there is a
`ClosedSolverInst2 1 1 32 par16` with the explicit parameter choices of `Chosen3` (`ε1 = 1/2`) and
`R = 2^15`. -/
theorem geomBuilder3_c32 (hT : U11N12.Fact23bTail) (hAll : Lemma194All Q) :
    U11N26.GeomBuilder3 1 1 32 par16 :=
  ⟨1, le_rfl, nsmp_one, inst hT hAll, rfl, inst_chosen3 hT hAll, 15, rfl⟩

/-- **Non-vacuity of Theorem 5(a) at `c = 32`.** For the constant `C` of the theorem: if the
parameter set `par16` is in the regime `C √n κ ≤ α q`, there is an instance with `ε1 = 1/2`, the
recursion succeeds with probability at least `1/2` on it, and the output factor is at most
`C n κ / α`. -/
theorem thm5a_c32_nonvac
    (h53 : U11N12.Lemma53c) (hBtail : U11N12.Fact23bTail) (hF23c : U11N16.Fact23cDGauss)
    (hLI : U11N18.LinearImagesAll) (hC : U11N18.Cor54aAll) (hL : U11N18.Lemma205All)
    (h32c : U11N22.Lemma32c) (hFa : U11H3.Fact23a) (hLI3 : U11H3.LinearImages)
    (hAll : Lemma194All Q) :
    ∃ C : ℝ, 0 < C ∧
      (C * Real.sqrt par16.n * MlweC.kappa C par16 ≤ par16.α * par16.q →
        ∃ i : U11N25.ClosedSolverInst2 1 1 32 par16, i.ε1 = 1 / 2 ∧ 1 / 2 ≤ U11N26.succProb i ∧
          Real.sqrt (2 * (par16.n : ℝ)) * (1 / MlweC.sw 1 (MlweC.kappa 1 par16) par16 1) ≤
            C * par16.n * MlweC.kappa C par16 / par16.α) := by
  obtain ⟨C, hCpos, H⟩ := U11N26.thm5a_final_half h53 hBtail hF23c hLI hC hL h32c hFa hLI3
    one_pos one_pos
  refine ⟨C, hCpos, fun hb => ?_⟩
  have h := H 32 par16 par16_cond hb ⟨5, le_rfl, by norm_num⟩ (inst hBtail hAll) rfl
  exact ⟨inst hBtail hAll, rfl, h.1, h.2⟩

end U11N38

end
