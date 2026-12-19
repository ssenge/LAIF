import Mathlib
import U11N18_Main
import U11N21_Data

/-!
# Proposition 20.9(c) for slot experiments from pure-noise law data

Proves the pure-noise comparison bounds `U11N18.ExpProp209cEnd` and `U11N18.ExpProp209cSeg`
(jointly `Prop209cStmt S σplus m' ε'`) from `U11H3.prop209c_slot` and `S : U11N21.Data n N`,
using the bridges `U11N18.expProp209cEnd_of_h3` and `U11N18.prop209c_seg_of_h3`:

* `expProp209cEnd_of_data`: proves `U11N18.ExpProp209cEnd S.E σplus m' ε'` via
  `U11N18.expProp209cEnd_of_h3` by evaluating `S.h3Pt` at `(mu b, hLam S.E σplus)`;
* `expProp209cSeg_of_data` and `slotModel_prop209c_of_data`: prove `U11N18.ExpProp209cSeg` and
  `(U11N11.slotModel_of_experiment S.E hD hEGE hKG).Prop209c` via `U11H3.prop209c_slot` and
  `U11N18.prop209c_seg_of_h3` by evaluating `S.h3Pt` at `(μ, 0)`;
* `i_prop209c_of_data`: derives `U11N4.I_Prop209c` from `expProp209cEnd_of_data`;
* `prop209c_of_data`, `prop209c_of_smoothAt`, and `prop209c_of_expSmoothSub`: prove
  `Prop209cStmt S σplus m' ε'` from `U11H3.Smooth` or `U11H2.SmoothAt` smoothness witnesses.

## Assuming

Classical statements entering as explicit named `Prop` hypotheses:

* `U11H3.Fact23a`: Poisson summation bound for Gaussian coset masses ([1, Fact 2.3(a)(i)]);
* `U11H3.LinearImages`: smoothness of linear images of smooth lattices
  ([1, Lemma 3.2 (Linear images)]).
-/

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal

namespace U11N21

/-- Joint Proposition 20.9(c) comparison statement for `S : Data n N` at step-2 width `σplus`,
sample count `m'`, and smoothness error `ε'`: both the step-2 endpoint bound
`U11N18.ExpProp209cEnd S.E σplus m' ε'` and the segment bound
`U11N18.ExpProp209cSeg S.E m' ε'` hold. -/
def Prop209cStmt {n N : ℕ} (S : Data n N) (σplus m' ε' : ℝ) : Prop :=
  U11N18.ExpProp209cEnd S.E σplus m' ε' ∧ U11N18.ExpProp209cSeg S.E m' ε'

/-- Proves `U11N18.ExpProp209cEnd S.E σplus m' ε'` from `U11H3.Fact23a`, `U11H3.LinearImages`,
and `S : Data n N` via `U11N18.expProp209cEnd_of_h3`. -/
theorem expProp209cEnd_of_data {n N : ℕ}
    (hF : U11H3.Fact23a) (hLI : U11H3.LinearImages)
    (S : Data n N) {σplus m' ε' cb s_end : ℝ}
    (hm : (S.E.m : ℝ) = m')
    (hcb : 0 < cb)
    (hJ : ∀ μ ∈ Icc 0 (U11G.hh N), ‖S.E.Jμ μ‖ ≤ cb)
    (hε0 : 0 ≤ ε') (hε3 : ε' ≤ 1 / 3)
    (hσplus : 0 < σplus)
    (hs_pos : 0 < s_end) (hs_le : s_end ≤ σplus / cb)
    (hsm : U11H3.Smooth ε' S.bX s_end) :
    U11N18.ExpProp209cEnd S.E σplus m' ε' := by
  have hm' : 0 ≤ m' := hm ▸ Nat.cast_nonneg S.E.m
  refine U11N18.expProp209cEnd_of_h3 (S := S.Pair) hF hLI S.E σplus m' ε' hm' fun b => ?_
  have hμ : U11N4.NearOrthModel.mu (N := N) b ∈ Icc 0 (U11G.hh N) := mu_mem_Icc_hh S.E b
  have hl : 0 ≤ U11N18.hLam S.E σplus := U11N18.hLam_nonneg S.E σplus
  have hsσ : s_end ≤ (Real.exp (U11N18.hLam S.E σplus) * S.E.σ0) / cb :=
    hs_le.trans (div_le_div_of_nonneg_right (le_sigmaEnd_right S.E hσplus) hcb.le)
  refine ⟨S.h3Pt hμ hl hcb (hJ _ hμ) hε0 hε3 hs_pos hsm hsσ, hm, le_rfl, ?_, ?_⟩
  · exact S.log_h3Pt_F hμ hl hcb (hJ _ hμ) hε0 hε3 hs_pos hsm hsσ
  · exact S.log_h3Pt_F0 hμ hl hcb (hJ _ hμ) hε0 hε3 hs_pos hsm hsσ

/-- Derives `U11N4.I_Prop209c` from `expProp209cEnd_of_data` via
`U11N18.prop209c_of_expProp209cEnd`. -/
theorem i_prop209c_of_data {n N : ℕ}
    (hF : U11H3.Fact23a) (hLI : U11H3.LinearImages)
    (S : Data n N) {σplus m' ε' cb s_end : ℝ} (wok : Prop)
    (hm : (S.E.m : ℝ) = m')
    (hcb : 0 < cb)
    (hJ : ∀ μ ∈ Icc 0 (U11G.hh N), ‖S.E.Jμ μ‖ ≤ cb)
    (hε0 : 0 ≤ ε') (hε3 : ε' ≤ 1 / 3)
    (hσplus : 0 < σplus)
    (hs_pos : 0 < s_end) (hs_le : s_end ≤ σplus / cb)
    (hsm : U11H3.Smooth ε' S.bX s_end) :
    U11N4.I_Prop209c wok m' ε' (U11N18.lnFendOfExp S.E σplus)
      (fun b => S.E.lnF0 (U11N4.NearOrthModel.mu (N := N) b)) :=
  U11N18.prop209c_of_expProp209cEnd S.E σplus m' ε' wok
    (expProp209cEnd_of_data hF hLI S hm hcb hJ hε0 hε3 hσplus hs_pos hs_le hsm)

/-- Proves `U11N18.ExpProp209cSeg S.E m' ε'` from `U11H3.Fact23a`, `U11H3.LinearImages`,
and `S : Data n N` via `U11Y.H3Pt.abs_log_le` (`U11H3.prop209c_slot`). -/
theorem expProp209cSeg_of_data {n N : ℕ}
    (hF : U11H3.Fact23a) (hLI : U11H3.LinearImages)
    (S : Data n N) {m' ε' cb s_seg : ℝ}
    (hm : (S.E.m : ℝ) = m')
    (hcb : 0 < cb)
    (hJ : ∀ μ ∈ Icc 0 (U11G.hh N), ‖S.E.Jμ μ‖ ≤ cb)
    (hε0 : 0 ≤ ε') (hε3 : ε' ≤ 1 / 3)
    (hs_pos : 0 < s_seg) (hs_le : s_seg ≤ S.E.σ0 / cb)
    (hsm : S.E.Smooth → U11H3.Smooth ε' S.bX s_seg) :
    U11N18.ExpProp209cSeg S.E m' ε' := by
  intro hSm μ hμ
  have hsσ : s_seg ≤ (Real.exp 0 * S.E.σ0) / cb := by
    simpa [Real.exp_zero] using hs_le
  let p := S.h3Pt hμ le_rfl hcb (hJ μ hμ) hε0 hε3 hs_pos (hsm hSm) hsσ
  have h1 : S.E.lnF μ = Real.log p.F := by
    rw [← U11N18.lnFLam_zero S.E μ]
    exact S.log_h3Pt_F hμ le_rfl hcb (hJ μ hμ) hε0 hε3 hs_pos (hsm hSm) hsσ
  have h2 : S.E.lnF0 μ = Real.log p.F0 :=
    S.log_h3Pt_F0 hμ le_rfl hcb (hJ μ hμ) hε0 hε3 hs_pos (hsm hSm) hsσ
  rw [h1, h2]
  have hle := p.abs_log_le hF hLI
  have hpm : (p.m : ℝ) = m' := hm
  have hpε : p.ε' = ε' := rfl
  rw [hpm, hpε] at hle
  exact hle

/-- Proves `(U11N11.slotModel_of_experiment S.E hD hEGE hKG).Prop209c m' ε'` via
`U11N18.prop209c_seg_of_h3`. -/
theorem slotModel_prop209c_of_data {n N : ℕ}
    (hF : U11H3.Fact23a) (hLI : U11H3.LinearImages)
    (S : Data n N)
    (hD : U11N11.I_DerivF S.E) (hEGE : U11N11.I_EGE S.E) (hKG : U11N11.I_KG S.E)
    {m' ε' cb s_seg : ℝ}
    (hm : (S.E.m : ℝ) = m')
    (hcb : 0 < cb)
    (hJ : ∀ μ ∈ Icc 0 (U11G.hh N), ‖S.E.Jμ μ‖ ≤ cb)
    (hε0 : 0 ≤ ε') (hε3 : ε' ≤ 1 / 3)
    (hs_pos : 0 < s_seg) (hs_le : s_seg ≤ S.E.σ0 / cb)
    (hsm : S.E.Smooth → U11H3.Smooth ε' S.bX s_seg) :
    (U11N11.slotModel_of_experiment S.E hD hEGE hKG).Prop209c m' ε' := by
  have hm' : 0 ≤ m' := hm ▸ Nat.cast_nonneg S.E.m
  refine U11N18.prop209c_seg_of_h3 (S := S.Pair) hF hLI S.E hD hEGE hKG m' ε' hm' fun hSm μ hμ => ?_
  have hsσ : s_seg ≤ (Real.exp 0 * S.E.σ0) / cb := by
    simpa [Real.exp_zero] using hs_le
  refine ⟨S.h3Pt hμ le_rfl hcb (hJ μ hμ) hε0 hε3 hs_pos (hsm hSm) hsσ, hm, le_rfl, ?_, ?_⟩
  · rw [← U11N18.lnFLam_zero S.E μ]
    exact S.log_h3Pt_F hμ le_rfl hcb (hJ μ hμ) hε0 hε3 hs_pos (hsm hSm) hsσ
  · exact S.log_h3Pt_F0 hμ le_rfl hcb (hJ μ hμ) hε0 hε3 hs_pos (hsm hSm) hsσ

/-- Proves `Prop209cStmt S σplus m' ε'` (both `ExpProp209cEnd` and `ExpProp209cSeg`) from
`U11H3.Fact23a`, `U11H3.LinearImages`, `S : Data n N`, and `U11H3.Smooth` witnesses at the
segment and step-2 endpoint scales. -/
theorem prop209c_of_data {n N : ℕ}
    (hF : U11H3.Fact23a) (hLI : U11H3.LinearImages)
    (S : Data n N) {σplus m' ε' cb s_seg s_end : ℝ}
    (hm : (S.E.m : ℝ) = m')
    (hcb : 0 < cb)
    (hJ : ∀ μ ∈ Icc 0 (U11G.hh N), ‖S.E.Jμ μ‖ ≤ cb)
    (hε0 : 0 ≤ ε') (hε3 : ε' ≤ 1 / 3)
    (hσplus : 0 < σplus)
    (hs_seg_pos : 0 < s_seg) (hs_seg_le : s_seg ≤ S.E.σ0 / cb)
    (hsm_seg : S.E.Smooth → U11H3.Smooth ε' S.bX s_seg)
    (hs_end_pos : 0 < s_end) (hs_end_le : s_end ≤ σplus / cb)
    (hsm_end : U11H3.Smooth ε' S.bX s_end) :
    Prop209cStmt S σplus m' ε' :=
  ⟨expProp209cEnd_of_data hF hLI S hm hcb hJ hε0 hε3 hσplus hs_end_pos hs_end_le hsm_end,
   expProp209cSeg_of_data hF hLI S hm hcb hJ hε0 hε3 hs_seg_pos hs_seg_le hsm_seg⟩

/-- Proves `Prop209cStmt S σplus (m_exp : ℝ) (U11H2.epsP ε_sm n)` from `U11H2.SmoothAt` witnesses
on `span_ℤ (range S.bX)` and the operator norm bound `‖S.E.Jμ μ‖ ≤ √2`. -/
theorem prop209c_of_smoothAt {n N : ℕ}
    (hF : U11H3.Fact23a) (hLI : U11H3.LinearImages)
    (S : Data n N) {σplus ε_sm s_seg s_end : ℝ} {m_exp : ℕ}
    (hm : S.E.m = m_exp)
    (hJ : ∀ μ ∈ Icc 0 (U11G.hh N), ‖S.E.Jμ μ‖ ≤ Real.sqrt 2)
    (hε0 : 0 ≤ ε_sm) (hε3 : U11H2.epsP ε_sm n ≤ 1 / 3)
    (hσplus : 0 < σplus)
    (hs_seg_pos : 0 < s_seg) (hs_seg_le : s_seg ≤ S.E.σ0 / Real.sqrt 2)
    (hsm_seg : S.E.Smooth → U11H2.SmoothAt ε_sm s_seg (Submodule.span ℤ (Set.range S.bX)))
    (hs_end_pos : 0 < s_end) (hs_end_le : s_end ≤ σplus / Real.sqrt 2)
    (hsm_end : U11H2.SmoothAt ε_sm s_end (Submodule.span ℤ (Set.range S.bX))) :
    Prop209cStmt S σplus (m_exp : ℝ) (U11H2.epsP ε_sm n) := by
  have heps0 : 0 ≤ U11H2.epsP ε_sm n := by
    unfold U11H2.epsP
    have h1 : (1 : ℝ) ≤ (1 + ε_sm) ^ n := one_le_pow₀ (by linarith)
    linarith
  exact prop209c_of_data (cb := Real.sqrt 2) hF hLI S (by exact_mod_cast hm)
    (Real.sqrt_pos.2 (by norm_num)) hJ
    heps0 hε3 hσplus hs_seg_pos hs_seg_le
    (fun hSm => smooth_of_smoothAt hε0 hs_seg_pos (hsm_seg hSm))
    hs_end_pos hs_end_le
    (smooth_of_smoothAt hε0 hs_end_pos hsm_end)

/-- Proves `Prop209cStmt S σplus (m_exp : ℝ) (U11H2.epsP ε_sm n)` from `U11N18.ExpSmoothSub`
and full-rank `U11H2.SmoothAt` at the canonical half-widths `S.E.σ0 / 2` (under `S.E.Smooth`)
and `σplus / 2` (unconditionally). -/
theorem prop209c_of_expSmoothSub {n N : ℕ}
    (hF : U11H3.Fact23a) (hLI : U11H3.LinearImages)
    (S : Data n N) {σplus ε_sm : ℝ} {m_exp : ℕ}
    (hSS : U11N18.ExpSmoothSub S.E m_exp ε_sm)
    (hε0 : 0 ≤ ε_sm) (hε3 : U11H2.epsP ε_sm n ≤ 1 / 3)
    (hσplus : 0 < σplus)
    (hsm_seg : S.E.Smooth →
      U11H2.SmoothAt ε_sm (S.E.σ0 / 2) (Submodule.span ℤ (Set.range S.bX)))
    (hsm_end : U11H2.SmoothAt ε_sm (σplus / 2) (Submodule.span ℤ (Set.range S.bX))) :
    Prop209cStmt S σplus (m_exp : ℝ) (U11H2.epsP ε_sm n) :=
  prop209c_of_smoothAt hF hLI S hSS.1 hSS.2.1 hε0 hε3 hσplus
    (half_pos S.E.hσ0) (half_le_div_sqrt_two S.E.hσ0.le) hsm_seg
    (half_pos hσplus) (half_le_div_sqrt_two hσplus.le) hsm_end

/-! ## Statements against `U11N19.SolverExp` -/

/-- Open fact 2 of `U11N19.SolverExp`: proves `U11N19.Prop209cStmt S σplus m' ε'` (the step-2
endpoint bound and the segment bound) from `U11H3.Fact23a`, `U11H3.LinearImages` and
`U11H3.Smooth` witnesses for the lattice basis `S.b_X` at the segment and step-2 endpoint
scales. -/
theorem prop209c_of_solver {n N : ℕ}
    (hF : U11H3.Fact23a) (hLI : U11H3.LinearImages)
    (S : U11N19.SolverExp n N) {σplus m' ε' cb s_seg s_end : ℝ}
    (hm : (S.E.m : ℝ) = m')
    (hcb : 0 < cb)
    (hJ : ∀ μ ∈ Icc 0 (U11G.hh N), ‖S.E.Jμ μ‖ ≤ cb)
    (hε0 : 0 ≤ ε') (hε3 : ε' ≤ 1 / 3)
    (hσplus : 0 < σplus)
    (hs_seg_pos : 0 < s_seg) (hs_seg_le : s_seg ≤ S.E.σ0 / cb)
    (hsm_seg : S.E.Smooth → U11H3.Smooth ε' S.b_X s_seg)
    (hs_end_pos : 0 < s_end) (hs_end_le : s_end ≤ σplus / cb)
    (hsm_end : U11H3.Smooth ε' S.b_X s_end) :
    U11N19.Prop209cStmt S σplus m' ε' :=
  prop209c_of_data hF hLI (Data.ofSolver S) hm hcb hJ hε0 hε3 hσplus hs_seg_pos hs_seg_le
    hsm_seg hs_end_pos hs_end_le hsm_end

/-- Open fact 2 of `U11N19.SolverExp` at the canonical half-widths: proves
`U11N19.Prop209cStmt S σplus (m_exp : ℝ) (U11H2.epsP ε_sm n)` from `U11N18.ExpSmoothSub` and
`U11H2.SmoothAt` of `span_ℤ (range S.b_X)` at the widths `S.E.σ0 / 2` (under `S.E.Smooth`) and
`σplus / 2`. -/
theorem prop209c_of_solver_expSmoothSub {n N : ℕ}
    (hF : U11H3.Fact23a) (hLI : U11H3.LinearImages)
    (S : U11N19.SolverExp n N) {σplus ε_sm : ℝ} {m_exp : ℕ}
    (hSS : U11N18.ExpSmoothSub S.E m_exp ε_sm)
    (hε0 : 0 ≤ ε_sm) (hε3 : U11H2.epsP ε_sm n ≤ 1 / 3)
    (hσplus : 0 < σplus)
    (hsm_seg : S.E.Smooth →
      U11H2.SmoothAt ε_sm (S.E.σ0 / 2) (Submodule.span ℤ (Set.range S.b_X)))
    (hsm_end : U11H2.SmoothAt ε_sm (σplus / 2) (Submodule.span ℤ (Set.range S.b_X))) :
    U11N19.Prop209cStmt S σplus (m_exp : ℝ) (U11H2.epsP ε_sm n) :=
  prop209c_of_expSmoothSub hF hLI (Data.ofSolver S) hSS hε0 hε3 hσplus hsm_seg hsm_end

end U11N21

end
