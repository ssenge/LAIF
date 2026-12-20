import Mathlib
import U11N15_NonVac
import U11N18_Main

/-!
# Concrete examples on `ℤ` and `exExp`, and failing cases

Instantiates the experiment-backed constructions of `U11N18_LamPath`, `U11N18_NearModel`, and
`U11N18_Main` on:

* `U11M6.exExp` and its offset-parametrized zero-span variant `exExpOffset u0` (with `n = 16`,
  `N = 2`), paired with a concrete `U11N15.RoundSpec` and `ConcreteRoundFamily` over the
  one-dimensional integer lattice `U11N15.latZ` (`ℤ`) of `U11N15_NonVac`;
* `U11M6.exExpNonConst`, verifying non-triviality (`gammaLam exExpNonConst 0 0 ≠ 0`) together
  with `prop209a_of_exp`.

The examples at `N = 2` are components (single fields and earlier structures); none of them is an
instance of `U11N25.ClosedSolverInst2`, and for one sample (`m_exp = 1`) `SolverAdv` requires `N_slot ≥ 3`.

Also proves four explicit failing cases demonstrating that none of the remaining named hypotheses
(`ExpGap`, `ExpProp209cEnd`, `ExpSmoothSub`, `NearMoMValid`) can be dropped:
* `failing_exExp_gap` (`U11M6.exExp` violates `ExpGap` for every `ϖ > 0`);
* `failing_exExp_prop209c_shifted` (shifting `lnF0` violates `ExpProp209cEnd`);
* `failing_exExp_no_smoothSub` (`U11M6.exExp` with `X = ⊥`, `spanX = ⊤` violates `ExpSmoothSub`);
* `failing_nearMoM_biased` (biased estimator violates `NearMoMValid` and `U11N4.I_NearMoM`).
-/

noncomputable section

open Finset Classical MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace U11N18

/-! ## Offset-parametrized zero-span variant of `U11M6.exExp` -/

/-- The zero sublattice `⊥` of `VS n` is smooth at every width `s` and level `ε ≥ 0`. -/
lemma smoothAt_bot {n : ℕ} {ε s : ℝ} :
    U11H2.SmoothAt ε s (⊥ : Submodule ℤ (U11G.VS n)) := by
  intro W hW
  have hWbot : W = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hmem : x ∈ Submodule.span ℝ ((⊥ : Submodule ℤ (U11G.VS n)) : Set (U11G.VS n)) :=
      (hW hx).1
    simpa using hmem
  subst hWbot
  have hrk : U11H2.rk (⊥ : Submodule ℤ (U11G.VS n)) = 0 := by
    unfold U11H2.rk
    simp
  rw [hrk, pow_zero, ENNReal.ofReal_one]
  unfold U11H2.rho
  have h0 : (0 : U11G.VS n) ∈ ((⊥ : Submodule ℤ (U11G.VS n)) : Set (U11G.VS n)) :=
    Submodule.zero_mem _
  rw [tsum_eq_single (⟨0, h0⟩ : {y : U11G.VS n // y ∈ ((⊥ : Submodule ℤ (U11G.VS n)) : Set (U11G.VS n))})]
  · simp
  · intro y hy
    exact absurd (Subtype.ext ((Submodule.mem_bot ℤ).1 y.2)) hy

/-- Constant-acceptance slot experiment in dimension `n = 16, N = 2` obtained from `U11M6.exExp`
by setting `spanX = ⊥` and offset `u0`. -/
def exExpOffset (u0 : U11G.VS 16) : U11M6.Exp 16 2 where
  m := U11M6.exExp.m
  b := U11M6.exExp.b
  hb := U11M6.exExp.hb
  Φ0 := U11M6.exExp.Φ0
  Φ0_meas := U11M6.exExp.Φ0_meas
  Φ0_bd := U11M6.exExp.Φ0_bd
  Λ0 := U11M6.exExp.Λ0
  Λ0_lat := U11M6.exExp.Λ0_lat
  Λ0_le := U11M6.exExp.Λ0_le
  Φ0_per := U11M6.exExp.Φ0_per
  Ei := U11M6.exExp.Ei
  Pi := U11M6.exExp.Pi
  e := U11M6.exExp.e
  u0 := u0
  spanX := ⊥
  Smooth := U11M6.exExp.Smooth
  lnF0 := U11M6.exExp.lnF0
  Ei_sa := U11M6.exExp.Ei_sa
  Ei_idem := U11M6.exExp.Ei_idem
  Ei_tr := U11M6.exExp.Ei_tr
  Pi_sa := U11M6.exExp.Pi_sa
  Pi_idem := U11M6.exExp.Pi_idem
  Ei_e := U11M6.exExp.Ei_e
  e_norm := U11M6.exExp.e_norm
  Ei_noise := U11M6.exExp.Ei_noise
  R := U11M6.exExp.R
  hR := U11M6.exExp.hR
  hRN := U11M6.exExp.hRN
  P := U11M6.exExp.P
  j := U11M6.exExp.j
  hj := U11M6.exExp.hj
  hP := U11M6.exExp.hP
  hEi := U11M6.exExp.hEi
  hRY := U11M6.exExp.hRY
  Φ0_rot := U11M6.exExp.Φ0_rot
  ipm := U11M6.exExp.ipm
  σ0 := U11M6.exExp.σ0
  hσ0 := U11M6.exExp.hσ0
  X := U11M6.exExp.X
  hX := fun _ hv => by
    rw [(Submodule.mem_bot ℤ).1 hv]
    exact Submodule.zero_mem _
  hΛ := fun μ v hv => by
    rw [(Submodule.mem_bot ℤ).1 hv]
    exact ⟨0, Submodule.zero_mem _, by simp⟩

lemma exExpOffset_DerivF (u0 : U11G.VS 16) : U11N11.I_DerivF (exExpOffset u0) := by
  intro μ
  have hF : (exExpOffset u0).Fμ = fun _ => (1 : ℝ) := by
    funext a
    unfold U11M6.Exp.Fμ U11M6.Exp.Fnum U11M6.Exp.Fden
    have h1 : ∀ y, (exExpOffset u0).Φ0 y = 1 := fun _ => rfl
    simp_rw [h1, one_mul]
    exact div_self ((exExpOffset u0).Fden_pos a).ne'
  have hrhs : (exExpOffset u0).Fμ μ * U11M6.Eτ (exExpOffset u0) μ -
      U11M6.EΦτ (exExpOffset u0) μ = 0 := by
    rw [hF]
    unfold U11M6.Eτ U11M6.EΦτ
    have h1 : ∀ y, (exExpOffset u0).Φ0 y = 1 := fun _ => rfl
    simp_rw [h1, one_mul]
    ring
  rw [hrhs, hF]
  exact hasDerivAt_const μ (1 : ℝ)

lemma exExpOffset_EGE (u0 : U11G.VS 16) : U11N11.I_EGE (exExpOffset u0) := by
  intro μ _
  rw [U11M6.gamma_const (exExpOffset u0) μ 1 (fun _ => rfl),
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  unfold U11G.trE
  ext x
  simp

lemma exExpOffset_KG (u0 : U11G.VS 16) : U11N11.I_KG (exExpOffset u0) := by
  intro μ _
  rw [U11M6.gamma_const (exExpOffset u0) μ 1 (fun _ => rfl), ContinuousLinearMap.comp_zero]
  unfold U11G.trE
  simp

lemma exExpOffset_Jμ_norm_le (u0 : U11G.VS 16) (μ : ℝ) :
    ‖(exExpOffset u0).Jμ μ‖ ≤ Real.sqrt 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun w => ?_
  have hnorm : ‖(exExpOffset u0).Jμ μ w‖ = ‖w‖ := by
    have hsq : ‖(exExpOffset u0).Jμ μ w‖ ^ 2 = ‖w‖ ^ 2 := by
      change ‖U11M6.toES 16 2
        (w, -((0 : U11G.VS 16 →ₗ[ℝ] (U11G.VS 16 →L[ℝ] U11G.RN 2)) _ w))‖ ^ 2 = ‖w‖ ^ 2
      rw [U11M6.norm_toES_sq]
      simp
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg w))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  rw [hnorm]
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt zero_le_one (by norm_num)]
    norm_num
  nlinarith [norm_nonneg w]

lemma exExpOffset_smoothSub (u0 : U11G.VS 16) (ε_smooth : ℝ) :
    ExpSmoothSub (exExpOffset u0) 1 ε_smooth :=
  ⟨rfl, fun μ _ => exExpOffset_Jμ_norm_le u0 μ,
    ⟨⊥, le_rfl, by simp [exExpOffset], smoothAt_bot⟩⟩

lemma exExpOffset_slotModel_Θ (u0 : U11G.VS 16) :
    (U11N11.slotModel_of_experiment (exExpOffset u0)
      (exExpOffset_DerivF u0) (exExpOffset_EGE u0) (exExpOffset_KG u0)).Θ = 0 := by
  unfold U11G.SlotModel.Θ
  have ht0 : ∀ μ, (U11N11.slotModel_of_experiment (exExpOffset u0)
      (exExpOffset_DerivF u0) (exExpOffset_EGE u0) (exExpOffset_KG u0)).t μ = 0 := fun μ =>
    U11M6.gamma_const_tr_zero (exExpOffset u0) μ 1 (fun _ => rfl)
  simp [ht0]

lemma exExpOffset_slotModel_A (u0 : U11G.VS 16) :
    (U11N11.slotModel_of_experiment (exExpOffset u0)
      (exExpOffset_DerivF u0) (exExpOffset_EGE u0) (exExpOffset_KG u0)).A = 0 := by
  unfold U11G.SlotModel.A
  have ht0 : ∀ μ, (U11N11.slotModel_of_experiment (exExpOffset u0)
      (exExpOffset_DerivF u0) (exExpOffset_EGE u0) (exExpOffset_KG u0)).t μ = 0 := fun μ =>
    U11M6.gamma_const_tr_zero (exExpOffset u0) μ 1 (fun _ => rfl)
  simp [ht0]

lemma exExpOffset_slotModel_W (u0 : U11G.VS 16) :
    (U11N11.slotModel_of_experiment (exExpOffset u0)
      (exExpOffset_DerivF u0) (exExpOffset_EGE u0) (exExpOffset_KG u0)).W = 0 := by
  unfold U11G.SlotModel.W
  have ht0 : ∀ μ, (U11N11.slotModel_of_experiment (exExpOffset u0)
      (exExpOffset_DerivF u0) (exExpOffset_EGE u0) (exExpOffset_KG u0)).t μ = 0 := fun μ =>
    U11M6.gamma_const_tr_zero (exExpOffset u0) μ 1 (fun _ => rfl)
  simp [ht0]

lemma exExpOffset_slotEmb_u0 (u0 : U11G.VS 16) :
    let seg := U11N11.slotModel_of_experiment (exExpOffset u0)
      (exExpOffset_DerivF u0) (exExpOffset_EGE u0) (exExpOffset_KG u0)
    U11AD.slotEmb seg (seg.Pi seg.u0) = u0 := by
  unfold U11AD.slotEmb
  change (Real.sqrt (((2 : ℕ) : ℝ) / 2) • ContinuousLinearMap.id ℝ (U11G.VS 16))
    ((ContinuousLinearMap.id ℝ (U11G.VS 16)) u0) = u0
  rw [show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.sqrt_one, one_smul]
  rfl

/-! ## Concrete `NearMoMBatches` on `Unit` matching zero invariants -/

private lemma theta0_two_one_pos : 0 < U11G.theta0 2 1 := by
  unfold U11G.theta0
  have hh := U11N14.hh_pos_of_two_le (N := 2) le_rfl
  positivity

private lemma frob_zero_local {n N : ℕ} :
    U11G.frob (0 : U11G.ES n N →L[ℝ] U11G.VS n) = 0 := by
  have hle : U11G.frob (0 : U11G.ES n N →L[ℝ] U11G.VS n) ≤ Real.sqrt n * 0 :=
    U11G.frob_le (0 : U11G.ES n N →L[ℝ] U11G.VS n) le_rfl fun y w => by simp
  rw [mul_zero] at hle
  exact le_antisymm hle (U11G.frob_nonneg _)

/-- Exact zero-batch `NearMoMBatches` on `Ω = Unit` at `n = 16, N = 2, θ0 = theta0 2 1, ε0 = 1/4`. -/
def zeroNearBatches :
    NearMoMBatches 16 2 (U11G.theta0 2 1) (varpiOf 2 (U11G.theta0 2 1)) (1 / 4) where
  Ω := Unit
  wt := fun _ => 1
  wt_nonneg := fun _ => zero_le_one
  wt_sum := by simp
  d1 := 1
  v1 := 1
  ε1 := U11F.eps2 (U11G.theta0 2 1) 16 / 3
  scale1 := 1
  hv1 := one_pos
  hε1 := by
    unfold U11F.eps2
    have := theta0_two_one_pos
    positivity
  scale1_pos := one_pos
  hε1_bd := by linarith
  toΘ := fun y => y 0
  toW := fun _ => 0
  toΘ_lip := fun y z => by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) (0 : Fin 1)
  toW_lip := fun _ _ => by simp [frob_zero_local, norm_nonneg]
  refW1 := fun _ => 1
  refW1_nonneg := fun _ => zero_le_one
  refW1_sum := by simp
  Z1 := fun _ => (0 : U11M8.Euc 1)
  batches1 := fun _ _ _ => (0 : U11M8.Euc 1)
  batchLaw1 := fun _ => Measure.dirac (fun _ => (0 : U11M8.Euc 1))
  batchLaw1_prob := fun _ => inferInstance
  d2 := 1
  v2 := 1
  ε2 := varpiOf 2 (U11G.theta0 2 1) / (300 * ((16 : ℕ) : ℝ) ^ 2)
  scale2 := 1
  hv2 := one_pos
  hε2 := by
    have := varpiOf_pos (N := 2) le_rfl theta0_two_one_pos
    positivity
  scale2_pos := one_pos
  hε2_bd := by
    have h : 3 * (varpiOf 2 (U11G.theta0 2 1) / (300 * ((16 : ℕ) : ℝ) ^ 2)) =
        1 * (varpiOf 2 (U11G.theta0 2 1) / (100 * ((16 : ℕ) : ℝ) ^ 2)) := by ring
    exact le_of_eq h
  toG := fun _ => 0
  toG_lip := fun _ _ => by
    have : U11N4.frobM (0 : U11N4.Mat 16) = 0 := by simp [U11N4.frobM]
    rw [sub_self, this]
    exact norm_nonneg _
  refW2 := fun _ _ => 1
  refW2_nonneg := fun _ _ => zero_le_one
  refW2_sum := fun _ => by simp
  Z2 := fun _ _ => (0 : U11M8.Euc 1)
  batches2 := fun _ _ _ _ => (0 : U11M8.Euc 1)
  batchLaw2 := fun _ _ => Measure.dirac (fun _ => (0 : U11M8.Euc 1))
  batchLaw2_prob := fun _ _ => inferInstance

lemma zeroNearBatches_valid :
    NearMoMValid zeroNearBatches (0 : ℝ) (0 : U11G.ES 16 2 →L[ℝ] U11G.VS 16)
      (fun _ => (0 : U11N4.Mat 16)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ∑ _ : Unit, (1 : ℝ) * ‖(0 : U11M8.Euc 1)‖ ^ 2 ≤ 1
    simp
  · change (∑ _ : Unit, (1 : ℝ) • (0 : U11M8.Euc 1)) (0 : Fin 1) = (1 : ℝ) * 0
    simp
  · change (0 : U11G.ES 16 2 →L[ℝ] U11G.VS 16) = (1 : ℝ) • 0
    simp
  · intro k A _
    have hlaw : U11N3.finLaw zeroNearBatches.refW1 zeroNearBatches.Z1 =
        Measure.dirac (0 : U11M8.Euc zeroNearBatches.d1) :=
      U11N3.finLaw_const zeroNearBatches.refW1_nonneg zeroNearBatches.refW1_sum
        (0 : U11M8.Euc zeroNearBatches.d1)
    have hpi : (Measure.pi fun _ : Fin (U11M8.momBatchSize zeroNearBatches.v1 zeroNearBatches.ε1) =>
        U11N3.finLaw zeroNearBatches.refW1 zeroNearBatches.Z1) =
        Measure.dirac (fun _ : Fin (U11M8.momBatchSize zeroNearBatches.v1 zeroNearBatches.ε1) =>
          (0 : U11M8.Euc zeroNearBatches.d1)) := by
      simp_rw [hlaw]; exact U11N3.pi_dirac _
    have hbl : zeroNearBatches.batchLaw1 k =
        Measure.dirac (fun _ : Fin (U11M8.momBatchSize zeroNearBatches.v1 zeroNearBatches.ε1) =>
          (0 : U11M8.Euc zeroNearBatches.d1)) := rfl
    rw [hpi, hbl, sub_self, abs_zero]
    norm_num
  · have h1 : U11N3.finLaw zeroNearBatches.wt zeroNearBatches.batches1 =
        Measure.dirac (fun _ _ => (0 : U11M8.Euc 1)) :=
      U11N3.finLaw_const zeroNearBatches.wt_nonneg zeroNearBatches.wt_sum
        (fun _ _ => (0 : U11M8.Euc 1))
    rw [h1]
    exact (U11N3.pi_dirac (fun _ _ => (0 : U11M8.Euc 1))).symm
  · intro _
    change ∑ _ : Unit, (1 : ℝ) * ‖(0 : U11M8.Euc 1)‖ ^ 2 ≤ 1
    simp
  · intro _
    change (0 : U11N4.Mat 16) = (1 : ℝ) • 0
    simp
  · intro b k A _
    have hlaw : U11N3.finLaw (zeroNearBatches.refW2 b) (zeroNearBatches.Z2 b) =
        Measure.dirac (0 : U11M8.Euc zeroNearBatches.d2) :=
      U11N3.finLaw_const (zeroNearBatches.refW2_nonneg b) (zeroNearBatches.refW2_sum b)
        (0 : U11M8.Euc zeroNearBatches.d2)
    have hpi : (Measure.pi fun _ : Fin (U11M8.momBatchSize zeroNearBatches.v2 zeroNearBatches.ε2) =>
        U11N3.finLaw (zeroNearBatches.refW2 b) (zeroNearBatches.Z2 b)) =
        Measure.dirac (fun _ : Fin (U11M8.momBatchSize zeroNearBatches.v2 zeroNearBatches.ε2) =>
          (0 : U11M8.Euc zeroNearBatches.d2)) := by
      simp_rw [hlaw]; exact U11N3.pi_dirac _
    have hbl : zeroNearBatches.batchLaw2 b k =
        Measure.dirac (fun _ : Fin (U11M8.momBatchSize zeroNearBatches.v2 zeroNearBatches.ε2) =>
          (0 : U11M8.Euc zeroNearBatches.d2)) := rfl
    rw [hpi, hbl, sub_self, abs_zero]
    norm_num
  · intro b
    have h2 : U11N3.finLaw zeroNearBatches.wt (zeroNearBatches.batches2 b) =
        Measure.dirac (fun _ _ => (0 : U11M8.Euc 1)) :=
      U11N3.finLaw_const zeroNearBatches.wt_nonneg zeroNearBatches.wt_sum
        (fun _ _ => (0 : U11M8.Euc 1))
    rw [h2]
    exact (U11N3.pi_dirac (fun _ _ => (0 : U11M8.Euc 1))).symm

/-! ## Concrete `ℤ` instance (`U11N15.latZ`) paired with `exExpOffset` -/

/-- Additive embedding of `ℝ^1` (`U11N15.Pz.n = 1`) into one slot in `ℝ^16` via the first
standard basis vector. -/
def embZ16 : U11M2.Eu U11N15.Pz.n →+ (Fin 1 → U11N7.En 16) where
  toFun v _ := v (0 : Fin U11N15.Pz.n) • (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) : U11N7.En 16)
  map_zero' := by funext _; simp
  map_add' x y := by funext _; simp [add_smul]

/-- Concrete `U11N15.RoundSpec` on the one-dimensional integer lattice `U11N15.latZ` with
slot dimension `16`, rounding rank `1`, and truncation radius `1`. -/
def specZ16 : U11N15.RoundSpec U11N15.Pz U11N15.latZ 1 1 16 1 where
  W := Unit
  T := Unit
  μ := fun _ => 1
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  b := fun _ : Fin 1 => (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) : U11N7.En 16)
  hb := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [Fin.sum_univ_one] at hg
    have h0 : (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) : U11N7.En 16) ≠ 0 := by
      intro h
      have := congrArg (fun x : U11N7.En 16 => x 0) h
      simp at this
    exact (smul_eq_zero.mp hg).resolve_right h0
  hd := le_rfl
  ρ := 1
  emb := embZ16
  emb_dual := fun w hw _ => by
    have hL := U11N15.mem_dualX_latZ w hw
    obtain ⟨z, hz⟩ := (U11M3.mem_lat_single w).mp hL (0 : Fin U11N15.Pz.n)
    change w (0 : Fin U11N15.Pz.n) •
        (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) : U11N7.En 16) ∈ _
    rw [hz, Int.cast_smul_eq_zsmul ℝ z]
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨(0 : Fin 1), rfl⟩)
  emb_inj := fun v₁ _ v₂ _ h => by
    have h0 := congrArg (fun f : Fin 1 → U11N7.En 16 => f 0 (0 : Fin 16)) h
    simp [embZ16] at h0
    ext i
    have hi : i = (0 : Fin U11N15.Pz.n) :=
      Fin.ext (by
        have hlt : i.val < 1 := i.isLt
        change i.val = 0
        omega)
    subst hi
    exact h0
  lamC := fun _ _ _ => 1
  lamC_nonneg := fun _ _ _ => zero_le_one
  lamC_sum := fun _ _ => by simp
  thC := fun _ _ _ _ _ => 0
  AC := fun _ _ _ _ _ => 0

/-- Concrete round family over `U11N15.latZ` (`ℤ`) in slot dimension `16`, matching `exExpOffset`. -/
def familyZ16 :
    U11N15.ConcreteRoundFamily U11N15.Pz U11N15.latZ 1
      (U11N12.qIdeal U11N15.latZ 1) 1 16 1 where
  hR := one_pos
  step := id
  sOf := fun _ => 1
  rMin := 1
  hi := 10
  N := 1
  I := 1
  N1 := 200
  θ0 := U11G.theta0 2 1
  d0 := 1
  B := 1
  q0 := 1 / 8
  f0 := 1 / 4
  ε0 := 1 / 4
  spec := fun _ _ => specZ16
  hAlg := fun _ _ _ => trivial
  Θs := fun _ _ _ _ _ => 0
  As := fun _ _ _ _ _ => 0
  nearP := fun _ => 1
  nearP_nonneg := fun _ => zero_le_one
  nearP_le_one := fun _ => le_rfl

/-- Experiment family over `U11N15.latZ` built from `exExpOffset`. -/
def EF_Z16 : (r : ℝ) → (S : U11M3.Sampler U11N15.latZ) → ℕ → Fin 1 →
    (Fin 1 → U11G.VS 16) → U11M6.Exp 16 2 :=
  fun _ _ _ j u => exExpOffset (u j)

/-- Small positive smoothness parameter `ε_sm = 1 / 100` satisfying `epsP ε_sm 16 ≤ 1 / 2`. -/
def epsSmNV : ℝ := 1 / 100

lemma epsP_epsSmNV_le_half : U11H2.epsP epsSmNV 16 ≤ 1 / 2 := by
  unfold U11H2.epsP epsSmNV
  norm_num

/-- Example on the `ℤ` lattice `U11N15.latZ` with the experiment `exExpOffset` (components at `N = 2`):
all derived witnesses (`varpiOf`, `ExpLink` / `hmatch_of_expLink`, `prop209a_of_exp`,
`prop209b_of_exp`, `prop209bG_of_exp`, `prop209c_of_expProp209cEnd`, `nearMoM_of_lemma215`,
and `U11N15.failLe_concrete`) hold jointly, and `U11M6.exExp` satisfies `prop209a_of_exp`
with `GmOfExp exExp 1 = 0` and `lnFendOfExp exExp 1 = 0`. -/
theorem nonvac_Z_exExp
    (hLI : LinearImagesAll) (hC : Cor54aAll) (hL : Lemma205All)
    (S : U11M3.Sampler U11N15.latZ) :
    let NM := fun r S i j u => nearOrthModelOf (EF_Z16 r S i j u)
      (exExpOffset_DerivF (u j)) (exExpOffset_EGE (u j)) (exExpOffset_KG (u j))
      familyZ16.θ0 1 familyZ16.ε0 zeroNearBatches
    (0 < varpiOf 2 familyZ16.θ0 ∧ U11G.theta0 2 (varpiOf 2 familyZ16.θ0) = familyZ16.θ0) ∧
    ExpLink familyZ16 EF_Z16
      (fun _ _ _ j u => exExpOffset_DerivF (u j))
      (fun _ _ _ j u => exExpOffset_EGE (u j))
      (fun _ _ _ j u => exExpOffset_KG (u j)) ∧
    (∀ i j u, U11Q.tn u ≤ 1 →
      (NM 1 S i j u).seg.Prop209b (1 : ℝ) (U11H2.epsP epsSmNV 16) ∧
      U11N4.I_Prop209a (U11N4.WidthOK 0 1 (NM 1 S i j u).σ0 (NM 1 S i j u).σplus)
        (NM 1 S i j u).Gm (NM 1 S i j u).lnFend
        (fun b => (NM 1 S i j u).seg.lnF (U11N4.NearOrthModel.mu (N := 2) b)) ∧
      U11N4.I_Prop209c (U11N4.WidthOK 0 1 (NM 1 S i j u).σ0 (NM 1 S i j u).σplus)
        (1 : ℝ) (U11H2.epsP epsSmNV 16) (NM 1 S i j u).lnFend
        (fun b => (NM 1 S i j u).seg.lnF0 (U11N4.NearOrthModel.mu (N := 2) b)) ∧
      U11N4.I_Prop209b (U11N4.WidthOK 0 1 (NM 1 S i j u).σ0 (NM 1 S i j u).σplus)
        (NM 1 S i j u).seg.spanX (1 : ℝ) (U11H2.epsP epsSmNV 16) (NM 1 S i j u).Gm ∧
      U11N4.I_NearMoM (NM 1 S i j u).wt (NM 1 S i j u).Good familyZ16.ε0) ∧
    (U11N4.I_Prop209a True (GmOfExp U11M6.exExp 1) (lnFendOfExp U11M6.exExp 1)
      (fun b => U11M6.exExp.lnF (U11N4.NearOrthModel.mu (N := 2) b)) ∧
      GmOfExp U11M6.exExp 1 true = 0 ∧ lnFendOfExp U11M6.exExp 1 true = 0) ∧
    U11N12.I_FailLe (U11N15.concreteM one_pos specZ16 1 1 1)
      (fun a => (U11N12.qIdeal U11N15.latZ 1).law
        (U11N15.concreteUOf (U11N12.qIdeal U11N15.latZ 1) specZ16 one_pos 1 1 (fun _ => trivial) a))
      (U11M7.groupG U11N15.latZ 1) 1 1 1 := by
  intro NM
  have hθ0 : 0 < familyZ16.θ0 := theta0_two_one_pos
  have hε0 : 0 < epsSmNV := by unfold epsSmNV; norm_num
  have hε1 : epsSmNV < 1 := by unfold epsSmNV; norm_num
  refine ⟨⟨varpiOf_pos le_rfl hθ0, theta0_varpiOf le_rfl hθ0⟩, ?_, ?_, ?_, ?_⟩
  · intro r S' i j u _
    dsimp only [EF_Z16, familyZ16]
    refine ⟨exExpOffset_slotModel_Θ (u j), ?_, exExpOffset_slotEmb_u0 (u j)⟩
    rw [exExpOffset_slotModel_A (u j), map_zero]
  · intro i j u _
    have hb := prop209b_of_exp (hLI 16 2) (hC 16 2) (hL 16 2) (exExpOffset (u j))
      (exExpOffset_DerivF (u j)) (exExpOffset_EGE (u j)) (exExpOffset_KG (u j))
      hε0 hε1 epsP_epsSmNV_le_half (exExpOffset_smoothSub (u j) epsSmNV)
    have ha := prop209a_of_exp (exExpOffset (u j)) 1
      (U11N4.WidthOK 0 1 (NM 1 S i j u).σ0 (NM 1 S i j u).σplus)
    have hc : U11N4.I_Prop209c (U11N4.WidthOK 0 1 (NM 1 S i j u).σ0 (NM 1 S i j u).σplus)
        (1 : ℝ) (U11H2.epsP epsSmNV 16) (NM 1 S i j u).lnFend
        (fun b => (NM 1 S i j u).seg.lnF0 (U11N4.NearOrthModel.mu (N := 2) b)) := by
      refine prop209c_of_expProp209cEnd (exExpOffset (u j)) 1 (1 : ℝ) (U11H2.epsP epsSmNV 16) _ ?_
      intro b
      rw [lnFendOfExp_const (exExpOffset (u j)) 1 (fun _ => rfl) b]
      have hln0 : (exExpOffset (u j)).lnF0 (U11N4.NearOrthModel.mu (N := 2) b) = 0 := rfl
      rw [hln0, sub_self, abs_zero]
      have hpos := epsP_pos hε0 (by norm_num : 1 ≤ 16)
      positivity
    have hbG := prop209bG_of_exp (N := 2) le_rfl (hLI 16 2) (hC 16 2) (hL 16 2)
      (exExpOffset (u j)) 1 (U11N4.WidthOK 0 1 (NM 1 S i j u).σ0 (NM 1 S i j u).σplus)
      hε0 hε1 epsP_epsSmNV_le_half (exExpOffset_smoothSub (u j) epsSmNV)
    have hmom : U11N4.I_NearMoM (NM 1 S i j u).wt (NM 1 S i j u).Good familyZ16.ε0 := by
      refine nearMoM_of_lemma215 (N := 2) le_rfl (exExpOffset (u j))
        (exExpOffset_DerivF (u j)) (exExpOffset_EGE (u j)) (exExpOffset_KG (u j))
        hθ0 (by norm_num [familyZ16]) (by norm_num [familyZ16]) zeroNearBatches ?_
      rw [exExpOffset_slotModel_Θ (u j), exExpOffset_slotModel_W (u j)]
      have hGm0 : GmOfExp (exExpOffset (u j)) 1 = fun _ => 0 :=
        funext fun b => GmOfExp_const (exExpOffset (u j)) 1 1 (fun _ => rfl) b
      rw [hGm0]
      exact zeroNearBatches_valid
    rw [Nat.cast_one] at hb hbG
    exact ⟨hb, ha, hc, hbG, hmom⟩
  · exact ⟨prop209a_of_exp U11M6.exExp 1 True,
      GmOfExp_const U11M6.exExp 1 1 (fun _ => rfl) true,
      lnFendOfExp_const U11M6.exExp 1 (fun _ => rfl) true⟩
  · exact U11N15.failLe_concrete (U11N12.qIdeal U11N15.latZ 1) one_pos specZ16 one_pos 1 1
      (fun _ => trivial)

/-- Scaling-path example on `U11M6.exExpNonConst`: `prop209a_of_exp` holds and
the second-moment difference operator `gammaLam exExpNonConst 0 0` is nonzero. -/
theorem nonvac_exExpNonConst_lam :
    U11N4.I_Prop209a True (GmOfExp U11M6.exExpNonConst 1) (lnFendOfExp U11M6.exExpNonConst 1)
      (fun b => U11M6.exExpNonConst.lnF (U11N4.NearOrthModel.mu (N := 2) b)) ∧
    gammaLam U11M6.exExpNonConst 0 0 ≠ 0 := by
  refine ⟨prop209a_of_exp U11M6.exExpNonConst 1 True, ?_⟩
  rw [gammaLam_zero]
  exact U11M6.gammaOp_exExpNonConst_ne_zero

/-! ## Failing cases demonstrating necessity of the named hypotheses -/

/-- Failing case 1: `U11M6.exExp` has `lnF0 ≡ 0`, so `ExpGap U11M6.exExp ϖ` fails for every
`ϖ > 0`. Thus `hgap` cannot be derived from `EF : U11M6.Exp` alone. -/
theorem failing_exExp_gap {ϖ : ℝ} (hϖ : 0 < ϖ) : ¬ ExpGap U11M6.exExp ϖ := by
  intro h
  unfold ExpGap at h
  change ϖ ≤ |(0 : ℝ) - 0| at h
  rw [sub_self, abs_zero] at h
  linarith

/-- Failing case 2: shifting the unconstrained `lnF0` field of `U11M6.exExp` to the constant `10`
violates `ExpProp209cEnd` at `m' = 1` for every `ε' ≤ 1 / 2`. Thus `hc` cannot be derived from
`EF : U11M6.Exp` alone. -/
theorem failing_exExp_prop209c_shifted {ε' : ℝ} (hε' : ε' ≤ 1 / 2) :
    ¬ ExpProp209cEnd { U11M6.exExp with lnF0 := fun _ => 10 } 1 1 ε' := by
  intro h
  have h0 := h false
  have hln : lnFendOfExp { U11M6.exExp with lnF0 := fun _ => 10 } 1 false = 0 :=
    lnFendOfExp_const { U11M6.exExp with lnF0 := fun _ => 10 } 1 (fun _ => rfl) false
  rw [hln] at h0
  change |(0 : ℝ) - 10| ≤ 3 * 1 * ε' at h0
  norm_num at h0
  linarith

/-- Failing case 3: `U11M6.exExp` has `X = ⊥` and `spanX = ⊤` in dimension `16`, so no sublattice
`X' ≤ exExp.X` can span `exExp.spanX`; hence `ExpSmoothSub` fails on `U11M6.exExp`. -/
theorem failing_exExp_no_smoothSub (m_exp : ℕ) (ε_smooth : ℝ) :
    ¬ ExpSmoothSub U11M6.exExp m_exp ε_smooth := by
  rintro ⟨_, _, X', hX'X, hspan, _⟩
  have hX'bot : X' = ⊥ := le_bot_iff.1 hX'X
  subst hX'bot
  have htop_eq_bot : (⊤ : Submodule ℝ (U11G.VS 16)) = ⊥ := by
    simpa [U11M6.exExp] using hspan
  have he : (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) : U11G.VS 16) ∈
      (⊥ : Submodule ℝ (U11G.VS 16)) := by
    rw [← htop_eq_bot]
    exact Submodule.mem_top
  have h0 : (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) : U11G.VS 16) = 0 :=
    (Submodule.mem_bot ℝ).1 he
  have hval := congrArg (fun v : U11G.VS 16 => v 0) h0
  simp at hval

/-- Biased `NearMoMBatches` on `Ω = Unit` returning `Θ' = 1` against `Θ = 0`. -/
def biasedNearBatches :
    NearMoMBatches 16 2 (U11G.theta0 2 1) (varpiOf 2 (U11G.theta0 2 1)) (1 / 4) :=
  { zeroNearBatches with
    Z1 := fun _ => WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
    batches1 := fun _ _ _ => WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
    batchLaw1 := fun _ => Measure.dirac (fun _ => WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)))
    batchLaw1_prob := fun _ => inferInstance }

/-- Failing case 4: on `biasedNearBatches` paired with `exExpOffset 0`, `NearMoMValid` and
`U11N4.I_NearMoM` both fail at `ε0 = 1 / 4`. -/
theorem failing_nearMoM_biased :
    let NM := nearOrthModelOf (exExpOffset 0)
      (exExpOffset_DerivF 0) (exExpOffset_EGE 0) (exExpOffset_KG 0)
      (U11G.theta0 2 1) 1 (1 / 4) biasedNearBatches
    ¬ NearMoMValid biasedNearBatches NM.seg.Θ NM.seg.W NM.Gm ∧
    ¬ U11N4.I_NearMoM NM.wt NM.Good (1 / 4) := by
  intro NM
  have hnotV : ¬ NearMoMValid biasedNearBatches NM.seg.Θ NM.seg.W NM.Gm := by
    rintro ⟨_, ⟨hmeanΘ, _⟩, _⟩
    have hΘ : NM.seg.Θ = 0 := exExpOffset_slotModel_Θ 0
    rw [hΘ] at hmeanΘ
    change (∑ _ : Unit, (1 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))) (0 : Fin 1) =
      (1 : ℝ) * 0 at hmeanΘ
    rw [Fintype.sum_unique, one_smul, mul_zero] at hmeanΘ
    change (1 : ℝ) = 0 at hmeanΘ
    norm_num at hmeanΘ
  have hnotI : ¬ U11N4.I_NearMoM NM.wt NM.Good (1 / 4) := by
    intro hI
    have hnotG : ¬ NM.Good () := by
      rintro ⟨h1, _, _⟩
      have hΘ : NM.seg.Θ = 0 := exExpOffset_slotModel_Θ 0
      have hθ0_eq : NM.θ0 = U11G.theta0 2 1 := by
        unfold U11N4.NearOrthModel.θ0
        exact theta0_varpiOf (N := 2) le_rfl theta0_two_one_pos
      have hhb : 0 < U11M8.momBatchSize biasedNearBatches.v1 biasedNearBatches.ε1 :=
        U11N3.momBatchSize_pos biasedNearBatches.hv1 biasedNearBatches.hε1
      have hhm : 0 < U11M8.momNumBatches ((1 / 4 : ℝ) / 3) :=
        U11N3.momNumBatches_pos (by norm_num) (by norm_num)
      have hΘ' : NM.Θ' () = 1 := by
        change (1 : ℝ)⁻¹ * (U11M8.medOfMeans biasedNearBatches.ε1
          (fun _ => U11M8.batchMean (fun _ => WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))))) 0 = 1
        simp_rw [U11N3.batchMean_const hhb]
        rw [U11N3.medOfMeans_const hhm biasedNearBatches.hε1.le]
        simp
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
    change (if NM.Good () then (0 : ℝ) else 1) ≤ 1 / 4 at hI
    simp only [hnotG, ite_false] at hI
    norm_num at hI
  exact ⟨hnotV, hnotI⟩

end U11N18

end
