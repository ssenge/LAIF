import Mathlib
import U11N14_Main
import U11N15_Concrete
import U11N16_Slot
import U11N16_MoM

/-!
# Concrete non-vacuity instances and failing cases

Constructs:
* `P1` and `lat1`: rank-1 module lattice `ℤ` in `ℝ^1` (`N = 1, d = 1, n = 1, R = 1`);
* `tinySpec`: explicit `U11N15.RoundSpec` with `d = 1`, `S_cnt = 1`, `n = 1`, and rank-1 lattice
  `lat1`, together with explicit `SlotConcSpec`, `MomSpec`, `RoundLinkNP`, and tail-bucket mass
  bound `<= 1 / 100`;
* `nonvac_concrete_witnesses`: verifies `slotConcLinkKept_concrete`, `momLink_concrete`,
  `roundLinkNP_concrete`, `hF23b_concrete`, `hBab_concrete`, `hMoM_concrete`, and
  `U11N15.failLe_concrete` on `tinySpec`;
* `nonvac_hL213e_concrete`: verifies `hL213e_concrete` on a concrete `ConcreteRoundFamily` in
  dimension `16`;
* `failing_concreteM_bucket_fact23c`: proves that the full-law `Fact23cFinite M.ν x s_err`
  fails on `tinySpec` for every `s_err > 0` and every `x` odd on kept errors satisfying `hev` at
  `none`;
* `failing_unbounded_dom_fact23c`: proves that for every `s_err > 0` and bound `M_bd`, there
  exists a `RoundSpec` and a symmetric probability law dominating `dGauss 1 (groupG lat1 1)` by
  a factor exceeding `M_bd` that violates `Fact23cFinite`.
-/

noncomputable section

open Finset Classical MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

namespace U11N16

/-! ## Rank-1 module lattice `lat1` in `ℝ^1` -/

/-- Minimal solver parameters `N = 1, d = 1` (dimension `n = 1`). -/
def P1 : MlweC.Par := ⟨1, 1, 1, 1, 2, 1, 1 / 2, 1 / 2⟩

instance : NeZero P1.N := ⟨by decide⟩

/-- Unique coordinate index in `Fin P1.n` (`P1.n = 1`). -/
def i0_1 : Fin P1.n := ⟨0, by decide⟩

lemma fin_P1_eq (i : Fin P1.n) : i = i0_1 := by
  rcases i with ⟨k, hk⟩
  change k < 1 at hk
  ext
  change k = 0
  omega

lemma fin_P1_N_eq (i : Fin P1.N) : i = 0 := by
  rcases i with ⟨k, hk⟩
  change k < 1 at hk
  ext
  simp only [Fin.val_zero]
  change k = 0
  omega

/-- Standard unit vector in `ℝ^{P1.n}` (`P1.n = 1`). -/
def e0_1 : U11M2.Eu P1.n := EuclideanSpace.single i0_1 (1 : ℝ)

lemma norm_e0_1 : ‖e0_1‖ = 1 := by
  simp [e0_1, PiLp.norm_single]

lemma e0_1_ne_zero : e0_1 ≠ 0 := by
  intro h
  have := norm_e0_1
  rw [h, norm_zero] at this
  norm_num at this

lemma norm_smul_e0_1 (c : ℝ) : ‖c • e0_1‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, norm_e0_1, mul_one]

lemma e0_1_apply (i : Fin P1.n) : e0_1 i = 1 := by
  rw [fin_P1_eq i]
  simp [e0_1]

lemma eq_smul_e0_1 (v : U11M2.Eu P1.n) : v = (v i0_1) • e0_1 := by
  ext i
  rw [fin_P1_eq i]
  simp [e0_1]

lemma linearIndependent_fin1 {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (v : E) (hv : v ≠ 0) : LinearIndependent ℝ (fun _ : Fin 1 => v) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [Fin.sum_univ_one] at hg
  exact (smul_eq_zero.mp hg).resolve_right hv

/-- The rank-1 module lattice `ℤ` in `ℝ^1`. -/
def lat1 : U11M3.ModLat P1 where
  r := P1.n
  b := fun i : Fin P1.n => (EuclideanSpace.single i (1 : ℝ) : U11M3.En P1.n)
  indep := by
    have h := (EuclideanSpace.basisFun (Fin P1.n) ℝ).toBasis.linearIndependent
    have e : (fun i : Fin P1.n => (EuclideanSpace.single i (1 : ℝ) : U11M3.En P1.n)) =
        ⇑(EuclideanSpace.basisFun (Fin P1.n) ℝ).toBasis := by
      ext i : 1; simp [EuclideanSpace.basisFun_apply]
    rw [e]; exact h
  ratl := fun i j => ⟨1, by
    rw [fin_P1_eq i, fin_P1_eq j]
    simp⟩
  inv := by
    intro v hv
    rw [U11M3.mem_lat_single] at hv ⊢
    intro i
    obtain ⟨z, hz⟩ := hv i0_1
    refine ⟨-z, ?_⟩
    change MlweM.sg ((finProdFinEquiv : Fin P1.N × Fin P1.d ≃ Fin (P1.N * P1.d)).symm i).1 *
      v (finProdFinEquiv
        (((finProdFinEquiv : Fin P1.N × Fin P1.d ≃ Fin (P1.N * P1.d)).symm i).1 - 1,
         ((finProdFinEquiv : Fin P1.N × Fin P1.d ≃ Fin (P1.N * P1.d)).symm i).2)) =
      ((-z : ℤ) : ℝ)
    set p : Fin P1.N × Fin P1.d :=
      (finProdFinEquiv : Fin P1.N × Fin P1.d ≃ Fin (P1.N * P1.d)).symm i
    have hidx : finProdFinEquiv (p.1 - 1, p.2) = i0_1 := fin_P1_eq _
    rw [hidx, fin_P1_N_eq p.1, hz]
    simp [MlweM.sg]

lemma e0_1_mem_lat1 : e0_1 ∈ lat1.L :=
  Submodule.subset_span ⟨i0_1, rfl⟩

lemma mem_dualX_lat1 (v : U11M2.Eu P1.n) :
    v ∈ U11M7.dualX lat1 ↔ ∃ z : ℤ, v = (z : ℝ) • e0_1 := by
  constructor
  · intro hv
    obtain ⟨_, hint⟩ := U11M7.mem_dualSub.mp hv
    obtain ⟨z, hz⟩ := hint e0_1 e0_1_mem_lat1
    have hinner : inner ℝ v e0_1 = v i0_1 := by
      unfold e0_1
      rw [EuclideanSpace.inner_single_right]
      simp
    refine ⟨z, ?_⟩
    rw [eq_smul_e0_1 v, ← hinner, hz]
  · rintro ⟨z, rfl⟩
    apply U11M7.mem_dualSub.mpr
    refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span e0_1_mem_lat1), fun x hx => ?_⟩
    have hxL : x ∈ MlweJ.lat
        (fun i : Fin P1.n => (EuclideanSpace.single i (1 : ℝ) : U11M3.En P1.n)) := hx
    obtain ⟨w, hw⟩ := (U11M3.mem_lat_single x).mp hxL i0_1
    refine ⟨z * w, ?_⟩
    rw [real_inner_smul_left]
    have hin : inner ℝ e0_1 x = x i0_1 := by
      unfold e0_1
      rw [EuclideanSpace.inner_single_left]
      simp
    rw [hin, hw]
    push_cast
    ring

lemma mem_groupG_lat1 (v : U11M2.Eu P1.n) :
    v ∈ U11M7.groupG lat1 1 ↔ ∃ z : ℤ, v = (z : ℝ) • e0_1 := by
  change ((1 : ℕ) : ℝ) • v ∈ U11M7.dualX lat1 ↔ _
  simp only [Nat.cast_one, one_smul]
  exact mem_dualX_lat1 v

lemma int_smul_e0_1_mem_groupG (z : ℤ) : (z : ℝ) • e0_1 ∈ U11M7.groupG lat1 1 :=
  (mem_groupG_lat1 _).mpr ⟨z, rfl⟩

lemma keptBall_lat1_zero : U11N15.keptBall lat1 1 one_pos 0 = {0} := by
  ext v
  rw [U11N15.mem_keptBall, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h⟩
    exact norm_le_zero_iff.mp h
  · rintro rfl
    exact ⟨(U11M7.groupG lat1 1).zero_mem, by simp⟩

lemma int_smul_e0_1_mem_keptBall {k : ℕ} {z : ℤ} (hz : |z| ≤ k) :
    (z : ℝ) • e0_1 ∈ U11N15.keptBall lat1 1 one_pos (k : ℝ) := by
  rw [U11N15.mem_keptBall]
  refine ⟨int_smul_e0_1_mem_groupG z, ?_⟩
  rw [norm_smul_e0_1]
  exact_mod_cast hz

/-! ## Exact tail-bucket bounds on `groupG lat1 1` -/

/-- Reindexing equivalence `ℤ ≃ groupG lat1 1`. -/
def intEquivGroupG1 : ℤ ≃ U11M7.groupG lat1 1 where
  toFun z := ⟨(z : ℝ) • e0_1, int_smul_e0_1_mem_groupG z⟩
  invFun g := Classical.choose ((mem_groupG_lat1 g.1).1 g.2)
  left_inv z := by
    have hspec := Classical.choose_spec ((mem_groupG_lat1 ((z : ℝ) • e0_1)).1
      (int_smul_e0_1_mem_groupG z))
    have h0 := congrArg (fun v : U11M2.Eu P1.n => v i0_1) hspec
    simp only [PiLp.smul_apply, smul_eq_mul, e0_1_apply, mul_one] at h0
    exact_mod_cast h0.symm
  right_inv g :=
    Subtype.ext (Classical.choose_spec ((mem_groupG_lat1 g.1).1 g.2)).symm

/-- On `groupG lat1 1`, the discrete Gaussian mass at `0` is strictly less than `1` for every
`s > 0`, so the `ρ = 0` tail-bucket weight is strictly positive. -/
lemma dGauss_lat1_zero_lt_one {s : ℝ} (hs : 0 < s) :
    (U11M2.dGauss s (U11M7.groupG lat1 1) 0).toReal < 1 := by
  have : DiscreteTopology (U11M7.groupG lat1 1) :=
    U11M7.scaledDual_discrete lat1.isLat_L 1 one_pos
  set G := U11M7.groupG lat1 1
  let g0 : G := ⟨0, G.zero_mem⟩
  let g1 : G := ⟨e0_1, by simpa using int_smul_e0_1_mem_groupG 1⟩
  have hne : g0 ≠ g1 := fun h => e0_1_ne_zero (congrArg Subtype.val h).symm
  have hsum_le :
      U11M2.rhoE s (0 : U11M2.Eu P1.n) + U11M2.rhoE s e0_1 ≤ U11M2.rhoMass s G := by
    have h := ENNReal.sum_le_tsum ({g0, g1} : Finset G) (f := fun g : G => U11M2.rhoE s g.1)
    rwa [Finset.sum_pair hne] at h
  have hmass_ne_top : U11M2.rhoMass s G ≠ ⊤ := U11M2.rhoMass_ne_top G hs
  have htoR := ENNReal.toReal_mono hmass_ne_top hsum_le
  have hadd :
      (U11M2.rhoE s (0 : U11M2.Eu P1.n) + U11M2.rhoE s e0_1).toReal = 1 + U11M2.rho s e0_1 := by
    rw [U11M2.rhoE_zero]
    unfold U11M2.rhoE
    rw [ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal (U11M2.rho_nonneg s e0_1)]
  rw [hadd] at htoR
  have hgt1 : 1 < (U11M2.rhoMass s G).toReal := by linarith [U11M2.rho_pos s e0_1]
  have hd : (U11M2.dGauss s G 0).toReal = ((U11M2.rhoMass s G).toReal)⁻¹ := by
    unfold U11M2.dGauss
    rw [U11M2.rhoE_zero, one_div, ENNReal.toReal_inv]
  rw [hd]
  exact inv_lt_one_of_one_lt₀ hgt1

lemma truncWeights_lat1_zero_pos {s : ℝ} (hs : 0 < s) :
    0 < U11N15.truncWeights (U11M7.groupG lat1 1) s (U11N15.keptBall lat1 1 one_pos 0) none := by
  unfold U11N15.truncWeights
  rw [Finset.sum_coe_sort (U11N15.keptBall lat1 1 one_pos 0)
    (fun v => (U11M2.dGauss s (U11M7.groupG lat1 1) v).toReal)]
  rw [keptBall_lat1_zero, Finset.sum_singleton]
  linarith [dGauss_lat1_zero_lt_one hs]

/-- For `0 < s <= 1 / 4`, the `ρ = 0` tail-bucket mass on `groupG lat1 1` is at most `1 / 100`. -/
lemma truncWeights_lat1_zero_le {s : ℝ} (hs : 0 < s) (hs4 : s ≤ 1 / 4) :
    U11N15.truncWeights (U11M7.groupG lat1 1) s (U11N15.keptBall lat1 1 one_pos 0) none ≤
      1 / 100 := by
  have : DiscreteTopology (U11M7.groupG lat1 1) :=
    U11M7.scaledDual_discrete lat1.isLat_L 1 one_pos
  set G := U11M7.groupG lat1 1
  set r : ℝ≥0∞ := ENNReal.ofReal (1 / 1000)
  have hexp48 : Real.exp (-48 : ℝ) ≤ 1 / 1000 := by
    have h12 : (13 : ℝ) ≤ Real.exp 12 := by linarith [Real.add_one_le_exp (12 : ℝ)]
    have h48 : (1000 : ℝ) ≤ Real.exp 48 := by
      have hpow : (13 : ℝ) ^ 4 ≤ (Real.exp 12) ^ 4 := pow_le_pow_left₀ (by norm_num) h12 4
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    rw [Real.exp_neg, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos 48) (by norm_num : (0 : ℝ) < 1000)]
    linarith
  have hterm : ∀ n : ℕ,
      U11M2.rhoE s ((((n + 1 : ℕ) : ℤ) : ℝ) • e0_1) ≤ r ^ (n + 1) := by
    intro n
    unfold U11M2.rhoE U11M2.rho
    rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
    apply ENNReal.ofReal_le_ofReal
    have habs : |((((n + 1 : ℕ) : ℤ) : ℝ))| = (n : ℝ) + 1 := by
      push_cast
      exact abs_of_nonneg (by positivity)
    rw [norm_smul_e0_1, habs]
    have hs2 : s ^ 2 ≤ 1 / 16 := by nlinarith
    have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs
    have hpi : (48 : ℝ) ≤ Real.pi / s ^ 2 := by
      rw [le_div_iff₀ hs2_pos]
      nlinarith [Real.pi_gt_three]
    have hsq_ge : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hexp_le : Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 / s ^ 2) ≤
        Real.exp (-48 : ℝ) ^ (n + 1) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hrew : -Real.pi * ((n : ℝ) + 1) ^ 2 / s ^ 2 = -(Real.pi / s ^ 2) * ((n : ℝ) + 1) ^ 2 := by
        ring
      rw [hrew, Nat.cast_add, Nat.cast_one]
      nlinarith [Real.pi_pos]
    exact hexp_le.trans (pow_le_pow_left₀ (Real.exp_pos _).le hexp48 (n + 1))
  have hterm_neg : ∀ n : ℕ,
      U11M2.rhoE s (((-((n : ℤ) + 1) : ℤ) : ℝ) • e0_1) ≤ r ^ (n + 1) := by
    intro n
    have hnorm : ‖(((-((n : ℤ) + 1) : ℤ) : ℝ) • e0_1)‖ = ‖((((n + 1 : ℕ) : ℤ) : ℝ) • e0_1)‖ := by
      rw [norm_smul_e0_1, norm_smul_e0_1]
      push_cast
      rw [abs_neg]
    have heq : U11M2.rhoE s (((-((n : ℤ) + 1) : ℤ) : ℝ) • e0_1) =
        U11M2.rhoE s ((((n + 1 : ℕ) : ℤ) : ℝ) • e0_1) := by
      unfold U11M2.rhoE U11M2.rho
      rw [hnorm]
    rw [heq]
    exact hterm n
  have hgeom : ∑' n : ℕ, r ^ (n + 1) = ENNReal.ofReal (1 / 999) := by
    have hmul : (fun n : ℕ => r ^ (n + 1)) = fun n => r * r ^ n := by
      funext n; rw [pow_succ']
    rw [hmul, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have h1r : (1 : ℝ≥0∞) - r = ENNReal.ofReal (999 / 1000) := by
      dsimp only [r]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
      norm_num
    rw [h1r]
    dsimp only [r]
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 999 / 1000),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
    norm_num
  have hmass_le : U11M2.rhoMass s G ≤ ENNReal.ofReal (1 + 1 / 100) := by
    let fZ : ℤ → ℝ≥0∞ := fun z => U11M2.rhoE s ((z : ℝ) • e0_1)
    have h1 : U11M2.rhoMass s G = ∑' z : ℤ, fZ z := by
      unfold U11M2.rhoMass
      rw [← intEquivGroupG1.tsum_eq]
      rfl
    have hsplit : ∑' z : ℤ, fZ z =
        (fZ 0 + ∑' n : ℕ, fZ ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, fZ (-((n : ℤ) + 1)) := by
      rw [← tsum_nat_add_neg_add_one (f := fZ) ENNReal.summable, ENNReal.tsum_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [tsum_eq_zero_add' (f := fun n : ℕ => fZ (n : ℤ)) ENNReal.summable]
        rfl
      · exact tsum_congr fun n => congrArg fZ (by omega)
    have hf0 : fZ 0 = 1 := by simp [fZ, U11M2.rhoE_zero]
    have hpos_sum : ∑' n : ℕ, fZ ((n + 1 : ℕ) : ℤ) ≤ ENNReal.ofReal (1 / 999) :=
      (ENNReal.tsum_le_tsum hterm).trans_eq hgeom
    have hneg_sum : ∑' n : ℕ, fZ (-((n : ℤ) + 1)) ≤ ENNReal.ofReal (1 / 999) :=
      (ENNReal.tsum_le_tsum hterm_neg).trans_eq hgeom
    rw [h1, hsplit, hf0]
    calc ((1 : ℝ≥0∞) + ∑' n : ℕ, fZ ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, fZ (-((n : ℤ) + 1))
        ≤ (ENNReal.ofReal 1 + ENNReal.ofReal (1 / 999)) + ENNReal.ofReal (1 / 999) := by
          rw [ENNReal.ofReal_one]
          exact add_le_add (add_le_add le_rfl hpos_sum) hneg_sum
      _ = ENNReal.ofReal ((1 + 1 / 999) + 1 / 999) := by
          rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 999),
            ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 + 1 / 999) (by norm_num : (0 : ℝ) ≤ 1 / 999)]
      _ ≤ ENNReal.ofReal (1 + 1 / 100) := ENNReal.ofReal_le_ofReal (by norm_num)
  have hmass_toR : (U11M2.rhoMass s G).toReal ≤ 1 + 1 / 100 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass_le
    rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 + 1 / 100)] at h
  have hmass_ge1 : 1 ≤ (U11M2.rhoMass s G).toReal := by
    have h := ENNReal.toReal_mono (U11M2.rhoMass_ne_top G hs) (U11M2.one_le_rhoMass s G)
    rwa [ENNReal.toReal_one] at h
  unfold U11N15.truncWeights
  rw [Finset.sum_coe_sort (U11N15.keptBall lat1 1 one_pos 0)
    (fun v => (U11M2.dGauss s G v).toReal), keptBall_lat1_zero, Finset.sum_singleton]
  have hd : (U11M2.dGauss s G 0).toReal = ((U11M2.rhoMass s G).toReal)⁻¹ := by
    unfold U11M2.dGauss
    rw [U11M2.rhoE_zero, one_div, ENNReal.toReal_inv]
  rw [hd]
  have hinv : 1 - ((U11M2.rhoMass s G).toReal)⁻¹ ≤ (U11M2.rhoMass s G).toReal - 1 := by
    have hm_pos : 0 < (U11M2.rhoMass s G).toReal := by linarith
    have h1 : (U11M2.rhoMass s G).toReal * (1 - ((U11M2.rhoMass s G).toReal)⁻¹) =
        (U11M2.rhoMass s G).toReal - 1 := by
      rw [mul_sub, mul_one, mul_inv_cancel₀ hm_pos.ne']
    nlinarith
  linarith

/-! ## Explicit tiny `RoundSpec` (`d = 1, S_cnt = 1, n = 1`, rank-1 lattice `lat1`) -/

/-- Standard unit vector in the slot space `U11N7.En 1`. -/
def u0_1 : U11N7.En 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

lemma norm_u0_1 : ‖u0_1‖ = 1 := by
  simp [u0_1, PiLp.norm_single]

lemma u0_1_ne_zero : u0_1 ≠ 0 := by
  intro h
  have := norm_u0_1
  rw [h, norm_zero] at this
  norm_num at this

lemma norm_smul_u0_1 (c : ℝ) : ‖c • u0_1‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, norm_u0_1, mul_one]

/-- Additive slot embedding `v ↦ (fun _ => (2 * v i0_1) • u0_1)` from `ℝ^{P1.n}` into
`Fin 1 → ℝ^1`. -/
def embTiny : U11M2.Eu P1.n →+ (Fin 1 → U11N7.En 1) where
  toFun v _ := (2 * v i0_1) • u0_1
  map_zero' := by funext _; simp
  map_add' x y := by
    funext _
    change (2 * (x i0_1 + y i0_1)) • u0_1 = (2 * x i0_1) • u0_1 + (2 * y i0_1) • u0_1
    rw [mul_add, add_smul]

/-- Concrete tiny `U11N15.RoundSpec` with `d = 1`, `S_cnt = 1`, `n = 1`, rank-1 lattice `lat1`,
rounding basis `b 0 = 2 • u0_1`, and truncation radius `ρ`. -/
def tinySpecRho (ρ : ℝ) : U11N15.RoundSpec P1 lat1 1 1 1 1 where
  W := Unit
  T := Unit
  μ := fun _ => 1
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  b := fun _ : Fin 1 => (2 : ℝ) • u0_1
  hb := linearIndependent_fin1 ((2 : ℝ) • u0_1) (smul_ne_zero (by norm_num) u0_1_ne_zero)
  hd := le_rfl
  ρ := ρ
  emb := embTiny
  emb_dual := fun w hw _ => by
    obtain ⟨z, rfl⟩ := (mem_dualX_lat1 w).mp hw
    change (2 * (((z : ℝ) • e0_1) i0_1)) • u0_1 ∈ MlweJ.lat (fun _ : Fin 1 => (2 : ℝ) • u0_1)
    have heq : (2 * (((z : ℝ) • e0_1) i0_1)) • u0_1 = z • ((2 : ℝ) • u0_1) := by
      simp only [PiLp.smul_apply, smul_eq_mul, e0_1_apply, mul_one]
      rw [← Int.cast_smul_eq_zsmul ℝ z, smul_smul, mul_comm]
    rw [heq]
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨(0 : Fin 1), rfl⟩)
  emb_inj := fun v₁ _ v₂ _ h => by
    have h0 : (2 * v₁ i0_1) • u0_1 = (2 * v₂ i0_1) • u0_1 := congrFun h 0
    have hc : 2 * v₁ i0_1 = 2 * v₂ i0_1 := by
      have hsub : (2 * v₁ i0_1 - 2 * v₂ i0_1) • u0_1 = 0 := by
        rw [sub_smul, h0, sub_self]
      have hzero : 2 * v₁ i0_1 - 2 * v₂ i0_1 = 0 :=
        (smul_eq_zero.mp hsub).resolve_right u0_1_ne_zero
      linarith
    rw [eq_smul_e0_1 v₁, eq_smul_e0_1 v₂]
    congr 1
    linarith
  lamC := fun _ _ _ => 1
  lamC_nonneg := fun _ _ _ => zero_le_one
  lamC_sum := fun _ _ => by simp
  thC := fun _ _ _ _ _ => 0
  AC := fun _ _ _ _ _ => 0

/-- The `ρ = 0` tiny `RoundSpec` instance. -/
def tinySpec : U11N15.RoundSpec P1 lat1 1 1 1 1 := tinySpecRho 0

lemma gs_tinySpec (i : Fin 1) :
    InnerProductSpace.gramSchmidt ℝ tinySpec.b i = (2 : ℝ) • u0_1 := by
  rw [InnerProductSpace.gramSchmidt_def]
  have : Finset.Iio i = ∅ := by
    ext j
    simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt]
    exact le_of_eq (Subsingleton.elim _ _)
  simp [this, tinySpec, tinySpecRho]

lemma norm_tinySpec_b0 : ‖tinySpec.b ⟨0, tinySpec.hd⟩‖ = 2 := by
  change ‖(2 : ℝ) • u0_1‖ = 2
  rw [norm_smul_u0_1]
  norm_num

/-- One-dimensional orthonormal slot on `U11M2.Eu P1.n`. -/
def eu1Slot : U11E.Slot (U11M2.Eu P1.n) 1 where
  r := 1
  hr := by norm_num
  b := fun _ => e0_1
  orth := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [norm_e0_1]

/-- Error width `s_tiny = 1 / (2 √2 * 20)` for `tinySpec` (`N_err = 2, d_err = 1, C1 = 2, κ = 20, d0 = 1`). -/
def sTiny : ℝ := 1 / (2 * Real.sqrt ((2 * 1 : ℕ) : ℝ) * 20)

lemma sTiny_pos : 0 < sTiny := by
  unfold sTiny
  positivity

lemma sTiny_le_quarter : sTiny ≤ 1 / 4 := by
  unfold sTiny
  have hsq : (1 : ℝ) ≤ Real.sqrt ((2 * 1 : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ ((2 * 1 : ℕ) : ℝ))]
    norm_num
  rw [div_le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt ((2 * 1 : ℕ) : ℝ) * 20)
    (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- Concrete `SlotConcSpec` witness for `tinySpec` at `s = sTiny`, `f0 = 1 / 4`, `d0 = 1`. -/
def tinySlotConcSpec : SlotConcSpec one_pos tinySpec sTiny (1 / 4) 1 where
  N_err := 2
  d_err := 1
  hN_err := le_rfl
  hd_err := le_rfl
  C1_err := 2
  κ_err := 20
  s_err := sTiny
  hC1_err := le_rfl
  hκ_err := by norm_num
  hk_err := by
    have hlog : Real.log (40 * ((2 : ℕ) : ℝ) / (1 / 4 : ℝ)) ≤
        40 * ((2 : ℕ) : ℝ) / (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    norm_num at hlog ⊢
    linarith
  hs_err := rfl
  hs_le := le_rfl
  Sl := fun _ => eu1Slot
  hev_kept := fun v hv => by
    have hv0 : v = 0 := by
      simpa [tinySpec, tinySpecRho, keptBall_lat1_zero] using hv
    subst hv0
    have htn : U11Q.tn (tinySpec.emb 0) = 0 := by
      rw [map_zero]
      apply le_antisymm
      · rw [U11Q.tn_le_iff]; intro _; simp
      · exact (norm_nonneg ((0 : Fin 1 → U11N7.En 1) (0 : Fin 1))).trans
          (U11Q.norm_le_tn (0 : Fin 1 → U11N7.En 1) (0 : Fin 1))
    rw [htn, tripleNorm_zero]

/-- Per-stage median-of-means failure parameter for `tinySpec` (`ε0 = 1/4, I = 1, N1 = 200`). -/
def pMomTiny : ℝ := (1 / 4 : ℝ) / (5 * (((1 : ℕ) : ℝ) + 1) * ((200 : ℕ) : ℝ))

lemma pMomTiny_pos : 0 < pMomTiny := by unfold pMomTiny; norm_num
lemma pMomTiny_lt_one : pMomTiny < 1 := by unfold pMomTiny; norm_num

/-- Concrete `MomSpec` witness for `tinySpec` matching zero segment invariants. -/
def tinyMomSpec :
    MomSpec one_pos tinySpec (U11G.theta0 2 1) 1 pMomTiny
      (fun _ _ _ => 0) (fun _ _ _ => 0) 1 where
  d_mom := 1
  v_mom := 1
  ε_mom := U11G.theta0 2 1 / 1200
  scale := 1
  hv := one_pos
  hε := by
    have := U11N4.theta0_pos
    positivity
  scale_pos := one_pos
  hε3 := by linarith
  hbucket_big := by
    rw [norm_tinySpec_b0]
    norm_num
  toTh := fun y => y 0
  toA := fun _ => 0
  toTh_lip := fun y z => by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) (0 : Fin 1)
  toA_lip := fun y z => by simp [norm_nonneg]
  refWC := fun _ _ _ _ _ => 1
  refWC_nonneg := fun _ _ _ _ _ => zero_le_one
  refWC_sum := fun _ _ _ _ => by
    change ∑ _ : Unit × Unit, (1 : ℝ) = 1
    simp
  ZC := fun _ _ _ _ _ => (0 : U11M8.Euc 1)
  batchesC := fun _ _ _ _ _ _ _ => (0 : U11M8.Euc 1)
  batchLawC := fun _ _ _ _ _ => Measure.dirac (fun _ => (0 : U11M8.Euc 1))
  batchLawC_prob := fun _ _ _ _ _ => inferInstance
  thC_eq := fun _ _ _ _ _ _ _ _ _ _ => by
    have hε : 0 < U11G.theta0 2 1 / 1200 := by
      have := U11N4.theta0_pos
      positivity
    have hp'0 : 0 < pMomTiny / ((1 : ℕ) : ℝ) := by simpa using pMomTiny_pos
    have hp'1 : pMomTiny / ((1 : ℕ) : ℝ) < 1 := by simpa using pMomTiny_lt_one
    have hb : 0 < U11M8.momBatchSize 1 (U11G.theta0 2 1 / 1200) :=
      U11N3.momBatchSize_pos one_pos hε
    have hm : 0 < U11M8.momNumBatches (pMomTiny / ((1 : ℕ) : ℝ)) :=
      U11N3.momNumBatches_pos hp'0 hp'1
    simp only [tinySpec, tinySpecRho, U11N3.batchMean_const hb,
      U11N3.medOfMeans_const hm hε.le, PiLp.zero_apply, inv_one, one_mul]
  AC_eq := fun _ _ _ _ _ _ _ _ _ _ => by simp [tinySpec, tinySpecRho]
  hsplit := fun v _ _ i _ _ =>
    ⟨{ WBefore := Unit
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
       μ_prod := fun _ => by simp [tinySpec, tinySpecRho]
       xiBefore := fun _ => 0
       xi_eq := fun _ => U11N7.xiSeq_zero 1 _ _ (fun _ _ => le_rfl) i
       lamBefore := fun _ _ => 1
       lamBatch := fun _ _ _ _ => 1
       lamBatch_nonneg := fun _ _ _ _ => zero_le_one
       lamBatch_sum := fun _ _ _ => by simp
       lam_prod := fun _ _ => by simp [tinySpec, tinySpecRho]
       batchFn := fun _ _ _ _ => (0 : U11M8.Euc 1)
       batches_eq := fun _ _ _ _ => rfl
       batchLaw_eq := fun _ _ => by
         change Measure.dirac (fun _ => (0 : U11M8.Euc 1)) =
           U11N3.finLaw (fun _ : Unit × Unit => (1 : ℝ) * 1) (fun _ _ => (0 : U11M8.Euc 1))
         exact (U11N3.finLaw_const (fun _ => by norm_num) (by simp)
           (fun _ => (0 : U11M8.Euc 1))).symm }⟩
  hvar := fun _ _ _ _ _ _ _ _ _ => by simp
  hmean := fun _ _ _ _ _ _ _ _ _ => by simp
  hbatch := fun _ _ _ _ _ _ _ _ _ k A _ => by
    have hlaw : U11N3.finLaw (fun _ : Unit × Unit => (1 : ℝ)) (fun _ => (0 : U11M8.Euc 1)) =
        Measure.dirac (0 : U11M8.Euc 1) :=
      U11N3.finLaw_const (fun _ => zero_le_one) (by simp) (0 : U11M8.Euc 1)
    have hpi : (Measure.pi fun _ : Fin (U11M8.momBatchSize 1 (U11G.theta0 2 1 / 1200)) =>
        U11N3.finLaw (fun _ : Unit × Unit => (1 : ℝ)) (fun _ => (0 : U11M8.Euc 1))) =
        Measure.dirac (fun _ => (0 : U11M8.Euc 1)) := by
      simp_rw [hlaw]
      exact U11N3.pi_dirac (fun _ => (0 : U11M8.Euc 1))
    change |(Measure.dirac (fun _ => (0 : U11M8.Euc 1))).real A -
        (Measure.pi fun _ : Fin (U11M8.momBatchSize 1 (U11G.theta0 2 1 / 1200)) =>
          U11N3.finLaw (fun _ : Unit × Unit => (1 : ℝ)) (fun _ => (0 : U11M8.Euc 1))).real A| ≤
        1 / 8
    rw [hpi, sub_self, abs_zero]
    norm_num

/-- Concrete `U11N15.ConcreteRoundFamily` backed by `tinySpec` on `lat1` (`d = 1, S_cnt = 1`). -/
def tinyFamily :
    U11N15.ConcreteRoundFamily P1 lat1 1 (U11N12.qIdeal lat1 1) 1 1 1 where
  hR := one_pos
  step := id
  sOf := fun _ => sTiny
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
  spec := fun _ _ => tinySpec
  hAlg := fun _ _ _ => trivial
  Θs := fun _ _ _ _ _ => 0
  As := fun _ _ _ _ _ => 0
  nearP := fun _ => 1
  nearP_nonneg := fun _ => zero_le_one
  nearP_le_one := fun _ => le_rfl

/-- Non-vacuity for `(1)-(3)` and `hF23b_concrete`, `hBab_concrete`, `hMoM_concrete`, and
`U11N15.failLe_concrete` on the explicit rank-1, `d = 1`, `S_cnt = 1` instance `tinySpec`. -/
theorem nonvac_concrete_witnesses (hF23c : Fact23cDGauss) (S : U11M3.Sampler lat1) :
    Nonempty (SlotConcLinkKept (U11N15.concreteM one_pos tinySpec sTiny 1 1) (1 / 4) 1) ∧
    Nonempty (U11N14.MoMLink (U11N15.concreteM one_pos tinySpec sTiny 1 1)
      (U11G.theta0 2 1) 1 pMomTiny (fun _ _ _ => 0) (fun _ _ _ => 0) 1) ∧
    Nonempty (U11N14.RoundLinkNP (d := 1) (U11N12.qIdeal lat1 1)
      (U11N15.concreteM one_pos tinySpec sTiny 1 1)
      (U11N15.concreteUOf (U11N12.qIdeal lat1 1) tinySpec one_pos 1 1 (fun _ => trivial))
      sTiny 1 1) ∧
    U11N12.I_Fact23b ((U11N15.decoderRoundData_concrete tinyFamily).M 1 S)
      (U11N15.decoderRoundData_concrete tinyFamily).d0
      (U11N15.decoderRoundData_concrete tinyFamily).q0 ∧
    U11N12.I_Babai ((U11N15.decoderRoundData_concrete tinyFamily).M 1 S)
      (U11N15.decoderRoundData_concrete tinyFamily).B ∧
    U11N12.I_MoMFail ((U11N15.decoderRoundData_concrete tinyFamily).M 1 S)
      tinyFamily.θ0 tinyFamily.d0
      (tinyFamily.ε0 / (5 * ((tinyFamily.I : ℝ) + 1) * (tinyFamily.N1 : ℝ)))
      (tinyFamily.Θs 1 S) (tinyFamily.As 1 S) tinyFamily.I ∧
    U11N12.I_FailLe (U11N15.concreteM one_pos tinySpec sTiny 1 1)
      (fun a => (U11N12.qIdeal lat1 1).law
        (U11N15.concreteUOf (U11N12.qIdeal lat1 1) tinySpec one_pos 1 1 (fun _ => trivial) a))
      (U11M7.groupG lat1 1) sTiny 1 1 := by
  have h1 := slotConcLinkKept_concrete hF23c (by decide : 1 ≤ P1.n) one_pos tinySpec
    sTiny_pos 1 tinySlotConcSpec
  have h2 := momLink_concrete one_pos tinySpec sTiny (U11G.theta0 2 1) 1 pMomTiny tinyMomSpec
  have h3 : Nonempty (U11N14.RoundLinkNP (d := 1) (U11N12.qIdeal lat1 1)
      (U11N15.concreteM one_pos tinySpec sTiny 1 1)
      (U11N15.concreteUOf (U11N12.qIdeal lat1 1) tinySpec one_pos 1 1 (fun _ => trivial))
      sTiny 1 1) :=
    ⟨roundLinkNP_concrete (U11N12.qIdeal lat1 1) one_pos tinySpec sTiny_pos 1 1 (fun _ => trivial)⟩
  have htail : (1 / 4 : ℝ) / 10 +
      U11N15.truncWeights (U11M7.groupG lat1 1) sTiny
        (U11N15.keptBall lat1 1 one_pos tinySpec.ρ) none ≤ 1 / 8 := by
    have hle := truncWeights_lat1_zero_le sTiny_pos sTiny_le_quarter
    change (1 / 4 : ℝ) / 10 +
      U11N15.truncWeights (U11M7.groupG lat1 1) sTiny
        (U11N15.keptBall lat1 1 one_pos 0) none ≤ 1 / 8
    linarith
  have hF23b : U11N12.I_Fact23b ((U11N15.decoderRoundData_concrete tinyFamily).M 1 S)
      (U11N15.decoderRoundData_concrete tinyFamily).d0
      (U11N15.decoderRoundData_concrete tinyFamily).q0 :=
    hF23b_concrete hF23c (by decide : 1 ≤ P1.n) one_pos tinySpec sTiny_pos
      (by norm_num) (by norm_num) one_pos 1 tinySlotConcSpec htail
  have hBab : U11N12.I_Babai ((U11N15.decoderRoundData_concrete tinyFamily).M 1 S)
      (U11N15.decoderRoundData_concrete tinyFamily).B :=
    hBab_concrete tinyFamily 1 S sTiny_pos (m0 := 2) (by norm_num)
      (fun i => by
        change (2 : ℝ) ≤ ‖InnerProductSpace.gramSchmidt ℝ tinySpec.b i‖
        rw [gs_tinySpec, norm_smul_u0_1]
        norm_num)
      (by
        change Real.sqrt ((1 : ℕ) : ℝ) / 2 ≤ 1
        norm_num)
  have hN1 : 2 * Real.log (5 / tinyFamily.ε0) / tinyFamily.f0 ≤ (tinyFamily.N1 : ℝ) := by
    have hlog : Real.log (5 / (1 / 4 : ℝ)) ≤ 5 / (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    change 2 * Real.log (5 / (1 / 4 : ℝ)) / (1 / 4 : ℝ) ≤ ((200 : ℕ) : ℝ)
    norm_num at hlog ⊢
    linarith
  have hMoM : U11N12.I_MoMFail ((U11N15.decoderRoundData_concrete tinyFamily).M 1 S)
      tinyFamily.θ0 tinyFamily.d0
      (tinyFamily.ε0 / (5 * ((tinyFamily.I : ℝ) + 1) * (tinyFamily.N1 : ℝ)))
      (tinyFamily.Θs 1 S) (tinyFamily.As 1 S) tinyFamily.I :=
    hMoM_concrete tinyFamily 1 S (by norm_num [tinyFamily]) (by norm_num [tinyFamily])
      (by norm_num [tinyFamily]) (by norm_num [tinyFamily]) hN1 tinyMomSpec
  have hFail := U11N15.failLe_concrete (U11N12.qIdeal lat1 1) one_pos tinySpec sTiny_pos 1 1
    (fun _ => trivial)
  exact ⟨h1, h2, h3, hF23b, hBab, hMoM, hFail⟩

/-! ## Non-vacuity for `hL213e_concrete` in dimension `16` -/

/-- Additive embedding of `U11M3.P0.n = 2` into `Fin 1 → U11N7.En 16` via the first two standard
basis vectors. -/
def embStd16 : U11M2.Eu U11M3.P0.n →+ (Fin 1 → U11N7.En 16) where
  toFun v _ :=
    v ⟨0, by decide⟩ • (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) : U11N7.En 16) +
    v ⟨1, by decide⟩ • (EuclideanSpace.single (1 : Fin 16) (1 : ℝ) : U11N7.En 16)
  map_zero' := by funext _; simp
  map_add' x y := by
    funext _
    simp only [Pi.add_apply, PiLp.add_apply, add_smul]
    abel

/-- Concrete `RoundSpec` on `U11M3.stdLat` with `n = 16`, `d = 16`, `S_cnt = 1`, `ρ = 0`. -/
def std16Spec : U11N15.RoundSpec U11M3.P0 U11M3.stdLat 1 1 16 16 where
  W := Unit
  T := Unit
  μ := fun _ => 1
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  b := fun i : Fin 16 => EuclideanSpace.single i (1 : ℝ)
  hb := by
    have h := (EuclideanSpace.basisFun (Fin 16) ℝ).toBasis.linearIndependent
    have e : (fun i : Fin 16 => (EuclideanSpace.single i (1 : ℝ) : U11N7.En 16)) =
        ⇑(EuclideanSpace.basisFun (Fin 16) ℝ).toBasis := by
      ext i : 1; simp [EuclideanSpace.basisFun_apply]
    rw [e]; exact h
  hd := by norm_num
  ρ := 0
  emb := embStd16
  emb_dual := fun w hw _ => by
    have hmem : w ∈ U11M3.stdLat.L :=
      U11N12.groupG_stdLat_le_L w (U11M7.dualSub_le_scaledDual U11M3.stdLat.L 1 hw)
    obtain ⟨z0, hz0⟩ := (U11M3.mem_lat_single w).mp hmem ⟨0, by decide⟩
    obtain ⟨z1, hz1⟩ := (U11M3.mem_lat_single w).mp hmem ⟨1, by decide⟩
    change w ⟨0, by decide⟩ • (EuclideanSpace.single (0 : Fin 16) (1 : ℝ) : U11N7.En 16) +
      w ⟨1, by decide⟩ • (EuclideanSpace.single (1 : Fin 16) (1 : ℝ) : U11N7.En 16) ∈ _
    rw [hz0, hz1, Int.cast_smul_eq_zsmul ℝ z0, Int.cast_smul_eq_zsmul ℝ z1]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ z0 (Submodule.subset_span ⟨(0 : Fin 16), rfl⟩))
      (Submodule.smul_mem _ z1 (Submodule.subset_span ⟨(1 : Fin 16), rfl⟩))
  emb_inj := fun v₁ _ v₂ _ h => by
    have h0 := congrFun h 0
    ext i
    have hi : i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ := by
      rcases i with ⟨val, hval⟩
      change val < 2 at hval
      interval_cases val
      · left; rfl
      · right; rfl
    rcases hi with rfl | rfl
    · have hk := congrArg (fun u : U11N7.En 16 => u (0 : Fin 16)) h0
      simpa [embStd16, PiLp.single_apply] using hk
    · have hk := congrArg (fun u : U11N7.En 16 => u (1 : Fin 16)) h0
      simpa [embStd16, PiLp.single_apply] using hk
  lamC := fun _ _ _ => 1
  lamC_nonneg := fun _ _ _ => zero_le_one
  lamC_sum := fun _ _ => by simp
  thC := fun _ _ _ _ _ => 0
  AC := fun _ _ _ _ _ => 0

/-- Concrete round family in dimension `16` with smooth slot invariants from `U11N14.smoothSegOf`. -/
def family16 :
    U11N15.ConcreteRoundFamily U11M3.P0 U11M3.stdLat 1
      (U11N12.qIdeal U11M3.stdLat 1) 1 16 16 where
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
  spec := fun _ _ => std16Spec
  hAlg := fun _ _ _ => trivial
  Θs := fun _ _ _ _ u => (U11N14.smoothSegOf (u 0)).Θ
  As := fun _ _ _ _ u => U11AD.slotEmb (U11N14.smoothSegOf (u 0)) (U11N14.smoothSegOf (u 0)).A
  nearP := fun _ => 1
  nearP_nonneg := fun _ => zero_le_one
  nearP_le_one := fun _ => le_rfl

/-- Non-vacuity lemma for `hL213e_concrete` on `family16` and `U11N14.smoothModelOf`. -/
theorem nonvac_hL213e_concrete (S : U11M3.Sampler U11M3.stdLat) :
    U11N12.I_Lemma213e (U11N15.decoderRoundData_concrete family16).θ0
      ((U11N15.decoderRoundData_concrete family16).Θs 2 S)
      ((U11N15.decoderRoundData_concrete family16).As 2 S) := by
  let NM : (r : ℝ) → (S : U11M3.Sampler U11M3.stdLat) → ℕ → Fin 1 →
      (Fin 1 → U11G.VS 16) → U11N4.NearOrthModel 16 2 :=
    fun _ _ _ j u => U11N14.smoothModelOf (u j)
  refine hL213e_concrete (C := 100000) (m' := 1) (ε' := U11N4.epsNV)
    family16 NM 2 S le_rfl (by norm_num) le_rfl (by norm_num) one_pos U11N4.epsNV_pos
    (fun _ _ _ _ => by simp [NM, U11N14.smoothModelOf, U11N4.mkModel])
    (fun _ _ _ _ => by simp only [NM, U11N14.smoothModelOf, U11N4.mkModel]; exact le_rfl)
    (fun _ j u _ => by
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      exact ⟨rfl, rfl, rfl, U11N14.smoothSegOf_slotEmb_u0 (u 0)⟩)
    (fun _ j u _ => U11N14.smoothSegOf_b (u j))
    (fun _ j u _ => U11N14.smoothSegOf_c (u j))
    (fun _ _ _ _ => by simp [NM, U11N14.smoothModelOf, U11N4.mkModel, U11N14.smoothSegOf])
    (fun _ _ _ _ => by simp [NM, U11N14.smoothModelOf, U11N4.mkModel, U11N14.smoothSegOf])
    (fun _ j u _ => U11N14.smoothSegOf_gap (u j))

/-! ## Failing cases -/

/-- Failing case 1 (tail bucket breaks full-law `Fact23cFinite` on `concreteM`): on `tinySpec`,
the tail-bucket weight `(concreteM ...).ν none` is strictly positive, so `Fact23cFinite M.ν x s_err`
is false for every `s_err > 0`, every `x` odd on kept errors, and every slot family satisfying
`hev` at `e = none`. -/
theorem failing_concreteM_bucket_fact23c :
    0 < (U11N15.concreteM one_pos tinySpec sTiny 1 1).ν none ∧
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (x : (U11N15.concreteM one_pos tinySpec sTiny 1 1).Err → E)
      (_ : ∀ v : {v // v ∈ U11N15.keptBall lat1 1 one_pos tinySpec.ρ},
        x (some ⟨-v.1, neg_mem_keptBall one_pos tinySpec.ρ v.2⟩) = -x (some v))
      {N_err d_err : ℕ} (Sl : Fin (N_err / 2) → U11E.Slot E d_err)
      (_ : U11Q.tn ((U11N15.concreteM one_pos tinySpec sTiny 1 1).ev none) ≤
        U11E.tripleNorm N_err Sl (x none))
      {s_err : ℝ} (_ : 0 < s_err),
      ¬ U11N12.Fact23cFinite (U11N15.concreteM one_pos tinySpec sTiny 1 1).ν x s_err := by
  have hpos : 0 < (U11N15.concreteM one_pos tinySpec sTiny 1 1).ν none := by
    refine lt_of_lt_of_eq (truncWeights_lat1_zero_pos sTiny_pos) ?_
    refine (congrArg (fun t => U11N15.truncWeights (U11M7.groupG lat1 1) t
      (U11N15.keptBall lat1 1 one_pos 0) none) (U11N15.sPos_eq_of_pos sTiny_pos).symm).trans ?_
    exact (concreteM_ν_none one_pos tinySpec sTiny 1 1).symm
  exact ⟨hpos, fun {E} _ _ x hodd {N_err d_err} Sl hev {s_err} hs_err =>
    not_fact23cFinite_concreteM one_pos tinySpec sTiny 1 1 hpos x hodd Sl hev hs_err⟩

/-- Failing case 2 (unbounded dominance over the discrete Gaussian violates `Fact23cFinite`):
for every width `s_err > 0` and every factor `M_bd`, there exists `k >= 1`, a kept point
`vk` at `k • e0_1` of `tinySpecRho k`, and a symmetric probability law `ν_k` on
`(concreteM one_pos (tinySpecRho k) 1 1 1).Err` supported on kept errors whose weight at `vk`
exceeds `M_bd * (dGauss 1 (groupG lat1 1) vk).toReal` and which violates `Fact23cFinite` at
width `s_err`. -/
theorem failing_unbounded_dom_fact23c {s_err : ℝ} (hs_err : 0 < s_err) (M_bd : ℝ) :
    ∃ (k : ℕ) (_ : 1 ≤ k)
      (vk : {v // v ∈ U11N15.keptBall lat1 1 one_pos (tinySpecRho (k : ℝ)).ρ})
      (ν_k : (U11N15.concreteM one_pos (tinySpecRho (k : ℝ)) 1 1 1).Err → ℝ),
      (∀ e, 0 ≤ ν_k e) ∧
      (∑ e, ν_k e = 1) ∧
      ν_k none = 0 ∧
      vk.1 = (k : ℝ) • e0_1 ∧
      M_bd * (U11M2.dGauss 1 (U11M7.groupG lat1 1) vk.1).toReal < ν_k (some vk) ∧
      ¬ U11N12.Fact23cFinite ν_k
        (concreteErrVec one_pos (tinySpecRho (k : ℝ)) 1 1 1) s_err := by
  have : DiscreteTopology (U11M7.groupG lat1 1) :=
    U11M7.scaledDual_discrete lat1.isLat_L 1 one_pos
  set G := U11M7.groupG lat1 1
  set p0 : ℝ := (U11M2.dGauss 1 G 0).toReal
  have hp0_nn : 0 ≤ p0 := ENNReal.toReal_nonneg
  have hp0_lt : p0 < 1 := dGauss_lat1_zero_lt_one one_pos
  set c : ℝ := (1 - p0) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (max (max 1 (max M_bd 0 / c)) (s_err ^ 2 / (Real.pi * c) + 1))
  have hk1 : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hk_gt
  have hk_nat : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := hk1.le
    exact_mod_cast this
  have hk_M : max M_bd 0 / c < (k : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hk_gt
  have hk_s : s_err ^ 2 / (Real.pi * c) + 1 < (k : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hk_gt
  set K := U11N15.keptBall lat1 1 one_pos (tinySpecRho (k : ℝ)).ρ
  let v0 : {v // v ∈ K} := ⟨0, U11N15.zero_mem_keptBall lat1 1 one_pos (Nat.cast_nonneg k)⟩
  let vpos : {v // v ∈ K} := ⟨((k : ℤ) : ℝ) • e0_1, by
    change ((k : ℤ) : ℝ) • e0_1 ∈ U11N15.keptBall lat1 1 one_pos (k : ℝ)
    refine int_smul_e0_1_mem_keptBall ?_
    simp⟩
  let vneg : {v // v ∈ K} := ⟨((-(k : ℤ) : ℤ) : ℝ) • e0_1, by
    change ((-(k : ℤ) : ℤ) : ℝ) • e0_1 ∈ U11N15.keptBall lat1 1 one_pos (k : ℝ)
    refine int_smul_e0_1_mem_keptBall ?_
    simp⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hpos_ne0 : vpos ≠ v0 := by
    intro h
    have h0 := congrArg (fun v : {v // v ∈ K} => v.1 i0_1) h
    simp [vpos, v0, e0_1_apply] at h0
    linarith
  have hneg_ne0 : vneg ≠ v0 := by
    intro h
    have h0 := congrArg (fun v : {v // v ∈ K} => v.1 i0_1) h
    simp [vneg, v0, e0_1_apply] at h0
    linarith
  have hneg_nepos : vneg ≠ vpos := by
    intro h
    have h0 := congrArg (fun v : {v // v ∈ K} => v.1 i0_1) h
    simp [vneg, vpos, e0_1_apply] at h0
    linarith
  let e0 : (U11N15.concreteM one_pos (tinySpecRho (k : ℝ)) 1 1 1).Err := some v0
  let epos : (U11N15.concreteM one_pos (tinySpecRho (k : ℝ)) 1 1 1).Err := some vpos
  let eneg : (U11N15.concreteM one_pos (tinySpecRho (k : ℝ)) 1 1 1).Err := some vneg
  let enone : (U11N15.concreteM one_pos (tinySpecRho (k : ℝ)) 1 1 1).Err := none
  have hepos_ne0 : epos ≠ e0 := fun h => hpos_ne0 (Option.some.inj h)
  have heneg_ne0 : eneg ≠ e0 := fun h => hneg_ne0 (Option.some.inj h)
  have heneg_nepos : eneg ≠ epos := fun h => hneg_nepos (Option.some.inj h)
  have henone_ne0 : enone ≠ e0 := (Option.some_ne_none v0).symm
  have henone_nepos : enone ≠ epos := (Option.some_ne_none vpos).symm
  have henone_neneg : enone ≠ eneg := (Option.some_ne_none vneg).symm
  let ν_k : (U11N15.concreteM one_pos (tinySpecRho (k : ℝ)) 1 1 1).Err → ℝ := fun e =>
    if e = e0 then p0
    else if e = epos then c
    else if e = eneg then c
    else 0
  have hν_nn : ∀ e, 0 ≤ ν_k e := fun e => by
    dsimp only [ν_k]
    split_ifs
    · exact hp0_nn
    · exact hc_pos.le
    · exact hc_pos.le
    · exact le_rfl
  have hν_none : ν_k enone = 0 := by
    simp [ν_k, henone_ne0, henone_nepos, henone_neneg]
  have hν_pos : ν_k epos = c := by
    simp [ν_k, hepos_ne0]
  have hν_sum : ∑ e, ν_k e = 1 := by
    have h_eq : ∀ e : (U11N15.concreteM one_pos (tinySpecRho (k : ℝ)) 1 1 1).Err,
        ν_k e = (if e = e0 then p0 else 0) +
          (if e = epos then c else 0) + (if e = eneg then c else 0) := by
      intro e
      dsimp only [ν_k]
      by_cases h1 : e = e0
      · subst h1
        simp [hepos_ne0.symm, heneg_ne0.symm]
      · by_cases h2 : e = epos
        · subst h2
          simp [h1, heneg_nepos.symm]
        · by_cases h3 : e = eneg
          · subst h3
            simp [h1, h2]
          · simp [h1, h2, h3]
    simp_rw [h_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    dsimp only [c]
    ring
  have hvk_eq : vpos.1 = (k : ℝ) • e0_1 := by
    simp [vpos]
  have hdom : M_bd * (U11M2.dGauss 1 G vpos.1).toReal < ν_k epos := by
    rw [hν_pos]
    have hdg_le : (U11M2.dGauss 1 G vpos.1).toReal ≤ Real.exp (-Real.pi * (k : ℝ) ^ 2) := by
      have h1 : U11M2.dGauss 1 G vpos.1 ≤ U11M2.rhoE 1 vpos.1 := by
        unfold U11M2.dGauss
        rw [div_eq_mul_inv]
        have hinv : (U11M2.rhoMass 1 G)⁻¹ ≤ 1 := by
          simpa using ENNReal.inv_le_inv.mpr (U11M2.one_le_rhoMass 1 G)
        exact mul_le_of_le_one_right' hinv
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rw [ENNReal.toReal_ofReal (U11M2.rho_nonneg 1 vpos.1)] at h2
      unfold U11M2.rho at h2
      rw [hvk_eq, norm_smul_e0_1, abs_of_nonneg hk_pos.le, one_pow, div_one] at h2
      exact h2
    have hexp_le : Real.exp (-Real.pi * (k : ℝ) ^ 2) ≤ 1 / (k : ℝ) := by
      have h1 : (k : ℝ) ≤ Real.exp (Real.pi * (k : ℝ) ^ 2) := by
        have hlin := Real.add_one_le_exp (Real.pi * (k : ℝ) ^ 2)
        have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        nlinarith [Real.pi_gt_three]
      rw [show -Real.pi * (k : ℝ) ^ 2 = -(Real.pi * (k : ℝ) ^ 2) by ring, Real.exp_neg,
        inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos (Real.pi * (k : ℝ) ^ 2)) hk_pos]
      linarith
    have hdg_k : (U11M2.dGauss 1 G vpos.1).toReal ≤ 1 / (k : ℝ) := hdg_le.trans hexp_le
    have hM_le : M_bd * (U11M2.dGauss 1 G vpos.1).toReal ≤ max M_bd 0 * (1 / (k : ℝ)) := by
      calc M_bd * (U11M2.dGauss 1 G vpos.1).toReal
          ≤ max M_bd 0 * (U11M2.dGauss 1 G vpos.1).toReal :=
            mul_le_mul_of_nonneg_right (le_max_left M_bd 0) ENNReal.toReal_nonneg
        _ ≤ max M_bd 0 * (1 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hdg_k (le_max_right M_bd 0)
    have hlt : max M_bd 0 * (1 / (k : ℝ)) < c := by
      have hmul : max M_bd 0 < c * (k : ℝ) := by
        have := (div_lt_iff₀ hc_pos).mp hk_M
        linarith [mul_comm c (k : ℝ)]
      rw [mul_one_div, div_lt_iff₀ hk_pos]
      exact hmul
    linarith
  have hnotF : ¬ U11N12.Fact23cFinite ν_k
      (concreteErrVec one_pos (tinySpecRho (k : ℝ)) 1 1 1) s_err := by
    intro hF
    set y : U11M2.Eu P1.n := ((k : ℝ) / s_err) • e0_1
    have hy := hF y
    have hterm_le :
        ν_k epos *
          Real.exp (2 * Real.pi / s_err *
            inner ℝ (concreteErrVec one_pos (tinySpecRho (k : ℝ)) 1 1 1 epos) y) ≤
        ∑ e, ν_k e *
          Real.exp (2 * Real.pi / s_err *
            inner ℝ (concreteErrVec one_pos (tinySpecRho (k : ℝ)) 1 1 1 e) y) :=
      Finset.single_le_sum
        (f := fun e => ν_k e * Real.exp (2 * Real.pi / s_err *
          inner ℝ (concreteErrVec one_pos (tinySpecRho (k : ℝ)) 1 1 1 e) y))
        (fun e _ => mul_nonneg (hν_nn e) (Real.exp_pos _).le)
        (Finset.mem_univ epos)
    have hcomb := hterm_le.trans hy
    have hinner :
        inner ℝ (concreteErrVec one_pos (tinySpecRho (k : ℝ)) 1 1 1 epos) y =
          (k : ℝ) ^ 2 / s_err := by
      change inner ℝ vpos.1 (((k : ℝ) / s_err) • e0_1) = _
      rw [hvk_eq, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_e0_1]
      ring
    have hny : ‖y‖ ^ 2 = (k : ℝ) ^ 2 / s_err ^ 2 := by
      dsimp only [y]
      rw [norm_smul_e0_1, abs_of_nonneg (div_nonneg hk_pos.le hs_err.le), div_pow]
    rw [hν_pos, hinner, hny] at hcomb
    have hexp_split :
        Real.exp (2 * Real.pi / s_err * ((k : ℝ) ^ 2 / s_err)) =
          Real.exp (Real.pi * ((k : ℝ) ^ 2 / s_err ^ 2)) *
            Real.exp (Real.pi * ((k : ℝ) ^ 2 / s_err ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_split] at hcomb
    have hcancel : c * Real.exp (Real.pi * ((k : ℝ) ^ 2 / s_err ^ 2)) ≤ 1 := by
      have hposE : 0 < Real.exp (Real.pi * ((k : ℝ) ^ 2 / s_err ^ 2)) := Real.exp_pos _
      rw [← mul_assoc] at hcomb
      have h1 : (c * Real.exp (Real.pi * ((k : ℝ) ^ 2 / s_err ^ 2))) *
          Real.exp (Real.pi * ((k : ℝ) ^ 2 / s_err ^ 2)) ≤
          1 * Real.exp (Real.pi * ((k : ℝ) ^ 2 / s_err ^ 2)) := by
        rwa [one_mul]
      exact le_of_mul_le_mul_right h1 hposE
    have hk2_ge : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hbig : 1 / c < Real.pi * ((k : ℝ) ^ 2 / s_err ^ 2) := by
      have h1 : s_err ^ 2 / (Real.pi * c) < (k : ℝ) ^ 2 := by linarith
      have h2 : s_err ^ 2 < Real.pi * (k : ℝ) ^ 2 * c := by
        have := (div_lt_iff₀ (mul_pos Real.pi_pos hc_pos)).mp h1
        linarith [show (k : ℝ) ^ 2 * (Real.pi * c) = Real.pi * (k : ℝ) ^ 2 * c by ring]
      rw [div_lt_iff₀ hc_pos]
      have h3 : 1 < Real.pi * (k : ℝ) ^ 2 / s_err ^ 2 * c := by
        rw [div_mul_eq_mul_div, one_lt_div (sq_pos_of_pos hs_err)]
        exact h2
      have h4 : Real.pi * ((k : ℝ) ^ 2 / s_err ^ 2) * c = Real.pi * (k : ℝ) ^ 2 / s_err ^ 2 * c := by
        ring
      linarith
    have hgt1 : 1 < c * Real.exp (Real.pi * ((k : ℝ) ^ 2 / s_err ^ 2)) := by
      have hexp := Real.add_one_le_exp (Real.pi * ((k : ℝ) ^ 2 / s_err ^ 2))
      have hlt : 1 / c < Real.exp (Real.pi * ((k : ℝ) ^ 2 / s_err ^ 2)) := by linarith
      have hmul := (div_lt_iff₀ hc_pos).mp hlt
      linarith [mul_comm c (Real.exp (Real.pi * ((k : ℝ) ^ 2 / s_err ^ 2)))]
    linarith
  exact ⟨k, hk_nat, vpos, ν_k, hν_nn, hν_sum, hν_none, hvk_eq, hdom, hnotF⟩

end U11N16

end
