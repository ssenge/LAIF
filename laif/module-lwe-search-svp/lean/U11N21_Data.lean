import Mathlib
import U11N18_NearModel
import U11N19_Def

/-!
# Pure-noise comparison data for slot experiments

Collects the bridge lemmas and the structure `U11N21.Data` needed to instantiate Proposition
20.9(c) (`U11H3.prop209c_slot` via `U11Y.H3Pt`) for a slot experiment `E : U11M6.Exp n N`:

* `slotDataOf`: constructs `U11H3.SlotData n N` from a continuous linear map
  `ip : U11G.VS n →L[ℝ] U11G.RN N` whose Gram operator `ip ∘ ip*` is diagonal in the standard
  basis of `ℝ^N` with entries `m j`, proving `0 ≤ m j` automatically;
* `norm_slotDataOf_J_eq` and `norm_slotDataOf_J_le`: identifies `‖(slotDataOf ...).J p‖` with
  `‖E.Jμ μ p‖` and transfers operator norm bounds `‖E.Jμ μ‖ ≤ cb` to `U11H3.SlotData.J`;
* `hh_pos_of_exp` and `mu_mem_Icc_hh`: proves `0 < U11G.hh N` and
  `U11N4.NearOrthModel.mu b ∈ Icc 0 (U11G.hh N)` from `E.hj`;
* `sigmaEnd_eq_max`, `le_sigmaEnd_left`, `le_sigmaEnd_right`: shows that the step-2 endpoint width
  `exp (hLam E σplus) * E.σ0` equals `max E.σ0 σplus` whenever `0 < σplus`;
* `smooth_of_smoothAt` and `smoothAt_of_smooth`: converts between sublattice smoothness
  `U11H2.SmoothAt` on `span_ℤ (range b)` and dual-mass smoothness `U11H3.Smooth` on `b`;
* `isProbabilityMeasure_expLaw_inv` and `isProbabilityMeasure_noiseLaw_inv`: normalizes positive
  finite-mass experiment and pure-noise densities into probability measures;
* `Data`: bundles a slot experiment `E` with slot-diagonalization norms, a full-rank lattice
  basis, a pair sample space, and experiment and pure-noise probability laws matching
  `U11N18.FLam` and `E.lnF0`, together with `Data.h3Pt` constructing `U11Y.H3Pt`.
-/

noncomputable section

open Finset Classical MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace U11N21

/-! ## Construction of `U11H3.SlotData` and norm identification -/

/-- Constructs `U11H3.SlotData n N` from a continuous linear map `ip : VS n →L[ℝ] RN N` whose
composition `ip ∘ ip*` is diagonal with entries `m j` in the standard basis of `ℝ^N`.
Nonnegativity `0 ≤ m j` follows from `m j = ‖ip* e_j‖²`. -/
def slotDataOf {n N : ℕ} (ip : U11G.VS n →L[ℝ] U11G.RN N) (m : Fin N → ℝ)
    (hslot : ∀ (t : U11G.RN N) (j : Fin N),
      ip (ContinuousLinearMap.adjoint ip t) j = m j * t j) :
    U11H3.SlotData n N where
  ip := ip.toLinearMap
  T := (ContinuousLinearMap.adjoint ip).toLinearMap
  m := m
  hadj := fun p t => (ContinuousLinearMap.adjoint_inner_right ip p t).symm
  hslot := hslot
  hm := fun j => by
    let ej : U11G.RN N := EuclideanSpace.single j (1 : ℝ)
    have hnn : 0 ≤ ‖ContinuousLinearMap.adjoint ip ej‖ ^ 2 := sq_nonneg _
    have heq : ‖ContinuousLinearMap.adjoint ip ej‖ ^ 2 = m j := by
      rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left]
      have hinner : ⟪ej, ip (ContinuousLinearMap.adjoint ip ej)⟫ =
          ip (ContinuousLinearMap.adjoint ip ej) j := by
        simp only [ej, EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [hinner, hslot ej j]
      simp [ej, PiLp.single_apply]
    linarith

/-- The norm of `(slotDataOf (E.ipm (E.ubar μ)) m hslot).J p` equals `‖E.Jμ μ p‖`. -/
theorem norm_slotDataOf_J_eq {n N : ℕ} (E : U11M6.Exp n N) (μ : ℝ) (m : Fin N → ℝ)
    (hslot : ∀ (t : U11G.RN N) (j : Fin N),
      E.ipm (E.ubar μ) (ContinuousLinearMap.adjoint (E.ipm (E.ubar μ)) t) j = m j * t j)
    (p : U11H3.Vn n) :
    ‖(slotDataOf (E.ipm (E.ubar μ)) m hslot).J p‖ = ‖E.Jμ μ p‖ := by
  have hsq : ‖(slotDataOf (E.ipm (E.ubar μ)) m hslot).J p‖ ^ 2 = ‖E.Jμ μ p‖ ^ 2 := by
    rw [U11H3.norm_sq_J]
    change ‖p‖ ^ 2 + ‖E.ipm (E.ubar μ) p‖ ^ 2 =
      ‖U11M6.toES n N (p, -(E.ipm (E.ubar μ) p))‖ ^ 2
    rw [U11M6.norm_toES_sq, norm_neg]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

/-- Transfers an operator norm bound `‖E.Jμ μ‖ ≤ cb` to a pointwise bound on `SlotData.J`. -/
theorem norm_slotDataOf_J_le {n N : ℕ} (E : U11M6.Exp n N) (μ cb : ℝ) (m : Fin N → ℝ)
    (hslot : ∀ (t : U11G.RN N) (j : Fin N),
      E.ipm (E.ubar μ) (ContinuousLinearMap.adjoint (E.ipm (E.ubar μ)) t) j = m j * t j)
    (hcb : ‖E.Jμ μ‖ ≤ cb) (p : U11H3.Vn n) :
    ‖(slotDataOf (E.ipm (E.ubar μ)) m hslot).J p‖ ≤ cb * ‖p‖ := by
  rw [norm_slotDataOf_J_eq]
  exact (ContinuousLinearMap.le_opNorm (E.Jμ μ) p).trans
    (mul_le_mul_of_nonneg_right hcb (norm_nonneg p))

/-- If `D.ip` agrees with `E.ipm (E.ubar μ)`, then an operator norm bound `‖E.Jμ μ‖ ≤ cb` gives
`‖D.J p‖ ≤ cb * ‖p‖`. -/
theorem norm_J_le_of_ip {n N : ℕ} (E : U11M6.Exp n N) (D : U11H3.SlotData n N) (μ cb : ℝ)
    (hip : ∀ p : U11G.VS n, D.ip p = E.ipm (E.ubar μ) p)
    (hcb : ‖E.Jμ μ‖ ≤ cb) (p : U11H3.Vn n) :
    ‖D.J p‖ ≤ cb * ‖p‖ := by
  have hsq : ‖D.J p‖ ^ 2 = ‖E.Jμ μ p‖ ^ 2 := by
    rw [U11H3.norm_sq_J, hip p]
    change ‖p‖ ^ 2 + ‖E.ipm (E.ubar μ) p‖ ^ 2 =
      ‖U11M6.toES n N (p, -(E.ipm (E.ubar μ) p))‖ ^ 2
    rw [U11M6.norm_toES_sq, norm_neg]
  have heq : ‖D.J p‖ = ‖E.Jμ μ p‖ :=
    le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _)) (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  rw [heq]
  exact (ContinuousLinearMap.le_opNorm (E.Jμ μ) p).trans
    (mul_le_mul_of_nonneg_right hcb (norm_nonneg p))

/-! ## Segment length and step-2 endpoint width -/

/-- Every slot experiment `E : U11M6.Exp n N` satisfies `0 < U11G.hh N`, since `E.hj` implies
`1 ≤ N`. -/
theorem hh_pos_of_exp {n N : ℕ} (E : U11M6.Exp n N) : 0 < U11G.hh N := by
  unfold U11G.hh
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have h1 : 1 ≤ N := by have := E.hj; omega
    exact_mod_cast h1
  have hsq : (1 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by
    rw [Real.le_sqrt zero_le_one (by linarith)]
    linarith
  exact Real.log_pos (by linarith)

/-- Both step-2 endpoint parameters `mu false = 0` and `mu true = hh N` lie in `[0, hh N]`. -/
theorem mu_mem_Icc_hh {n N : ℕ} (E : U11M6.Exp n N) (b : Bool) :
    U11N4.NearOrthModel.mu (N := N) b ∈ Icc 0 (U11G.hh N) := by
  have hh0 : 0 ≤ U11G.hh N := (hh_pos_of_exp E).le
  cases b
  · exact ⟨le_rfl, hh0⟩
  · exact ⟨hh0, le_rfl⟩

/-- At the step-2 endpoint `l = hLam E σplus`, the scaled width `exp l * E.σ0` equals
`max E.σ0 σplus` whenever `0 < σplus`. -/
theorem sigmaEnd_eq_max {n N : ℕ} (E : U11M6.Exp n N) {σplus : ℝ} (hσ : 0 < σplus) :
    Real.exp (U11N18.hLam E σplus) * E.σ0 = max E.σ0 σplus := by
  unfold U11N18.hLam
  rcases le_or_gt σplus E.σ0 with hle | hgt
  · have hdiv : σplus / E.σ0 ≤ 1 := (div_le_one E.hσ0).2 hle
    have hlog : Real.log (σplus / E.σ0) ≤ 0 := Real.log_nonpos (div_pos hσ E.hσ0).le hdiv
    rw [max_eq_left hlog, Real.exp_zero, one_mul, max_eq_left hle]
  · have hdiv : 1 < σplus / E.σ0 := (one_lt_div E.hσ0).2 hgt
    have hlog : 0 ≤ Real.log (σplus / E.σ0) := (Real.log_pos hdiv).le
    rw [max_eq_right hlog, Real.exp_log (div_pos hσ E.hσ0),
      div_mul_cancel₀ σplus E.hσ0.ne', max_eq_right hgt.le]

/-- The step-2 endpoint width is at least `E.σ0`. -/
theorem le_sigmaEnd_left {n N : ℕ} (E : U11M6.Exp n N) {σplus : ℝ} (hσ : 0 < σplus) :
    E.σ0 ≤ Real.exp (U11N18.hLam E σplus) * E.σ0 := by
  rw [sigmaEnd_eq_max E hσ]
  exact le_max_left _ _

/-- The step-2 endpoint width is at least `σplus`. -/
theorem le_sigmaEnd_right {n N : ℕ} (E : U11M6.Exp n N) {σplus : ℝ} (hσ : 0 < σplus) :
    σplus ≤ Real.exp (U11N18.hLam E σplus) * E.σ0 := by
  rw [sigmaEnd_eq_max E hσ]
  exact le_max_right _ _

/-- Half a positive width is bounded by the width divided by `√2`. -/
theorem half_le_div_sqrt_two {σ : ℝ} (hσ : 0 ≤ σ) : σ / 2 ≤ σ / Real.sqrt 2 := by
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  exact div_le_div_of_nonneg_left hσ hsq_pos hsq_le

/-! ## Bridge between `U11H2.SmoothAt` and `U11H3.Smooth` -/

private lemma span_real_span_int_range {n : ℕ} (b : Fin n → U11H3.Vn n) :
    Submodule.span ℝ ((Submodule.span ℤ (Set.range b) : Submodule ℤ (U11G.VS n)) : Set (U11G.VS n)) =
      Submodule.span ℝ (Set.range b) := by
  refine le_antisymm ?_ (Submodule.span_mono Submodule.subset_span)
  rw [Submodule.span_le]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul k y _ hy =>
    rw [← Int.cast_smul_eq_zsmul ℝ k y]
    exact Submodule.smul_mem _ (k : ℝ) hy

/-- The dual set `U11H3.dualSet b` coincides with `U11H2.dualIn (span_ℤ (range b))`. -/
theorem dualSet_eq_dualIn {n : ℕ} (b : Fin n → U11H3.Vn n) :
    U11H3.dualSet b = U11H2.dualIn (Submodule.span ℤ (Set.range b)) := by
  ext w
  unfold U11H3.dualSet U11H2.dualIn
  simp only [Set.mem_setOf_eq, span_real_span_int_range]
  refine and_congr_right fun _ => ⟨fun hi x hx => ?_, fun hL i => hL (b i) (Submodule.subset_span ⟨i, rfl⟩)⟩
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hi i
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨zy, hzy⟩ := hy
    obtain ⟨zz, hzz⟩ := hz
    exact ⟨zy + zz, by rw [inner_add_right, hzy, hzz]; push_cast; ring⟩
  | smul k y _ hy =>
    obtain ⟨zy, hzy⟩ := hy
    refine ⟨k * zy, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ k y, real_inner_smul_right, hzy]
    push_cast; ring

/-- The dual set `U11H3.dualSet b` as a `ℤ`-submodule of `U11G.VS n`. -/
def dualSubmodule {n : ℕ} (b : Fin n → U11H3.Vn n) : Submodule ℤ (U11G.VS n) where
  carrier := U11H3.dualSet b
  zero_mem' := ⟨Submodule.zero_mem _, fun _ => ⟨0, by simp⟩⟩
  add_mem' := fun {x y} hx hy =>
    ⟨Submodule.add_mem _ hx.1 hy.1, fun i => by
      obtain ⟨z1, hz1⟩ := hx.2 i
      obtain ⟨z2, hz2⟩ := hy.2 i
      exact ⟨z1 + z2, by rw [inner_add_left, hz1, hz2]; push_cast; ring⟩⟩
  smul_mem' := fun k {x} hx =>
    ⟨by
      rw [← Int.cast_smul_eq_zsmul ℝ k x]
      exact Submodule.smul_mem _ (k : ℝ) hx.1,
     fun i => by
      obtain ⟨z, hz⟩ := hx.2 i
      refine ⟨k * z, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ k x, real_inner_smul_left, hz]
      push_cast; ring⟩

/-- The Gaussian mass `U11H2.rho (1 / s) (dualSet b)` equals `1 + U11H3.dualMass b s`. -/
theorem rho_dualSet_eq_one_add_dualMass {n : ℕ} (b : Fin n → U11H3.Vn n) {s : ℝ} (hs : 0 < s) :
    U11H2.rho (1 / s) (U11H3.dualSet b) = 1 + U11H3.dualMass b s := by
  unfold U11H2.rho U11H3.dualMass
  have h0mem : (0 : U11G.VS n) ∈ U11H3.dualSet b := (dualSubmodule b).zero_mem
  obtain ⟨y0, hy0⟩ : ∃ y0 : ↥(U11H3.dualSet b), (y0 : U11G.VS n) = 0 := ⟨⟨0, h0mem⟩, rfl⟩
  rw [ENNReal.tsum_eq_add_tsum_ite y0]
  have hzero : ENNReal.ofReal (Real.exp (-π * ‖(y0 : U11G.VS n)‖ ^ 2 / (1 / s) ^ 2)) = 1 := by
    simp [hy0]
  rw [hzero]
  congr 1
  have hexp : ∀ x : U11G.VS n, -π * ‖x‖ ^ 2 / (1 / s) ^ 2 = -π * s ^ 2 * ‖x‖ ^ 2 := fun x => by
    have hsne : s ≠ 0 := hs.ne'
    field_simp
  refine le_antisymm ?_ ?_
  · have hle : ∀ (f1 : ↥(U11H3.dualSet b) → ℝ≥0∞),
        f1 y0 = 0 →
        (∀ y, y ≠ y0 → f1 y = ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖(y : U11G.VS n)‖ ^ 2))) →
        (∑' y, f1 y) ≤ ∑' w : {w : U11H3.Vn n // w ∈ U11H3.dualSet b ∧ w ≠ 0},
          ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖w.1‖ ^ 2)) := by
      intro f1 hf10 hf1ne
      have hfin : ∀ F : Finset ↥(U11H3.dualSet b), ∑ y ∈ F, f1 y ≤
          ∑' w : {w : U11H3.Vn n // w ∈ U11H3.dualSet b ∧ w ≠ 0},
            ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖w.1‖ ^ 2)) := by
        intro F
        have hF1 : ∑ y ∈ F.filter (fun y => y ≠ y0), f1 y = ∑ y ∈ F, f1 y := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro y hy hy'
          have hyy : y = y0 := by
            by_contra hne
            exact hy' (Finset.mem_filter.2 ⟨hy, hne⟩)
          rw [hyy, hf10]
        obtain ⟨g, hg⟩ : ∃ g : {y // y ∈ F.filter (fun y => y ≠ y0)} →
            {w : U11H3.Vn n // w ∈ U11H3.dualSet b ∧ w ≠ 0}, ∀ y, (g y).1 = (y.1 : U11G.VS n) :=
          ⟨fun y => ⟨y.1.1, y.1.2, fun h =>
            (Finset.mem_filter.1 y.2).2 (Subtype.ext (h.trans hy0.symm))⟩, fun y => rfl⟩
        have hginj : Function.Injective g := fun a b h =>
          Subtype.ext (Subtype.ext (by rw [← hg a, ← hg b, h]))
        have himg : ∑ w ∈ (F.filter (fun y => y ≠ y0)).attach.image g,
              ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖w.1‖ ^ 2)) =
            ∑ y ∈ (F.filter (fun y => y ≠ y0)).attach,
              ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖(g y).1‖ ^ 2)) :=
          Finset.sum_image (fun a _ b _ h => hginj h)
        calc ∑ y ∈ F, f1 y
            = ∑ y ∈ F.filter (fun y => y ≠ y0), f1 y := hF1.symm
          _ = ∑ y ∈ (F.filter (fun y => y ≠ y0)).attach, f1 y.1 := (Finset.sum_attach _ _).symm
          _ = ∑ w ∈ (F.filter (fun y => y ≠ y0)).attach.image g,
                ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖w.1‖ ^ 2)) := by
              rw [himg]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [hg y]
              exact hf1ne y.1 (Finset.mem_filter.1 y.2).2
          _ ≤ ∑' w : {w : U11H3.Vn n // w ∈ U11H3.dualSet b ∧ w ≠ 0},
                ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖w.1‖ ^ 2)) := ENNReal.sum_le_tsum _
      calc ∑' y, f1 y = ⨆ F : Finset ↥(U11H3.dualSet b), ∑ y ∈ F, f1 y := ENNReal.tsum_eq_iSup_sum
        _ ≤ _ := iSup_le hfin
    exact hle _ (by simp) (fun y hy =>
      (if_neg hy).trans (congrArg ENNReal.ofReal (congrArg Real.exp (hexp _))))
  · refine ENNReal.summable.tsum_le_tsum_of_inj
      (fun w => (⟨w.1, w.2.1⟩ : ↥(U11H3.dualSet b)))
      (fun w1 w2 h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext h')
      (fun _ _ => zero_le) (fun w => ?_) ENNReal.summable
    have hne : (⟨w.1, w.2.1⟩ : ↥(U11H3.dualSet b)) ≠ y0 :=
      fun h => w.2.2 ((congrArg Subtype.val h).trans hy0)
    exact le_of_eq ((if_neg hne).trans
      (congrArg ENNReal.ofReal (congrArg Real.exp (hexp _)))).symm

/-- Sublattice smoothness `U11H2.SmoothAt ε s (span_ℤ (range b))` implies dual-mass smoothness
`U11H3.Smooth (U11H2.epsP ε n) b s`. -/
theorem smooth_of_smoothAt {n : ℕ} {b : Fin n → U11H3.Vn n} {ε s : ℝ}
    (hε : 0 ≤ ε) (hs : 0 < s)
    (hsm : U11H2.SmoothAt ε s (Submodule.span ℤ (Set.range b))) :
    U11H3.Smooth (U11H2.epsP ε n) b s := by
  unfold U11H3.Smooth
  have hsub : ((dualSubmodule b : Submodule ℤ (U11G.VS n)) : Set (U11G.VS n)) ⊆
      U11H2.dualIn (Submodule.span ℤ (Set.range b)) := by
    rw [← dualSet_eq_dualIn]
    exact subset_rfl
  have hrho := hsm (dualSubmodule b) hsub
  have hpow : (1 + ε) ^ U11H2.rk (dualSubmodule b) ≤ (1 + ε) ^ n :=
    pow_le_pow_right₀ (by linarith) (U11N18.rk_le_dim (dualSubmodule b))
  have hbound : 1 + U11H3.dualMass b s ≤ ENNReal.ofReal ((1 + ε) ^ n) := by
    rw [← rho_dualSet_eq_one_add_dualMass b hs]
    exact hrho.trans (ENNReal.ofReal_le_ofReal hpow)
  have h1le : (1 : ℝ) ≤ (1 + ε) ^ n := one_le_pow₀ (by linarith)
  have heps : 0 ≤ U11H2.epsP ε n := by unfold U11H2.epsP; linarith
  have hsplit : ENNReal.ofReal ((1 + ε) ^ n) = 1 + ENNReal.ofReal (U11H2.epsP ε n) := by
    rw [show (1 + ε) ^ n = 1 + U11H2.epsP ε n by unfold U11H2.epsP; ring,
      ENNReal.ofReal_add zero_le_one heps, ENNReal.ofReal_one]
  rw [hsplit] at hbound
  exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 hbound

/-- Conversely, dual-mass smoothness `U11H3.Smooth ε b s` implies `U11H2.SmoothAt ε s (span_ℤ (range b))`. -/
theorem smoothAt_of_smooth {n : ℕ} {b : Fin n → U11H3.Vn n} {ε s : ℝ}
    (hε : 0 ≤ ε) (hs : 0 < s) (hsm : U11H3.Smooth ε b s) :
    U11H2.SmoothAt ε s (Submodule.span ℤ (Set.range b)) := by
  intro W hW
  by_cases hbot : W = ⊥
  · subst hbot
    have hrk : U11H2.rk (⊥ : Submodule ℤ (U11G.VS n)) = 0 := by
      unfold U11H2.rk; simp
    rw [hrk, pow_zero, ENNReal.ofReal_one]
    unfold U11H2.rho
    have h0 : (0 : U11G.VS n) ∈ ((⊥ : Submodule ℤ (U11G.VS n)) : Set (U11G.VS n)) :=
      Submodule.zero_mem _
    rw [tsum_eq_single (⟨0, h0⟩ : ((⊥ : Submodule ℤ (U11G.VS n)) : Set (U11G.VS n)))]
    · simp
    · intro y hy
      exfalso
      apply hy
      have hy2 : (y : U11G.VS n) ∈ (⊥ : Submodule ℤ (U11G.VS n)) := y.2
      exact Subtype.ext ((Submodule.mem_bot ℤ).1 hy2)
  · have hne : ∃ w ∈ W, w ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot (eq_bot_iff.2 fun x hx => (Submodule.mem_bot ℤ).2 (h x hx))
    obtain ⟨w, hwW, hw0⟩ := hne
    have hrk_pos : 1 ≤ U11H2.rk W := by
      unfold U11H2.rk
      have hpos : 0 < Module.finrank ℝ (Submodule.span ℝ (W : Set (U11G.VS n))) :=
        Module.finrank_pos_iff_exists_ne_zero.2
          ⟨⟨w, Submodule.subset_span hwW⟩, fun h => hw0 (congrArg Subtype.val h)⟩
      exact hpos
    have hW_sub : (W : Set (U11G.VS n)) ⊆ U11H3.dualSet b := by
      rw [dualSet_eq_dualIn]
      exact hW
    have hrho_le : U11H2.rho (1 / s) (W : Set (U11G.VS n)) ≤
        U11H2.rho (1 / s) (U11H3.dualSet b) :=
      ENNReal.summable.tsum_le_tsum_of_inj (fun y => ⟨y.1, hW_sub y.2⟩)
        (fun a b h => by
          have h' := congrArg Subtype.val h
          exact Subtype.ext h')
        (fun _ _ => zero_le) (fun _ => le_rfl) ENNReal.summable
    have h1 : U11H2.rho (1 / s) (U11H3.dualSet b) ≤ ENNReal.ofReal (1 + ε) := by
      rw [rho_dualSet_eq_one_add_dualMass b hs, ENNReal.ofReal_add zero_le_one hε,
        ENNReal.ofReal_one]
      exact add_le_add le_rfl hsm
    have h2 : (1 + ε) ≤ (1 + ε) ^ U11H2.rk W := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith) hrk_pos
    exact hrho_le.trans (h1.trans (ENNReal.ofReal_le_ofReal h2))

/-! ## Normalization helpers for `expLaw` and `noiseLaw` -/

/-- Normalizing `U11H3.expDens` by the inverse of a positive finite total mass yields a
probability measure. -/
theorem isProbabilityMeasure_expLaw_inv {n N : ℕ} {S : Type*} [MeasurableSpace S]
    (ν : Measure S) (D : U11H3.SlotData n N) (σ : ℝ) (χ : Fin N → ℝ) (b : Fin n → U11H3.Vn n)
    {pa : S → U11H3.Vn n} {bt : S → U11H3.Rn N}
    (hZ0 : ∫⁻ s, U11H3.expDens D σ χ b (pa s) (bt s) ∂ν ≠ 0)
    (hZtop : ∫⁻ s, U11H3.expDens D σ χ b (pa s) (bt s) ∂ν ≠ ⊤) :
    IsProbabilityMeasure
      (U11H3.expLaw ν (∫⁻ s, U11H3.expDens D σ χ b (pa s) (bt s) ∂ν)⁻¹ D σ χ b pa bt) := by
  refine ⟨?_⟩
  unfold U11H3.expLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hZ0)]
  exact ENNReal.inv_mul_cancel hZ0 hZtop

/-- Normalizing `U11H3.noiseDens` by the inverse of a positive finite total mass yields a
probability measure. -/
theorem isProbabilityMeasure_noiseLaw_inv {n N : ℕ} {S : Type*} [MeasurableSpace S]
    (ν : Measure S) (D : U11H3.SlotData n N) (χ : Fin N → ℝ) {bt : S → U11H3.Rn N}
    (hZ0 : ∫⁻ s, U11H3.noiseDens D χ (bt s) ∂ν ≠ 0)
    (hZtop : ∫⁻ s, U11H3.noiseDens D χ (bt s) ∂ν ≠ ⊤) :
    IsProbabilityMeasure
      (U11H3.noiseLaw ν (∫⁻ s, U11H3.noiseDens D χ (bt s) ∂ν)⁻¹ D χ bt) := by
  refine ⟨?_⟩
  unfold U11H3.noiseLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hZ0)]
  exact ENNReal.inv_mul_cancel hZ0 hZtop

/-! ## Pure-noise comparison data `U11N21.Data` -/

/-- Pure-noise comparison data for a slot experiment `E : U11M6.Exp n N`.

Asserts:
* `E`: the underlying slot experiment in dimension `(n, N)`;
* `D`, `hD_ip`: a slot datum `D μ : U11H3.SlotData n N` whose inner-product map equals
  `E.ipm (E.ubar μ)` for `μ ∈ [0, hh N]`, so that `D μ` has the same embedding norm as `E.Jμ μ`;
* `bX`, `hbX`: a linearly independent basis `bX : Fin n → ℝ^n` of the kernel lattice;
* `Pair`, `ν`, `pa`, `bt`, `χ`: a measurable pair space with base measure `ν`, measurable coset
  and noise projections `(pa, bt)`, and positive noise widths `χ μ j > 0` for `μ ∈ [0, hh N]`;
* `φ`: a measurable `[0, 1]`-valued acceptance test on `E.m` independent pairs;
* `K`, `K0`, `hP`, `hP0`: normalizing constants making `U11H3.expLaw` (at width
  `exp l * E.σ0` for `μ ∈ [0, hh N]`, `0 ≤ l`) and `U11H3.noiseLaw` (at `μ ∈ [0, hh N]`)
  probability measures;
* `hF_eq`, `hF0_eq`: the experiment acceptance probability `U11N18.FLam E μ l` equals the
  acceptance probability of `expLaw` under `φ` (in particular, `E.Fμ μ` at `l = 0` and the
  step-2 endpoint probability at `l = hLam E σplus`), and `E.lnF0 μ` equals the logarithm of the
  pure-noise acceptance probability of `noiseLaw` under `φ`. -/
structure Data (n N : ℕ) where
  E : U11M6.Exp n N
  D : ℝ → U11H3.SlotData n N
  hD_ip : ∀ μ ∈ Icc 0 (U11G.hh N), ∀ (p : U11G.VS n), (D μ).ip p = E.ipm (E.ubar μ) p
  bX : Fin n → U11H3.Vn n
  hbX : LinearIndependent ℝ bX
  Pair : Type
  [measPair : MeasurableSpace Pair]
  ν : Measure Pair
  pa : Pair → U11H3.Vn n
  bt : Pair → U11H3.Rn N
  hpa : Measurable pa
  hbt : Measurable bt
  χ : ℝ → Fin N → ℝ
  hχ : ∀ μ ∈ Icc 0 (U11G.hh N), ∀ j : Fin N, 0 < χ μ j
  φ : (Fin E.m → Pair) → ℝ
  hφ : Measurable φ
  hφ0 : ∀ x, 0 ≤ φ x
  hφ1 : ∀ x, φ x ≤ 1
  K : ℝ → ℝ → ℝ≥0∞
  K0 : ℝ → ℝ≥0∞
  hP : ∀ μ (_ : μ ∈ Icc 0 (U11G.hh N)), ∀ l : ℝ, 0 ≤ l →
    IsProbabilityMeasure (U11H3.expLaw ν (K μ l) (D μ) (Real.exp l * E.σ0) (χ μ) bX pa bt)
  hP0 : ∀ μ (_ : μ ∈ Icc 0 (U11G.hh N)),
    IsProbabilityMeasure (U11H3.noiseLaw ν (K0 μ) (D μ) (χ μ) bt)
  hF_eq : ∀ μ (_ : μ ∈ Icc 0 (U11G.hh N)), ∀ l : ℝ, 0 ≤ l →
    U11N18.FLam E μ l = U11H3.accProb (U11H3.expLaw ν (K μ l) (D μ)
      (Real.exp l * E.σ0) (χ μ) bX pa bt) φ
  hF0_eq : ∀ μ (_ : μ ∈ Icc 0 (U11G.hh N)),
    E.lnF0 μ = Real.log (U11H3.accProb (U11H3.noiseLaw ν (K0 μ) (D μ) (χ μ) bt) φ)

attribute [instance] Data.measPair

namespace Data

variable {n N : ℕ} (S : Data n N)

/-- The `U11H3.SlotData n N` of `S` at parameter `μ ∈ [0, hh N]`. -/
def slotData (μ : ℝ) (_ : μ ∈ Icc 0 (U11G.hh N)) : U11H3.SlotData n N :=
  S.D μ

/-- Constructs a `U11Y.H3Pt n N S.Pair` witness at parameter `(μ, l)` with `μ ∈ [0, hh N]` and
`0 ≤ l`, given an operator norm bound `‖S.E.Jμ μ‖ ≤ cb` and smoothness of `S.bX` at scale `s`
with `s ≤ (exp l * S.E.σ0) / cb`. -/
def h3Pt {μ l cb ε' s : ℝ} (hμ : μ ∈ Icc 0 (U11G.hh N)) (hl : 0 ≤ l)
    (hcb : 0 < cb) (hJ : ‖S.E.Jμ μ‖ ≤ cb)
    (hε0 : 0 ≤ ε') (hε3 : ε' ≤ 1 / 3)
    (hs : 0 < s) (hsm : U11H3.Smooth ε' S.bX s)
    (hsσ : s ≤ (Real.exp l * S.E.σ0) / cb) :
    U11Y.H3Pt n N S.Pair where
  D := S.slotData μ hμ
  σ := Real.exp l * S.E.σ0
  hσ := mul_pos (Real.exp_pos l) S.E.hσ0
  χ := S.χ μ
  hχ := S.hχ μ hμ
  b := S.bX
  hb := S.hbX
  cb := cb
  hc := hcb
  hJ := norm_J_le_of_ip S.E (S.D μ) μ cb (S.hD_ip μ hμ) hJ
  ε' := ε'
  hε := hε0
  hε3 := hε3
  s := s
  hs := hs
  hsm := hsm
  hsσ := hsσ
  ν := S.ν
  pa := S.pa
  bt := S.bt
  hpa := S.hpa
  hbt := S.hbt
  K := S.K μ l
  K0 := S.K0 μ
  hP := S.hP μ hμ l hl
  hP0 := S.hP0 μ hμ
  m := S.E.m
  φ := S.φ
  hφ := S.hφ
  h0 := S.hφ0
  h1 := S.hφ1

/-- The logarithm of the acceptance probability of `S.h3Pt` equals `U11N18.lnFLam S.E μ l`. -/
theorem log_h3Pt_F {μ l cb ε' s : ℝ} (hμ : μ ∈ Icc 0 (U11G.hh N)) (hl : 0 ≤ l)
    (hcb : 0 < cb) (hJ : ‖S.E.Jμ μ‖ ≤ cb)
    (hε0 : 0 ≤ ε') (hε3 : ε' ≤ 1 / 3)
    (hs : 0 < s) (hsm : U11H3.Smooth ε' S.bX s)
    (hsσ : s ≤ (Real.exp l * S.E.σ0) / cb) :
    U11N18.lnFLam S.E μ l = Real.log (S.h3Pt hμ hl hcb hJ hε0 hε3 hs hsm hsσ).F := by
  exact congrArg Real.log (S.hF_eq μ hμ l hl)

/-- The logarithm of the pure-noise acceptance probability of `S.h3Pt` equals `S.E.lnF0 μ`. -/
theorem log_h3Pt_F0 {μ l cb ε' s : ℝ} (hμ : μ ∈ Icc 0 (U11G.hh N)) (hl : 0 ≤ l)
    (hcb : 0 < cb) (hJ : ‖S.E.Jμ μ‖ ≤ cb)
    (hε0 : 0 ≤ ε') (hε3 : ε' ≤ 1 / 3)
    (hs : 0 < s) (hsm : U11H3.Smooth ε' S.bX s)
    (hsσ : s ≤ (Real.exp l * S.E.σ0) / cb) :
    S.E.lnF0 μ = Real.log (S.h3Pt hμ hl hcb hJ hε0 hε3 hs hsm hsσ).F0 :=
  S.hF0_eq μ hμ

end Data

/-- The pure-noise comparison data carried by a solver-backed slot experiment
`S : U11N19.SolverExp n N`: the slot data `S.slotData`, the sample space `S.SampleSp`, the laws
`U11H3.expLaw`, `U11H3.noiseLaw` and the test `S.φ_test`, with the acceptance equations
`S.hFLam_acc`, `S.hlnF0_eq`, `S.hF0_acc`. -/
def Data.ofSolver {n N : ℕ} (S : U11N19.SolverExp n N) : Data n N where
  E := S.E
  D := S.slotData
  hD_ip := fun μ hμ => S.hslotData_ip μ hμ
  bX := S.b_X
  hbX := S.hb_X
  Pair := S.SampleSp
  measPair := S.measSampleSp
  ν := S.ν_samp
  pa := S.pa
  bt := S.bt
  hpa := S.hpa_meas
  hbt := S.hbt_meas
  χ := S.χ
  hχ := fun μ hμ j => S.hχ_pos μ hμ j
  φ := S.φ_test
  hφ := S.hφ_meas
  hφ0 := fun x => by linarith [(S.hφ_bd x).1]
  hφ1 := fun x => (S.hφ_bd x).2
  K := S.K_exp
  K0 := S.K_noise
  hP := fun μ hμ l _ => S.hP_exp μ hμ l
  hP0 := fun μ hμ => S.hP_noise μ hμ
  hF_eq := fun μ hμ l _ => S.hFLam_acc μ hμ l
  hF0_eq := fun μ hμ => (S.hlnF0_eq μ hμ).trans (congrArg Real.log (S.hF0_acc μ hμ))

end U11N21

end
