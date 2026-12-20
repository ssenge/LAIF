import Mathlib
import U11N22_SmoothSub
import U11N22_IpCompat

/-!
# Concrete examples on `ℤ` and failing cases for `SmoothSubStmt` and `IpCompatStmt`

Instantiates the theorems of `U11N22_SmoothSub` and `U11N22_IpCompat` on the `ℤ` lattice example
(`U11N15.latZ`, `U11N18.familyZ16`, `U11N19.SF_Z16`, `U11N19.exSolverExp`) and proves concrete
failing cases showing that:

* `U11N19.SmoothSubStmt` does not follow from `U11N19.SolverExp` without a smoothness hypothesis
  on `S.X_smooth` (`failing_smoothSub_unsmooth`) or sample-count equality
  (`failing_smoothSub_wrong_m`);
* `U11N19.IpCompatStmt` does not follow from `U11N19.SolverExp` without `SlotAdjointAlign`
  (`failing_ipCompat_nonzero_offset`) and is unsatisfiable whenever `3 ≤ N`
  (`failing_ipCompat_dim_ge_three`).
-/

noncomputable section

open Finset Classical MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace U11N22

/-! ## Examples on the `ℤ` lattice (`U11N15.latZ`, `U11N19.SF_Z16`) -/

/-- The first standard basis vector in `U11G.VS 16`. -/
def e0_16 : U11G.VS 16 := EuclideanSpace.single (0 : Fin 16) (1 : ℝ)

lemma norm_e0_16 : ‖e0_16‖ = 1 := by
  simp [e0_16]

lemma latZ_gs_le_one :
    ∀ i : Fin U11N15.latZ.r, ‖InnerProductSpace.gramSchmidt ℝ U11N15.latZ.b i‖ ≤ 1 := by
  intro i
  rw [InnerProductSpace.gramSchmidt_def]
  have hIio : Finset.Iio i = ∅ := by
    ext j
    simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false, not_lt]
    have hi : i.val < 1 := i.isLt
    have hj : j.val < 1 := j.isLt
    exact Fin.le_def.2 (by omega)
  rw [hIio, Finset.sum_empty, sub_zero]
  have h1 : ∀ j : Fin U11N15.Pz.n,
      ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin U11N15.Pz.n))‖ = 1 := by
    intro j
    simp
  exact (h1 i).le

lemma exSolverExp_basisSmoothWindow (u0 : U11G.VS 16) :
    BasisSmoothWindow (U11N19.exSolverExp u0) U11N18.epsSmNV 0 := by
  refine ⟨le_rfl, 0, Fin.elim0, linearIndependent_empty_type, ?_, fun i => Fin.elim0 i, ?_⟩
  · simp [U11N19.exSolverExp]
  · change Real.sqrt (Real.log (2.001 / U11N18.epsSmNV) / Real.pi) * 0 ≤ (1 : ℝ) / 2
    norm_num

lemma exSolverExp_smoothWindow (u0 : U11G.VS 16) :
    SmoothWindowAt (U11N19.exSolverExp u0) U11N18.epsSmNV := by
  change U11H2.SmoothAt U11N18.epsSmNV ((1 : ℝ) / 2) ⊥
  exact U11N18.smoothAt_bot

/-- Example for `SmoothSubStmt` on `U11N19.SF_Z16` and
`U11N15.latZ`: `Jμ_norm_le_sqrt_two`, `smoothSubStmt_of_smoothWindow`, and
`accurate_and_smoothSub_of_fact23e` all hold. -/
theorem nonvac_smoothSub_Z
    (h23e : U11N12.Fact23e) (h32c : Lemma32c)
    (r : ℝ) (samp : U11M3.Sampler U11N15.latZ) (i : ℕ) (j : Fin 1) (u : Fin 1 → U11G.VS 16) :
    (∀ μ ∈ Set.Icc (0 : ℝ) (U11G.hh 2), ‖(U11N19.SF_Z16 r samp i j u).E.Jμ μ‖ ≤ Real.sqrt 2) ∧
    U11N19.SmoothSubStmt (U11N19.SF_Z16 r samp i j u) 1 U11N18.epsSmNV ∧
    (∃ samp' : U11M3.Sampler U11N15.latZ, ∀ N_calls : ℕ,
      U11M3.Accurate U11N15.latZ samp'
        (1 * Real.sqrt (Real.log (2 * (U11N15.latZ.r : ℝ) + 4) / Real.pi) / (U11N15.Pz.q : ℝ))
        (U11N19.SF_Z16 r samp i j u).σ_hi N_calls) := by
  have hε0 : 0 < U11N18.epsSmNV := by unfold U11N18.epsSmNV; norm_num
  have hε12 : U11N18.epsSmNV ≤ 1 / 12 := by unfold U11N18.epsSmNV; norm_num
  have h1 := accurate_and_smoothSub_of_fact23e h23e h32c U11N15.latZ
    (U11N19.SF_Z16 r samp i j u) hε0 hε12 latZ_gs_le_one rfl
    (exSolverExp_basisSmoothWindow (u j))
  exact ⟨Jμ_norm_le_on_Icc (U11N19.SF_Z16 r samp i j u),
    smoothSubStmt_of_smoothWindow (U11N19.SF_Z16 r samp i j u) rfl
      (exSolverExp_smoothWindow (u j)),
    h1.1⟩

/-- Example for `IpCompatStmt` on `U11N19.SF_Z16` at zero offset:
`SlotAdjointAlign`, `U11N19.IpCompatStmt`, and `U11N11.I_KG` hold via `ipCompatStmt_of_N_eq_two`. -/
theorem nonvac_ipCompat_Z
    (r : ℝ) (samp : U11M3.Sampler U11N15.latZ) (i : ℕ) (j : Fin 1) :
    SlotAdjointAlign (U11N19.SF_Z16 r samp i j 0) ∧
    U11N19.IpCompatStmt (U11N19.SF_Z16 r samp i j 0) ∧
    U11N11.I_KG (U11N19.SF_Z16 r samp i j 0).E := by
  have halign : SlotAdjointAlign (U11N19.SF_Z16 r samp i j 0) := by
    intro μ _
    change (0 : U11G.VS 16) = ContinuousLinearMap.id ℝ (U11G.VS 16)
      (U11M6.ubarOf (ContinuousLinearMap.id ℝ (U11G.VS 16)) 0 μ)
    simp [U11M6.ubarOf]
  have h := ipCompatStmt_of_N_eq_two (U11N19.SF_Z16 r samp i j 0) halign
  exact ⟨halign, h.1, h.2⟩

/-! ## Concrete unsmooth `SolverExp` and failing cases -/

/-- The vector `10 e_0` in `U11G.VS 16`. -/
def v10 : U11G.VS 16 := (10 : ℝ) • e0_16

/-- The rank-one sublattice `ℤ (10 e_0)` in `U11G.VS 16`. -/
def lat10 : Submodule ℤ (U11G.VS 16) := Submodule.span ℤ ({v10} : Set (U11G.VS 16))

/-- The rank-one kernel sublattice `ℤ (10 e_0, 0)` in `U11G.ES 16 2`. -/
def ker10 : Submodule ℤ (U11G.ES 16 2) :=
  Submodule.span ℤ ({U11M6.toES 16 2 (v10, 0)} : Set (U11G.ES 16 2))

private lemma norm_v10 : ‖v10‖ = 10 := by
  rw [v10, norm_smul, Real.norm_of_nonneg (by norm_num), norm_e0_16, mul_one]

private lemma norm_toES_v10 : ‖U11M6.toES 16 2 (v10, 0)‖ = 10 := by
  have hsq : ‖U11M6.toES 16 2 (v10, 0)‖ ^ 2 = (10 : ℝ) ^ 2 := by
    rw [U11M6.norm_toES_sq, norm_v10, norm_zero]
    norm_num
  exact le_antisymm (le_of_sq_le_sq hsq.le (by norm_num))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

private lemma ker10_isLat : U11H2.IsLat ker10 := by
  refine ⟨10, by norm_num, fun x hx hx0 => ?_⟩
  obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have hk : k ≠ 0 := by
    intro h
    rw [h, zero_smul] at hx0
    exact hx0 rfl
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    exact_mod_cast h1
  rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs, norm_toES_v10]
  nlinarith

private lemma zsmul_toES_v10 (k : ℤ) :
    k • U11M6.toES 16 2 (v10, 0) = U11M6.toES 16 2 (k • v10, 0) := by
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · change k • v10 = k • v10; rfl
  · change k • (0 : U11G.RN 2) = 0; simp

private lemma ker10_le_G0 : ∀ x ∈ ker10, x ∈ U11M6.G0 U11M6.bEx 2 := by
  intro x hx
  obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine ⟨fun j => if j = 0 then 10 * k else 0, 0, ?_⟩
  rw [zsmul_toES_v10]
  refine congrArg (U11M6.toES 16 2) (Prod.ext ?_ rfl)
  ext j
  simp only [U11M6.latPt_apply]
  rw [← Int.cast_smul_eq_zsmul ℝ]
  by_cases hj : j = 0
  · subst hj
    have h1 : ((k : ℝ) • v10) 0 = (k : ℝ) * 10 := by simp [v10, e0_16]
    rw [h1]
    simp <;> ring
  · have h1 : ((k : ℝ) • v10) j = 0 := by simp [v10, e0_16, hj, Ne.symm hj]
    rw [h1]
    simp [hj]

/-- Slot experiment on `ℝ^16 ⊕ ℝ^2` identical to `U11N18.exExpOffset 0` except with
`X = ℤ (10 e_0)`, `Λ0 = ℤ (10 e_0, 0)`, and `spanX = ℝ e_0`. -/
def exExpUnsmooth : U11M6.Exp 16 2 :=
  { U11N18.exExpOffset 0 with
    Λ0 := ker10
    Λ0_lat := ker10_isLat
    Λ0_le := ker10_le_G0
    Φ0_per := fun _ _ _ => rfl
    X := lat10
    spanX := Submodule.span ℝ (lat10 : Set (U11G.VS 16))
    hX := fun _ hv => Submodule.subset_span hv
    hΛ := fun μ v hv => by
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 hv
      refine ⟨k • U11M6.toES 16 2 (v10, 0),
        Submodule.smul_mem _ k (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
      have hEiX : (U11N18.exExpOffset 0).Ei (k • U11M6.toES 16 2 (v10, 0)) = 0 := by
        rw [map_zsmul, ((U11N18.exExpOffset 0).Ei_noise v10).1, smul_zero]
      have key : U11M6.Mμ (U11N18.exExpOffset 0).Ei μ (k • U11M6.toES 16 2 (v10, 0)) =
          (1 : ℝ)⁻¹ • U11M6.toES 16 2 (k • v10, -(0 : U11G.RN 2)) := by
        rw [U11M6.Mμ_apply, hEiX, smul_zero, add_zero, zsmul_toES_v10]
        simp
      exact key }

/-- Concrete `U11N19.SolverExp 16 2` wrapping `exExpUnsmooth` with `X_smooth = lat10 = ℤ (10 e_0)`,
`σ_lo = σ_hi = σ0 = 1`, and `E.m = 1`. -/
def exSolverExpUnsmooth : U11N19.SolverExp 16 2 :=
  { U11N19.exSolverExp 0 with
    E := exExpUnsmooth
    hu0_slot := (U11N19.exSolverExp 0).hu0_slot
    hslotData_ip := fun _ _ _ => rfl
    hlnF0_eq := (U11N19.exSolverExp 0).hlnF0_eq
    hb_eq := (U11N19.exSolverExp 0).hb_eq
    hP_exp := (U11N19.exSolverExp 0).hP_exp
    hP_noise := (U11N19.exSolverExp 0).hP_noise
    φ_test := (U11N19.exSolverExp 0).φ_test
    hφ_meas := (U11N19.exSolverExp 0).hφ_meas
    hφ_bd := (U11N19.exSolverExp 0).hφ_bd
    hΦ0_eq := fun _ => rfl
    hFLam_acc := fun μ hμ l => by
      have hacc := (U11N19.exSolverExp 0).hFLam_acc μ hμ l
      have h1 : U11N18.FLam exExpUnsmooth μ l = 1 := by
        unfold U11N18.FLam U11N18.FnumLam U11N18.FdenLam
        have hΦ : ∀ y, exExpUnsmooth.Φ0 y = 1 := fun _ => rfl
        simp_rw [hΦ, one_mul]
        exact div_self (U11N18.FdenLam_pos exExpUnsmooth μ l).ne'
      have h2 : U11N18.FLam (U11N18.exExpOffset 0) μ l = 1 := by
        unfold U11N18.FLam U11N18.FnumLam U11N18.FdenLam
        have hΦ : ∀ y, (U11N18.exExpOffset 0).Φ0 y = 1 := fun _ => rfl
        simp_rw [hΦ, one_mul]
        exact div_self (U11N18.FdenLam_pos (U11N18.exExpOffset 0) μ l).ne'
      rw [h1, ← h2]
      exact hacc
    hF0_acc := (U11N19.exSolverExp 0).hF0_acc
    hσ_range := ⟨le_rfl, le_rfl⟩
    X_smooth := lat10
    hX_smooth_le := le_rfl
    hspanX_eq := rfl }

/-- Failing case 1: for every `ε_smooth < 1`, `exSolverExpUnsmooth` violates both
`SmoothWindowAt` and `U11N19.SmoothSubStmt exSolverExpUnsmooth 1 ε_smooth`. Every sublattice
`X' ≤ ℤ (10 e_0)` spanning `ℝ e_0` contains `(1 / 10) e_0` in its dual, so `ρ_2(X'^*) > 2 > 1 + ε`. -/
theorem failing_smoothSub_unsmooth {ε_smooth : ℝ} (hε : ε_smooth < 1) :
    ¬ SmoothWindowAt exSolverExpUnsmooth ε_smooth ∧
    ¬ U11N19.SmoothSubStmt exSolverExpUnsmooth 1 ε_smooth := by
  have hno : ∀ (X' : Submodule ℤ (U11G.VS 16)),
      X' ≤ lat10 →
      Submodule.span ℝ (lat10 : Set (U11G.VS 16)) = Submodule.span ℝ (X' : Set (U11G.VS 16)) →
      ¬ U11H2.SmoothAt ε_smooth ((1 : ℝ) / 2) X' := by
    intro X' hX'le hspan hsm
    let y : U11G.VS 16 := (1 / 10 : ℝ) • e0_16
    let W : Submodule ℤ (U11G.VS 16) := Submodule.span ℤ ({y} : Set (U11G.VS 16))
    have hy0 : y ≠ 0 := by
      intro h
      have h0 := congrArg (fun v : U11G.VS 16 => v 0) h
      simp [y, e0_16] at h0
    have hny : ‖y‖ = 1 / 10 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_e0_16, mul_one]
    have hW_dual : (W : Set (U11G.VS 16)) ⊆ U11H2.dualIn X' := by
      intro w hw
      obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hw
      constructor
      · rw [← hspan]
        have hv10 : v10 ∈ Submodule.span ℝ (lat10 : Set (U11G.VS 16)) :=
          Submodule.subset_span (Submodule.subset_span (Set.mem_singleton v10))
        have heq : m • y = ((m : ℝ) / 100) • v10 := by
          rw [← Int.cast_smul_eq_zsmul ℝ]
          simp only [y, v10, smul_smul]
          congr 1
          ring
        rw [heq]
        exact Submodule.smul_mem _ _ hv10
      · intro x hx
        obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.1 (hX'le hx)
        refine ⟨m * k, ?_⟩
        rw [← Int.cast_smul_eq_zsmul ℝ m, ← Int.cast_smul_eq_zsmul ℝ k]
        simp only [y, v10, smul_smul, real_inner_smul_left, real_inner_smul_right]
        have he : inner ℝ e0_16 e0_16 = 1 := by
          rw [real_inner_self_eq_norm_sq, norm_e0_16, one_pow]
        rw [he]
        push_cast
        ring
    have hrkW : U11H2.rk W = 1 := by
      unfold U11H2.rk
      change Module.finrank ℝ (Submodule.span ℝ
        ((Submodule.span ℤ ({y} : Set (U11G.VS 16)) : Submodule ℤ _) : Set (U11G.VS 16))) = 1
      rw [Submodule.span_span_of_tower ℤ ℝ]
      exact finrank_span_singleton (K := ℝ) hy0
    have hbd := hsm W hW_dual
    rw [hrkW, pow_one] at hbd
    let w0 : {w : U11G.VS 16 // w ∈ (W : Set (U11G.VS 16))} := ⟨0, Submodule.zero_mem W⟩
    let w1 : {w : U11G.VS 16 // w ∈ (W : Set (U11G.VS 16))} :=
      ⟨y, Submodule.subset_span (Set.mem_singleton y)⟩
    let w2 : {w : U11G.VS 16 // w ∈ (W : Set (U11G.VS 16))} :=
      ⟨-y, Submodule.neg_mem W (Submodule.subset_span (Set.mem_singleton y))⟩
    have h01 : w0 ≠ w1 := fun h => hy0 (congrArg Subtype.val h).symm
    have h02 : w0 ≠ w2 := fun h => by
      have := congrArg (fun z : {w : U11G.VS 16 // w ∈ (W : Set (U11G.VS 16))} => z.1 0) h
      simp [w0, w2, y, e0_16] at this
    have h12 : w1 ≠ w2 := fun h => by
      have := congrArg (fun z : {w : U11G.VS 16 // w ∈ (W : Set (U11G.VS 16))} => z.1 0) h
      simp [w1, w2, y, e0_16] at this <;> linarith
    have hsum_le :
        ENNReal.ofReal (Real.exp (-π * ‖(w0 : U11G.VS 16)‖ ^ 2 / (1 / ((1 : ℝ) / 2)) ^ 2)) +
        ENNReal.ofReal (Real.exp (-π * ‖(w1 : U11G.VS 16)‖ ^ 2 / (1 / ((1 : ℝ) / 2)) ^ 2)) +
        ENNReal.ofReal (Real.exp (-π * ‖(w2 : U11G.VS 16)‖ ^ 2 / (1 / ((1 : ℝ) / 2)) ^ 2)) ≤
        U11H2.rho (1 / ((1 : ℝ) / 2)) (W : Set (U11G.VS 16)) := by
      unfold U11H2.rho
      have hfin := ENNReal.sum_le_tsum ({w0, w1, w2} : Finset _)
        (f := fun z : {w : U11G.VS 16 // w ∈ (W : Set (U11G.VS 16))} =>
          ENNReal.ofReal (Real.exp (-π * ‖(z : U11G.VS 16)‖ ^ 2 / (1 / ((1 : ℝ) / 2)) ^ 2)))
      have hmem0 : w0 ∉ ({w1, w2} : Finset _) := by simp [h01, h02]
      have hmem1 : w1 ∉ ({w2} : Finset _) := by simp [h12]
      rw [Finset.sum_insert hmem0, Finset.sum_insert hmem1, Finset.sum_singleton] at hfin
      simpa [add_assoc] using hfin
    have hexp_ge : (9 / 10 : ℝ) ≤ Real.exp (-π * (1 / 10 : ℝ) ^ 2 / (1 / ((1 : ℝ) / 2)) ^ 2) := by
      have hpi : π < 4 := Real.pi_lt_four
      have h1 : (-1 / 10 : ℝ) ≤ -π * (1 / 10 : ℝ) ^ 2 / (1 / ((1 : ℝ) / 2)) ^ 2 := by nlinarith
      have h2 : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
      exact h2.trans (Real.exp_le_exp.2 h1)
    have h0_eq : ENNReal.ofReal (Real.exp (-π * ‖(w0 : U11G.VS 16)‖ ^ 2 /
        (1 / ((1 : ℝ) / 2)) ^ 2)) = ENNReal.ofReal 1 := by
      simp [w0]
    have h1_ge : ENNReal.ofReal (9 / 10) ≤
        ENNReal.ofReal (Real.exp (-π * ‖(w1 : U11G.VS 16)‖ ^ 2 / (1 / ((1 : ℝ) / 2)) ^ 2)) := by
      apply ENNReal.ofReal_le_ofReal
      simpa [w1, hny] using hexp_ge
    have h2_ge : ENNReal.ofReal (9 / 10) ≤
        ENNReal.ofReal (Real.exp (-π * ‖(w2 : U11G.VS 16)‖ ^ 2 / (1 / ((1 : ℝ) / 2)) ^ 2)) := by
      apply ENNReal.ofReal_le_ofReal
      simpa [w2, norm_neg, hny] using hexp_ge
    have hlow : ENNReal.ofReal (28 / 10) ≤ U11H2.rho (1 / ((1 : ℝ) / 2)) (W : Set (U11G.VS 16)) := by
      have heq : ENNReal.ofReal (28 / 10) =
          ENNReal.ofReal 1 + ENNReal.ofReal (9 / 10) + ENNReal.ofReal (9 / 10) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rw [heq]
      refine le_trans ?_ hsum_le
      rw [h0_eq]
      exact add_le_add (add_le_add le_rfl h1_ge) h2_ge
    have hlt2 : ENNReal.ofReal (28 / 10) ≤ ENNReal.ofReal 2 :=
      (hlow.trans hbd).trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hreal : (28 / 10 : ℝ) ≤ 2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hlt2
    norm_num at hreal
  constructor
  · exact hno lat10 le_rfl rfl
  · rintro ⟨_, _, X', hX'le, hspan, hsm⟩
    exact hno X' hX'le hspan hsm

/-- Failing case 2: `U11N19.exSolverExp 0` has `E.m = 1`, so `SmoothSubStmt` fails at `m_exp = 2`. -/
theorem failing_smoothSub_wrong_m :
    ¬ U11N19.SmoothSubStmt (U11N19.exSolverExp 0) 2 U11N18.epsSmNV := by
  rintro ⟨hm, _⟩
  change (1 : ℕ) = 2 at hm
  omega

/-- Failing case 3: at the nonzero offset `u0 = e0_16`, `U11N19.exSolverExp e0_16` violates both
`SlotAdjointAlign` and `U11N19.IpCompatStmt`. -/
theorem failing_ipCompat_nonzero_offset :
    ¬ SlotAdjointAlign (U11N19.exSolverExp e0_16) ∧
    ¬ U11N19.IpCompatStmt (U11N19.exSolverExp e0_16) := by
  constructor
  · intro halign
    have h0 := halign 0 (U11N19.mem_win_zero (N := 2) (hh_pos_of_pos (N := 2) (by norm_num)).le)
    change (0 : U11G.VS 16) = ContinuousLinearMap.id ℝ (U11G.VS 16)
      (U11M6.ubarOf (ContinuousLinearMap.id ℝ (U11G.VS 16)) e0_16 0) at h0
    simp only [U11M6.ubarOf, neg_zero, Real.exp_zero, sub_self, zero_smul, sub_zero,
      ContinuousLinearMap.id_apply] at h0
    have hval := congrArg (fun v : U11G.VS 16 => v 0) h0
    simp [e0_16] at hval
  · exact U11N19.failing_exSolverExp_ipCompat_nonzero

/-- Failing case 4: for every dimension `N ≥ 3` and every `S : U11N19.SolverExp n N`,
`U11N19.IpCompatStmt S` is false. -/
theorem failing_ipCompat_dim_ge_three {n N : ℕ} (hN : 3 ≤ N) (S : U11N19.SolverExp n N) :
    ¬ U11N19.IpCompatStmt S :=
  not_ipCompatStmt_of_three_le hN S

end U11N22

end
