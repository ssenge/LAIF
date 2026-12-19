import Mathlib
import U11M6f_Main

/-!
# Non-vacuity and failing cases for the rotation statements

The instance `exExp` satisfies the hypotheses of all four statements. The second-moment operator of
`exExp` vanishes since the acceptance function is constant. Without `2 ≤ N` the scalar compression
fails, and without the commutation of the slot projection with the rotation the weight is not
rotation invariant.
-/

noncomputable section

open Real MeasureTheory Set U11G U11H3
open scoped RealInnerProductSpace

namespace U11M6

/-- For a constant acceptance function the second-moment operator vanishes. -/
theorem gammaOp_exExp (μ : ℝ) : exExp.gammaOp μ = 0 := by
  have hB : ∀ w y, exExp.Bform μ w y = 0 := by
    intro w y
    unfold Exp.Bform Exp.Fnum Exp.Fden
    simp [exExp]
  ext w
  apply ext_inner_right ℝ
  intro y
  rw [exExp.inner_gammaOp, hB]
  simp

/-- Non-vacuity: all four conclusions hold for the concrete experiment `exExp`. -/
theorem nonvac_J6 :
    (νm exExp.b 2 exExp.m).map (fun y i => ofES 16 2 (exExp.R (toES 16 2 (y i)))) =
        νm exExp.b 2 exExp.m ∧
    (∀ (μ : ℝ) (y : Fin exExp.m → VS 16 × RN 2),
      wt exExp.Ei μ (fun i => ofES 16 2 (exExp.R (toES 16 2 (y i)))) = wt exExp.Ei μ y) ∧
    (∀ μ : ℝ, Commute (exExp.gammaOp μ).toLinearMap exExp.R) ∧
    (∀ μ ∈ Icc 0 (hh 2), exExp.Ei ∘L exExp.gammaOp μ ∘L exExp.Ei =
      ((1 / 2 : ℝ) * trE (exExp.Ei ∘L exExp.gammaOp μ)) • exExp.Ei) :=
  ⟨gmeas_rot exExp, wt_rot exExp, gamma_comm_R exExp, EGE_field exExp⟩

/-- Failing case for the scalar compression: for `N = 1` the identity `Q Γ Q = (1/2) tr (Q Γ) Q`
is false (here with `Q = Γ = 1` on the line), so the condition `2 ≤ N` cannot be dropped. -/
theorem EGE_needs_two_le_N :
    ¬ ((1 : ℝ →ₗ[ℝ] ℝ) * 1 * 1 = ((1 : ℝ) / 2 * LinearMap.trace ℝ ℝ (1 * 1)) • (1 : ℝ →ₗ[ℝ] ℝ)) :=
  U11V2.lemma3b_fails_N1

/-- The first coordinate vector of the lattice space. -/
def e0V : VS 16 := EuclideanSpace.single (0 : Fin 16) 1

/-- The coordinate projection onto the first coordinate of the lattice space. -/
def Q0 : ES 16 2 →L[ℝ] ES 16 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => toES 16 2 (EuclideanSpace.single (0 : Fin 16) ((ofES 16 2 x).1 0), 0)
      map_add' := fun x y => by
        rw [← toES_add]
        refine congrArg (toES 16 2) (Prod.ext ?_ (by simp))
        ext i
        simp [ofES, PiLp.single_apply]
        split_ifs <;> simp
      map_smul' := fun c x => by
        rw [← toES_smul]
        refine congrArg (toES 16 2) (Prod.ext ?_ (by simp))
        ext i
        simp [ofES, PiLp.single_apply] }

theorem Q0_apply (x : ES 16 2) :
    Q0 x = toES 16 2 (EuclideanSpace.single (0 : Fin 16) ((ofES 16 2 x).1 0), 0) := rfl

theorem rotK_e0V_zero : (rotK 16 hk16 e0V) 0 = 0 := by
  have : pairσ 16 hk16 0 = 1 := by simp [pairσ]
  rw [rotK, rotLin_apply, this]
  simp [e0V, PiLp.single_apply]

theorem Q0_Rex : Q0 (Rex (toES 16 2 (e0V, 0))) = 0 := by
  rw [Q0_apply, Rex_toES]
  have h := rotK_e0V_zero
  have : (ofES 16 2 (toES 16 2 (rotK 16 hk16 e0V, rotK 2 hk2 (0 : RN 2)))).1 0 = 0 := h
  rw [this]
  simp [toES]

theorem Q0_e0 : Q0 (toES 16 2 (e0V, 0)) = toES 16 2 (e0V, 0) := by
  rw [Q0_apply]
  rfl

theorem norm_e0 : ‖toES 16 2 (e0V, 0)‖ = 1 := by
  have h := Gc.norm_toES_sq (n := 16) (N := 2) (e0V, 0)
  have h1 : ‖e0V‖ = 1 := by simp [e0V]
  simp [h1] at h
  rcases h with h | h
  · exact h
  · have := norm_nonneg (toES 16 2 (e0V, 0))
    have h' : ‖toES 16 2 (e0V, 0)‖ = -1 := h
    linarith

/-- Failing case for the weight invariance: if the slot projection does not commute with the
rotation, the weight is not rotation invariant. -/
theorem wt_rot_needs_commutation :
    ¬ (∀ x, Q0 (Rex x) = Rex (Q0 x)) ∧
    ∃ y : Fin 1 → VS 16 × RN 2,
      wt Q0 1 (fun i => ofES 16 2 (Rex (toES 16 2 (y i)))) ≠ wt Q0 1 y := by
  have hn : ‖Rex (toES 16 2 (e0V, 0))‖ = 1 := by
    have h := Rex_inner (toES 16 2 (e0V, 0)) (toES 16 2 (e0V, 0))
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_e0] at h
    nlinarith [norm_nonneg (Rex (toES 16 2 (e0V, 0)))]
  refine ⟨fun h => ?_, fun _ => (e0V, 0), fun h => ?_⟩
  · have := h (toES 16 2 (e0V, 0))
    rw [Q0_Rex, Q0_e0] at this
    have h0 : ‖Rex (toES 16 2 (e0V, 0))‖ = 0 := by rw [← this]; simp
    rw [hn] at h0
    norm_num at h0
  · unfold wt at h
    simp only [Finset.univ_unique, Finset.sum_singleton, toES_ofES] at h
    rw [Mμ_apply, Mμ_apply, Q0_Rex, Q0_e0] at h
    have h1 := Real.exp_injective h
    simp only [smul_zero, add_zero] at h1
    rw [hn] at h1
    have h2 : (toES 16 2 (e0V, 0) + (Real.exp (-1) - 1) • toES 16 2 (e0V, 0)) =
        Real.exp (-1) • toES 16 2 (e0V, 0) := by
      rw [← one_smul ℝ (toES 16 2 (e0V, 0)), smul_smul, ← add_smul]; simp
    rw [h2, norm_smul, norm_e0, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h1
    have h3 : (1 : ℝ) = Real.exp (-1) ^ 2 := by nlinarith [Real.pi_pos]
    have h4 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    nlinarith [Real.exp_pos (-1)]

end U11M6
