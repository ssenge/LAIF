import Mathlib
import U11F_Main

/-!
Non-vacuity for the nearly orthogonal vector step: the concrete model `n = 16`, `N = 2`,
`ϖ = 1`, `h = 1`, `m' = 1`, `C = 10^5`, `ε' = 1 / (10^5 · 16³)`.
-/

set_option maxHeartbeats 1000000

namespace U11F

/-- `W v = v_0 · e_0`: rank one, with first column `e_0` and all other columns `0`. -/
noncomputable def Wone : Esp 16 2 →L[ℝ] Vsp 16 :=
  (EuclideanSpace.proj (0 : Fin (16 + 2))).smulRight (EuclideanSpace.single (0 : Fin 16) (1 : ℝ))

/-- The line spanned by the second standard basis vector of `V`. -/
noncomputable def Sone : Submodule ℝ (Vsp 16) :=
  Submodule.span ℝ {EuclideanSpace.single (1 : Fin 16) (1 : ℝ)}

/-- The line spanned by the first standard basis vector of `V`. -/
noncomputable def Szero : Submodule ℝ (Vsp 16) :=
  Submodule.span ℝ {EuclideanSpace.single (0 : Fin 16) (1 : ℝ)}

theorem col_Wone (k : Fin (16 + 2)) :
    col Wone k = if k = 0 then EuclideanSpace.single (0 : Fin 16) (1 : ℝ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [col, Wone]
  · simp [col, Wone, hk]

theorem frob_Wone_ge : 1 ≤ frob Wone := by
  have := col_le_frob Wone 0
  rw [col_Wone] at this
  simpa using this

theorem frob_zero : frob (0 : Esp 16 2 →L[ℝ] Vsp 16) = 0 := by
  have : colVec (0 : Esp 16 2 →L[ℝ] Vsp 16) = 0 := by
    ext k : 1; simp [colVec, col]
  unfold frob; rw [this, norm_zero]

theorem theta0_one : theta0 1 1 = 1 / 4 := by unfold theta0; norm_num

theorem Wone_inner_Sone (y : Esp 16 2) (w : Vsp 16) (hw : w ∈ Sone) :
    inner ℝ (Wone y) w = 0 := by
  unfold Sone at hw
  rw [Submodule.mem_span_singleton] at hw
  obtain ⟨c, rfl⟩ := hw
  simp [Wone, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right]

/-- All hypotheses of the main theorem hold together in the model, and the conclusion holds. -/
theorem nonvac_main :
    ∃ (W W' : Esp 16 2 →L[ℝ] Vsp 16) (S : Submodule ℝ (Vsp 16)) (Θ Θ' ε' : ℝ),
      MoMAcc (theta0 1 1) Θ Θ' W W' ∧ Bound5d S W 1 ε' 1 Θ ∧
      Dich (n := 16) (N := 2) False (theta0 1 1) Θ W ∧
      ε' ≤ 1 / (100000 * (16 : ℝ) ^ 3 * 1 * 1) ∧ 0 ≤ ε' ∧
      Real.exp 1 ≤ 3 * Real.sqrt (16 : ℕ) ∧
      (Θ < theta0 1 1 ∨
        (TestPasses (theta0 1 1) Θ' W' ∧
          ∀ k : Fin (16 + 2), (∀ j, ‖col W' j‖ ≤ ‖col W' k‖) →
            Θ' / (50 * Real.sqrt (16 + 2 : ℕ) * Real.sqrt (16 : ℕ)) ≤ ‖col W' k‖ ∧
              0 < ‖col W' k‖ ∧
              ∀ w ∈ S, |inner ℝ (col W' k) w| ≤ ‖col W' k‖ / (8 * (16 : ℕ)) * ‖w‖)) := by
  have hexp : Real.exp 1 ≤ 3 * Real.sqrt (16 : ℕ) := by
    have h4 : Real.sqrt (16 : ℕ) = 4 := by
      rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    have := Real.exp_one_lt_d9
    linarith
  have hmom : MoMAcc (theta0 1 1) (1 : ℝ) 1 Wone Wone := by
    refine ⟨?_, ?_⟩
    · simp [eps2, theta0_one]; norm_num
    · rw [sub_self]
      rw [frob_zero]; unfold eps2; rw [theta0_one]; norm_num
  have hb : Bound5d Sone Wone 1 (1 / (100000 * (16 : ℝ) ^ 3 * 1 * 1)) 1 (1 : ℝ) := by
    intro y w hw
    rw [Wone_inner_Sone y w hw]
    simp only [abs_zero]
    positivity
  have hd : Dich (n := 16) (N := 2) False (theta0 1 1) (1 : ℝ) Wone := by
    right; right
    have := frob_Wone_ge
    have h4 : Real.sqrt (16 : ℕ) = 4 := by
      rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; linarith
  refine ⟨Wone, Wone, Sone, 1, 1, 1 / (100000 * (16 : ℝ) ^ 3 * 1 * 1), hmom, hb, hd,
    le_rfl, by positivity, hexp, ?_⟩
  exact nearly_orthogonal_step7 (n := 16) (N := 2) (by norm_num) (by norm_num)
    (ϖ := 1) (h := 1) (m' := 1) (C := 100000) one_pos le_rfl one_pos (by positivity)
    le_rfl (by simpa using le_rfl) hexp Sone Wone Wone False hmom hb hd (fun h => h)

/-- Dropping `MoMAcc` in part A (`Θ = 0`, `Θ' = 1`, `W = 0`, `W' = Wone`): the test passes for `W'`,
`W` satisfies the bound of step 5(d), but the largest column of `W'` is not nearly orthogonal
to `S`. -/
theorem fail_without_mom_A :
    ¬ MoMAcc (theta0 1 1) (0 : ℝ) 1 (0 : Esp 16 2 →L[ℝ] Vsp 16) Wone ∧
    Bound5d Szero (0 : Esp 16 2 →L[ℝ] Vsp 16) 1 (1 / (100000 * (16 : ℝ) ^ 3 * 1 * 1)) 1 (0 : ℝ) ∧
    TestPasses (theta0 1 1) 1 Wone ∧
    (∀ j, ‖col Wone j‖ ≤ ‖col Wone 0‖) ∧
    ∃ w ∈ Szero, ¬ |inner ℝ (col Wone 0) w| ≤ ‖col Wone 0‖ / (8 * (16 : ℕ)) * ‖w‖ := by
  have hc0 : col Wone 0 = EuclideanSpace.single (0 : Fin 16) (1 : ℝ) := by
    rw [col_Wone]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, -⟩
    unfold eps2 at h1
    rw [theta0_one] at h1
    norm_num at h1
  · intro y w hw
    simp
  · refine ⟨by rw [theta0_one]; norm_num, ?_⟩
    have h4 : Real.sqrt (16 : ℕ) = 4 := by
      rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; have := frob_Wone_ge; linarith
  · intro j
    rw [hc0, col_Wone]
    split_ifs <;> simp
  · refine ⟨EuclideanSpace.single (0 : Fin 16) (1 : ℝ), Submodule.subset_span rfl, ?_⟩
    rw [hc0]
    simp
    norm_num

/-- Dropping `MoMAcc` in part B (`W' = 0`, `Θ' = 0`): the dichotomy and `Θ ≥ θ₀` hold, `¬ dec`,
but neither `Θ < θ₀` nor the test passes. -/
theorem fail_without_mom_B :
    ¬ MoMAcc (theta0 1 1) (1 : ℝ) 0 Wone (0 : Esp 16 2 →L[ℝ] Vsp 16) ∧
    Dich (n := 16) (N := 2) False (theta0 1 1) 1 Wone ∧
    ¬ (1 : ℝ) < theta0 1 1 ∧
    ¬ TestPasses (theta0 1 1) 0 (0 : Esp 16 2 →L[ℝ] Vsp 16) := by
  have h4 : Real.sqrt (16 : ℕ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, -⟩
    unfold eps2 at h1
    rw [theta0_one] at h1
    norm_num at h1
  · right; right
    have := frob_Wone_ge
    rw [h4]; linarith
  · rw [theta0_one]; norm_num
  · rintro ⟨h1, -⟩
    rw [theta0_one] at h1
    norm_num at h1

end U11F
