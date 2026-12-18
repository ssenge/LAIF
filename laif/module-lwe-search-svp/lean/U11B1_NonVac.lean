import Mathlib
import U11B1_Main

/-!
Non-vacuity and sharpness for step 2 of the nearly orthogonal vector procedure:
concrete satisfying instances and failing cases in dimension `n = 16` with
`ϖ = 1`, `h = 1`, `m' = 1`, `C = 10^5`, `ε' = 1 / (10^5 * 16^3)`.
-/

set_option maxHeartbeats 1000000

open Real MeasureTheory Set

namespace U11B1

/-- Rank-one orthogonal projection `P0 v = v_0 * e_0` on `V = R^16`. -/
noncomputable def P0 : Vsp 16 →L[ℝ] Vsp 16 :=
  (EuclideanSpace.proj (0 : Fin 16)).smulRight (EuclideanSpace.single (0 : Fin 16) (1 : ℝ))

/-- The line spanned by the second standard basis vector `e_1` of `V = R^16`. -/
noncomputable def Sone : Submodule ℝ (Vsp 16) :=
  Submodule.span ℝ {EuclideanSpace.single (1 : Fin 16) (1 : ℝ)}

/-- The line spanned by the first standard basis vector `e_0` of `V = R^16`. -/
noncomputable def Szero : Submodule ℝ (Vsp 16) :=
  Submodule.span ℝ {EuclideanSpace.single (0 : Fin 16) (1 : ℝ)}

/-- The concrete parameter `ε' = 1 / (10^5 * 16^3)`. -/
noncomputable def epsEx : ℝ := 1 / (100000 * (16 : ℝ) ^ 3 * 1 * 1)

theorem epsEx_nonneg : 0 ≤ epsEx := by unfold epsEx; positivity

theorem epsEx_le_half : epsEx ≤ 1 / 2 := by unfold epsEx; norm_num

theorem col_P0 (k : Fin 16) :
    col P0 k = if k = 0 then EuclideanSpace.single (0 : Fin 16) (1 : ℝ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [col, P0]
  · simp [col, P0, hk]

theorem diag_P0 (k : Fin 16) :
    diag P0 k = if k = 0 then 1 else 0 := by
  unfold diag
  rw [col_P0]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

theorem trV_P0 : trV P0 = 1 := by
  rw [trV_eq_sum_diag]
  simp [diag_P0]

theorem trV_zero : trV (0 : Vsp 16 →L[ℝ] Vsp 16) = 0 := by
  unfold trV; simp

theorem frob_zero : frob (0 : Vsp 16 →L[ℝ] Vsp 16) = 0 := by
  have : colVec (0 : Vsp 16 →L[ℝ] Vsp 16) = 0 := by
    ext k : 1; simp [colVec, col]
  unfold frob; rw [this, norm_zero]

theorem frob_P0_ge : 1 ≤ frob P0 := by
  have h := col_le_frob P0 0
  rw [col_P0] at h
  simpa using h

theorem P0_sa : IsSelfAdjoint P0 := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp [P0, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right]
  ring

theorem P0_apply_Sone (w : Vsp 16) (hw : w ∈ Sone) : P0 w = 0 := by
  unfold Sone at hw
  rw [Submodule.mem_span_singleton] at hw
  obtain ⟨c, rfl⟩ := hw
  simp [P0]

theorem P0_inner_Sone (y w : Vsp 16) (hw : w ∈ Sone) : inner ℝ (P0 y) w = 0 := by
  have h : inner ℝ (P0 y) w = inner ℝ y (P0 w) := P0_sa.isSymmetric y w
  rw [h, P0_apply_Sone w hw, inner_zero_right]

/-- Non-vacuity for `nearly_orthogonal_step2` and `col_of_abs_trV_ge`: all hypotheses hold
simultaneously for `G = G' = P0`, `S = span {e_1}`, and the conclusion holds. -/
theorem nonvac_nearly_orthogonal_step2 :
    ∃ (G G' : Vsp 16 →L[ℝ] Vsp 16) (S : Submodule ℝ (Vsp 16)),
      (1 : ℝ) / 4 - 3 * 1 * epsEx ≤ |trV G| ∧
      MoMAccStep2 1 G G' ∧
      BoundStep2 S G 1 epsEx ∧
      ∃ k : Fin 16, (∀ j, |diag G' j| ≤ |diag G' k|) ∧
        0.24 * 1 / (16 : ℕ) ≤ ‖col G' k‖ ∧ 0 < ‖col G' k‖ ∧
        ∀ w ∈ S, |inner ℝ (col G' k) w| ≤ ‖col G' k‖ / (8 * (16 : ℕ)) * ‖w‖ := by
  have htr : (1 : ℝ) / 4 - 3 * 1 * epsEx ≤ |trV P0| := by
    rw [trV_P0]; unfold epsEx; norm_num
  have hG' : MoMAccStep2 1 P0 P0 := by
    unfold MoMAccStep2 epsStep2
    rw [sub_self, frob_zero]
    norm_num
  have hb : BoundStep2 Sone P0 1 epsEx := by
    intro w hw y
    rw [P0_inner_Sone y w hw, abs_zero]
    have := epsEx_nonneg
    positivity
  refine ⟨P0, P0, Sone, htr, hG', hb, ?_⟩
  exact nearly_orthogonal_step2 (n := 16) (by norm_num) (ϖ := 1) (h := 1) (m' := 1)
    (ε' := epsEx) (C := 100000) one_pos le_rfl one_pos epsEx_nonneg le_rfl
    (by unfold epsEx; norm_num) Sone P0 P0 htr hG' hb

/-- Failing case for `nearly_orthogonal_step2` when `MoMAccStep2` is dropped (`G = P0`, `G' = 0`):
`|tr G| ≥ ϖ / 4 - 3 m' ε'` and `BoundStep2` hold, but `MoMAccStep2` fails and no column of `G'`
meets the norm lower bound `0.24 ϖ / n`. -/
theorem fail_step2_without_mom :
    (1 : ℝ) / 4 - 3 * 1 * epsEx ≤ |trV P0| ∧
    BoundStep2 Sone P0 1 epsEx ∧
    ¬ MoMAccStep2 1 P0 (0 : Vsp 16 →L[ℝ] Vsp 16) ∧
    ∀ k : Fin 16, ¬ (0.24 * (1 : ℝ) / (16 : ℕ) ≤ ‖col (0 : Vsp 16 →L[ℝ] Vsp 16) k‖) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [trV_P0]; unfold epsEx; norm_num
  · intro w hw y
    rw [P0_inner_Sone y w hw, abs_zero]
    have := epsEx_nonneg
    positivity
  · intro h
    unfold MoMAccStep2 epsStep2 at h
    have h1 : frob ((0 : Vsp 16 →L[ℝ] Vsp 16) - P0) = frob P0 := by
      have : colVec ((0 : Vsp 16 →L[ℝ] Vsp 16) - P0) = -colVec P0 := by
        ext k : 1; simp [colVec, col]
      unfold frob; rw [this, norm_neg]
    rw [h1] at h
    have hge := frob_P0_ge
    norm_num at h
    linarith
  · intro k
    have hc : col (0 : Vsp 16 →L[ℝ] Vsp 16) k = 0 := by simp [col]
    rw [hc, norm_zero]
    norm_num

/-- Non-vacuity for `col_of_abs_trV_ge` when `BoundStep2` is dropped (`G = G' = P0`,
`S = span {e_0}`): `|tr G'| ≥ 0.24 ϖ` and `MoMAccStep2` hold, but `BoundStep2` fails and the
maximal-diagonal column `k = 0` is not nearly orthogonal to `S`. -/
theorem fail_col_without_bound :
    0.24 * (1 : ℝ) ≤ |trV P0| ∧
    MoMAccStep2 1 P0 P0 ∧
    (∀ j : Fin 16, |diag P0 j| ≤ |diag P0 0|) ∧
    ¬ BoundStep2 Szero P0 1 epsEx ∧
    ∃ w ∈ Szero, ¬ (|inner ℝ (col P0 0) w| ≤ ‖col P0 0‖ / (8 * (16 : ℕ)) * ‖w‖) := by
  have hc0 : col P0 0 = EuclideanSpace.single (0 : Fin 16) (1 : ℝ) := by
    rw [col_P0]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [trV_P0]; norm_num
  · unfold MoMAccStep2 epsStep2; rw [sub_self, frob_zero]; norm_num
  · intro j
    by_cases hj : j = 0
    · subst hj; exact le_rfl
    · rw [diag_P0 j, diag_P0 0, ite_eq_right hj, ite_eq_left (rfl : (0 : Fin 16) = 0)]
      norm_num
  · intro hb
    have h := hb (EuclideanSpace.single (0 : Fin 16) (1 : ℝ)) (Submodule.subset_span rfl)
      (EuclideanSpace.single (0 : Fin 16) (1 : ℝ))
    have hP : P0 (EuclideanSpace.single (0 : Fin 16) (1 : ℝ)) =
        EuclideanSpace.single (0 : Fin 16) (1 : ℝ) := by simpa [col] using hc0
    rw [hP] at h
    simp at h
    unfold epsEx at h
    norm_num at h
  · refine ⟨EuclideanSpace.single (0 : Fin 16) (1 : ℝ), Submodule.subset_span rfl, ?_⟩
    rw [hc0]
    simp
    norm_num

/-- Non-vacuity for `nearly_orthogonal_step2_choose`: endpoint 0 has `G0 = G0' = P0`, endpoint `h`
has `Gh = Gh' = 0`, all hypotheses hold, and the chosen column satisfies the conclusion. -/
theorem nonvac_step2_choose :
    ((1 : ℝ) / 4 - 3 * 1 * epsEx ≤ |trV P0| ∨
      (1 : ℝ) / 4 - 3 * 1 * epsEx ≤ |trV (0 : Vsp 16 →L[ℝ] Vsp 16)|) ∧
    MoMAccStep2 1 P0 P0 ∧
    MoMAccStep2 1 (0 : Vsp 16 →L[ℝ] Vsp 16) (0 : Vsp 16 →L[ℝ] Vsp 16) ∧
    BoundStep2 Sone P0 1 epsEx ∧
    BoundStep2 Sone (0 : Vsp 16 →L[ℝ] Vsp 16) 1 epsEx ∧
    let Gsel' := if |trV (0 : Vsp 16 →L[ℝ] Vsp 16)| ≤ |trV P0| then P0 else 0
    ∀ k : Fin 16, (∀ j, |diag Gsel' j| ≤ |diag Gsel' k|) →
      0.24 * 1 / (16 : ℕ) ≤ ‖col Gsel' k‖ ∧ 0 < ‖col Gsel' k‖ ∧
      ∀ w ∈ Sone, |inner ℝ (col Gsel' k) w| ≤ ‖col Gsel' k‖ / (8 * (16 : ℕ)) * ‖w‖ := by
  have htr : (1 : ℝ) / 4 - 3 * 1 * epsEx ≤ |trV P0| ∨
      (1 : ℝ) / 4 - 3 * 1 * epsEx ≤ |trV (0 : Vsp 16 →L[ℝ] Vsp 16)| := by
    left; rw [trV_P0]; unfold epsEx; norm_num
  have hG0' : MoMAccStep2 1 P0 P0 := by
    unfold MoMAccStep2 epsStep2; rw [sub_self, frob_zero]; norm_num
  have hGh' : MoMAccStep2 1 (0 : Vsp 16 →L[ℝ] Vsp 16) 0 := by
    unfold MoMAccStep2 epsStep2; rw [sub_self, frob_zero]; norm_num
  have hb0 : BoundStep2 Sone P0 1 epsEx := by
    intro w hw y; rw [P0_inner_Sone y w hw, abs_zero]; have := epsEx_nonneg; positivity
  have hbh : BoundStep2 Sone (0 : Vsp 16 →L[ℝ] Vsp 16) 1 epsEx := by
    intro w _ y; simp; have := epsEx_nonneg; positivity
  refine ⟨htr, hG0', hGh', hb0, hbh, ?_⟩
  exact nearly_orthogonal_step2_choose (n := 16) (by norm_num) (ϖ := 1) (h := 1) (m' := 1)
    (ε' := epsEx) (C := 100000) one_pos le_rfl one_pos epsEx_nonneg le_rfl
    (by unfold epsEx; norm_num) Sone P0 P0 0 0 htr hG0' hGh' hb0 hbh

/-- Failing case for `nearly_orthogonal_step2_choose` when the trace disjunction is dropped
(`G0 = G0' = Gh = Gh' = 0`): accuracy and orthogonality bounds hold at both endpoints, yet the
selected matrix is zero and every column fails the norm lower bound. -/
theorem fail_step2_choose_without_trace :
    ¬ ((1 : ℝ) / 4 - 3 * 1 * epsEx ≤ |trV (0 : Vsp 16 →L[ℝ] Vsp 16)| ∨
        (1 : ℝ) / 4 - 3 * 1 * epsEx ≤ |trV (0 : Vsp 16 →L[ℝ] Vsp 16)|) ∧
    MoMAccStep2 1 (0 : Vsp 16 →L[ℝ] Vsp 16) 0 ∧
    BoundStep2 Sone (0 : Vsp 16 →L[ℝ] Vsp 16) 1 epsEx ∧
    ∀ k : Fin 16, ¬ (0.24 * (1 : ℝ) / (16 : ℕ) ≤ ‖col (0 : Vsp 16 →L[ℝ] Vsp 16) k‖) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [trV_zero, abs_zero]; unfold epsEx; norm_num
  · unfold MoMAccStep2 epsStep2; rw [sub_self, frob_zero]; norm_num
  · intro w _ y; simp; have := epsEx_nonneg; positivity
  · intro k
    have hc : col (0 : Vsp 16 →L[ℝ] Vsp 16) k = 0 := by simp [col]
    rw [hc, norm_zero]; norm_num

/-- Non-vacuity for `step2_trace_and_bound_of_path` and `nearorth_step2_full`:
on `E = V = R^16`, `J0 = Jh = K = id`, `h0 = 1`, `hh_end = 0`, `Γ0(λ) = P0`, `Γh(λ) = 0`,
`lnF0_path(λ) = λ`, `lnF0_0 = 1`, `lnFh_path(λ) = 0`, `lnF0_h = 0`, all hypotheses hold
simultaneously and the conclusion holds. -/
theorem nonvac_nearorth_step2_full :
    let idV := ContinuousLinearMap.id ℝ (Vsp 16)
    let G0 := ∫ lam in (0 : ℝ)..(1 : ℝ), ContinuousLinearMap.adjoint idV ∘L (fun _ : ℝ => P0) lam ∘L idV
    let Gh := ∫ lam in (0 : ℝ)..(0 : ℝ), ContinuousLinearMap.adjoint idV ∘L (fun _ : ℝ => (0 : Vsp 16 →L[ℝ] Vsp 16)) lam ∘L idV
    trV G0 = 1 - 0 ∧
    (1 : ℝ) / 4 - 3 * 1 * epsEx ≤ |trV G0| ∧
    BoundStep2 Sone G0 1 epsEx ∧
    let Gsel' := if |trV Gh| ≤ |trV G0| then G0 else Gh
    ∀ k : Fin 16, (∀ j, |diag Gsel' j| ≤ |diag Gsel' k|) →
      0.24 * 1 / (16 : ℕ) ≤ ‖col Gsel' k‖ ∧ 0 < ‖col Gsel' k‖ ∧
      ∀ w ∈ Sone, |inner ℝ (col Gsel' k) w| ≤ ‖col Gsel' k‖ / (8 * (16 : ℕ)) * ‖w‖ := by
  intro idV G0 Gh
  have hK : ∀ y : Vsp 16, ‖idV y‖ ≤ ‖y‖ := fun _ => le_rfl
  have hΓ0_sa : ∀ lam ∈ Icc (0 : ℝ) 1, IsSelfAdjoint P0 := fun _ _ => P0_sa
  have hΓh_sa : ∀ lam ∈ Icc (0 : ℝ) 0, IsSelfAdjoint (0 : Vsp 16 →L[ℝ] Vsp 16) := by
    intro _ _
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp
  have htr0_pt : ∀ lam : ℝ, trV (ContinuousLinearMap.adjoint idV ∘L P0 ∘L idV) = 1 := by
    intro _
    have hid : ContinuousLinearMap.adjoint idV ∘L P0 ∘L idV = P0 := by
      ext x; simp [idV, ContinuousLinearMap.adjoint_id]
    rw [hid, trV_P0]
  have htrh_pt : ∀ lam : ℝ,
      trV (ContinuousLinearMap.adjoint idV ∘L (0 : Vsp 16 →L[ℝ] Vsp 16) ∘L idV) = 0 := by
    intro _
    have hz : ContinuousLinearMap.adjoint idV ∘L (0 : Vsp 16 →L[ℝ] Vsp 16) ∘L idV = 0 := by
      ext x; simp
    rw [hz, trV_zero]
  have hderiv0 : ∀ lam ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => x)
      (trV (ContinuousLinearMap.adjoint idV ∘L P0 ∘L idV)) (Icc 0 1) lam := by
    intro lam _
    rw [htr0_pt lam]
    exact (hasDerivAt_id lam).hasDerivWithinAt
  have hderivh : ∀ lam ∈ Icc (0 : ℝ) 0, HasDerivWithinAt (fun _ : ℝ => (0 : ℝ))
      (trV (ContinuousLinearMap.adjoint idV ∘L (0 : Vsp 16 →L[ℝ] Vsp 16) ∘L idV)) (Icc 0 0) lam := by
    intro lam _
    rw [htrh_pt lam]
    exact (hasDerivAt_const lam (0 : ℝ)).hasDerivWithinAt
  have h5c0 : (1 : ℝ) / 4 ≤ |(0 : ℝ) - 1| := by norm_num
  have h209c0 : |(1 : ℝ) - 1| ≤ 3 * 1 * epsEx := by
    simp only [sub_self, abs_zero]; have := epsEx_nonneg; positivity
  have h209ch : |(0 : ℝ) - 0| ≤ 3 * 1 * epsEx := by
    simp only [sub_self, abs_zero]; have := epsEx_nonneg; positivity
  have h209b0 : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ w ∈ Sone,
      ‖P0 (idV w)‖ ≤ 21 * 1 * (epsEx ^ Real.exp (2 * lam)) * Real.sqrt 2 * ‖w‖ := by
    intro lam _ w hw
    simp only [idV, ContinuousLinearMap.id_apply, P0_apply_Sone w hw, norm_zero]
    have hpow := Real.rpow_nonneg epsEx_nonneg (Real.exp (2 * lam))
    positivity
  have h209bh : ∀ lam ∈ Icc (0 : ℝ) 0, ∀ w ∈ Sone,
      ‖(0 : Vsp 16 →L[ℝ] Vsp 16) (idV w)‖ ≤
        21 * 1 * (epsEx ^ Real.exp (2 * lam)) * Real.sqrt 2 * ‖w‖ := by
    intro lam _ w _
    simp only [ContinuousLinearMap.zero_apply, norm_zero]
    have hpow := Real.rpow_nonneg epsEx_nonneg (Real.exp (2 * lam))
    positivity
  have hpath := step2_trace_and_bound_of_path (n := 16) (E := Vsp 16) (hμ := 1) (ϖ := 1)
    (m' := 1) (ε' := epsEx) zero_le_one zero_le_one epsEx_nonneg epsEx_le_half
    Sone idV idV hK (fun _ => P0) continuousOn_const hΓ0_sa
    (fun x => x) 1 hderiv0 h5c0 h209c0 h209b0
  have hG0' : MoMAccStep2 1 G0 G0 := by
    unfold MoMAccStep2 epsStep2; rw [sub_self, frob_zero]; norm_num
  have hGh' : MoMAccStep2 1 Gh Gh := by
    unfold MoMAccStep2 epsStep2; rw [sub_self, frob_zero]; norm_num
  have hfull := nearorth_step2_full (n := 16) (E := Vsp 16) (by norm_num)
    (ϖ := 1) (h := 1) (m' := 1) (ε' := epsEx) (C := 100000) (h0 := 1) (hh_end := 0)
    one_pos le_rfl one_pos epsEx_nonneg epsEx_le_half le_rfl (by unfold epsEx; norm_num)
    zero_le_one le_rfl
    Sone idV idV idV hK (fun _ => P0) (fun _ => 0) continuousOn_const continuousOn_const
    hΓ0_sa hΓh_sa (fun x => x) (fun _ => 0) 1 0 hderiv0 hderivh (Or.inl h5c0)
    h209c0 h209ch h209b0 h209bh G0 Gh hG0' hGh'
  exact ⟨hpath.1, hpath.2.1, hpath.2.2, hfull⟩

/-- Failing case for `nearorth_step2_full` when the step 5(c) endpoint gap hypothesis is dropped:
taking zero paths `Γ0 = Γh = 0`, `lnF0_path = lnFh_path = 0`, `lnF0_0 = lnF0_h = 0`, all other
hypotheses hold, while `Gsel' = 0` fails the norm lower bound for every column. -/
theorem fail_nearorth_step2_full_without_5c :
    ¬ ((1 : ℝ) / 4 ≤ |(0 : ℝ) - 0| ∨ (1 : ℝ) / 4 ≤ |(0 : ℝ) - 0|) ∧
    |(0 : ℝ) - 0| ≤ 3 * 1 * epsEx ∧
    ∀ k : Fin 16, ¬ (0.24 * (1 : ℝ) / (16 : ℕ) ≤ ‖col (0 : Vsp 16 →L[ℝ] Vsp 16) k‖) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · simp only [sub_self, abs_zero]; have := epsEx_nonneg; positivity
  · intro k
    have hc : col (0 : Vsp 16 →L[ℝ] Vsp 16) k = 0 := by simp [col]
    rw [hc, norm_zero]; norm_num

/-- Rank-one non-symmetric operator `Tbad y = y_1 * (e_1 + 1000 e_0)` showing that replacing
`|⟨G y, w⟩|` by `|⟨G^T y, w⟩|` in `BoundStep2` makes the conclusion of `nearly_orthogonal_step2`
false even when `G' = G` and `tr G = 1`. -/
noncomputable def Tbad : Vsp 16 →L[ℝ] Vsp 16 :=
  (EuclideanSpace.proj (1 : Fin 16)).smulRight
    (EuclideanSpace.single (1 : Fin 16) (1 : ℝ) +
      (1000 : ℝ) • EuclideanSpace.single (0 : Fin 16) (1 : ℝ))

theorem col_Tbad (k : Fin 16) :
    col Tbad k = if k = 1 then
      EuclideanSpace.single (1 : Fin 16) (1 : ℝ) +
        (1000 : ℝ) • EuclideanSpace.single (0 : Fin 16) (1 : ℝ)
    else 0 := by
  by_cases hk : k = 1
  · subst hk; simp [col, Tbad]
  · simp [col, Tbad, hk]

theorem trV_Tbad : trV Tbad = 1 := by
  rw [trV_eq_sum_diag]
  have hd : ∀ k : Fin 16, diag Tbad k = if k = 1 then 1 else 0 := by
    intro k
    unfold diag
    rw [col_Tbad]
    by_cases hk : k = 1
    · subst hk
      simp [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left]
    · simp [hk]
  simp [hd]

/-- Counterexample for the transposed bound: `Tbad` satisfies `|tr Tbad| ≥ ϖ / 4 - 3 m' ε'`,
`MoMAccStep2 1 Tbad Tbad`, and `∀ w ∈ Szero, ∀ y, |⟨Tbad^T y, w⟩| ≤ 30 m' ε' ‖y‖ ‖w‖`,
yet NO column `k : Fin 16` satisfies both `0.24 / 16 ≤ ‖col Tbad k‖` and
`∀ w ∈ Szero, |⟨col Tbad k, w⟩| ≤ ‖col Tbad k‖ / (8 * 16) * ‖w‖`. -/
theorem fail_with_transpose_bound :
    (1 : ℝ) / 4 - 3 * 1 * epsEx ≤ |trV Tbad| ∧
    MoMAccStep2 1 Tbad Tbad ∧
    (∀ w ∈ Szero, ∀ y : Vsp 16,
      |inner ℝ (ContinuousLinearMap.adjoint Tbad y) w| ≤ 30 * 1 * epsEx * ‖y‖ * ‖w‖) ∧
    ¬ ∃ k : Fin 16, 0.24 * (1 : ℝ) / (16 : ℕ) ≤ ‖col Tbad k‖ ∧
      ∀ w ∈ Szero, |inner ℝ (col Tbad k) w| ≤ ‖col Tbad k‖ / (8 * (16 : ℕ)) * ‖w‖ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [trV_Tbad]; unfold epsEx; norm_num
  · unfold MoMAccStep2 epsStep2; rw [sub_self, frob_zero]; norm_num
  · intro w hw y
    rw [ContinuousLinearMap.adjoint_inner_left]
    unfold Szero at hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    have hTw : Tbad (c • EuclideanSpace.single (0 : Fin 16) (1 : ℝ)) = 0 := by
      simp [Tbad]
    rw [hTw, inner_zero_right, abs_zero]
    have := epsEx_nonneg
    positivity
  · rintro ⟨k, hnorm, horth⟩
    by_cases hk : k = 1
    · subst hk
      have h1 := horth (EuclideanSpace.single (0 : Fin 16) (1 : ℝ)) (Submodule.subset_span rfl)
      have hc1 : col Tbad 1 = EuclideanSpace.single (1 : Fin 16) (1 : ℝ) +
          (1000 : ℝ) • EuclideanSpace.single (0 : Fin 16) (1 : ℝ) := by
        rw [col_Tbad]; simp
      have hinner : inner ℝ (col Tbad 1) (EuclideanSpace.single (0 : Fin 16) (1 : ℝ)) = 1000 := by
        simp [hc1, inner_add_left, EuclideanSpace.inner_single_right]
      have hnsq : ‖col Tbad 1‖ ≤ 1001 := by
        rw [hc1]
        have htri := norm_add_le (EuclideanSpace.single (1 : Fin 16) (1 : ℝ))
          ((1000 : ℝ) • EuclideanSpace.single (0 : Fin 16) (1 : ℝ))
        have hn1 : ‖(EuclideanSpace.single (1 : Fin 16) (1 : ℝ) : Vsp 16)‖ = 1 := by simp
        have hn0 : ‖((1000 : ℝ) • EuclideanSpace.single (0 : Fin 16) (1 : ℝ) : Vsp 16)‖ = 1000 := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; simp
        linarith
      have he0 : ‖(EuclideanSpace.single (0 : Fin 16) (1 : ℝ) : Vsp 16)‖ = 1 := by simp
      rw [hinner, he0, mul_one] at h1
      norm_num at h1
      linarith
    · rw [col_Tbad, ite_eq_right hk, norm_zero] at hnorm
      norm_num at hnorm

end U11B1
