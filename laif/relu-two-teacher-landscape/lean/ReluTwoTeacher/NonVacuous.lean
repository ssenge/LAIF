import ReluTwoTeacher.Main

namespace ReluTwoTeacher
open Real Set MeasureTheory intervalIntegral

noncomputable def orthogonalRows : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]

theorem orthogonal_critical : Critical orthogonalRows := by
  have hz (x y : ℝ) : residual orthogonalRows x y = 0 := by
    simp [residual,student,teacher,orthogonalRows,Fin.sum_univ_succ,relu]
  have hx (b : ℝ × ℝ) : force₁ orthogonalRows b = 0 := by simp [force₁,avg,hz]
  have hy (b : ℝ × ℝ) : force₂ orthogonalRows b = 0 := by simp [force₂,avg,hz]
  exact ⟨fun i _ => ⟨hx _,hy _⟩,fun _ u _ => by simp [hx,hy]⟩

private lemma critical_nonparallel_example :
    ∃ w : Fin 2 → ℝ × ℝ, Critical w ∧ HasNonparallel w := by
  refine ⟨orthogonalRows,orthogonal_critical,0,1,?_⟩
  norm_num [orthogonalRows]

theorem zero_student_not_critical : ¬ Critical (fun _ : Fin 2 => ((0 : ℝ),(0 : ℝ))) :=
  not_critical_zero

noncomputable def diagonalMass : ℝ := 3/4+1/π
noncomputable def collapsedRows (_ : Fin 2) : ℝ × ℝ := (diagonalMass/2,diagonalMass/2)

private lemma diagonal_arc {t : ℝ} (ht : t ∈ Icc (-(π/4)) (3*π/4)) :
    student collapsedRows (cos t) (sin t) = diagonalMass*(cos t+sin t) := by
  have he := cos_nonneg_of_mem_Icc (x := t-π/4)
    ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩
  rw [cos_sub,← show sin (π/4) = cos (π/4) by rw [sin_pi_div_four,cos_pi_div_four],
    ← add_mul] at he
  have hp := sin_pos_of_pos_of_lt_pi (x := π/4) (by positivity) (by linarith [pi_pos])
  have hs := nonneg_of_mul_nonneg_left he hp
  have hm : 0 < diagonalMass := by unfold diagonalMass; positivity
  have hn : 0 ≤ diagonalMass/2*cos t+diagonalMass/2*sin t := by
    rw [← mul_add]; positivity
  rw [student,Fin.sum_univ_two]
  simp only [collapsedRows,relu,max_eq_left hn]
  ring

private lemma first_arc :
    (∫ t in (-(π/4))..(3*π/4), relu (cos t)*cos t) = 3*π/8+1/4 := by
  have hi := (show Continuous (fun t => relu (cos t)*cos t) by unfold relu; fun_prop)
  have hl : (∫ t in (-(π/4))..(π/2), relu (cos t)*cos t) =
      ∫ t in (-(π/4))..(π/2), cos t^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith [pi_pos] : -(π/4) ≤ π/2)]
    intro t ht
    have hc := cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [ht.1,pi_pos],ht.2⟩
    simp only [relu,max_eq_left hc,sq]
  have hr : (∫ t in (π/2)..(3*π/4), relu (cos t)*cos t) =
      ∫ _ in (π/2)..(3*π/4), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith [pi_pos] : π/2 ≤ 3*π/4)]
    intro t ht
    have hc := cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2,pi_pos])
    simp only [relu,max_eq_right hc,zero_mul]
  rw [← integral_add_adjacent_intervals (hi.intervalIntegrable (μ := volume) (-(π/4)) (π/2))
    (hi.intervalIntegrable _ (3*π/4)),hl,hr,intervalIntegral.integral_zero,
    integral_cos_sq,cos_neg,sin_neg,cos_pi_div_two,sin_pi_div_two,
    cos_pi_div_four,sin_pi_div_four]
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private lemma second_arc :
    (∫ t in (-(π/4))..(3*π/4), relu (sin t)*cos t) = 1/4 := by
  have hi := (show Continuous (fun t => relu (sin t)*cos t) by unfold relu; fun_prop)
  have hl : (∫ t in (-(π/4))..0, relu (sin t)*cos t) =
      ∫ _ in (-(π/4))..0, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith [pi_pos] : -(π/4) ≤ 0)]
    intro t ht
    have hs := sin_nonpos_of_nonpos_of_neg_pi_le ht.2 (by linarith [ht.1,pi_pos])
    simp only [relu,max_eq_right hs,zero_mul]
  have hr : (∫ t in (0:ℝ)..(3*π/4), relu (sin t)*cos t) =
      ∫ t in (0:ℝ)..(3*π/4), sin t*cos t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by positivity : 0 ≤ 3*π/4)]
    intro t ht
    have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
    simp only [relu,max_eq_left hs]
  rw [← integral_add_adjacent_intervals (hi.intervalIntegrable (μ := volume) (-(π/4)) 0)
    (hi.intervalIntegrable _ (3*π/4)),hl,hr,intervalIntegral.integral_zero,
    integral_sin_mul_cos₁,show 3*π/4 = π-π/4 by ring,sin_pi_sub,sin_zero,sin_pi_div_four]
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private lemma diagonal_force : force₁ collapsedRows (cos (π/4),sin (π/4)) = 0 := by
  rw [force₁_angle,show π/4-π/2 = -(π/4) by ring,show π/4+π/2 = 3*π/4 by ring]
  have hi : (∫ t in (-(π/4))..(3*π/4), residual collapsedRows (cos t) (sin t)*cos t) =
      ∫ t in (-(π/4))..(3*π/4), (relu (cos t)*cos t+relu (sin t)*cos t) -
        diagonalMass*(cos t^2+sin t*cos t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith [pi_pos] : -(π/4) ≤ 3*π/4)]
    intro t ht
    simp only [residual,teacher,diagonal_arc ht]
    ring
  have int (f : ℝ → ℝ) (hf : Continuous f) := hf.intervalIntegrable (μ := volume) (-(π/4)) (3*π/4)
  have a := int (fun t => relu (cos t)*cos t) (by unfold relu; fun_prop)
  have b := int (fun t => relu (sin t)*cos t) (by unfold relu; fun_prop)
  have c := int (fun t => cos t^2) (by fun_prop)
  have d := int (fun t => sin t*cos t) (by fun_prop)
  rw [hi,intervalIntegral.integral_sub (a.add b) ((c.add d).const_mul diagonalMass),
    intervalIntegral.integral_add a b,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add c d,first_arc,second_arc,integral_cos_sq,integral_sin_mul_cos₁,
    show 3*π/4 = π-π/4 by ring,cos_pi_sub,sin_pi_sub,cos_neg,sin_neg]
  unfold diagonalMass
  field_simp
  <;> ring

theorem collapsed_critical : Critical collapsedRows := by
  have hm : 0 < diagonalMass := by unfold diagonalMass; positivity
  have nz (i : Fin 2) : collapsedRows i ≠ 0 := by
    intro he
    have e : diagonalMass/2 = 0 := congrArg Prod.fst he
    linarith
  refine ⟨?_,fun ⟨i,hi⟩ => (nz i hi).elim⟩
  intro i _
  have hp := cos_pos_of_mem_Ioo (x := π/4) ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have eq : sin (π/4) = cos (π/4) := by rw [sin_pi_div_four,cos_pi_div_four]
  have e : collapsedRows i = (diagonalMass/2/cos (π/4)) • (cos (π/4),sin (π/4)) := by
    rw [eq]
    change (diagonalMass/2,diagonalMass/2) =
      (diagonalMass/2/cos (π/4)*cos (π/4),diagonalMass/2/cos (π/4)*cos (π/4))
    rw [div_mul_cancel₀ _ hp.ne']
  have pos : 0 < diagonalMass/2/cos (π/4) := by positivity
  rw [e,force₁_smul _ _ pos,force₂_smul _ _ pos]
  refine ⟨diagonal_force,?_⟩
  have f := (exchange_forces collapsedRows (cos (π/4)) (sin (π/4))).1
  have g := diagonal_force
  rw [eq] at f g ⊢
  exact f.symm.trans g

theorem collapsed_parallel : ¬ HasNonparallel collapsedRows := by
  rintro ⟨i,j,h⟩
  exact h (sub_self _)

theorem collapsed_differs : student collapsedRows 1 (-1) ≠ teacher 1 (-1) := by
  norm_num [student,collapsedRows,teacher,relu,Fin.sum_univ_succ]

end ReluTwoTeacher
