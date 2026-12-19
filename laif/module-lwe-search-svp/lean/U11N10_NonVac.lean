import U11N10_Main
/-!
# Examples and failing cases for `U11N10_Main`

* the one-point instance (every clause `True`) satisfies all four clauses of `I_Prop22Fl`, and `rw_thm5a_abs` applies;
* without the link clause the conclusion is false (`Red := False`);
* the window of slot rates of the divergence bound is narrower than the rate box.
-/
open Real MlweC MlweE MlweH

namespace U11N10

/-- One-point index family. -/
abbrev Idx : ℕ → Par → Type := fun _ _ => Unit

/-- The one-point instance satisfies every clause of `I_Prop22Fl`. -/
lemma nonvac_iface (C1 Ce : ℝ) :
    I_Prop22Fl (ι := Idx) (fun _ _ _ => True) (fun _ _ _ _ => True) C1 Ce :=
  ⟨fun _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ => ⟨1, one_pos, trivial⟩,
    fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩

/-- Theorem 5(a) holds for the one-point instance, as given by `rw_thm5a_abs`. -/
lemma nonvac_thm5a : Thm5aStmt (fun _ _ _ => True) :=
  rw_thm5a_abs (ι := Idx) (Good := fun _ _ _ _ => True) (C1 := 1) (Ce := 1) one_pos one_pos
    monoRed_nonvac (nonvac_iface 1 1)

/-- The step clauses are the clauses of `nonvac_iface`, so `rw_thm5a` applies to the one-point instance. -/
lemma nonvac_step (C1 Ce : ℝ) : I_Step (ι := Idx) (fun _ _ _ _ => True) C1 Ce :=
  ⟨(nonvac_iface C1 Ce).1, (nonvac_iface C1 Ce).2.1, (nonvac_iface C1 Ce).2.2.1⟩

lemma nonvac_rw_thm5a : Thm5aStmt (RedRW (ι := Idx) (fun _ _ _ _ => True)) :=
  rw_thm5a one_pos one_pos (nonvac_step 1 1)

/-- Failing case: the first three clauses hold with `Red := False`, the link clause fails. -/
lemma link_needed :
    I_Step (ι := Idx) (fun _ _ _ _ => True) 1 1 ∧
      ¬ I_Prop22Fl (ι := Idx) (fun _ _ _ => False) (fun _ _ _ _ => True) 1 1 ∧
      ¬ Thm5aStmt (fun _ _ _ => False) := by
  refine ⟨nonvac_step 1 1, ?_, thm5a_not_trivial⟩
  intro h
  exact h.2.2.2 4 (exPar 2) 0 (exPar_basic (le_refl 2)) (fun _ => trivial)

/-- The corollary is not trivial either. -/
lemma cor6_needs_content : ¬ Cor6Stmt (fun _ _ _ => False) := cor6_not_trivial

/-- The slot rates `a_j ∈ [α, α √(1+ρ)]` of the divergence bound form a window narrower than the
box `[α'/√2, α']` of rates when `ρ < 1`: a rate box of width `√2` is not contained in it. -/
lemma box_not_in_window {α α' ρ : ℝ} (hα : 0 < α) (hα' : 0 < α') (hρ : ρ < 1) :
    ¬ (α ≤ α' / sqrt 2 ∧ α' ≤ α * sqrt (1 + ρ)) := by
  rintro ⟨h1, h2⟩
  have h2' : 0 < sqrt 2 := by positivity
  have h3 : α * sqrt 2 ≤ α' := by
    rwa [le_div_iff₀ h2'] at h1
  rcases le_or_gt 0 (1 + ρ) with h0 | hneg
  · have h4 : sqrt (1 + ρ) < sqrt 2 := Real.sqrt_lt_sqrt h0 (by linarith)
    nlinarith [mul_lt_mul_of_pos_left h4 hα]
  · have := Real.sqrt_eq_zero_of_nonpos hneg.le
    rw [this] at h2
    linarith

end U11N10
