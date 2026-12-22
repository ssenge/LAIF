import DictMatch.Main

/-!
# Non-vacuity of Theorem 1

On a concrete instance (alphabet `Bool`, text `x = true`, dictionary `{true}`, `m = n = 1`) the hypotheses of
`theorem1` hold together: the answer law that always returns a good answer with probability one, at cost zero,
meets every specification with error zero. The conclusion then holds with failure probability zero, and the
conclusion fails for the program that always answers "no occurrence" (`wrong_program_fails`).
-/

namespace DictMatch

open QueryModel QueryModel.Prog Classical
open scoped ENNReal

/-- Every query has a good answer. -/
theorem exists_good (x : ℕ → Bool) (q : Q0 Bool) : ∃ r, good0 x q r := by
  cases q with
  | ident Z s L => exact ⟨wnd x s L, fun _ => rfl⟩
  | verify s M => exact ⟨decide (wnd x s M.length = M), decide_eq_true_iff⟩
  | lastBreak q lo hi =>
    by_cases h : ((Finset.Ico lo hi).filter fun j => x j ≠ x (j + q)).Nonempty
    · refine ⟨some (((Finset.Ico lo hi).filter fun j => x j ≠ x (j + q)).max' h), ?_⟩
      have hm := Finset.max'_mem _ h
      simp only [Finset.mem_filter, Finset.mem_Ico] at hm
      refine ⟨hm.1.1, hm.1.2, hm.2, fun j' hj' hj'' => ?_⟩
      by_contra hne
      have := Finset.le_max' ((Finset.Ico lo hi).filter fun j => x j ≠ x (j + q)) j'
        (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, hj''⟩, hne⟩)
      omega
    · refine ⟨none, fun j h1 h2 => ?_⟩
      by_contra hne
      exact h ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, hne⟩⟩
  | firstBreak q lo hi =>
    by_cases h : ((Finset.Ico lo hi).filter fun j => x j ≠ x (j - q)).Nonempty
    · refine ⟨some (((Finset.Ico lo hi).filter fun j => x j ≠ x (j - q)).min' h), ?_⟩
      have hm := Finset.min'_mem _ h
      simp only [Finset.mem_filter, Finset.mem_Ico] at hm
      refine ⟨hm.1.1, hm.1.2, hm.2, fun j' hj' hj'' => ?_⟩
      by_contra hne
      have := Finset.min'_le ((Finset.Ico lo hi).filter fun j => x j ≠ x (j - q)) j'
        (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hj', by omega⟩, hne⟩)
      omega
    · refine ⟨none, fun j h1 h2 => ?_⟩
      by_contra hne
      exact h ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, hne⟩⟩
  | walk rev start U W P => exact ⟨runIdeal (idealAns (uOf x rev start) U) P, fun _ => rfl⟩

theorem exists_goodSearch (x : ℕ → Bool) (m n : ℕ) (D : Finset (Fin m → Bool)) (K : ℕ) :
    ∃ r, GoodSearch x m n D K r := by
  by_cases h : ∃ j < K, BlockHas x m n D (j * blockW m)
  · obtain ⟨j, hj, hh⟩ := h
    exact ⟨some j, hj, hh⟩
  · exact ⟨none, fun j hj hh => h ⟨j, hj, hh⟩⟩

/-- The ideal answer law: a good answer with probability one. -/
noncomputable def idealLaw (x : ℕ → Bool) (m n : ℕ) (D : Finset (Fin m → Bool)) :
    (q : Q1 Bool) → PMF (R1 Bool q)
  | .base q => PMF.pure (Classical.choose (exists_good x q))
  | .search K B test => PMF.pure (Classical.choose (exists_goodSearch x m n D K))

/-- The instance: the dictionary `{true}` of patterns of length `1`. -/
def instD : Finset (Fin 1 → Bool) := {fun _ => true}

theorem idealLaw_specs (x : ℕ → Bool) (m n : ℕ) (D : Finset (Fin m → Bool)) (ε0 εt εs : ℝ≥0∞) :
    KothariSpec 1 ε0 x (fun q => idealLaw x m n D (.base q)) (fun _ => 0) ∧
    BBHTSpec 1 ε0 x (fun q => idealLaw x m n D (.base q)) (fun _ => 0) ∧
    DurrHoyerSpec 1 ε0 x (fun q => idealLaw x m n D (.base q)) (fun _ => 0) ∧
    ComposeSpec 1 ε0 x (fun q => idealLaw x m n D (.base q)) (fun _ => 0) ∧
    SearchSpec 1 εt εs x m n D (idealLaw x m n D) (fun _ => 0) := by
  have hz : ∀ q : Q0 Bool, ((idealLaw x m n D (.base q)).toOuterMeasure {r | ¬ good0 x q r}) ≤ ε0 := by
    intro q
    have := Classical.choose_spec (exists_good x q)
    refine le_trans (le_of_eq ?_) bot_le
    simp [idealLaw, PMF.toOuterMeasure_pure_apply]
    exact this
  refine ⟨fun Z s L => ⟨hz _, fun _ d _ _ => ?_⟩, fun s M => ⟨hz _, by simp⟩,
    ⟨fun q lo hi => ⟨hz _, by simp⟩, fun q lo hi => ⟨hz _, by simp⟩⟩,
    fun rev start U W P => ⟨hz _, by simp⟩, fun K B test _ => ⟨?_, by simp⟩⟩
  · simp only [Nat.cast_zero]
    unfold identBound
    split_ifs <;> positivity
  · have := Classical.choose_spec (exists_goodSearch x m n D K)
    refine le_trans (le_of_eq ?_) bot_le
    simp [idealLaw, PMF.toOuterMeasure_pure_apply]
    exact this

/-- On the instance, `theorem1` applies with all hypotheses satisfied, and the failure probability is zero. -/
theorem content_theorem1 :
    ∃ (p : Prog (Q1 Bool) (R1 Bool) (Option ℕ)) (ans : (q : Q1 Bool) → PMF (R1 Bool q)) (cost : Q1 Bool → ℕ),
      KothariSpec 1 0 (fun _ => true) (fun q => ans (.base q)) (fun q => cost (.base q)) ∧
      BBHTSpec 1 0 (fun _ => true) (fun q => ans (.base q)) (fun q => cost (.base q)) ∧
      DurrHoyerSpec 1 0 (fun _ => true) (fun q => ans (.base q)) (fun q => cost (.base q)) ∧
      ComposeSpec 1 0 (fun _ => true) (fun q => ans (.base q)) (fun q => cost (.base q)) ∧
      SearchSpec 1 (6 * 0) 0 (fun _ => true) 1 1 instD ans cost ∧
      CostLE cost p (searchBudget 1 1 1 1 1 1 1 instD) ∧
      (Prog.eval ans cost p).toOuterMeasure {r | ¬ Correct (fun _ => true) 1 1 instD r.1} ≤ 6 * 0 + 0 := by
  obtain ⟨p, hp⟩ := theorem1 (α := Bool) (by decide) (m := 1) (n := 1) le_rfl le_rfl instD 1 1 1 1 1 0 0
  obtain ⟨h1, h2, h3, h4, h5⟩ := idealLaw_specs (fun _ => true) 1 1 instD 0 (6 * 0) 0
  exact ⟨p, idealLaw (fun _ => true) 1 1 instD, fun _ => 0, h1, h2, h3, h4, h5,
    hp _ _ _ h1 h2 h3 h4 h5⟩

/-- The instance has an occurrence. -/
theorem instance_occurs : OccAt (fun _ : ℕ => true) (pat (fun _ : Fin 1 => true)) 1 0 := by
  intro k hk
  simp [pat, hk]

/-- A wrong algorithm, the program that always answers "no occurrence", fails on the instance with probability one:
the conclusion of `theorem1` does not hold for it. -/
theorem wrong_program_fails (ans : (q : Q1 Bool) → PMF (R1 Bool q)) (cost : Q1 Bool → ℕ) :
    (Prog.eval ans cost (Prog.pure none : Prog (Q1 Bool) (R1 Bool) (Option ℕ))).toOuterMeasure
      {r | ¬ Correct (fun _ => true) 1 1 instD r.1} = 1 := by
  have hnc : ¬ Correct (fun _ => true) 1 1 instD none := by
    intro h
    exact h 0 (by norm_num) (fun _ => true) (by simp [instD]) instance_occurs
  simp [eval, PMF.toOuterMeasure_pure_apply, hnc]

/-- `theorem1_main` on the instance: all hypotheses hold (error bounds `1/48`, `6/48`, `1/6`), the budget is at most
`(4 + 1)(3 κ + 1 + 2 + 4 + 2 (2 κ + 3))√(1 · (1 + log₂ 1))` and the failure probability is at most `1/3`. -/
theorem content_theorem1_main :
    ∃ (p : Prog (Q1 Bool) (R1 Bool) (Option ℕ)) (B : ℕ) (ans : (q : Q1 Bool) → PMF (R1 Bool q)) (cost : Q1 Bool → ℕ),
      (B : ℝ) ≤ (4 * 1 + 1) * (3 * 1 * kappa Bool + 1 + 2 * 1 + 4 * 1 + 2 * 1 * (2 * kappa Bool + 3)) *
        Real.sqrt (1 * (1 + Real.logb 2 (instD.card : ℝ))) ∧
      KothariSpec 1 48⁻¹ (fun _ => true) (fun q => ans (.base q)) (fun q => cost (.base q)) ∧
      BBHTSpec 1 48⁻¹ (fun _ => true) (fun q => ans (.base q)) (fun q => cost (.base q)) ∧
      DurrHoyerSpec 1 48⁻¹ (fun _ => true) (fun q => ans (.base q)) (fun q => cost (.base q)) ∧
      ComposeSpec 1 48⁻¹ (fun _ => true) (fun q => ans (.base q)) (fun q => cost (.base q)) ∧
      SearchSpec 1 (6 * 48⁻¹) 6⁻¹ (fun _ => true) 1 1 instD ans cost ∧
      CostLE cost p B ∧
      (Prog.eval ans cost p).toOuterMeasure {r | ¬ Correct (fun _ => true) 1 1 instD r.1} ≤ 3⁻¹ := by
  obtain ⟨p, B, hB, hp⟩ := theorem1_main (α := Bool) (by decide) (m := 1) (n := 1) le_rfl le_rfl instD
    ⟨fun _ => true, by simp [instD]⟩ 1 1 1 1 1
  obtain ⟨h1, h2, h3, h4, h5⟩ := idealLaw_specs (fun _ => true) 1 1 instD 48⁻¹ (6 * 48⁻¹) 6⁻¹
  obtain ⟨hc, hf⟩ := hp _ (idealLaw (fun _ => true) 1 1 instD) (fun _ => 0) h1 h2 h3 h4 h5
  exact ⟨p, B, idealLaw (fun _ => true) 1 1 instD, fun _ => 0, by exact_mod_cast hB, h1, h2, h3, h4, h5, hc, hf⟩

end DictMatch
