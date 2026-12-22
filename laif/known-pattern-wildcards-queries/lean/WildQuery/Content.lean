import WildQuery.Main

/-!
# Non-vacuity

* `ideal_oracles`: for every text there are answer laws that meet `Spec1` and `SearchSpec` together (the truthful
  oracles), so the hypotheses of Theorem 1 and Corollary 2 hold together.
* `instance_thm1`: on the text `010` and the pattern `1 ?`, Theorem 1 applies, and the pattern occurs.
* `wrong_alg_fails`: the program that always answers `none` does not meet the error bound of Theorem 1 on this instance.
* `lower_instance`, `no_zero_query`: the lower-bound model is not empty (one query decide the pattern `1` in a text
  of length one) and an algorithm with no query decides nothing, so the conclusion of `cor2_lower` is not trivial.
-/

namespace WildQuery

open QueryModel QueryModel.Prog KnownPattern
open scoped ENNReal

open Classical

section Ideal

variable {α : Type} [Inhabited α]

/-- The truthful answer of every primitive. -/
noncomputable def idealAns (x : ℕ → α) : (q : Q1 α) → R1 q
  | .mism pairs => decide (∃ p ∈ pairs, x p.1 ≠ p.2)
  | .ident _ s L win =>
      if h : ∃ i, ∀ j < L, x (s + j) = win i j then some (Classical.choose h) else none
  | .lastMism lo hi W =>
      if h : ((Finset.Ico lo hi).filter (fun j => x j ≠ W j)).Nonempty then
        some (((Finset.Ico lo hi).filter (fun j => x j ≠ W j)).max' h) else none
  | .firstMism lo hi W =>
      if h : ((Finset.Ico lo hi).filter (fun j => x j ≠ W j)).Nonempty then
        some (((Finset.Ico lo hi).filter (fun j => x j ≠ W j)).min' h) else none
  | .anyMatch cands =>
      if h : ∃ i c, cands[i]? = some c ∧ ∀ p ∈ c, x p.1 = p.2 then some (Classical.choose h) else none

theorem ideal_good (x : ℕ → α) : ∀ q : Q1 α, good1 x q (idealAns x q) := by
  intro q
  cases q with
  | mism pairs => exact decide_eq_true_iff
  | ident w s L win =>
    intro hex
    have e : idealAns x (.ident w s L win) = some (Classical.choose hex) := dif_pos hex
    rw [e]
    exact ⟨_, rfl, Classical.choose_spec hex⟩
  | lastMism lo hi W =>
    by_cases hn : ((Finset.Ico lo hi).filter (fun j => x j ≠ W j)).Nonempty
    · have e : idealAns x (.lastMism lo hi W) = some (((Finset.Ico lo hi).filter (fun j => x j ≠ W j)).max' hn) :=
        dif_pos hn
      rw [e]
      have hm := Finset.max'_mem _ hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hm
      refine ⟨hm.1.1, hm.1.2, hm.2, fun j' hj' hj'' => ?_⟩
      by_contra hne
      have : j' ∈ (Finset.Ico lo hi).filter (fun j => x j ≠ W j) :=
        Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, hj''⟩, hne⟩
      have := Finset.le_max' _ _ this
      omega
    · have e : idealAns x (.lastMism lo hi W) = none := dif_neg hn
      rw [e]
      intro j h1 h2
      by_contra hne
      exact hn ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, hne⟩⟩
  | firstMism lo hi W =>
    by_cases hn : ((Finset.Ico lo hi).filter (fun j => x j ≠ W j)).Nonempty
    · have e : idealAns x (.firstMism lo hi W) = some (((Finset.Ico lo hi).filter (fun j => x j ≠ W j)).min' hn) :=
        dif_pos hn
      rw [e]
      have hm := Finset.min'_mem _ hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hm
      refine ⟨hm.1.1, hm.1.2, hm.2, fun j' hj' hj'' => ?_⟩
      by_contra hne
      have : j' ∈ (Finset.Ico lo hi).filter (fun j => x j ≠ W j) :=
        Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hj', by omega⟩, hne⟩
      have := Finset.min'_le _ _ this
      omega
    · have e : idealAns x (.firstMism lo hi W) = none := dif_neg hn
      rw [e]
      intro j h1 h2
      by_contra hne
      exact hn ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, hne⟩⟩
  | anyMatch cands =>
    by_cases hn : ∃ (i : ℕ) (c : List (ℕ × α)), cands[i]? = some c ∧ ∀ p ∈ c, x p.1 = p.2
    · have e : idealAns x (.anyMatch cands) = some (Classical.choose hn) := dif_pos hn
      rw [e]
      exact ⟨_, (Classical.choose_spec (Classical.choose_spec hn)).1,
        (Classical.choose_spec (Classical.choose_spec hn)).2⟩
    · have e : idealAns x (.anyMatch cands) = none := dif_neg hn
      rw [e]
      intro c hc
      by_contra hne
      push_neg at hne
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
      exact hn ⟨i, c, hi, hne⟩

/-- Truthful answer laws for the primitives. -/
noncomputable def idealLaw (x : ℕ → α) : (q : Q1 α) → PMF (R1 q) := fun q => PMF.pure (idealAns x q)

theorem ideal_spec1 (x : ℕ → α) : Spec1 (idealLaw x) x := by
  intro q
  simp [idealLaw, PMF.toOuterMeasure_pure_apply, ideal_good x q]

theorem two_tenth : (1 / 10 + 1 / 10 : ℝ≥0∞) < 1 := by
  rw [← ENNReal.toReal_lt_toReal (by simp [ENNReal.add_eq_top]) (by simp)]
  rw [ENNReal.toReal_add (by simp) (by simp)]
  simp
  norm_num

theorem testsAccurate_unique {ans1 : (q : Q1 α) → PMF (R1 q)} {C : ℕ} {s : SearchQ α} {b b' : Fin s.N → Bool}
    (h : TestsAccurate ans1 C s b) (h' : TestsAccurate ans1 C s b') : b = b' := by
  funext i
  by_contra hne
  set μ := (eval ans1 (cost1 C) (s.tests i)).toOuterMeasure
  have h1 : μ Set.univ ≤ μ {y | y.1.isSome ≠ b i} + μ {y | y.1.isSome ≠ b' i} := by
    refine le_trans (MeasureTheory.measure_mono (μ := μ) ?_) (MeasureTheory.measure_union_le _ _)
    intro y _
    simp only [Set.mem_union, Set.mem_setOf_eq]
    by_cases hy : y.1.isSome = b i
    · right; rw [hy]; exact hne
    · left; exact hy
  have h2 : μ Set.univ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
  have := le_trans h1 (add_le_add (h i).2 (h' i).2)
  rw [h2] at this
  exact absurd this (not_le.2 two_tenth)

/-- The truthful answer of a search over tests. -/
noncomputable def idealSearch (ans1 : (q : Q1 α) → PMF (R1 q)) (C : ℕ) (s : SearchQ α) : Option (Fin s.N) :=
  if h : ∃ b, TestsAccurate ans1 C s b then
    (if h2 : ∃ i, (Classical.choose h) i = true then some (Classical.choose h2) else none)
  else none

/-- Truthful answer laws for the primitives and the searches. -/
noncomputable def idealLaw2 (x : ℕ → α) (C : ℕ) : (q : Q2 α) → PMF (R2 q)
  | .inl q => idealLaw x q
  | .inr s => PMF.pure (idealSearch (idealLaw x) C s)

theorem ideal_search (x : ℕ → α) (C : ℕ) : SearchSpec (idealLaw x) C (idealLaw2 x C) := by
  intro s b hb
  show (PMF.pure (idealSearch (idealLaw x) C s)).toOuterMeasure {r | ¬ SearchGood b r} ≤ 1 / 50
  have h : ∃ b, TestsAccurate (idealLaw x) C s b := ⟨b, hb⟩
  have hb0 : Classical.choose h = b := testsAccurate_unique (Classical.choose_spec h) hb
  have hg : SearchGood b (idealSearch (idealLaw x) C s) := by
    simp only [idealSearch, dif_pos h]
    by_cases h2 : ∃ i, (Classical.choose h) i = true
    · simp only [dif_pos h2]
      refine ⟨fun i hi => ?_, fun h' => by simp at h'⟩
      obtain rfl := Option.some.inj hi
      exact (congrFun hb0 _).symm.trans (Classical.choose_spec h2)
    · simp only [dif_neg h2]
      refine ⟨fun i hi => by simp at hi, fun _ i => ?_⟩
      have := not_exists.1 h2 i
      rw [hb0] at this
      simpa using this
  rw [PMF.toOuterMeasure_pure_apply]
  simp [hg]

/-- The hypotheses of Theorem 1 and Corollary 2 hold together: truthful answer laws exist for every text. -/
theorem ideal_oracles (x : ℕ → α) (C : ℕ) :
    ∃ (ans1 : (q : Q1 α) → PMF (R1 q)) (ans2 : (q : Q2 α) → PMF (R2 q)),
      (∀ q, ans2 (Sum.inl q) = ans1 q) ∧ Spec1 ans1 x ∧ SearchSpec ans1 C ans2 :=
  ⟨idealLaw x, idealLaw2 x C, fun _ => rfl, ideal_spec1 x, ideal_search x C⟩

end Ideal

/-! ## A concrete instance: the pattern `1 ?` in the text `010` -/

/-- The text `010`. -/
def x0 : ℕ → Bool := fun j => decide (j = 1)

theorem x0_occ : WOcc x0 (starPat 1) 2 1 := (starPat_occ 1 x0 1).2 (by simp [x0])

theorem starPat1_longest : IsLongestRun (starPat 1) 2 0 1 := by
  refine ⟨fun i hi => ⟨true, by simp [starPat, show i = 0 by omega]⟩, by omega, le_rfl, ?_⟩
  intro a len hl hr
  by_contra hlen
  have h1 := hr 1 (by omega)
  obtain ⟨c, hc⟩ := h1
  simp [starPat] at hc

theorem six_fifty_lt_one : ¬ (1 ≤ 6 * (1 / 50 : ℝ≥0∞)) := by
  rw [not_le, ← ENNReal.toReal_lt_toReal (by simp [ENNReal.mul_eq_top]) (by simp)]
  simp
  norm_num

/-- Theorem 1 applies on the instance, and gives the error bound. -/
theorem instance_thm1 :
    (eval (idealLaw2 x0 1) (cost2 1) (topProg 1 (starPat 1) 2 3 0 1)).toOuterMeasure
      {y | ¬ Correct x0 (starPat 1) 2 3 y.1} ≤ 6 * (1 / 50) :=
  (thm1 1 le_rfl starPat1_longest (by omega : 2 ≤ 3)).2.2 x0 (idealLaw x0) (idealLaw2 x0 1)
    (fun _ => rfl) (ideal_spec1 x0) (ideal_search x0 1)

/-- On this instance a pattern occurs, so the program that always answers `none` is wrong, and it violates the
error bound of Theorem 1 with probability one. -/
theorem wrong_alg_fails :
    ¬ ((eval (idealLaw2 x0 1) (cost2 1) (Prog.pure none : Prog (Q2 Bool) R2 (Option ℕ))).toOuterMeasure
      {y | ¬ Correct x0 (starPat 1) 2 3 y.1} ≤ 6 * (1 / 50)) := by
  have hnc : ¬ Correct x0 (starPat 1) 2 3 none := fun h =>
    h.2 rfl 1 (by omega) x0_occ
  simp only [eval, PMF.toOuterMeasure_pure_apply]
  simp only [Set.mem_setOf_eq, hnc, not_false_eq_true, if_true]
  exact six_fifty_lt_one

/-- Corollary 2 (upper bound) applies on the instance. -/
theorem instance_cor2 :
    ∃ (prog : Prog (Q2 Bool) R2 (Option ℕ)) (B : ℕ), CostLE (cost2 1) prog B ∧
      (B : ℝ) ≤ 200 * ((1 : ℕ) : ℝ) ^ 2 * (((wildCount (starPat 1) 2 : ℕ) : ℝ) + 1) * Real.sqrt (3 : ℕ) ∧
      (eval (idealLaw2 x0 1) (cost2 1) prog).toOuterMeasure
        {y | ¬ Correct x0 (starPat 1) 2 3 y.1} ≤ 6 * (1 / 50) := by
  obtain ⟨prog, B, h1, h2, h3⟩ := cor2_upper 1 le_rfl (starPat 1) 2 3 (by omega)
    (by rw [starPat_wild]; omega)
  exact ⟨prog, B, h1, h2, h3 x0 (idealLaw x0) (idealLaw2 x0 1) (fun _ => rfl) (ideal_spec1 x0)
    (ideal_search x0 1)⟩

/-! ## The lower-bound model -/

/-- One query to the text of length one decides the pattern `1`, with no error. -/
def oneQuery : QAlg 1 Unit where
  T := 1
  U := fun _ => 1
  init := (0, false, ())
  acc := {(0, true, ())}

theorem oneQuery_acc (x : ℕ → Bool) : qAcc oneQuery x = if x 0 = true then 1 else 0 := by
  unfold qAcc
  simp [oneQuery, qState, qOracle]
  cases hx : x 0 <;> simp [Matrix.one_apply, hx]

theorem lower_instance : DecidesPattern oneQuery (starPat 0) 1 1 := by
  intro x
  have e := oneQuery_acc x
  have hocc : (∃ t, t + 1 ≤ 1 ∧ WOcc x (starPat 0) 1 t) ↔ x 0 = true :=
    ⟨fun ⟨t, ht, h⟩ => by
      have : t = 0 := by omega
      subst this; exact (starPat_occ 0 x 0).1 h,
     fun h => ⟨0, le_rfl, (starPat_occ 0 x 0).2 h⟩⟩
  constructor
  · intro h
    rw [e, if_pos (hocc.1 h)]; norm_num
  · intro h
    rw [e, if_neg (fun h' => h (hocc.2 h'))]; norm_num

/-- An algorithm without queries cannot decide the pattern: its acceptance probability does not depend on the text. -/
theorem no_zero_query {Z : Type} [Fintype Z] [DecidableEq Z] (A : QAlg 1 Z) (hT : A.T = 0) :
    ¬ DecidesPattern A (starPat 0) 1 1 := by
  intro h
  have e : ∀ x y : ℕ → Bool, qAcc A x = qAcc A y := by
    intro x y; unfold qAcc; rw [hT]; rfl
  have h1 := (h (fun _ => true)).1 ⟨0, le_rfl, (starPat_occ 0 _ 0).2 rfl⟩
  have h2 := (h (fun _ => false)).2 (fun ⟨t, _, ht⟩ => by simpa using (starPat_occ 0 _ t).1 ht)
  rw [e (fun _ => true) (fun _ => false)] at h1
  linarith

end WildQuery
