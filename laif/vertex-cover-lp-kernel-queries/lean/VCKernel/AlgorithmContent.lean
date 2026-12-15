import VCKernel.Algorithm

/-!
# Non-vacuity of the hypotheses of Theorem 1

* the five specifications of the primitives hold together for an explicit choice of answer laws (the
  exact oracle), on every graph;
* each specification is false for a degenerate primitive;
* the correctness notion can fail.
-/

namespace VCKernel

open QueryModel QueryModel.Prog
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

variable {V : Type} [Fintype V]

/-- A maximum matching of the double cover exists. -/
theorem exists_max_match (adj : V → V → Prop) :
    ∃ M : Finset (V × V), IsMatch adj M ∧ ∀ M', IsMatch adj M' → M'.card ≤ M.card := by
  have hne : ((Finset.univ : Finset (Finset (V × V))).filter (IsMatch adj)).Nonempty :=
    ⟨∅, by simp [IsMatch]⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM hmax
  exact ⟨M, hM, fun M' h => hmax M' h⟩

/-- The exact primitives: they always return the correct answer. -/
noncomputable def idealAns (adj : V → V → Prop) (M₀ : Finset (V × V)) : (q : Query V) → PMF (Ans V q)
  | .adj u w => PMF.pure (decide (adj u w))
  | .kMatch _ => PMF.pure M₀
  | .maxMatch _ => PMF.pure M₀
  | .search A u _ => PMF.pure (if h : ∃ v ∈ A, adj u v then some h.choose else none)
  | .findAll A u _ => PMF.pure (A.filter (adj u))
  | .charge _ => PMF.pure ()

/-- The five specifications are satisfiable together, on every graph. -/
theorem specs_satisfiable (adj : V → V → Prop) :
    ∃ ans : (q : Query V) → PMF (Ans V q), AdjSpec adj ans ∧ KMatchSpec adj ans ∧ MaxMatchSpec adj ans ∧
      SearchSpec adj ans ∧ FindAllSpec adj ans := by
  obtain ⟨M₀, hM₀, hmax⟩ := exists_max_match adj
  refine ⟨idealAns adj M₀, fun u w => rfl, ?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨fun r hr => ?_, fun ⟨M, hM, ht⟩ => ?_⟩
    · have : r = M₀ := by simpa [idealAns, PMF.support_pure] using hr
      rw [this]; exact hM₀
    · show (PMF.pure M₀).toOuterMeasure _ ≤ _
      rw [PMF.toOuterMeasure_pure_apply]
      have : ¬ M₀.card < t := by have := hmax M hM; omega
      simp [this]
  · intro b
    refine ⟨fun r hr => ?_, fun _ => ?_⟩
    · have : r = M₀ := by simpa [idealAns, PMF.support_pure] using hr
      rw [this]; exact hM₀
    · show (PMF.pure M₀).toOuterMeasure _ ≤ _
      rw [PMF.toOuterMeasure_pure_apply]
      have : ¬ ∃ M, IsMatch adj M ∧ M₀.card < M.card := by
        rintro ⟨M, hM, h⟩; have := hmax M hM; omega
      simp [this]
  · intro A u m
    refine ⟨fun r hr v hv => ?_, fun h => ?_⟩
    · have hr' : r = if h : ∃ v ∈ A, adj u v then some h.choose else none := by
        simpa [idealAns, PMF.support_pure] using hr
      by_cases h : ∃ v ∈ A, adj u v
      · rw [dif_pos h] at hr'
        have : h.choose = v := by rw [hr'] at hv; exact Option.some.inj hv
        rw [← this]; exact h.choose_spec
      · rw [dif_neg h] at hr'; rw [hr'] at hv; cases hv
    · show (PMF.pure (if h : ∃ v ∈ A, adj u v then some h.choose else none)).toOuterMeasure _ ≤ _
      rw [PMF.toOuterMeasure_pure_apply]
      simp [dif_pos h]
  · intro A u m
    refine ⟨fun r hr => ?_, ?_⟩
    · have : r = A.filter (adj u) := by simpa [idealAns, PMF.support_pure] using hr
      rw [this]
    · show (PMF.pure (A.filter (adj u))).toOuterMeasure _ ≤ _
      rw [PMF.toOuterMeasure_pure_apply]
      simp

/-! ## Each specification has content -/

/-- The graph with two vertices and one edge. -/
def edge2 : Bool → Bool → Prop := fun a b => a ≠ b

theorem edge2_match : IsMatch edge2 {(false, true)} := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [edge2]

theorem adjSpec_false (ans : (q : Query Bool) → PMF (Ans Bool q))
    (h : (ans (.adj false true) : PMF Bool) = PMF.pure false) : ¬ AdjSpec edge2 ans := by
  intro hs
  have := hs false true
  rw [h] at this
  have h2 := congrArg (fun p : PMF Bool => p true) this
  simp [edge2] at h2

theorem kMatchSpec_false (ans : (q : Query Bool) → PMF (Ans Bool q))
    (h : (ans (.kMatch 1) : PMF (Finset (Bool × Bool))) = PMF.pure ∅) : ¬ KMatchSpec edge2 ans := by
  intro hs
  have := (hs 1).2 ⟨{(false, true)}, edge2_match, by simp⟩
  rw [h, PMF.toOuterMeasure_pure_apply] at this
  simp at this

theorem maxMatchSpec_false (ans : (q : Query Bool) → PMF (Ans Bool q))
    (h : (ans (.maxMatch 2) : PMF (Finset (Bool × Bool))) = PMF.pure ∅) :
    ¬ MaxMatchSpec edge2 ans := by
  intro hs
  have := (hs 2).2 (by
    intro M hM
    calc M.card = (lm M).card := hM.card_lm.symm
      _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_univ _
      _ = 2 := by simp)
  rw [h, PMF.toOuterMeasure_pure_apply] at this
  have hm : (∅ : Finset (Bool × Bool)) ∈ {r : Finset (Bool × Bool) | ∃ M, IsMatch edge2 M ∧ r.card < M.card} :=
    ⟨{(false, true)}, edge2_match, by simp⟩
  simp [hm] at this

theorem searchSpec_false (ans : (q : Query Bool) → PMF (Ans Bool q))
    (h : (ans (.search Finset.univ false 2) : PMF (Option Bool)) = PMF.pure none) :
    ¬ SearchSpec edge2 ans := by
  intro hs
  have := (hs Finset.univ false 2).2 ⟨true, Finset.mem_univ _, by simp [edge2]⟩
  rw [h, PMF.toOuterMeasure_pure_apply] at this
  simp at this

theorem findAllSpec_false (ans : (q : Query Bool) → PMF (Ans Bool q))
    (h : (ans (.findAll Finset.univ false 2) : PMF (Finset Bool)) = PMF.pure ∅) :
    ¬ FindAllSpec edge2 ans := by
  intro hs
  have := (hs Finset.univ false 2).2
  rw [h, PMF.toOuterMeasure_pure_apply] at this
  have hm : (∅ : Finset Bool) ∈ {T : Finset Bool | T ≠ Finset.univ.filter (edge2 false)} := by
    intro h'
    have : true ∈ Finset.univ.filter (edge2 false) := by simp [edge2]
    rw [← h'] at this
    simp at this
  rw [if_pos hm] at this
  simp at this

/-- The conclusion of `Konig` fails for a non-maximum matching: it has content. -/
theorem konig_needs_max :
    ¬ ∃ A B : Finset Bool, (∀ v w, edge2 v w → v ∈ A ∨ w ∈ B) ∧
      A.card + B.card = (∅ : Finset (Bool × Bool)).card := by
  rintro ⟨A, B, hc, hcard⟩
  rw [Finset.card_empty] at hcard
  have h1 : A = ∅ := Finset.card_eq_zero.1 (by omega)
  have h2 : B = ∅ := Finset.card_eq_zero.1 (by omega)
  have := hc false true (by simp [edge2])
  simp [h1, h2] at this

/-- The conclusion of `NemhauserTrotter` fails for a feasible but non-optimal half-integral solution:
the optimality hypothesis has content. -/
theorem nt_needs_opt :
    ¬ ∃ S : Finset Bool, Cov edge2 S ∧ (∀ S' : Finset Bool, Cov edge2 S' → S.card ≤ S'.card) ∧
      ∀ v : Bool, (fun _ : Bool => 2) v = 2 → v ∈ S := by
  rintro ⟨S, -, hmin, hall⟩
  have hS : S = Finset.univ := Finset.eq_univ_iff_forall.2 fun v => hall v rfl
  have := hmin {false} (fun v w h => by cases v <;> cases w <;> simp_all [edge2])
  rw [hS] at this
  simp at this

/-! ## The correctness notion can fail -/

theorem wrong_none : Wrong edge2 1 (none : Option (Finset Bool)) :=
  ⟨{false}, fun v w h => by cases v <;> cases w <;> simp_all [edge2], by simp⟩

theorem wrong_empty : Wrong edge2 1 (some (∅ : Finset Bool)) := by
  rintro ⟨h, -⟩
  have := h false true (by simp [edge2])
  simp at this

/-- The whole theorem is non-vacuous: on the graph with one edge, the exact primitives satisfy all the
hypotheses, and the conclusions hold. -/
theorem theorem1_instance (c k : ℕ) : ∃ ans : (q : Query Bool) → PMF (Ans Bool q),
    (eval ans (qcost c (Fintype.card Bool)) (algo c k)).toOuterMeasure {x | Wrong edge2 k x.1} ≤ 1 / 3 ∧
    CostLE (qcost (V := Bool) c (Fintype.card Bool)) (algo c k) (costBound c (Fintype.card Bool) k) := by
  obtain ⟨ans, h1, h2, h3, h4, h5⟩ := specs_satisfiable edge2
  have hsymm : ∀ v w, edge2 v w → edge2 w v := fun v w h => by cases v <;> cases w <;> simp_all [edge2]
  have hirr : ∀ v, ¬ edge2 v v := fun v => by simp [edge2]
  obtain ⟨a, b, -⟩ := vertex_cover_queries hsymm hirr ans h1 h2 h3 h4 h5 c k
  exact ⟨ans, a, b⟩

end VCKernel
