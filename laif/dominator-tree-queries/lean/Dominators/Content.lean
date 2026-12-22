import Dominators.Upper
import Dominators.Lower

/-!
# Non-vacuity

The hypotheses of the upper bounds hold together on a concrete instance: an exact oracle for search and for
minimum finding meets `SearchSpec` and `MinSpec` for every digraph, and so the theorems apply to it. The
conclusion is not automatic: a program that outputs no dominators fails the event on the digraph with one edge.
-/

open scoped ENNReal
open QueryModel QueryModel.Prog

namespace Dominators

section Perfect

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- The right answer to a search at `(v, S)`, found with no queries. -/
noncomputable def perfectSearch (E : V → V → Prop) (v : V) (S : Finset V) : Option V :=
  if h : ∃ w, E v w ∧ w ∉ S then some h.choose else none

theorem perfectSearch_ok (E : V → V → Prop) (v : V) (S : Finset V) :
    SearchOK E v S (perfectSearch E v S) := by
  classical
  unfold perfectSearch
  split_ifs with h
  · exact h.choose_spec
  · intro w hw
    by_contra hn
    exact h ⟨w, hw, hn⟩

open Classical in
/-- The right answer to minimum finding at `(w, key)`, found with no queries. -/
noncomputable def perfectMin (E : V → V → Prop) (w : V) (key : V → WithTop ℕ) : Option V :=
  if h : (Finset.univ.filter fun v => E v w).Nonempty then
    some (Finset.exists_min_image _ key h).choose
  else none

theorem perfectMin_ok (E : V → V → Prop) (w : V) (key : V → WithTop ℕ) :
    MinOK E w key (perfectMin E w key) := by
  classical
  unfold perfectMin
  split_ifs with h
  · obtain ⟨hi, hle⟩ := (Finset.exists_min_image _ key h).choose_spec
    exact Or.inl ⟨_, rfl, by simpa using hi, fun j hj => hle j (by simpa using hj)⟩
  · refine Or.inr ⟨rfl, fun j hj => ?_⟩
    exact absurd ⟨j, by simpa using hj⟩ h

/-- Exact oracles: the right answer with no queries and no error. -/
noncomputable def perfectAns (E : V → V → Prop) : (q : DQ V) → PMF (DR q)
  | .search v S => PMF.pure (perfectSearch E v S, 0)
  | .isearch v S => PMF.pure (perfectSearch (fun a b => E b a) v S, 0)
  | .minf w key => PMF.pure (perfectMin E w key, 0)

theorem perfect_searchSpec (E : V → V → Prop) (N : V → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    SearchSpec E N C (perfectAns E) := by
  intro v S
  simp only [perfectAns, PMF.support_pure, Set.mem_singleton_iff, forall_eq]
  refine ⟨fun w hw => ?_, ?_, fun ht => ⟨?_, ?_⟩⟩
  · have := perfectSearch_ok E v S
    rw [hw] at this
    exact this
  · simp only [Nat.cast_zero]
    positivity
  · simp [PMF.pure_apply]
  · have : ¬ (perfectSearch E v S = none) := by
      intro h0
      have := perfectSearch_ok E v S
      rw [h0] at this
      obtain ⟨w, hw⟩ := Finset.card_pos.mp ht
      simp only [unvisitedNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact hw.2 (this w hw.1)
    simp [PMF.toOuterMeasure_pure_apply, this]

theorem perfect_minSpec (E : V → V → Prop) {δ : ℝ} (hδ : 0 ≤ δ) : MinSpec E δ (perfectAns E) := by
  intro w key
  simp [perfectAns, PMF.toOuterMeasure_pure_apply, perfectMin_ok]

end Perfect

/-! ## The digraph with one edge -/

/-- The digraph on `{0, 1}` with the single edge `0 → 1`. -/
def oneEdge : Fin 2 → Fin 2 → Prop := fun a b => a = 0 ∧ b = 1

theorem oneEdge_idom : IsIdom oneEdge 0 0 1 := by
  refine ⟨Reach.edge ⟨rfl, rfl⟩, by decide, fun p => Walk.start_mem p, fun d hd _ p => ?_⟩
  have : d = 0 := by omega
  subst this
  exact Walk.start_mem p

open Classical in
/-- **Theorem 2, array model: the hypotheses hold and the conclusion is not automatic.** The exact oracles meet
the specifications on the digraph with one edge, and the theorem gives a program that succeeds with probability
at least `2/3`. -/
theorem content_theorem2_array :
    exp (perfectAns oneEdge) (domProg 1 (1 / (12 * (Fintype.card (Fin 2) : ℝ))) (fun w => (inDeg oneEdge w : ℝ))
        (rAmp (Fintype.card (Fin 2))) (2 * Fintype.card (Fin 2)) 0)
      (fun o => if (∀ u w, o.1 w = some u ↔ IsIdom oneEdge 0 u w) ∧ (o.2 : ℝ) ≤ thetaArray oneEdge 1 1
        then 0 else 1) ≤ 1 / 3 := by
  convert theorem2_array (V := Fin 2) (E := oneEdge) (by simp) 0 zero_le_one zero_le_one
    (perfect_searchSpec _ _ zero_le_one) (perfect_minSpec _ (by positivity)) using 3 <;> congr!

open Classical in
/-- **Theorem 2, matrix model**, on the same instance. -/
theorem content_theorem2_matrix :
    exp (perfectAns oneEdge) (domProg 1 (1 / (12 * (Fintype.card (Fin 2) : ℝ))) (fun _ => (Fintype.card (Fin 2) : ℝ))
        (rAmp (Fintype.card (Fin 2))) (2 * Fintype.card (Fin 2)) 0)
      (fun o => if (∀ u w, o.1 w = some u ↔ IsIdom oneEdge 0 u w) ∧ (o.2 : ℝ) ≤ thetaMatrix (Fin 2) 1 1
        then 0 else 1) ≤ 1 / 3 := by
  convert theorem2_matrix (V := Fin 2) (E := oneEdge) (by simp) 0 zero_le_one zero_le_one
    (perfect_searchSpec _ _ zero_le_one) (perfect_minSpec _ (by positivity)) using 3 <;> congr!

open Classical in
/-- A wrong program, which outputs no immediate dominator, fails the event of the theorems with probability
one on the digraph with one edge. So the bound `1/3` of the conclusion is a property of the algorithm. -/
theorem content_wrong_program (θ : ℝ) :
    exp (perfectAns oneEdge)
      (Prog.pure ((fun _ => none), 0) : DProg (Fin 2) ((Fin 2 → Option (Fin 2)) × ℕ))
      (fun o => if (∀ u w, o.1 w = some u ↔ IsIdom oneEdge 0 u w) ∧ (o.2 : ℝ) ≤ θ then 0 else 1) = 1 := by
  classical
  have : ¬ (∀ u w, (none : Option (Fin 2)) = some u ↔ IsIdom oneEdge 0 u w) := fun h =>
    by simpa using (h 0 1).mpr oneEdge_idom
  rw [exp_pure, if_neg (fun h => this h.1)]

theorem perfect_isearchSpec {V : Type} [Fintype V] [DecidableEq V] (E : V → V → Prop) (N : V → ℝ) {C : ℝ}
    (hC : 0 ≤ C) : SearchSpecQ DQ.isearch (fun x y => E y x) N C (perfectAns E) := by
  intro v S
  simp only [perfectAns, PMF.support_pure, Set.mem_singleton_iff, forall_eq]
  refine ⟨fun w hw => ?_, ?_, fun ht => ⟨?_, ?_⟩⟩
  · have := perfectSearch_ok (fun a b => E b a) v S
    rw [hw] at this
    exact this
  · simp only [Nat.cast_zero]
    positivity
  · simp [PMF.pure_apply]
  · have : ¬ (perfectSearch (fun a b => E b a) v S = none) := by
      intro h0
      have := perfectSearch_ok (fun a b => E b a) v S
      rw [h0] at this
      obtain ⟨w, hw⟩ := Finset.card_pos.mp ht
      simp only [unvisitedNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact hw.2 (this w hw.1)
    simp [PMF.toOuterMeasure_pure_apply, this]

theorem oneEdge_bridge : IsBridge oneEdge 0 0 1 := by
  refine (isBridge_iff_cuts (E := oneEdge) (r := 0) ⟨rfl, rfl⟩ (Reach.refl _ _)).2
    ⟨1, Reach.edge ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨p⟩
  cases p with
  | cons h _ => exact h.2 ⟨h.1.1, by have := h.1; simp only [oneEdge] at this; exact this.2⟩

open Classical in
/-- **Theorem 3, bridges of a flow graph, array model: the hypotheses hold and the conclusion is not
automatic.** The exact oracles, including the one for in-searches, meet the specifications on the digraph with one
edge, and the theorem gives a program that outputs its bridges with probability at least `2/3`. -/
theorem content_theorem3_array :
    exp (perfectAns oneEdge) (bridgeProg 1 (1 / (12 * (Fintype.card (Fin 2) : ℝ))) (fun w => (inDeg oneEdge w : ℝ))
        (rAmp (Fintype.card (Fin 2))) (2 * Fintype.card (Fin 2)) 0)
      (fun o => if (∀ u v, o.1 v = some u ↔ IsBridge oneEdge 0 u v) ∧
          (o.2 : ℝ) ≤ thetaBridgeArray oneEdge 1 1 1 then 0 else 1) ≤ 1 / 3 := by
  convert theorem3_bridges_array (V := Fin 2) (E := oneEdge) (by simp) 0 zero_le_one zero_le_one zero_le_one
    (perfect_searchSpec _ _ zero_le_one) (perfect_minSpec _ (by positivity))
    (perfect_isearchSpec _ _ zero_le_one) using 3 <;> congr!

open Classical in
/-- **Theorem 3, bridges of a flow graph, matrix model**, on the same instance. -/
theorem content_theorem3_matrix :
    exp (perfectAns oneEdge) (bridgeProg 1 (1 / (12 * (Fintype.card (Fin 2) : ℝ)))
        (fun _ => (Fintype.card (Fin 2) : ℝ)) (rAmp (Fintype.card (Fin 2))) (2 * Fintype.card (Fin 2)) 0)
      (fun o => if (∀ u v, o.1 v = some u ↔ IsBridge oneEdge 0 u v) ∧
          (o.2 : ℝ) ≤ thetaBridgeMatrix (Fin 2) 1 1 1 then 0 else 1) ≤ 1 / 3 := by
  convert theorem3_bridges_matrix (V := Fin 2) (E := oneEdge) (by simp) 0 zero_le_one zero_le_one zero_le_one
    (perfect_searchSpec _ _ zero_le_one) (perfect_minSpec _ (by positivity))
    (perfect_isearchSpec _ _ zero_le_one) using 3 <;> congr!

open Classical in
/-- A wrong program, which reports no bridge, fails the event of Theorem 3 with probability one on the digraph
with one edge, whose only edge is a bridge. -/
theorem content_wrong_bridge_program (θ : ℝ) :
    exp (perfectAns oneEdge)
      (Prog.pure ((fun _ => none), 0) : DProg (Fin 2) ((Fin 2 → Option (Fin 2)) × ℕ))
      (fun o => if (∀ u v, o.1 v = some u ↔ IsBridge oneEdge 0 u v) ∧ (o.2 : ℝ) ≤ θ then 0 else 1) = 1 := by
  have : ¬ (∀ u v, (none : Option (Fin 2)) = some u ↔ IsBridge oneEdge 0 u v) := fun h =>
    by simpa using (h 0 1).mpr oneEdge_bridge
  rw [exp_pure, if_neg (fun h => this h.1)]

end Dominators
