import Targets.Defs

/-!
# T04b: lifting a program over the level queries to the queries of a run

The expected cost of `liftL p` under laws and costs on all queries is the expected cost of `p` under their
restriction to the level queries.
Proof: README, Section 3 (the stages are built from the searches of Section 2).
-/

namespace Targets
open QueryModel QueryModel.Prog CollList

variable {α β γ : Type}

/-- The joint law of output and cost of a lifted program is that of the original program under the restricted
laws and costs. -/
theorem eval_liftL (ans : (q : SQ α β) → PMF (SR α β q)) (cost : SQ α β → ℕ)
    (p : Prog (LQ α) (LR α) γ) :
    eval ans cost (liftL p) = eval (fun q => ans (Sum.inl q)) (fun q => cost (Sum.inl q)) p := by
  induction p with
  | pure x => rfl
  | query q k ih =>
    simp only [liftL, eval]
    congr 1
    funext r
    rw [ih r]

theorem expCost_liftL (ans : (q : SQ α β) → PMF (SR α β q)) (cost : SQ α β → ℕ)
    (p : Prog (LQ α) (LR α) γ) :
    expCost ans cost (liftL p) = expCost (fun q => ans (Sum.inl q)) (fun q => cost (Sum.inl q)) p := by
  unfold expCost
  rw [eval_liftL]

theorem CostLE_liftL (cost : SQ α β → ℕ) (p : Prog (LQ α) (LR α) γ) (n : ℕ)
    (h : CostLE (fun q => cost (Sum.inl q)) p n) : CostLE cost (liftL p) n := by
  induction h with
  | pure a n => exact CostLE.pure a n
  | query q k n hq hk ih => exact CostLE.query (Sum.inl q) _ n hq ih

/-- Non-vacuity: a lifted pure program has cost zero. -/
theorem liftL_content (ans : (q : SQ ℕ ℕ) → PMF (SR ℕ ℕ q)) (cost : SQ ℕ ℕ → ℕ) :
    expCost ans cost (liftL (Prog.pure 5 : Prog (LQ ℕ) (LR ℕ) ℕ)) = 0 := by
  rw [expCost_liftL]
  exact expCost_pure _ _ _

/-- Failing case: the cost of the lifted one-query program is not zero when the level query has cost one. -/
theorem liftL_needs_levelcost :
    ∃ (ans : (q : SQ ℕ ℕ) → PMF (SR ℕ ℕ q)) (cost : SQ ℕ ℕ → ℕ),
      expCost ans cost (liftL (Prog.query (⟨∅, 0, 0⟩ : LQ ℕ) (fun _ => Prog.pure 0) :
        Prog (LQ ℕ) (LR ℕ) ℕ)) ≠ 0 := by
  refine ⟨fun q => match q with
    | .inl _ => PMF.pure (none : Option (Finset ℕ))
    | .inr (.test _ _) => PMF.pure true
    | .inr (.setup _) => PMF.pure ()
    | .inr (.recover _ _) => PMF.pure (∅ : Finset ℕ)
    | .inr .scan => PMF.pure (), fun _ => 1, ?_⟩
  rw [expCost_liftL]
  unfold expCost
  intro h
  have h1 := (ENNReal.tsum_eq_zero.1 h) (0, 1)
  simp [eval] at h1

end Targets
