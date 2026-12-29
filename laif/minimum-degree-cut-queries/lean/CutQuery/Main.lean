import CutQuery.Content

/-!
# Main statements and axiom check

`mod4_theta` collects the two sides of README Section 11 (item 7): the lower bound for every algorithm and the
upper bound program. Theorem 10 is `modK_bound` (and `modK_bound_min`), Proposition 11 is `modK_upper_bound`
and `modK_upper_bound_four`. `#print axioms` lists the axioms of every new theorem.
-/

namespace CutQuery

/-- README item 7: with answers modulo 4 on simple graphs, `Ω(√n)` queries are necessary (assuming the approximate
degree of `AND`) and `O(√n)` suffice (assuming the specification of minimum finding). -/
theorem mod4_theta (hA : AndApproxDegree) :
    (∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (n : ℕ) [NeZero n] (T : ℕ) (S : Type) [Fintype S] [DecidableEq S] (q : QAlg n T S),
        (∀ A : Weights n, IsSimple A → q.errAt 4 A (minDegree A) ≤ 1 / 3) → c₀ * Real.sqrt n ≤ T + 1) ∧
    (∀ (n : ℕ) [NeZero n] (A : Weights n), IsSimple A → ∀ ans : (q : DQ n) → PMF (DR n q),
        FindSpec A ans → EvalSpec A ans →
        (QueryModel.Prog.eval ans (dqCost n) (degProg n 1)).toOuterMeasure {x | x.1 ≠ minDegree A} ≤ 1 / 4 ∧
        ∀ x ∈ (QueryModel.Prog.eval ans (dqCost n) (degProg n 1)).support,
          (x.2 : ℝ) ≤ 568 * Real.sqrt n + 16) :=
  ⟨mod4_simple_bound hA, fun n _ A hA' ans hf he => mod4_upper_bound A hA' ans hf he⟩

end CutQuery

#print axioms CutQuery.restricted_bound
#print axioms CutQuery.restricted_bound_n
#print axioms CutQuery.restricted_small_sets
#print axioms CutQuery.restricted_small_phase
#print axioms CutQuery.mod4_upper_bound
#print axioms CutQuery.degAlg_errAt
#print axioms CutQuery.degAlg_acc
#print axioms CutQuery.mod4_theta
#print axioms CutQuery.content_restricted
#print axioms CutQuery.content_restricted_conclusion
#print axioms CutQuery.no_zero_query
#print axioms CutQuery.specs_satisfiable
#print axioms CutQuery.pure_program_fails
#print axioms CutQuery.content_upper
#print axioms CutQuery.modK_bound
#print axioms CutQuery.modK_bound_min
#print axioms CutQuery.abs_walsh_le
#print axioms CutQuery.sq_le_edges
#print axioms CutQuery.modK_upper_bound
#print axioms CutQuery.modK_upper_bound_four
#print axioms CutQuery.content_modK
#print axioms CutQuery.content_modK_no_query
#print axioms CutQuery.content_modK_specs
#print axioms CutQuery.content_modK_wrong
#print axioms CutQuery.content_modK_four
