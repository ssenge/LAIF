import QueryModel

/-!
# Expected cost in the query model

`expCost` is the expected total cost of the run of a program under the answer laws. Its recursion over queries is
`expCost_query`: the cost of the first query plus the average of the expected cost of the continuations.
-/

namespace QueryModel

open scoped ENNReal

namespace Prog

variable {Q : Type} {R : Q → Type} {α : Type}
variable (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ)

/-- Expected total cost of a run. -/
noncomputable def expCost (p : Prog Q R α) : ℝ≥0∞ :=
  ∑' x : α × ℕ, (eval ans cost p) x * (x.2 : ℝ≥0∞)

theorem expCost_pure (a : α) : expCost ans cost (pure a : Prog Q R α) = 0 := by
  classical
  unfold expCost
  simp only [eval, PMF.pure_apply]
  rw [tsum_eq_single (a, 0)]
  · simp
  · intro b hb; simp [hb]

theorem expCost_query (q : Q) (k : R q → Prog Q R α) :
    expCost ans cost (query q k) = ∑' r, ans q r * ((cost q : ℝ≥0∞) + expCost ans cost (k r)) := by
  classical
  unfold expCost
  simp only [eval, PMF.bind_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  simp_rw [mul_assoc]
  rw [ENNReal.tsum_mul_left]
  congr 1
  simp only [PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  have : ∀ y : α × ℕ, ∑' x : α × ℕ, (if x = (y.1, y.2 + cost q) then (eval ans cost (k r)) y else 0) * (x.2 : ℝ≥0∞)
      = (eval ans cost (k r)) y * ((y.2 : ℝ≥0∞) + cost q) := by
    intro y
    rw [tsum_eq_single (y.1, y.2 + cost q)]
    · simp
    · intro x hx; simp [hx]
  have h2 : (∑' (b : α × ℕ) (a : α × ℕ), (if a = (b.1, b.2 + cost q) then (eval ans cost (k r)) b else 0) * (a.2 : ℝ≥0∞)) =
      ∑' y : α × ℕ, (eval ans cost (k r)) y * ((y.2 : ℝ≥0∞) + cost q) :=
    tsum_congr fun y => by convert this y
  have h3 : ∑' y : α × ℕ, (eval ans cost (k r)) y * ((y.2 : ℝ≥0∞) + cost q) =
      (cost q : ℝ≥0∞) + ∑' x : α × ℕ, (eval ans cost (k r)) x * (x.2 : ℝ≥0∞) := by
    simp_rw [mul_add]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, add_comm]
  refine Eq.trans ?_ h3
  convert h2

end Prog

end QueryModel
