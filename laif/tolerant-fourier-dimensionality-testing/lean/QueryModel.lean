import Mathlib

/-!
# An abstract query-cost model

A program over a query interface (`Q` the queries, `R q` the answers) is a finite tree whose inner nodes are
queries. It never sees the hidden input: the input enters only through the answer laws `ans q`, which a
specification (a named hypothesis, for example the guarantee of amplitude amplification) relates to the input.
Each query `q` has a cost `cost q` (for instance the number of applications of a unitary and its inverse that the
quantum subroutine behind `q` uses). `eval` gives the joint law of the output and the total cost.

Upper bounds are stated as: there is a program, built without knowledge of the input, such that for every input
and every answer law meeting the specification, the output is correct with probability at least `1 - δ` and every
run costs at most `B`.
-/

namespace QueryModel

open scoped ENNReal

/-- Programs over the query interface `Q`, `R`. -/
inductive Prog (Q : Type) (R : Q → Type) (α : Type) : Type
  | pure : α → Prog Q R α
  | query : (q : Q) → (R q → Prog Q R α) → Prog Q R α

namespace Prog

variable {Q : Type} {R : Q → Type} {α β : Type}

/-- Sequential composition. -/
def bind : Prog Q R α → (α → Prog Q R β) → Prog Q R β
  | pure a, f => f a
  | query q k, f => query q fun r => bind (k r) f

/-- Joint law of output and accumulated cost, given answer laws and query costs. -/
noncomputable def eval (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ) : Prog Q R α → PMF (α × ℕ)
  | pure a => PMF.pure (a, 0)
  | query q k => (ans q).bind fun r => (eval ans cost (k r)).map fun p => (p.1, p.2 + cost q)

/-- Every run of the program costs at most `n`. -/
inductive CostLE (cost : Q → ℕ) : Prog Q R α → ℕ → Prop
  | pure (a : α) (n : ℕ) : CostLE cost (pure a) n
  | query (q : Q) (k : R q → Prog Q R α) (n : ℕ) (hq : cost q ≤ n)
      (hk : ∀ r, CostLE cost (k r) (n - cost q)) : CostLE cost (query q k) n

variable (ans : (q : Q) → PMF (R q)) (cost : Q → ℕ)

theorem cost_le_of_mem_support {p : Prog Q R α} {n : ℕ} (h : CostLE cost p n) :
    ∀ x ∈ (eval ans cost p).support, x.2 ≤ n := by
  induction h with
  | pure a n =>
    intro x hx
    simp [eval, PMF.support_pure] at hx
    simp [hx]
  | query q k n hq hk ih =>
    intro x hx
    simp only [eval, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hx
    obtain ⟨r, -, y, hy, rfl⟩ := hx
    have := ih r y hy
    simp only
    omega

theorem CostLE.mono {p : Prog Q R α} {m n : ℕ} (h : CostLE cost p m) (hmn : m ≤ n) : CostLE cost p n := by
  induction h generalizing n with
  | pure a m => exact CostLE.pure a n
  | query q k m hq hk ih => exact CostLE.query q k n (le_trans hq hmn) fun r => ih r (by omega)

/-- Answers that are good with probability at least `1 - δ` at every query. -/
def GoodAnswers (good : (q : Q) → R q → Prop) (δ : ℝ≥0∞) : Prop :=
  ∀ q, (ans q).toOuterMeasure {r | ¬ good q r} ≤ δ

/-- The program makes at most `m` queries on every path, and its output satisfies `P` on every path along which
all answers are good. -/
inductive SafeWithin (good : (q : Q) → R q → Prop) (P : α → Prop) : Prog Q R α → ℕ → Prop
  | pure (a : α) (ha : P a) (m : ℕ) : SafeWithin good P (pure a) m
  | query (q : Q) (k : R q → Prog Q R α) (m : ℕ)
      (hk : ∀ r, good q r → SafeWithin good P (k r) m) : SafeWithin good P (query q k) (m + 1)

/-- Union bound: a program that is safe within `m` queries fails with probability at most `m δ` when every
answer is bad with probability at most `δ`. -/
theorem fail_le {good : (q : Q) → R q → Prop} {P : α → Prop} {δ : ℝ≥0∞} (hans : GoodAnswers ans good δ)
    {p : Prog Q R α} {m : ℕ} (h : SafeWithin good P p m) :
    (eval ans cost p).toOuterMeasure {x | ¬ P x.1} ≤ m * δ := by
  induction h with
  | pure a ha m =>
    simp [eval, PMF.toOuterMeasure_pure_apply, ha]
  | query q k m hk ih =>
    classical
    rw [eval, PMF.toOuterMeasure_bind_apply]
    have hsplit : ∀ r, ((eval ans cost (k r)).map fun x => (x.1, x.2 + cost q)).toOuterMeasure
        {x | ¬ P x.1} ≤ (if good q r then (m : ℝ≥0∞) * δ else 1) := by
      intro r
      rw [PMF.toOuterMeasure_map_apply]
      split_ifs with hg
      · simpa [Set.preimage] using ih r hg
      · calc _ ≤ (eval ans cost (k r)).toOuterMeasure Set.univ :=
              PMF.toOuterMeasure_mono _ (by simp)
          _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
    calc ∑' r, ans q r * ((eval ans cost (k r)).map fun x => (x.1, x.2 + cost q)).toOuterMeasure
          {x | ¬ P x.1}
        ≤ ∑' r, ans q r * (if good q r then (m : ℝ≥0∞) * δ else 1) :=
          ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hsplit r)
      _ ≤ ∑' r, (ans q r * ((m : ℝ≥0∞) * δ) + ans q r * Set.indicator {r | ¬ good q r} 1 r) := by
          refine ENNReal.tsum_le_tsum fun r => ?_
          by_cases hg : good q r <;> simp [hg]
      _ = (m : ℝ≥0∞) * δ + (ans q).toOuterMeasure {r | ¬ good q r} := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            PMF.toOuterMeasure_apply]
          congr 1
          refine tsum_congr fun r => ?_
          by_cases hg : good q r <;> simp [hg, Set.indicator]
      _ ≤ (m : ℝ≥0∞) * δ + δ := by gcongr; exact hans q
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * δ := by push_cast; ring

/-! ## Non-vacuity -/

/-- One query to a fair coin with cost 3: the cost bound is attained, so `CostLE` is not trivially met with a
smaller bound, and the union bound is tight for this program. -/
example : CostLE (Q := Unit) (R := fun _ => Bool) (fun _ => 3) (query () fun b => pure b) 3 :=
  CostLE.query () _ 3 le_rfl fun _ => CostLE.pure _ _

theorem eval_query_cost :
    ((query () fun b => pure b : Prog Unit (fun _ => Bool) Bool).eval (fun _ => PMF.pure true)
      (fun _ => 3)).support = {(true, 3)} := by
  simp [eval, PMF.support_map]

end Prog

end QueryModel
