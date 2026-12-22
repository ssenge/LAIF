import QueryModel

/-!
# Ideal first-difference procedures (the classical side of Lemma 2)

The trie walk of Lemma 2 is a classical adaptive procedure whose steps are first-difference searches against a
known string and single-letter reads. Here the procedure is a `QueryModel.Prog` over these two kinds of steps,
answered truthfully by `idealAns`. Its cost is the sum over the steps of the cost of the step on its answer: a
first-difference search that finds the first difference at gap `g` costs `rt g = ⌊√g⌋ + 1`, a letter read costs `1`.
This answer-dependent cost is the input-dependent cost that the cited composition theorems add up.

* `FDQ β`: the steps. `fd z p₀` searches the first `p ∈ [p₀, |z|)` with `p ≥ U` or `u p ≠ z[p]`; `letter p` reads `u p`.
* `idealAns u U`: the true answer of every step for the string `u` of length `U`.
* `IdealCost p n`: on every branch of `p`, the costs of the steps add up to at most `n`.
-/

namespace DictMatch

open QueryModel

/-- Integer square-root cost of a search over a gap of length `g`. -/
def rt (g : ℕ) : ℕ := Nat.sqrt g + 1

/-- The steps of an ideal first-difference procedure on a string over `β`. -/
inductive FDQ (β : Type) : Type
  | fd (z : List β) (p₀ : ℕ) : FDQ β
  | letter (p : ℕ) : FDQ β

/-- Answer types: the position of the first difference (or none), and a letter. -/
def FDR (β : Type) : FDQ β → Type
  | .fd _ _ => Option ℕ
  | .letter _ => β

/-- Position `p` is a difference: `p` is past the end of `u` (of length `U`) or `u p ≠ z[p]`. -/
def IsDiff {β : Type} (u : ℕ → β) (U : ℕ) (z : List β) (p : ℕ) : Prop := U ≤ p ∨ z[p]? ≠ some (u p)

open Classical in
/-- The true answers: the first difference of `u` against `z` in `[p₀, |z|)`, and the letters of `u`. -/
noncomputable def idealAns {β : Type} (u : ℕ → β) (U : ℕ) : (q : FDQ β) → FDR β q
  | .fd z p₀ =>
      if h : ∃ p, p₀ ≤ p ∧ p < z.length ∧ IsDiff u U z p then some (Nat.find h) else none
  | .letter p => u p

/-- The cost of a step on its answer. A search with answer `p` costs `rt (min (p + 1 - p₀) (|z| - p₀))`, a search without answer
costs `rt (|z| - p₀)`, a letter read costs `1`. -/
def fdCost {β : Type} : (q : FDQ β) → FDR β q → ℕ
  | .fd z p₀, none => rt (z.length - p₀)
  | .fd z p₀, some p => rt (min (p + 1 - p₀) (z.length - p₀))
  | .letter _, _ => 1

/-- Run a procedure with an oracle that answers every step. -/
def runIdeal {β α : Type} (o : (q : FDQ β) → FDR β q) : Prog (FDQ β) (FDR β) α → α
  | .pure a => a
  | .query q k => runIdeal o (k (o q))

/-- On every branch of the procedure, the step costs add up to at most `n`. -/
inductive IdealCost {β α : Type} : Prog (FDQ β) (FDR β) α → ℕ → Prop
  | pure (a : α) (n : ℕ) : IdealCost (.pure a) n
  | query (q : FDQ β) (k : FDR β q → Prog (FDQ β) (FDR β) α) (n : ℕ)
      (hq : ∀ r, fdCost q r ≤ n) (hk : ∀ r, IdealCost (k r) (n - fdCost q r)) : IdealCost (.query q k) n

end DictMatch
