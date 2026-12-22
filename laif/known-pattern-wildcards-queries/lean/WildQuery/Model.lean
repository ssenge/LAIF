import QueryModel
import WildQuery.Comb

/-!
# The query interface for matching a known pattern with wildcards

A text is a map `x : ℕ → α` (the program reads only positions below `n`). The program sees `x` only through the
answers of the primitive subroutines below. Their specifications are the cited results, stated as hypotheses on the
answer laws (`Spec1`, `SearchSpec`). The constant `C` is the common constant of the cited `O(·)` bounds: every
primitive has cost `C` times a square root bound.

* `mism` (search for a mismatch, [2]): are all listed `(position, letter)` pairs equal to the text.
* `ident` (oracle identification, [6, Proposition 2]): which of `w` known strings equals the text on a window.
* `lastMism`, `firstMism` (minimum finding, [7]): the largest or least position of a range where the text differs
  from a given word.
* `anyMatch` (search with bounded-error tests, [4], over tests of the form [2]): which of the listed families of pairs
  all agree with the text.
* `SearchQ` (search over bounded-error tests that are programs, [4]).
-/

namespace WildQuery

open QueryModel QueryModel.Prog
open scoped ENNReal

variable {α : Type}

/-- The cost of a search over `n` items: `⌊√n⌋ + 1 ≥ √n`. -/
def sq (n : ℕ) : ℕ := Nat.sqrt n + 1

/-- Primitive subroutines on the text. -/
inductive Q1 (α : Type) : Type
  | mism (pairs : List (ℕ × α))
  | ident (w s L : ℕ) (win : Fin w → ℕ → α)
  | lastMism (lo hi : ℕ) (W : ℕ → α)
  | firstMism (lo hi : ℕ) (W : ℕ → α)
  | anyMatch (cands : List (List (ℕ × α)))

/-- Answer types of the primitives. -/
def R1 : Q1 α → Type
  | .mism _ => Bool
  | .ident w _ _ _ => Option (Fin w)
  | .lastMism _ _ _ => Option ℕ
  | .firstMism _ _ _ => Option ℕ
  | .anyMatch _ => Option ℕ

/-- The longest list of a family. -/
def maxLen (cands : List (List (ℕ × α))) : ℕ := (cands.map List.length).foldr max 0

/-- Cost of a primitive, with the common constant `C`. -/
def cost1 (C : ℕ) : Q1 α → ℕ
  | .mism pairs => C * sq pairs.length
  | .ident w _ _ _ => C * sq w
  | .lastMism lo hi _ => C * sq (hi - lo)
  | .firstMism lo hi _ => C * sq (hi - lo)
  | .anyMatch cands => C * sq cands.length * sq (maxLen cands)

/-- Truthful answers of the primitives on the text `x`. -/
def good1 (x : ℕ → α) : (q : Q1 α) → R1 q → Prop
  | .mism pairs, r => (r : Bool) = true ↔ ∃ p ∈ pairs, x p.1 ≠ p.2
  | .ident _ s L win, r =>
      (∃ i, ∀ j < L, x (s + j) = win i j) → ∃ i, (r : Option _) = some i ∧ ∀ j < L, x (s + j) = win i j
  | .lastMism lo hi W, r =>
      match (r : Option ℕ) with
      | none => ∀ j, lo ≤ j → j < hi → x j = W j
      | some j => lo ≤ j ∧ j < hi ∧ x j ≠ W j ∧ ∀ j', j < j' → j' < hi → x j' = W j'
  | .firstMism lo hi W, r =>
      match (r : Option ℕ) with
      | none => ∀ j, lo ≤ j → j < hi → x j = W j
      | some j => lo ≤ j ∧ j < hi ∧ x j ≠ W j ∧ ∀ j', lo ≤ j' → j' < j → x j' = W j'
  | .anyMatch cands, r =>
      match (r : Option ℕ) with
      | none => ∀ c ∈ cands, ∃ p ∈ c, x p.1 ≠ p.2
      | some i => ∃ c, cands[i]? = some c ∧ ∀ p ∈ c, x p.1 = p.2

/-- Specification of the primitives (the cited results [2], [4], [6], [7] with error `1/50`): every query is
answered truthfully with probability at least `49/50`. -/
def Spec1 (ans1 : (q : Q1 α) → PMF (R1 q)) (x : ℕ → α) : Prop :=
  GoodAnswers ans1 (good1 x) (1 / 50)

/-- A search over bounded-error tests that are programs over the primitives. -/
structure SearchQ (α : Type) where
  N : ℕ
  T : ℕ
  tests : Fin N → Prog (Q1 α) R1 (Option ℕ)

/-- The two-level interface: primitives and searches over programs. -/
abbrev Q2 (α : Type) : Type := Q1 α ⊕ SearchQ α

/-- Answer types of the two-level interface. -/
def R2 : Q2 α → Type
  | .inl q => R1 q
  | .inr s => Option (Fin s.N)

/-- Cost of a query of the two-level interface. -/
def cost2 (C : ℕ) : Q2 α → ℕ
  | .inl q => cost1 C q
  | .inr s => C * sq s.N * s.T

/-- The tests `s.tests` have cost at most `s.T` on every run and decide `b i` with error at most `1/10` (the answer is
`some _` iff `b i`). -/
def TestsAccurate (ans1 : (q : Q1 α) → PMF (R1 q)) (C : ℕ) (s : SearchQ α) (b : Fin s.N → Bool) : Prop :=
  ∀ i, CostLE (cost1 C) (s.tests i) s.T ∧
    (eval ans1 (cost1 C) (s.tests i)).toOuterMeasure {y | y.1.isSome ≠ b i} ≤ 1 / 10

/-- A search answer is good for `b`: an index is returned only if its test is positive, and `none` only if all are
negative. -/
def SearchGood {N : ℕ} (b : Fin N → Bool) (r : Option (Fin N)) : Prop :=
  (∀ i, r = some i → b i = true) ∧ (r = none → ∀ i, b i = false)

/-- Specification of the search over bounded-error tests [4]: if the tests decide `b` with error at most `1/10` and
cost at most `T`, the search returns a good answer with probability at least `49/50`. -/
def SearchSpec (ans1 : (q : Q1 α) → PMF (R1 q)) (C : ℕ) (ans2 : (q : Q2 α) → PMF (R2 q)) : Prop :=
  ∀ (s : SearchQ α) (b : Fin s.N → Bool), TestsAccurate ans1 C s b →
    (ans2 (.inr s)).toOuterMeasure {r | ¬ SearchGood b (r : Option (Fin s.N))} ≤ 1 / 50

/-! ## Lifting programs -/

/-- A program over the primitives as a program over the two-level interface. -/
def Prog.lift : Prog (Q1 α) R1 β → Prog (Q2 α) R2 β
  | .pure a => .pure a
  | .query q k => .query (Sum.inl q) fun r => Prog.lift (k r)

theorem costLE_lift (C : ℕ) {p : Prog (Q1 α) R1 β} {n : ℕ} (h : CostLE (cost1 C) p n) :
    CostLE (cost2 C) (Prog.lift p) n := by
  induction h with
  | pure a n => exact CostLE.pure a n
  | query q k n hq hk ih => exact CostLE.query (Sum.inl q) _ n hq ih

/-- The goodness predicate of the two-level interface: truthful primitives, no constraint on searches. -/
def good2 (x : ℕ → α) : (q : Q2 α) → R2 q → Prop
  | .inl q, r => good1 x q r
  | .inr _, _ => True

theorem safe_lift (x : ℕ → α) {P : β → Prop} {p : Prog (Q1 α) R1 β} {m : ℕ}
    (h : SafeWithin (good1 x) P p m) : SafeWithin (good2 x) P (Prog.lift p) m := by
  induction h with
  | pure a ha m => exact SafeWithin.pure a ha m
  | query q k m hk ih => exact SafeWithin.query (Sum.inl q) _ m ih

end WildQuery
