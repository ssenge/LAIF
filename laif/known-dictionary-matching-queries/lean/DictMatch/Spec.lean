import DictMatch.Decide
import DictMatch.IdealModel

/-!
# The query interface of Theorem 1 and the cited subroutines as hypotheses

The algorithm sees the text `x` only through the answers of the cited subroutines, each of which is one query of
`Q0`, and through the bounded-error search over blocks of `Q1`. A subroutine is described by a `def ... : Prop`
about the answer laws and the costs of its queries:

* `KothariSpec`: oracle identification [2, Proposition 2 and Theorem 2], on `L`-letter strings over an alphabet
  of `σ` letters, written in binary with `κ = ⌈log₂ σ⌉` bits per letter.
* `BBHTSpec`: search for a mismatch [3].
* `DurrHoyerSpec`: the largest or least position of a range with a given property [4].
* `ComposeSpec`: a sequence of first-difference searches [2, Theorem 6] composed with input-dependent costs [2,
  Section 3.3, Theorems 4 and 5] and [9]: an ideal procedure `P` whose steps cost `IdealCost P W` in total is
  answered correctly with the stated error and at cost `c W`.
* `SearchSpec`: search over `K` items with a bounded-error test of cost `B` [5].
-/

namespace DictMatch

open QueryModel Classical
open scoped ENNReal

/-- The queries of the block decision. -/
inductive Q0 (α : Type) : Type
  | ident (Z : Finset (List α)) (s L : ℕ)
  | verify (s : ℕ) (M : List α)
  | lastBreak (q lo hi : ℕ)
  | firstBreak (q lo hi : ℕ)
  | walk (rev : Bool) (start U W : ℕ) (P : Prog (FDQ α) (FDR α) (List α))

/-- The answer types of the queries of the block decision. -/
def R0 (α : Type) : Q0 α → Type
  | .ident .. => List α
  | .verify .. => Bool
  | .lastBreak .. => Option ℕ
  | .firstBreak .. => Option ℕ
  | .walk .. => List α

/-- The queries of the whole algorithm: block decision queries and the search over blocks. -/
inductive Q1 (α : Type) : Type
  | base (q : Q0 α)
  | search (K B : ℕ) (test : ℕ → Prog (Q0 α) (R0 α) Bool)

/-- The answer types of the queries of the whole algorithm. -/
def R1 (α : Type) : Q1 α → Type
  | .base q => R0 α q
  | .search .. => Option ℕ

variable {α : Type} [Inhabited α]

/-- The string read by a `walk` query: `x[start + p]` or, reversed, `x[start - p]`. -/
def uOf (x : ℕ → α) (rev : Bool) (start : ℕ) : ℕ → α := fun p => if rev then x (start - p) else x (start + p)

/-- `r` is the largest `j ∈ [lo, hi)` with `x j ≠ x (j + q)`, or `none` if there is none. -/
def IsLastBreak (x : ℕ → α) (q lo hi : ℕ) : Option ℕ → Prop
  | some j => lo ≤ j ∧ j < hi ∧ x j ≠ x (j + q) ∧ ∀ j', j < j' → j' < hi → x j' = x (j' + q)
  | none => ∀ j, lo ≤ j → j < hi → x j = x (j + q)

/-- `r` is the least `j ∈ [lo, hi)` with `x j ≠ x (j - q)`, or `none` if there is none. -/
def IsFirstBreak (x : ℕ → α) (q lo hi : ℕ) : Option ℕ → Prop
  | some j => lo ≤ j ∧ j < hi ∧ x j ≠ x (j - q) ∧ ∀ j', lo ≤ j' → j' < j → x j' = x (j' - q)
  | none => ∀ j, lo ≤ j → j < hi → x j = x (j - q)

/-- The correct answers of the block decision queries. -/
def good0 (x : ℕ → α) : (q : Q0 α) → R0 α q → Prop
  | .ident Z s L, r => wnd x s L ∈ Z → r = wnd x s L
  | .verify s M, r => (r = true ↔ wnd x s M.length = M)
  | .lastBreak q lo hi, r => IsLastBreak x q lo hi r
  | .firstBreak q lo hi, r => IsFirstBreak x q lo hi r
  | .walk rev start U W P, r => IdealCost P W → r = runIdeal (idealAns (uOf x rev start) U) P

/-- The bound of [2, Theorem 2] on `N`-bit strings from a set of `d` strings, for `d > N`, and the bound `√d` of
[2, Proposition 2] for `d ≤ N`. -/
noncomputable def identBound (N d : ℕ) : ℝ :=
  if d ≤ N then Real.sqrt d
  else Real.sqrt (N * Real.logb 2 d / (Real.logb 2 (N / Real.logb 2 d) + 1))

/-- Bits per letter. -/
def kappa (α : Type) [Fintype α] : ℕ := Nat.clog 2 (Fintype.card α)

section specs

variable [Fintype α]

/-- [2, Proposition 2, Theorem 2]: identification of an `L`-letter string among at most `d` candidates, with error
at most `ε`, in at most `c · identBound (L κ) d` queries; the bound holds for every `d` that is at least the number
of candidates and at most `2^(Lκ)`. -/
def KothariSpec (c : ℕ) (ε : ℝ≥0∞) (x : ℕ → α) (ans : (q : Q0 α) → PMF (R0 α q)) (cost : Q0 α → ℕ) : Prop :=
  ∀ Z s L, (ans (.ident Z s L)).toOuterMeasure {r | ¬ good0 x (.ident Z s L) r} ≤ ε ∧
    ((∀ z ∈ Z, z.length = L) → ∀ d, Z.card ≤ d → d ≤ 2 ^ (L * kappa α) →
      (cost (.ident Z s L) : ℝ) ≤ c * identBound (L * kappa α) d)

/-- [3]: search for a mismatch among `|M|` positions. -/
def BBHTSpec (c : ℕ) (ε : ℝ≥0∞) (x : ℕ → α) (ans : (q : Q0 α) → PMF (R0 α q)) (cost : Q0 α → ℕ) : Prop :=
  ∀ s M, (ans (.verify s M)).toOuterMeasure {r | ¬ good0 x (.verify s M) r} ≤ ε ∧
    cost (.verify s M) ≤ c * (Nat.sqrt M.length + 1)

/-- [4]: the largest or least break of a range of `hi - lo` positions. -/
def DurrHoyerSpec (c : ℕ) (ε : ℝ≥0∞) (x : ℕ → α) (ans : (q : Q0 α) → PMF (R0 α q)) (cost : Q0 α → ℕ) : Prop :=
  (∀ q lo hi, (ans (.lastBreak q lo hi)).toOuterMeasure {r | ¬ good0 x (.lastBreak q lo hi) r} ≤ ε ∧
    cost (.lastBreak q lo hi) ≤ c * (Nat.sqrt (hi - lo) + 1)) ∧
  (∀ q lo hi, (ans (.firstBreak q lo hi)).toOuterMeasure {r | ¬ good0 x (.firstBreak q lo hi) r} ≤ ε ∧
    cost (.firstBreak q lo hi) ≤ c * (Nat.sqrt (hi - lo) + 1))

/-- [2, Theorem 6, Section 3.3, Theorems 4 and 5], [9]: an ideal first-difference procedure of total cost `W` is
carried out with error at most `ε` and at most `c W` queries. -/
def ComposeSpec (c : ℕ) (ε : ℝ≥0∞) (x : ℕ → α) (ans : (q : Q0 α) → PMF (R0 α q)) (cost : Q0 α → ℕ) : Prop :=
  ∀ rev start U W P, (ans (.walk rev start U W P)).toOuterMeasure {r | ¬ good0 x (.walk rev start U W P) r} ≤ ε ∧
    cost (.walk rev start U W P) ≤ c * W

/-- A block of starts `[b, b + w)` contains the start of an occurrence of a pattern of `D`. -/
def BlockHas (x : ℕ → α) (m n : ℕ) (D : Finset (Fin m → α)) (b : ℕ) : Prop :=
  ∃ t, b ≤ t ∧ t < b + blockW m ∧ t + m ≤ n ∧ ∃ y ∈ D, OccAt x (pat y) m t

/-- The correct answers of the search over `K` blocks (the `j`-th block starts at `j w`). -/
def GoodSearch (x : ℕ → α) (m n : ℕ) (D : Finset (Fin m → α)) (K : ℕ) : Option ℕ → Prop
  | some j => j < K ∧ BlockHas x m n D (j * blockW m)
  | none => ∀ j < K, ¬ BlockHas x m n D (j * blockW m)

/-- [5]: search over `K` blocks with a bounded-error test of at most `B` queries and error at most `εt` finds a
block with an occurrence with error at most `εs`, with at most `c (√K + 1) B` queries. The answer laws and costs
of the tests are those of the base queries. -/
def SearchSpec (c : ℕ) (εt εs : ℝ≥0∞) (x : ℕ → α) (m n : ℕ) (D : Finset (Fin m → α))
    (ans : (q : Q1 α) → PMF (R1 α q)) (cost : Q1 α → ℕ) : Prop :=
  ∀ K B (test : ℕ → Prog (Q0 α) (R0 α) Bool),
    (∀ j < K, Prog.CostLE (fun q => cost (.base q)) (test j) B ∧
      (Prog.eval (fun q => ans (.base q)) (fun q => cost (.base q)) (test j)).toOuterMeasure
        {r | r.1 ≠ decide (BlockHas x m n D (j * blockW m))} ≤ εt) →
    (ans (.search K B test)).toOuterMeasure {r | ¬ GoodSearch x m n D K r} ≤ εs ∧
      cost (.search K B test) ≤ c * (Nat.sqrt K + 1) * B

end specs

end DictMatch
