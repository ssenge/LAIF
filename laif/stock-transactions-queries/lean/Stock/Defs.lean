import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Stock.Basic

/-!
# The value `f(t)`: best profit of at most `t` disjoint transactions

Days are `0, …, n - 1` (the README's `1, …, n`), prices `x : ℕ → ℤ`. A transaction is a pair `(i, j)`
(buy at day `i`, sell at day `j`). A list of transactions is valid when the days
`i₁, j₁, i₂, j₂, …` are strictly increasing and below `n`.
-/

namespace Stock

/-- The days `i₁, j₁, i₂, j₂, …` of a list of transactions. -/
def days (L : List (ℕ × ℕ)) : List ℕ := L.flatMap fun p => [p.1, p.2]

/-- A list of disjoint transactions inside days `0, …, n - 1` with `i₁ < j₁ < i₂ < j₂ < ⋯`. -/
def Valid (n : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (days L).Pairwise (· < ·) ∧ ∀ d ∈ days L, d < n

/-- Total profit `∑ (x_j - x_i)`. -/
def profit (x : ℕ → ℤ) (L : List (ℕ × ℕ)) : ℤ := (L.map fun p => x p.2 - x p.1).sum

/-- `v` is attained by at most `t` valid transactions. -/
def Attains (x : ℕ → ℤ) (n t : ℕ) (v : ℤ) : Prop :=
  ∃ L, Valid n L ∧ L.length ≤ t ∧ profit x L = v

/-- `f(t)`: the largest total profit of at most `t` disjoint transactions on days `0, …, n - 1`. -/
noncomputable def fval (x : ℕ → ℤ) (n t : ℕ) : ℤ := sSup {v | Attains x n t v}

/-- Price of the bits `b`: `0, b₀, 0, b₁, …` (README, Theorem 2). -/
def enc (b : ℕ → ℤ) (d : ℕ) : ℤ := if d % 2 = 1 then b (d / 2) else 0

lemma days_nil : days [] = [] := rfl
lemma days_cons (a : ℕ × ℕ) (L : List (ℕ × ℕ)) : days (a :: L) = a.1 :: a.2 :: days L := by
  simp [days]

lemma mem_days {L : List (ℕ × ℕ)} {d : ℕ} : d ∈ days L ↔ ∃ a ∈ L, d = a.1 ∨ d = a.2 := by
  simp [days, eq_comm]

end Stock
