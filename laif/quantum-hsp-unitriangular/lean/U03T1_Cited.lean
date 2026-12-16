import Mathlib
import U03T1_Solve

/-!
# Cited statements and the cost-carrying procedure type

Three results of other papers enter as named hypotheses (`CitedR`, `CitedB`, `CitedQ`). A `Box`
is a randomized procedure together with declared worst-case bounds on queries and further gates.
-/

namespace UnitriHSP
open U03T1
variable {p : ℕ} [Fact p.Prime]

/-- A randomized procedure with declared worst-case numbers of queries and further gates. -/
structure Box (α : Type) where
  law : Law α
  q : ℝ
  g : ℝ

/-- `λ = log₂ p`. -/
noncomputable def lam (p : ℕ) : ℝ := Real.logb 2 p

/-- Output of the reduction stage. -/
inductive RedOut (p : ℕ) [Fact p.Prime]
  | done (L : List (U4 p))
  | cyc
  | pair (h1 : U4 p)

/-- The known part `H ∩ K` announced by the stage. -/
def RedOut.known : RedOut p → Subgroup (U4 p)
  | .done _ => ⊤
  | .cyc => ⊥
  | .pair h1 => Subgroup.zpowers h1

/-- Generators of the known part. -/
def RedOut.gens : RedOut p → List (U4 p)
  | .done L => L
  | .cyc => []
  | .pair h1 => [h1]

/-- The guarantee of a correct stage output for the hidden subgroup `H`. -/
def RedCorrect (H : Subgroup (U4 p)) : RedOut p → Prop
  | .done L => Subgroup.closure {x | x ∈ L} = H
  | .cyc => H ⊓ Kgrp p = ⊥ ∧ Nat.card H ≤ p
  | .pair h1 => h1.b1 = 0 ∧ h1.z = 0 ∧ h1.c2 = 0 ∧ h1 ≠ 1 ∧ H ⊓ Kgrp p = Subgroup.zpowers h1 ∧
      Nat.card H ≤ p ^ 2

/-- The three directions used: `(1,0)`, `(0,1)`, `(1,1)`. -/
def AxisOrDiag (u w : ZMod p) : Prop := (u = 1 ∧ w = 0) ∨ (u = 0 ∧ w = 1) ∨ (u = 1 ∧ w = 1)

/-- [1, Proposition 2 with Section 4.4 and Propositions 3, 5, 6, 7, 8]: for every prime `p ≥ 5` there is
a procedure that, for every oracle hiding some `H ≤ U₄(F_p)`, makes at most `cR λ^kR` queries and
`cR λ^kR` further gates and outputs, with probability at least `9/10`, either generators of `H`, or the
tag `cyc` with `H ∩ K = 1` and `|H| ≤ p`, or the tag `pair h1` with `h1 ∈ U₄'` nontrivial,
`H ∩ K = ⟨h1⟩` and `|H| ≤ p²`. The label length obeys `m ≤ cm λ^km`. -/
def CitedR (cm km cR kR : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ m : ℕ, (m : ℝ) ≤ cm * lam p ^ km →
    ∃ red : (U4 p → (Fin m → Bool)) → Box (RedOut p),
      (∀ f, (red f).q ≤ cR * lam p ^ kR ∧ (red f).g ≤ cR * lam p ^ kR) ∧
      ∀ f H, Hides f H → 9 / 10 ≤ (red f).law.pr (RedCorrect H)

/-- [2, Theorem 6] for rank four: for every prime `p` and the three actions `M_δ` there is a procedure
for the hidden subgroup problem in `F_p⁴ ⋊_{M_δ} Z_p`, with at most `u ≤ cB λ^kB` queries and
`u` further gates, that outputs at most `u` generators of the hidden subgroup with probability `≥ 2/3`. -/
def CitedB (cm km cB kB : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ m : ℕ, (m : ℝ) ≤ cm * lam p ^ km →
    ∀ (u w : ZMod p), AxisOrDiag u w →
      ∃ (W : (Gd p u w → (Fin m → Bool)) → Box (List (Gd p u w))) (uu : ℕ),
        1 ≤ uu ∧ (uu : ℝ) ≤ cB * lam p ^ kB ∧ (∀ g, (W g).q ≤ uu ∧ (W g).g ≤ uu) ∧
        SolverSpec (fun g => (W g).law) uu

/-- [4, Theorem 3]: search with unknown success probability. For a circuit `A` on `n` basis states
with `w i` the probability that the flag is set given register value `i`, and `a = (Σ w i) / n > 0`,
the search halts with a measured good state, after `N` applications of `A` or `A⁻¹` with
`E[N] ≤ C / √a`, and the measured register value has `w i ≠ 0` (the measured state lies in the span of the good
and bad parts of `A|0⟩`). -/
def CitedQ (C : ℝ) : Prop :=
  1 ≤ C ∧ ∃ qs : ∀ n : ℕ, NeZero n → (Fin n → ℝ) → Law (ℕ × Fin n),
    ∀ (n : ℕ) (hn : NeZero n) (w : Fin n → ℝ), (∀ i, 0 ≤ w i ∧ w i ≤ 1) → 0 < (∑ i, w i) / n →
      (qs n hn w).avg (fun z => (z.1 : ℝ)) ≤ C / Real.sqrt ((∑ i, w i) / n) ∧
      (qs n hn w).pr (fun z => w z.2 = 0) = 0

end UnitriHSP
