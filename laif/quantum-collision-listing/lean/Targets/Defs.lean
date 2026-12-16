import Mathlib
import CollListFix

/-!
# Shared definitions of the units of the collision-listing targets

Definitions only (no statements to prove). Programs are trees over a query interface as in `QueryModel`.
`stageWalk` is the chain of searches of one stage of Theorem 1: each search is run on the current domain with the
current subset size, the extraction `X` that it returns is removed together with all elements sharing a value with
`X` (Lemma 4), and the subset size is reset to `r` when it drops below `r/2`.
-/

namespace Targets

open CollList QueryModel QueryModel.Prog

section Walk

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The subset size after an extraction `X`: `s - |X|`, set up again with `r` elements when it is below `r/2`. -/
def nextSize (r s : ℕ) (X : Finset α) : ℕ := if 2 * (s - X.card) < r then r else s - X.card

/-- One stage: at most `k` successful searches, started with subset size `s`, with `fuel` levels per search.
The stage stops when a search returns nothing or when the domain has fewer than `n0 / 2` elements. -/
def stageWalk (f : α → β) (n0 r fuel : ℕ) : ℕ → ℕ → Finset α → Prog (LQ α) (LR α) (Finset α)
  | 0, _, D => Prog.pure D
  | k + 1, s, D =>
    if 2 * D.card < n0 then Prog.pure D else
    (searchLoop D s 1 fuel).bind fun o =>
      match o with
      | none => Prog.pure D
      | some X => stageWalk f n0 r fuel k (nextSize r s X) (restrictDom D f X)

/-- Every answer of a level is `none` or the extraction `X(S)` of a marked `s`-subset `S` of the queried domain. -/
def ExtractionSound (f : α → β) (ans : (q : LQ α) → PMF (Option (Finset α))) : Prop :=
  ∀ (D : Finset α) (s i : ℕ) (X : Finset α), 0 < ans ⟨D, s, i⟩ (some X) →
    ∃ S ⊆ D, S.card = s ∧ Marked f S ∧ xset f S = X

end Walk

section Lift

/-- Auxiliary queries of a run: the classical test of a stage, the set-up of the walk, and the search for the
remaining preimages of a value. -/
inductive AQ (α β : Type) where
  | test (D : Finset α) (r : ℕ)
  | setup (r : ℕ)
  | recover (D : Finset α) (u : β)
  | scan

/-- Answers of the auxiliary queries: the test outcome, nothing, and the preimages. -/
def AR (α β : Type) : AQ α β → Type
  | .test _ _ => Bool
  | .setup _ => Unit
  | .recover _ _ => Finset α
  | .scan => Unit

/-- Queries of a whole run: phase-search levels and auxiliary queries. -/
abbrev SQ (α β : Type) := LQ α ⊕ AQ α β

/-- Answer types of the queries of a whole run. -/
def SR (α β : Type) : SQ α β → Type
  | .inl q => LR α q
  | .inr a => AR α β a

/-- A program over the level queries as a program over all queries. -/
def liftL {α β γ : Type} : Prog (LQ α) (LR α) γ → Prog (SQ α β) (SR α β) γ
  | .pure x => .pure x
  | .query q k => .query (.inl q) fun r => liftL (k r)

section Run

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Stage `i` of a run (guess `2^i`, subset size `rr i`, `fz i` levels per search). It does nothing when no class is
left or when fewer than `N/2` elements remain. Otherwise it runs the classical test; when the test passes it sets
up the walk and runs the stage walk with at most `2 * 2^i` successful searches. -/
def stageProg (f : α → β) (N : ℕ) (rr fz : ℕ → ℕ) (i : ℕ) (D : Finset α) :
    Prog (SQ α β) (SR α β) (Finset α) :=
  if (classes D f).card = 0 ∨ 2 * D.card < N then Prog.pure D else
  Prog.query (Sum.inr (AQ.test D (rr i))) fun (ok : Bool) =>
    if ok then
      Prog.query (Sum.inr (AQ.setup (rr i))) fun (_ : Unit) =>
        liftL (stageWalk f N (rr i) (fz i) (2 * 2 ^ i) (rr i) D)
    else Prog.pure D

/-- The ending of a run: if a class is left, read the whole function. -/
def finishProg (f : α → β) (D : Finset α) : Prog (SQ α β) (SR α β) (Finset α) :=
  if (classes D f).card = 0 then Prog.pure D else
  Prog.query (Sum.inr (AQ.scan)) fun (_ : Unit) => Prog.pure ∅

/-- Search for the remaining preimages of the value `u` (the whole preimage is in the answer). -/
def recoverProg [Fintype α] (u : β) (y : Finset α) : Prog (SQ α β) (SR α β) (Finset α) :=
  Prog.query (Sum.inr (AQ.recover Finset.univ u)) fun (_ : Finset α) => Prog.pure y

/-- Search for the remaining preimages of every value of the list, one after the other. -/
def recoverList [Fintype α] : List β → Finset α → Prog (SQ α β) (SR α β) (Finset α)
  | [], y => Prog.pure y
  | u :: us, y => (recoverProg u y).bind (recoverList us)

end Run

end Lift

section RandomFunction

/-- Number of colliding pairs of `f : Fin N → Fin M`. -/
def collPairs {N M : ℕ} (f : Fin N → Fin M) : ℕ :=
  (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ f p.1 = f p.2).card

/-- Number of triples `a < b < c` with equal values. -/
def collTriples {N M : ℕ} (f : Fin N → Fin M) : ℕ :=
  (Finset.univ.filter fun t : Fin N × Fin N × Fin N => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    f t.1 = f t.2.1 ∧ f t.2.1 = f t.2.2).card

/-- Every value of `f` has at most two preimages. -/
def AllPairs {N M : ℕ} (f : Fin N → Fin M) : Prop := ∀ u : Fin M, (Finset.univ.filter fun x => f x = u).card ≤ 2

open Classical in
/-- The uniform probability of an event over all functions `Fin N → Fin M`. -/
noncomputable def probFun (N M : ℕ) (E : (Fin N → Fin M) → Prop) : ℝ :=
  (((Finset.univ : Finset (Fin N → Fin M)).filter fun f => E f).card : ℝ) / (M : ℝ) ^ N

/-- The uniform expectation over all functions `Fin N → Fin M`. -/
noncomputable def expFun (N M : ℕ) (Z : (Fin N → Fin M) → ℝ) : ℝ :=
  (∑ f : Fin N → Fin M, Z f) / (M : ℝ) ^ N

end RandomFunction

end Targets
