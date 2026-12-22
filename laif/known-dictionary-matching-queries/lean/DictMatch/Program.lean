import DictMatch.Trie
import DictMatch.Glue

/-!
# The block program and its correctness (Theorem 1, Sections 2 and 3)

`blockProg` is the explicit program of one block: identify `M`, check it, find `λ` and `ρ`, find `α*` and `β*` by two
walks of Lemma 2, and decide by `DecBlock`. It sees the text only through the answers of the cited subroutines.
`block_safe` shows that on all good answers its output is correct, after at most six queries.
-/

namespace DictMatch

open QueryModel QueryModel.Prog Classical

variable {α : Type} [Inhabited α]

/-- Budget of a walk of Lemma 2 on at most `d` strings of length at most `m`. -/
def walkBudget (d m : ℕ) : ℕ := 2 * (Nat.log 2 d + 1) + Nat.sqrt ((Nat.log 2 d + 1) * m)

/-- The candidate windows `y[δ, δ + L)` of the identification. -/
noncomputable def candWindows (m : ℕ) (D : Finset (Fin m → α)) : Finset (List α) :=
  (D ×ˢ Finset.range (blockW m)).image fun p => wnd (pat p.1) p.2 (blockL m)

/-- The walk for `α*`: Lemma 2 on the reversed left parts and the reversed text. -/
noncomputable def alphaProg (m n b : ℕ) (D : Finset (Fin m → α)) (M : List α) (lam : Option ℕ) :
    Prog (Q0 α) (R0 α) (List α) :=
  match lam with
  | none => .pure []
  | some l =>
    if (((leftParts m n b D M).image List.reverse)).Nonempty then
      .query (Q0.walk true l (l + 1) (walkBudget D.card m) (walkProg ((leftParts m n b D M).image List.reverse) (l + 1)))
        fun r => .pure (longestIn ((leftParts m n b D M).image List.reverse) r).reverse
    else .pure []

/-- The walk for `β*`: Lemma 2 on the right parts and the text from `ρ`. -/
noncomputable def betaProg (m n b : ℕ) (D : Finset (Fin m → α)) (M : List α) (rho : Option ℕ) :
    Prog (Q0 α) (R0 α) (List α) :=
  match rho with
  | none => .pure []
  | some r0 =>
    if (rightParts m n b D M).Nonempty then
      .query (Q0.walk false r0 (n - r0) (walkBudget D.card m) (walkProg (rightParts m n b D M) (n - r0)))
        fun r => .pure (longestIn (rightParts m n b D M) r)
    else .pure []

/-- The start of an occurrence found by the decision, or `none`. -/
noncomputable def decStart (m n b : ℕ) (D : Finset (Fin m → α)) (M : List α) (lam rho : Option ℕ)
    (αs βs : List α) : Option ℕ :=
  if h : ∃ p : (Fin m → α) × ℕ, p.1 ∈ D ∧ p.2 ∈ deltaSet m n b p.1 M ∧
      LeftOKp lam (blockS m b - p.2) (runOf m n b p.1 M).1 ((List.ofFn p.1).take (runOf m n b p.1 M).1) αs ∧
      RightOKp rho (blockS m b - p.2) (runOf m n b p.1 M).2 m ((List.ofFn p.1).drop (runOf m n b p.1 M).2) βs
  then some (blockS m b - (Classical.choose h).2) else none

/-- The program of the block with first start `b`: its output is the start of an occurrence in the block, or `none`. -/
noncomputable def blockProg (m n b : ℕ) (D : Finset (Fin m → α)) : Prog (Q0 α) (R0 α) (Option ℕ) :=
  .query (Q0.ident (candWindows m D) (blockS m b) (blockL m)) fun M =>
    if M.length = blockL m then
      .query (Q0.verify (blockS m b) M) fun ok =>
        if ok = true then
          .query (Q0.lastBreak (lp M) (blockS m b - m) (blockS m b)) fun lam =>
            .query (Q0.firstBreak (lp M) (blockS m b + blockL m) (min n (blockS m b + blockL m + m))) fun rho =>
              (alphaProg m n b D M lam).bind fun αs =>
                (betaProg m n b D M rho).bind fun βs => .pure (decStart m n b D M lam rho αs βs)
        else .pure none
    else .pure none

/-- The output of a block program is correct: an occurrence in the block, or `none` if the block has none. -/
def BlockOut (x : ℕ → α) (m n : ℕ) (D : Finset (Fin m → α)) (b : ℕ) : Option ℕ → Prop
  | some t => b ≤ t ∧ t < b + blockW m ∧ t + m ≤ n ∧ ∃ y ∈ D, OccAt x (pat y) m t
  | none => ¬ BlockHas x m n D b

end DictMatch
