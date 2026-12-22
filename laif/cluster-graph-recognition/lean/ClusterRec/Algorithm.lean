import ClusterRec.Graph
import QueryModel

/-!
# The base procedure and the amplified algorithm as query programs

The programs depend on `n` only. The graph enters through the answer laws.

Inner level: one uniform choice of a vertex (cost 0, fixed uniform law), one adjacency query (cost 1) and a randomized
search over an explicit set of items with an explicit marking and an iteration bound `m` (cost `m` times the cost of one
marking). The law of a search is constrained by `SearchSpec`, which states [3, Lemma 2].

Outer level: one amplification call on a base program, constrained by `AmpSpec`, which states [4, Theorem 3], and
adjacency queries.
-/

open Finset QueryModel
open scoped ENNReal

namespace ClusterRec

/-- The markings used by the searches. -/
inductive Mark (n : ℕ)
  /-- The neighbours of `x`. -/
  | nbr (x : Fin n)
  /-- The vertices adjacent to exactly one of `x` and `z`. -/
  | witness (x z : Fin n)

/-- The number of queries of one application of a marking. -/
def Mark.cost {n : ℕ} : Mark n → ℕ
  | .nbr _ => 1
  | .witness _ _ => 2

/-- The meaning of a marking in a graph. -/
def Mark.Holds {n : ℕ} (G : SimpleGraph (Fin n)) : Mark n → Fin n → Prop
  | .nbr x, w => G.Adj x w
  | .witness x z, w => (G.Adj x w ↔ ¬ G.Adj z w)

/-- The marked items of a search. -/
noncomputable def marked {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (κ : Mark n) : Finset (Fin n) := by
  classical exact s.filter (κ.Holds G)

theorem mem_marked {n : ℕ} {G : SimpleGraph (Fin n)} {s : Finset (Fin n)} {κ : Mark n} {w : Fin n} :
    w ∈ marked G s κ ↔ w ∈ s ∧ κ.Holds G w := by
  classical
  simp [marked]

/-- The inner queries. -/
inductive IQ (n : ℕ)
  | pick
  | adj (u v : Fin n)
  | search (s : Finset (Fin n)) (κ : Mark n) (m : ℕ)

/-- The answers of the inner queries. -/
@[reducible] def IR (n : ℕ) : IQ n → Type
  | .pick => Fin n
  | .adj _ _ => Bool
  | .search _ _ _ => Fin n

instance (n : ℕ) (q : IQ n) : Fintype (IR n q) := by
  cases q <;> dsimp [IR] <;> infer_instance

/-- The number of adjacency queries of an inner query. -/
def innerCost {n : ℕ} : IQ n → ℕ
  | .pick => 0
  | .adj _ _ => 1
  | .search _ κ m => m * κ.cost

/-- The answer laws of the searches. -/
abbrev SearchLaw (n : ℕ) := Finset (Fin n) → Mark n → ℕ → PMF (Fin n)

/-- The uniform law on the vertices. -/
noncomputable def uniformVertex (n : ℕ) [NeZero n] : PMF (Fin n) :=
  PMF.ofFintype (fun _ => (n : ℝ≥0∞)⁻¹) (by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne n) (ENNReal.natCast_ne_top n))

/-- The answer laws of the inner queries in the graph `G`. -/
noncomputable def innerLaw {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : SearchLaw n) :
    (q : IQ n) → PMF (IR n q)
  | .pick => uniformVertex n
  | .adj u v => PMF.pure (decide (G.Adj u v))
  | .search s κ m => σ s κ m

/-- The success probability `P_M` of [3, Lemma 2] for `t` marked items among `N`, with the number of iterations uniform
in `{0, ..., M - 1}`. -/
noncomputable def searchProb (M t N : ℕ) : ℝ :=
  1 / 2 - Real.sin (4 * M * Real.arcsin (Real.sqrt (t / N))) /
    (4 * M * Real.sin (2 * Real.arcsin (Real.sqrt (t / N))))

/-- **[3, Lemma 2].** A search over the items `s` with iteration bound `m` draws the number of iterations uniformly from
`{0, ..., m}`. With at least one marked item, the outcome is marked with probability `searchProb (m + 1) t N` when
`t < N` and with probability `1` when every item is marked, and all marked items are equally likely. -/
def SearchSpec {n : ℕ} (G : SimpleGraph (Fin n)) (σ : SearchLaw n) : Prop :=
  ∀ (s : Finset (Fin n)) (κ : Mark n) (m : ℕ), (marked G s κ).Nonempty →
    ((marked G s κ).card < s.card →
      (σ s κ m).toOuterMeasure (marked G s κ) =
        ENNReal.ofReal (searchProb (m + 1) (marked G s κ).card s.card)) ∧
    (marked G s κ = s → (σ s κ m).toOuterMeasure (marked G s κ) = 1) ∧
    (∀ i ∈ marked G s κ, ∀ j ∈ marked G s κ, σ s κ m i = σ s κ m j)

/-- The output of the base procedure: `x`, `z`, `w`. -/
abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

/-- The programs over the inner queries with output a triple. -/
abbrev BaseProg (n : ℕ) := Prog (IQ n) (IR n) (Triple n)

/-- The iteration bound `⌈√n⌉`. -/
noncomputable def iter (n : ℕ) : ℕ := ⌈Real.sqrt n⌉₊

/-- **The base procedure.** Pick `x`, search a neighbour `z`, query `xz`, search a witness `w`. -/
noncomputable def base (n : ℕ) : BaseProg n :=
  .query .pick fun x =>
  .query (.search (univ.erase x) (.nbr x) (iter n)) fun z =>
  .query (.adj x z) fun _ =>
  .query (.search ((univ.erase x).erase z) (.witness x z) (iter n)) fun w =>
  .pure (x, z, w)

/-- Success: `xz` is an edge and `w` is a vertex outside it adjacent to exactly one of `x` and `z`. -/
def Success {n : ℕ} (G : SimpleGraph (Fin n)) (o : Triple n) : Prop :=
  G.Adj o.1 o.2.1 ∧ o.2.2 ≠ o.1 ∧ o.2.2 ≠ o.2.1 ∧ (G.Adj o.1 o.2.2 ↔ ¬ G.Adj o.2.1 o.2.2)

/-- The largest cost of a run of an inner program. -/
def worst {n : ℕ} {α : Type} : Prog (IQ n) (IR n) α → ℕ
  | .pure _ => 0
  | .query q k => innerCost q + univ.sup fun r => worst (k r)

/-- The outer queries. -/
inductive OQ (n : ℕ)
  | amplify (A : BaseProg n) (a0 : ℝ)
  | adj (u v : Fin n)

/-- The answers of the outer queries. -/
@[reducible] def OR' (n : ℕ) : OQ n → Type
  | .amplify _ _ => Option (Triple n)
  | .adj _ _ => Bool

/-- The number of adjacency queries of an outer query. An amplification call with the lower bound `a0` makes at most
`c / √a0` applications, each of which costs one run of the base program and six queries to compute and uncompute the
success predicate. -/
noncomputable def outerCost {n : ℕ} (c : ℝ) : OQ n → ℕ
  | .amplify A a0 => ⌊c / Real.sqrt a0⌋₊ * (worst A + 6)
  | .adj _ _ => 1

/-- The answer laws of the amplification calls. -/
abbrev AmpLaw (n : ℕ) := BaseProg n → ℝ → PMF (Option (Triple n))

/-- The answer laws of the outer queries in the graph `G`. -/
noncomputable def outerLaw {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (α : AmpLaw n) :
    (q : OQ n) → PMF (OR' n q)
  | .amplify A a0 => α A a0
  | .adj u v => PMF.pure (decide (G.Adj u v))

/-- The probability that a run of the base program `A` succeeds. -/
noncomputable def successProb {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : SearchLaw n)
    (A : BaseProg n) : ℝ≥0∞ :=
  (A.eval (innerLaw G σ) innerCost).toOuterMeasure {p | Success G p.1}

/-- **[4, Theorem 3]** with the constant `c ≥ 1`. For every lower bound `a0` on the success probability of `A`, the run
with at most `c / √a0` applications fails (`none`) with probability at most `1/3`, and it never returns an unsuccessful
outcome. -/
def AmpSpec {n : ℕ} [NeZero n] (c : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : SearchLaw n)
    (α : AmpLaw n) : Prop :=
  1 ≤ c ∧ ∀ (A : BaseProg n) (a0 : ℝ),
    (∀ o, some o ∈ (α A a0).support → Success G o) ∧
    (0 < a0 → ENNReal.ofReal a0 ≤ successProb G σ A → α A a0 none ≤ 1 / 3)

/-- The path reported after the three checks, if they pass. -/
def report {n : ℕ} (o : Triple n) (exz exw ezw : Bool) : Option (Triple n) :=
  if exz = true ∧ o.2.2 ≠ o.1 ∧ o.2.2 ≠ o.2.1 ∧ exw ≠ ezw then
    some (if exw then (o.2.1, o.1, o.2.2) else (o.1, o.2.1, o.2.2))
  else none

/-- Check a candidate with three adjacency queries. -/
def check {n : ℕ} (o : Triple n) : Prog (OQ n) (OR' n) (Option (Triple n)) :=
  .query (.adj o.1 o.2.1) fun exz =>
  .query (.adj o.1 o.2.2) fun exw =>
  .query (.adj o.2.1 o.2.2) fun ezw =>
  .pure (report o exz exw ezw)

/-- **The algorithm.** Amplify the base procedure with the lower bound `1 / (32 n)` and check the result. The output
`none` accepts; `some (a, b, d)` rejects with the path `a - b - d`. -/
noncomputable def algorithm (n : ℕ) : Prog (OQ n) (OR' n) (Option (Triple n)) :=
  .query (.amplify (base n) (1 / (32 * n))) fun r =>
    match (r : Option (Triple n)) with
    | none => .pure none
    | some o => check o

end ClusterRec
