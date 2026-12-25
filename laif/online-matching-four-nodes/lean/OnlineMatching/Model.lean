import Mathlib

/-!
# Fractional online matching under edge arrivals: the model

`n`-node graphs, edges arrive one at a time. After the prefix `p` (a list of edges) the algorithm
assigns the value `A p ≥ 0` to the newest edge of `p`; this value is irrevocable and may depend on the whole prefix.
The load of a vertex `v` along a sequence `s` is the sum of the values of the edges of `s` that contain `v`;
it must be at most one. The algorithm is `c`-competitive on a family `T` of sequences if, for every `s ∈ T`,
the total value `∑ A (prefix) ≥ c * (maximum matching size of s)`. A family `T` is a finite adversary menu;
the bound proved for a menu holds for every algorithm.
-/

namespace OnlineMatching

abbrev Edge := ℕ × ℕ

/-- An online algorithm: the value given to the newest edge after each prefix. -/
abbrev Alg := List Edge → ℝ

/-- The nonempty prefixes of an edge sequence. -/
def prefixes (s : List Edge) : List (List Edge) :=
  (List.range s.length).map fun j => s.take (j + 1)

/-- The total value of the algorithm along `s`. -/
def algValue (A : Alg) (s : List Edge) : ℝ := ((prefixes s).map A).sum

/-- The edge `e` contains the vertex `v`. -/
def touches (e : Edge) (v : ℕ) : Bool := decide (e.1 = v ∨ e.2 = v)

/-- The load of the vertex `v` along `s`. -/
def load (A : Alg) (s : List Edge) (v : ℕ) : ℝ :=
  ((s.zip (prefixes s)).map fun p => if touches p.1 v then A p.2 else 0).sum

/-- The edges of `t` are pairwise vertex disjoint. -/
def disjointEdges (t : List Edge) : Bool :=
  decide ((t.map Prod.fst ++ t.map Prod.snd).Nodup)

/-- The size of a maximum matching of the edge list `s` (largest vertex-disjoint sublist). -/
def matchingNumber (s : List Edge) : ℕ :=
  ((s.sublists.filter disjointEdges).map List.length).foldr max 0

/-- `A` is a feasible fractional online algorithm that is `c`-competitive on the menu `T`. -/
structure Competitive (A : Alg) (c : ℝ) (T : List (List Edge)) : Prop where
  nonneg : ∀ p, 0 ≤ A p
  capacity : ∀ s ∈ T, ∀ v, load A s v ≤ 1
  ratio : ∀ s ∈ T, c * (matchingNumber s : ℝ) ≤ algValue A s

end OnlineMatching
