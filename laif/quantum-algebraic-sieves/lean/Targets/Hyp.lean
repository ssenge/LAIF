import Targets.Common

/-!
Named hypotheses: results of the cited papers that are used as inputs and are not reproved.
Each is a `Prop`.  The sieve statements name the polynomial of the cited construction as an
existentially quantified object; they say that a sum over `2 ^ L` terms of polynomials over a finite
field of characteristic two vanishes without a solution and is a nonzero polynomial of bounded
degree for an admissible partition.
-/

namespace Targets

open Finset

/-- [1, Sections 3 and 4] (determinant sums for undirected Hamiltonicity), in the form used for a
random balanced partition `S` (the vertex set `V1`) and `L = n / 2 + m` labels: the sum over the
subsets `X` of the label set of the terms vanishes, as a polynomial, when `G` has no Hamiltonian
cycle, and it is a nonzero polynomial of degree at most `d`, with `2 d` at most the field size,
when some Hamiltonian cycle has exactly `m` arcs inside `S` and `|S| = n / 2`. -/
def HamSieve : Prop :=
  ∀ (n m : ℕ), 3 ≤ n → ∀ G : SimpleGraph (Fin n), ∃ (F : Type) (_ : Field F) (_ : Fintype F)
    (N : ℕ) (term : Finset (Fin n) → Finset (Fin (n / 2 + m)) → MvPolynomial (Fin N) F) (d : ℕ),
    ringChar F = 2 ∧ 2 * d ≤ Fintype.card F ∧ d ≤ 4 * n ^ 2 ∧ N ≤ n ^ 2 ∧
    ((¬ ∃ u, ∃ p : G.Walk u u, p.IsHamiltonianCycle) →
      ∀ S, ∑ X, term S X = 0) ∧
    (∀ (S : Finset (Fin n)) (u : Fin n) (p : G.Walk u u), p.IsHamiltonianCycle →
      S.card = n / 2 → insideEdges p S = m →
      ∑ X, term S X ≠ 0 ∧ (∑ X, term S X).totalDegree ≤ d)

/-- Weight of a closed walk for edge weights `wt`. -/
def walkWeight {V : Type*} {G : SimpleGraph V} {u : V} (wt : Sym2 V → ℕ) (p : G.Walk u u) : ℕ :=
  (p.edges.map wt).sum

/-- [1, Section 5] (undirected TSP with integer weights), for the complete graph on `n` vertices,
`|S| = n / 2`, `L = n / 2 + m` labels and every finite field `F` of characteristic two: `term S j X`
are polynomials in the field values, and `coef S j = ∑ X, term S j X` is the coefficient of `y ^ j`
of the sum over `2 ^ L` terms.  Every `coef S j` has total degree at most `n`; it vanishes when no
tour has weight `j`; and it is nonzero for the weight `j` of a tour of minimal weight with exactly
`m` arcs inside `S`. -/
def TspSieve : Prop :=
  ∀ (n m : ℕ), 3 ≤ n → ∀ wt : Sym2 (Fin n) → ℕ, (∀ e, 1 ≤ wt e) →
    ∀ (F : Type) (_ : Field F) (_ : Fintype F), ringChar F = 2 →
    ∃ (N : ℕ) (term : Finset (Fin n) → ℕ → Finset (Fin (n / 2 + m)) → MvPolynomial (Fin N) F),
    N ≤ n ^ 2 ∧
    (∀ (S : Finset (Fin n)) (j : ℕ), (∑ X, term S j X).totalDegree ≤ n) ∧
    (∀ (S : Finset (Fin n)) (j : ℕ), (¬ ∃ (u : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk u u),
        p.IsHamiltonianCycle ∧ walkWeight wt p = j) → ∑ X, term S j X = 0) ∧
    (∀ (S : Finset (Fin n)) (u : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk u u),
      p.IsHamiltonianCycle → S.card = n / 2 → insideEdges p S = m →
      (∀ (v : Fin n) (q : (⊤ : SimpleGraph (Fin n)).Walk v v), q.IsHamiltonianCycle →
        walkWeight wt p ≤ walkWeight wt q) →
      ∑ X, term S (walkWeight wt p) X ≠ 0)

/-- Number of vertices of colour `true` on a walk. -/
noncomputable def colourOnes {V : Type*} {G : SimpleGraph V} {u v : V} (c : V → Bool)
    (p : G.Walk u v) : ℕ := (p.support.filter c).length

/-- Number of edges of a walk with both ends of colour `false`. -/
noncomputable def colourInside {V : Type*} {G : SimpleGraph V} {u v : V} (c : V → Bool)
    (p : G.Walk u v) : ℕ := by
  classical
  exact (p.edges.filter (fun e => decide (∀ x ∈ e, c x = false))).length

/-- [2, Section 3] (narrow sieves for parameterized paths), for a fixed start vertex `s`, a
2-colouring `c` of the vertices and `L = k1 + l2` labels: the sum over the `2 ^ L` label subsets
vanishes when `G` has no path with `k` vertices from `s`, and is a nonzero polynomial of degree at
most `d`, with `2 d` at most the field size, when some such path has `k1` vertices of colour `true`
and `l2` edges inside colour `false`. -/
def KPathSieve : Prop :=
  ∀ (n k k1 l2 : ℕ), 2 ≤ k → ∀ G : SimpleGraph (Fin n), ∀ s : Fin n,
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (N : ℕ)
      (term : (Fin n → Bool) → Finset (Fin (k1 + l2)) → MvPolynomial (Fin N) F) (d : ℕ),
    ringChar F = 2 ∧ 2 * d ≤ Fintype.card F ∧ d ≤ 4 * (n + k) ^ 2 ∧ N ≤ (n + k) ^ 2 ∧
    ((¬ ∃ (v : Fin n) (p : G.Walk s v), p.IsPath ∧ p.length + 1 = k) →
      ∀ c, ∑ X, term c X = 0) ∧
    (∀ (c : Fin n → Bool) (v : Fin n) (p : G.Walk s v), p.IsPath → p.length + 1 = k →
      colourOnes c p = k1 → colourInside c p = l2 →
      ∑ X, term c X ≠ 0 ∧ (∑ X, term c X).totalDegree ≤ d)

/-- [2, Section 4] (narrow sieves for packings), for `q`-sets over the universe `Fin (q * p)`, a
random subset `U1` of size `n1`, and `L = q p0 + (q - 1) p1 + (q - 2) p2` labels: the sum over the
`2 ^ L` label subsets vanishes when the family has no packing of `p` sets, and is a nonzero
polynomial of degree at most `d`, with `2 d` at most the field size, when some packing of `p`
sets has exactly `p_j` sets meeting `U1` in exactly `j` elements for `j = 0, 1, 2`. -/
def PackSieve : Prop :=
  ∀ (q p p0 p1 p2 : ℕ), 3 ≤ q → p0 + p1 + p2 = p → ∀ fam : Finset (Finset (Fin (q * p))),
    (∀ A ∈ fam, A.card = q) →
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (N : ℕ)
      (term : Finset (Fin (q * p)) → Finset (Fin (q * p0 + (q - 1) * p1 + (q - 2) * p2)) →
        MvPolynomial (Fin N) F) (d : ℕ),
    ringChar F = 2 ∧ 2 * d ≤ Fintype.card F ∧ d ≤ 4 * (q * p) ^ 2 ∧ N ≤ (q * p) ^ 2 ∧
    ((¬ ∃ P ⊆ fam, P.card = p ∧ (P : Set (Finset (Fin (q * p)))).PairwiseDisjoint id) →
      ∀ U1, ∑ X, term U1 X = 0) ∧
    (∀ (U1 : Finset (Fin (q * p))) (P : Finset (Finset (Fin (q * p)))), P ⊆ fam → P.card = p →
      (P : Set (Finset (Fin (q * p)))).PairwiseDisjoint id →
      U1.card = p1 + 2 * p2 →
      (P.filter fun A => (A ∩ U1).card = 0).card = p0 →
      (P.filter fun A => (A ∩ U1).card = 1).card = p1 →
      (P.filter fun A => (A ∩ U1).card = 2).card = p2 →
      ∑ X, term U1 X ≠ 0 ∧ (∑ X, term U1 X).totalDegree ≤ d)

end Targets
