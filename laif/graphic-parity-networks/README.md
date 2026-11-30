# Graphic parity networks: a counterexample to Conjecture 1 of [1]

29 Nov 2026

## Setting

A graphic parity network for a graph G on vertices 1, ..., n is a circuit of CNOT gates on n wires such that, for every edge {u, v} of G, some wire holds x_u ⊕ x_v at some point, and every wire holds its input at the end [1]. Such circuits, together with R_z rotations, implement the phase layers of QAOA and other Ising-type algorithms. For a connected graph with m edges every graphic parity network has at least m + n − 1 gates [1, Thm 1.1]. A network of exactly this size is called perfect, and a graph that has one is called perpane.

A perfect cancellation ordering is an ordering σ of V(G) such that, for every vertex v and every component C of G − v, the neighbours of v that come after v and lie in C are consecutive pairwise adjacent when listed in the order σ. Graphs with such an ordering are the perfect cancellation graphs. They include all chordal graphs, and every perfect cancellation graph is perpane [1, Thm 1.4]. Conjecture 1 of [1] states the converse: a graph is perpane if and only if it is a perfect cancellation graph. The paper calls this its main open problem.

## Result

**Theorem.** Let W be the graph K_{3,3} with sides {0, 4, 5} and {1, 2, 3}, together with a vertex 6 adjacent to all six others (n = 7, m = 15). Then W is perpane, and W is not a perfect cancellation graph. So W is a counterexample to Conjecture 1 of [1].

*Perfect network.* The 21 = m + n − 1 gates (control, target)

(0,1) (0,2) (0,6) (3,4) (0,3) (6,1) (6,3) (2,6) (0,2) (2,5) (3,4) (6,5) (5,3) (1,5) (4,1) (6,4) (2,4) (2,6) (4,1) (1,5) (5,3)

produce, on their target wires, the terms

{0,1} {0,2} {0,6} {3,4} {0,3} {1,6} {3,6} {2,6} {2} {2,5} {4,6} {5,6} {3,5} {1,5} {1,4} {2,4} {4} {6} {1} {5} {3}.

All 15 edges of W appear, and the last six gates, together with gate 9, restore every wire. Every term is a singleton or a pair, and wire t always holds x_t, so the network also has properties (C1) and (C3) of [1, Sec. 4].

*No perfect cancellation ordering.* W is biconnected, so G − v is connected for every v and the condition reads: for every v, the later neighbours of v, listed in the order σ, are consecutive pairwise adjacent. Let v be the first vertex of σ. If v ≠ 6, then all four neighbours of v come later, and they induce a star K_{1,3} (vertex 6 and three pairwise non-adjacent vertices of the other side), which has no Hamiltonian path. So v = 6. Let w be the second vertex, which lies in K_{3,3}. Its later neighbours are the three vertices of the other side, and they are pairwise non-adjacent. So no ordering works.

**Corollary (infinitely many counterexamples).** Let G be obtained by gluing W and a perpane connected graph H at one vertex (identify a vertex of W with a vertex of H). Then G is perpane and not a perfect cancellation graph. In particular, for every n ≥ 7 there is a counterexample with n vertices, for instance W with a path attached.

*Proof.* Running a perfect network for W and then a perfect network for H gives a graphic parity network for G, since all wires are restored after the first part. Its size is (m_W + 7 − 1) + (m_H + n_H − 1) = m + n − 1, as G has n = 7 + n_H − 1 vertices and m = m_W + m_H edges. Conversely, let σ be a perfect cancellation ordering of G and let y be the glued vertex. For a vertex v of W other than y, all neighbours of v lie in W, and a simple path in G − v between two vertices of W cannot leave W, since it would have to pass through y twice. Hence the components of W − v are the traces on W of the components of G − v, and the condition for v in W is the condition for v in G. For v = y, every component of W − y is a component of G − y. So σ restricted to W is a perfect cancellation ordering of W, which does not exist.

**Exhaustive check for small graphs.** For every connected graph with at most 6 vertices, perpane and perfect cancellation coincide. These graphs also satisfy (C1), (C2) and (C3) of [1, Sec. 4], each alone and all three in one perfect network. So W has the smallest possible number of vertices for a counterexample.

| n | connected graphs | perpane = perfect cancellation |
|---|---|---|
| 4 | 6 | 5 |
| 5 | 21 | 16 |
| 6 | 112 | 69 |

**Proposition (a second counterexample).** Let G_{a,b} be K_{a,b} together with a vertex adjacent to all a + b others. For a, b ≥ 3, G_{a,b} is not a perfect cancellation graph, and G_{3,4} (n = 8, m = 19) is perpane. So G_{3,4} is a counterexample to Conjecture 1 of [1] that is biconnected and not obtained from W by gluing.

*No perfect cancellation ordering.* The argument for W applies: G_{a,b} is biconnected; if the first vertex v of σ is not the apex, its later neighbours contain the apex and at least three pairwise non-adjacent vertices of the other side, a star with no Hamiltonian path; so v is the apex, and the second vertex has at least three pairwise non-adjacent later neighbours.

*Perfect network for G_{3,4}* (sides {0, 1, 2} and {3, 4, 5, 6}, apex 7). The 26 = m + n − 1 gates (control, target)

(0,3) (0,7) (1,4) (5,1) (0,5) (6,2) (0,6) (7,3) (7,5) (5,1) (1,4) (7,6) (6,2) (1,6) (2,5) (3,1) (2,3) (4,2) (7,4) (0,4) (0,7) (4,2) (2,3) (2,5) (3,1) (1,6)

produce, on their target wires, the terms

{0,3} {0,7} {1,4} {1,5} {0,5} {2,6} {0,6} {3,7} {5,7} {1,7} {4,7} {6,7} {2,7} {1,6} {2,5} {1,3} {2,3} {2,4} {0,4} {4} {7} {2} {3} {5} {1} {6}.

All 19 edges appear, every wire returns to its input, and every term is a singleton or a pair.

## Method

A perfect network has exactly m gates whose new term is a pair, one for each edge, and exactly n − 1 other gates [1, Lemma 2.2]. Applying the same lemma to the inverse network [1, Prop. 2.1] gives exactly n − 1 gates whose target term before the gate is not a pair. The search runs over the wire contents (rows of an invertible matrix over F_2) and the set of edges produced so far, under both budgets. It prunes states in which more wires differ from their input than non-pair outputs are left, merges repeated states, and keeps adjacent commuting gates in sorted order. Every network that the search returns is replayed and checked in Python. Perfect cancellation orderings are tested by brute force over all orderings, and by an incremental backtracking test that agrees with it on all connected graphs with at most 6 vertices.

## Lean

`lean/GraphicParity/Basic.lean` (Lean 4, Mathlib) proves the theorem with the standard axioms only (`lean/axioms.txt`).

- `main`: `IsGPN wAdj wNet ∧ wNet.length = edgeCount wAdj + 7 - 1 ∧ ∀ pos, ¬ IsPCO wAdj pos`.
- `IsGPN adj net`: every gate has two distinct wires, the circuit returns every wire to its input, and for every edge {a, b} the term x_a ⊕ x_b appears on a target wire. Wire contents are bit masks over the inputs.
- `IsPCO adj pos`: `pos` is injective, and for every vertex v, any two later neighbours of v in one component of G − v that are consecutive among the later neighbours of v in that component are adjacent. Components of G − v are given by reachability that avoids v.
- `wNet_isGPN`, `wEdges` (15 edges) and `wNet_length` are checked by `decide`. `no_pco` follows the argument above: `three` shows that three pairwise non-adjacent later neighbours with at most one further later neighbour contradict the ordering, and `fail_at` applies it to the first vertex, or to the second if the first is the apex.
- Non-vacuity: `pco_triangle` (the triangle with the identity order satisfies `IsPCO`), `not_gpn_nil` and `not_gpn_dropLast` (the empty circuit, and the network without its last gate, fail `IsGPN`).

Build: `cd lean && lake exe cache get && lake build GraphicParity GraphicParity.Axioms`.

## Scope

The theorem is fully machine-checked in Lean, and the script below checks both parts with asserts. The exhaustive table covers n ≤ 6 only and is a numerical result of the search. Graphs with 7 or more vertices are covered only by W, the corollary and G_{3,4}. The proposition is checked by the script `sim/k1_k34.py` and is not formalized in Lean. The corollary is proved above and checked by the script for two graphs; it is not formalized in Lean.

## Files

- `sim/counterexample.py`: plain Python, no dependencies. Replays the 21 gates and checks all 5040 orderings of W, and checks the corollary for W with a path of 1 or 2 vertices attached (all orderings). `python3 sim/counterexample.py`
- `sim/k1_k34.py`: plain Python, no dependencies. Replays the 26 gates for G_{3,4} and checks all 40320 orderings. `python3 sim/k1_k34.py`
- `sim/gpn.c`: exhaustive search for perfect networks. Input lines `n m u1 v1 ...`. Mode argument: 1 = only singleton and pair terms (C1), 2 = wire t always holds x_t (C3), 4 = some wire is never a control (C2), 8 = some wire is never a target. Build with `cc -O2 -o sim/gpn_c sim/gpn.c`.
- `sim/gpn.py`: replay check of a network, and the two tests for perfect cancellation orderings.
- `sim/gpn_run.py n`: perpane against perfect cancellation on all connected graphs with n vertices (networkx graph atlas).
- `sim/ctest.py n`: properties (C1) to (C3) on every perpane connected graph with n vertices.

## References

1. Y. Cao, Y. Lu, J. Nie, X. Sun, G. Tian. Toward minimum graphic parity networks. arXiv:2509.10070 (2025).

## Use of AI

The search, the scripts and this text were developed with Claude Opus 5.5.
