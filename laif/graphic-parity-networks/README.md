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

**Theorem (finiteness).** If G_{a,b} is perpane, then 7ab ≤ 25a + 16b − 9 and 7ab ≤ 25b + 16a − 9. So for a, b ≥ 3 only finitely many G_{a,b} are perpane: up to exchanging a and b, at most (3, b) for 3 ≤ b ≤ 13, (4, b) for 4 ≤ b ≤ 7, (5, 5) and (5, 6). In particular G_{a,b} is not perpane for a, b ≥ 6. A perfect network of some G_{a,b} without a term of weight 4 has (a − 2)(b − 2) ≤ 2, and so does one with at most two wires that are never a target.

*Proof.* Write A, B for the sides and z for the apex. A term is a set of variables, its weight is its size, binary means weight 2. A gate (c, t) has input the term f on t before the gate, control the term r on c, output f + r. An occurrence is a maximal time interval in which a wire holds one term.

F0. Every circuit that starts at the identity and ends with no pair on any wire, and whose pair terms form a connected graph on the n variables, has at least n − 1 gates with non-pair output. Let NB be the number of such gates so far, P the number of wires holding a pair, and E the span over F_2 of all even terms seen so far. NB + P ≥ dim E holds at the start, and each of the four cases (input and output pair or not) keeps it: if the input is a pair and the output is a pair, the control is even and both lie in E; if the input is a pair and the output is not, P drops by one, NB grows by one and the output is in E when it is even. At the end P = 0 and dim E = n − 1. (This is the counting of [1, Lemma 2.2].)

F1. In a perfect network: exactly n − 1 outputs are not pairs, every pair output is an edge, each edge is the output of exactly one gate and the input of exactly one gate, and exactly n − 1 inputs are not pairs. Let U be the set of wires that are never a target, τ = n − |U|, and s the number of non-pair outputs other than the last gate on each targeted wire. Then τ + s = n − 1. Let O be the set of non-pair occurrences that are the input of some gate (the τ initial singletons of targeted wires and the s intermediate ones); |O| = a + b.

L1. A gate with an AB edge as output has as input a z-edge, or an AB edge disjoint from the output (the control is then a weight-4 term {x, x′, y, y′} with x, x′ ∈ A and y, y′ ∈ B, called C4 type, and the gate is a β-use of that occurrence), or a term in O. One occurrence of a C4-type term has at most one β-use per perfect matching of its four vertices, so at most two. For o ∈ O let v(o) = [the gate consuming o outputs an AB edge] + (number of β-uses of o) and δ(o) = 2 − v(o); v ≤ 1 unless o is of C4 type, and v ≤ 3. With α the number of gates with z-edge input and AB-edge output (α ≤ a + b):

  ab = α + Σ_O v,  Σ_O δ = 2(a + b) − ab + α ≤ 3(a + b) − ab.  (1)

L5. The first gate with a z-edge output has neither a z-edge as input nor as control, and the last gate consuming a z-edge has neither control nor output a z-edge. Without C4-type terms, δ ≥ 1 on O; the first z-edge comes from a term o ∈ O with v(o) = 0, and the last consumed z-edge does not become an AB edge, so α ≤ a + b − 1 and (1) gives ab ≤ 2(a + b) − 2. The case of at most two untargeted wires (s ≤ 1) reduces to this one: the single intermediate non-pair term X is a sum of two singletons or edges, so if it is of C4 type one of its matchings consists of the two edges it was made from and v(X) ≤ 1; the same two steps then lose two units.

L3 (entry charges). Let Q be the occurrences of O not of C4 type. For u ∈ B ∪ {z} let g_u be the first gate in which wire u is control or target; before g_u the variable x_u is only on wire u, and no gate is g_u for two vertices of B (it would produce a non-edge pair). If u is the target of g_u, charge its initial singleton. If u is the control and the target holds c: if c is a singleton, the output is an edge and c is charged; if c is a pair, the output has weight 3 and is charged; if c has weight at least 3 and is not of C4 type, it is consumed into a non-edge, v(c) = 0, and c is charged; if c is of C4 type, the output has weight 5 and is charged. A term is charged at most once at its production and at most once at its consumption, except when one gate is g_z and g_u at once (then the input is a singleton with δ = 2), and a production charge together with a consumption charge forces δ = 2. So the b + 1 charges use at most Σ_Q δ units.

L4 (servers). If k ∈ O is of C4 type with v(k) = 3, all four edges inside k are produced before k is consumed, and the gate consuming k outputs a new AB edge e, so its control d = k + e has weight 4 (three vertices on one side) or weight 6 (three on each side). Call d a server; it lies in Q, has no production charge and keeps one unit of δ uncharged. A server serves at most three such k: for weight 6, the nine AB edges inside d are produced once each and each k uses three of them; for weight 4, d = {x_1, x_2, x_3, y}, each β-use of k has an edge x_i y as input or output, and the three edges x_i y give six slots, two per k.

Counting. Let S be the number of servers and V_3 the number of k of C4 type with v(k) = 3; δ is negative (equal to −1) only for those. By L3, L4, b + 1 + S ≤ Σ_Q δ and b + 1 ≤ S + 2(|Q| − S), so V_3 ≤ min(3S, a + (b − 1 − S)/2) and

  Σ_O δ ≥ b + 1 + S − min(3S, a + (b − 1 − S)/2) ≥ (5b + 9 − 4a)/7,

with the two branches equal at S = (2a + b − 1)/7. Together with (1) this gives 7ab ≤ 25a + 16b − 9. The proof uses the two sides symmetrically except in L3, which works for A in the same way, so the second inequality follows. ∎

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

The theorem is fully machine-checked in Lean, and the script below checks both parts with asserts. The exhaustive table covers n ≤ 6 only and is a numerical result of the search. Graphs with 7 or more vertices are covered only by W, the corollary and G_{3,4}. The proposition is checked by the script `sim/k1_k34.py` and is not formalized in Lean. The finiteness theorem is a Claim: a written proof, with its bookkeeping checked by script on perfect networks with terms of weight at most 3; no perfect network of any G_{a,b} with a term of weight 4 or more is known, so L4 and the C4-type cases are covered by the proof only. The pairs it leaves open, except (3, 3) and (3, 4), are undecided. The corollary is proved above and checked by the script for two graphs; it is not formalized in Lean.

## Files

- `sim/counterexample.py`: plain Python, no dependencies. Replays the 21 gates and checks all 5040 orderings of W, and checks the corollary for W with a path of 1 or 2 vertices attached (all orderings). `python3 sim/counterexample.py`
- `sim/k1_k34.py`: plain Python, no dependencies. Replays the 26 gates for G_{3,4} and checks all 40320 orderings. `python3 sim/k1_k34.py`
- `sim/family_checks.py f0 algebra heavy`: F0 by exhaustive search over all circuits for every connected graph with at most 4 vertices and on random circuits; the counting step of the finiteness theorem in exact arithmetic for a ≤ 40, b ≤ 120; the bookkeeping of the proof on about 2700 random perfect networks of G_{1,2}, G_{1,3}, G_{2,2}, G_{2,3}, among them networks with terms of weight 3.
- `sim/family_bound.py`: the bookkeeping of the proof on the perfect networks of G_{3,3} and G_{3,4}, and the list of pairs that the theorem leaves open (needs networkx). `sim/family_search.c`: search for perfect networks of G_{a,b} with a fixed set of untargeted wires.
- `sim/gpn.c`: exhaustive search for perfect networks. Input lines `n m u1 v1 ...`. Mode argument: 1 = only singleton and pair terms (C1), 2 = wire t always holds x_t (C3), 4 = some wire is never a control (C2), 8 = some wire is never a target. Build with `cc -O2 -o sim/gpn_c sim/gpn.c`.
- `sim/gpn.py`: replay check of a network, and the two tests for perfect cancellation orderings.
- `sim/gpn_run.py n`: perpane against perfect cancellation on all connected graphs with n vertices (networkx graph atlas).
- `sim/ctest.py n`: properties (C1) to (C3) on every perpane connected graph with n vertices.

## References

1. Y. Cao, Y. Lu, J. Nie, X. Sun, G. Tian. Toward minimum graphic parity networks. arXiv:2509.10070 (2025).

## Use of AI

The search, the scripts and this text were developed with Claude Opus 5.5.
