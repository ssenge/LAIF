# Cyclically adjacent arborescences for resilient static routing

Posted 2026-12-09.

## Result

| Setting | Previous best bound | Our bound | Status |
|---|---|---|---|
| Circular arborescence routing to a destination d with k ≥ 3 arc-disjoint spanning arborescences rooted at d: number of failed edges tolerated | k − 1 for k ≤ 3 with any arborescences, for k = 4 with suitably built ones, and for k arborescences from k/2 edge-disjoint Hamiltonian cycles; ⌊k/2⌋ − 1 in general [1] | k − 1 whenever two arborescences that share an edge are cyclically consecutive | Lean |
| Static routing functions on k ≥ 4 arc-disjoint arborescences, k − 1 of them cyclically adjacent | k − 1 for k ≤ 5 [1] | k − 1, implied by Theorem 1 and Lemma 5 of [1] | Claim (Theorem 1 in Lean) |
| Graphs with m ≥ 1 edge-disjoint 2-edge-connected spanning subgraphs, circular arborescence routing | 2m − 1 for m edge-disjoint Hamiltonian cycles [1] | 2m − 1 | Lean, assuming [2, Theorem 1] |

Whether every k-edge-connected graph admits static routing functions that tolerate k − 1 failed edges is settled for
k ≤ 5 [1]. By Theorem 2 it holds for every graph that has, for each destination d, k arc-disjoint spanning
arborescences rooted at d of which k − 1 are cyclically adjacent.

## Model

G is a graph and d a destination vertex. An arborescence T rooted at d is a spanning tree of G whose edges are
directed towards d; it gives every vertex v ≠ d one outgoing arc (v, p_T(v)). Arborescences T_0, …, T_{k−1} are
arc-disjoint if no arc lies in two of them, so an edge {v, w} can carry at most two of them, one in each direction.
They are **cyclically adjacent** if, whenever an edge carries the arc (v, w) of T_i and the arc (w, v) of T_j,
j = i + 1 or i = j + 1 modulo k.

In circular arborescence routing a packet travels along its current arborescence T_i. When the next edge on T_i has
failed, the packet stays at its vertex and continues on T_{i+1}, indices modulo k. A set of routing functions
tolerates f failed edges if every packet reaches d whenever at most f edges have failed, from every start vertex.

## Theorems

**Theorem 1.** Let k ≥ 3 and let T_0, …, T_{k−1} be cyclically adjacent arc-disjoint arborescences rooted at d.
Then circular arborescence routing delivers every packet to d, from every start vertex and every start arborescence,
whenever at most k − 1 edges have failed.

For k = 3 every order is cyclically adjacent, and the theorem is Theorem 1 of [1].

**Theorem 2.** Let k ≥ 4 and let T_0, …, T_{k−1} be arc-disjoint arborescences rooted at d such that
T_0, …, T_{k−2} are cyclically adjacent (with k − 1 in place of k). Route a packet along T_{k−1}; at the first failed
edge {x, y} hit at x, switch to circular arborescence routing on T_0, …, T_{k−2}, starting with the arborescence that
contains (y, x) if there is one. These routing functions tolerate k − 1 failed edges.

**Corollary 3.** If G contains m ≥ 2 edge-disjoint 2-edge-connected spanning subgraphs, then G has 2m arc-disjoint
cyclically adjacent arborescences rooted at any vertex, so circular arborescence routing tolerates 2m − 1 failed
edges. If G contains in addition a spanning tree edge-disjoint from these subgraphs, it has static routing functions
that tolerate 2m failed edges.

Corollary 3 contains the construction from m edge-disjoint Hamiltonian cycles in [1].

## Proofs

**Theorem 1.** Step (a) is the argument used in [1] for two and three arborescences. Suppose a packet never reaches d. Each arborescence leads to d, so the packet hits failed edges
infinitely often. Number the hits t = 0, 1, …; hit t happens at a vertex x_t on the arborescence T_{c+t} (indices
modulo k), on the failed edge e_t = {x_t, p(x_t)}, and between hits t and t + 1 the packet walks along T_{c+t+1}.

(a) Consecutive hits use different edges. If e_t = e_{t+1}, the two arcs are opposite, since the arborescences are
arc-disjoint and T_{c+t} ≠ T_{c+t+1}. So T_{c+t+1} contains the arc (x_{t+1}, x_t), and the walk on T_{c+t+1} from
x_t to x_{t+1} closes a cycle in T_{c+t+1}, which never reaches d.

(b) Two hits t < s with s − t < k and e_t = e_s satisfy s − t = k − 1. Their arborescences differ, so the arcs are
opposite, and cyclic adjacency gives s − t ≡ ±1 modulo k. The case s − t = 1 is excluded by (a).

(c) Any k consecutive hits lie on at most k − 1 failed edges, so two of them share an edge, and by (b) they are the
first and the last. Hence e_t = e_{t+k−1} for every t. The edge e_0 = e_{k−1} = e_{2k−2} then carries arcs of
T_c, T_{c−1} and T_{c−2}, three different arborescences for k ≥ 3, while an edge carries at most two arcs. This
contradiction proves the theorem.

**Theorem 2.** By Theorem 1 with k − 1 ≥ 3 arborescences, circular arborescence routing on T_0, …, T_{k−2}
tolerates k − 2 failed edges from every start vertex and every start arborescence. Lemma 5 of [1] states that the
routing functions of Theorem 2 then tolerate k − 1 failed edges.

**Corollary 3.** A 2-edge-connected graph H_j has a strongly connected orientation D_j. Take an arborescence A_j
rooted at d in D_j and an arborescence B_j rooted at d in the reverse of D_j. The 2m arborescences are arc-disjoint,
and an edge carries two of them only if both come from the same H_j, so the order A_1, B_1, …, A_m, B_m is cyclically
adjacent. Theorem 1 gives the first claim. For the second, add the spanning tree, directed towards d, as T_{k−1} with
k = 2m + 1 and apply Theorem 2.

## Checks

- `lean/Row/Main.lean`:
  - `step`: one step of circular arborescence routing on a state (vertex, arborescence).
  - `circular_routing_resilient`: Theorem 1. From every state the packet reaches d after finitely many steps.
  - `nonvacuous`: three arc-disjoint arborescences of K₄ satisfy all hypotheses, with two failed edges.
  - `fails_with_k_failures`: in the same instance three failed edges keep a packet from d forever.
- `lean/Row/TwoEdge.lean`:
  - `EdmondsTwoBranchings`: the assumed classical theorem [2, Theorem 1], for two branchings in a 2-edge-connected graph.
  - `resilient_one_failure`: two arc-disjoint arborescences tolerate one failed edge.
  - `two_edge_connected_resilient`: the first part of Corollary 3, for every m ≥ 1. The 2m arborescences use edges of G.
  - `nonvacuous_two_edge`: the hypotheses on the subgraphs hold for two edge-disjoint Hamiltonian cycles of K₅.
- `lean/axioms.txt`: all theorems use only propext, Classical.choice and Quot.sound.
- `sim/check_cyclic.py` checks two cyclically adjacent decompositions of 6-edge-connected graphs on 9 vertices
  (`sim/decompositions.json`, six arborescences each, every pair of consecutive arborescences sharing edges)
  exhaustively: every set of at most five failed edges, every source and every start arborescence. The same
  arborescences in the order 0, 3, 1, 4, 2, 5 let a packet loop.

## Scope

- **Lean covers** Theorem 1 and the first part of Corollary 3. The latter assumes one classical theorem as a named
  hypothesis: a 2-edge-connected graph has two arc-disjoint spanning arborescences rooted at any vertex, which is
  Theorem 1 of [2] for the digraph with both orientations of every edge. It replaces the orientation argument in the
  proof above.
- **Assuming:** Lemma 5 of [1] in Theorem 2 and the second part of Corollary 3.
- **Not formalized:** Theorem 2 and the second part of Corollary 3. The Lean model identifies an arc with its two end vertices, so it
  covers graphs without parallel edges; the paper proof of Theorem 1 holds for multigraphs.
- Theorem 2 needs the arborescences. For k ≥ 6 their existence in every k-edge-connected graph is not established
  here.

## Files

- `README.md`: this page.
- `lean/Row/Main.lean`: Theorem 1; `lean/Row/TwoEdge.lean`: Corollary 3, first part; `lean/Row/Axioms.lean`,
  `lean/axioms.txt`.
- `sim/check_cyclic.py`, `sim/decompositions.json`: the exhaustive check (Python 3, standard library only).

## References

1. M. Chiesa, A. Gurtov, A. Mądry, S. Mitrović, I. Nikolaevskiy, A. Panda, M. Schapira, S. Shenker. Exploring the limits of static failover routing. arXiv:1409.0034.
2. J. Edmonds. Edge-disjoint branchings. Combinatorial Algorithms, 1973.

## Use of AI

The proofs, the checks and this page were produced with Claude Opus 5.5.
