# Register size and stabilization time for self-stabilizing shortest paths

Posted 2026-12-08.

## Result

| Setting | Previous bound | Our bound | Status |
|---|---|---|---|
| Self-stabilizing exact single-source shortest-path distances, synchronous state model, registers of S bits with 72(S + 1) ≤ n, weights in {1, ..., n} | Ω(D) rounds; Ω(log n) bits per register for silent algorithms for spanning trees and related tasks [1]; no lower bound on the stabilization time in terms of the register size | Every deterministic algorithm with S-bit registers has stabilization time greater than √(n / (72(S + 1))) on some instance of hop diameter at most log n + 5, even from a configuration that was stabilized before a single weight decrease | Lean |
| Same model with 288(S + 1) ≤ n and weights in {1, ..., √n}, shortest-path trees: every node outputs a neighbour on a shortest path to s | as above | Stabilization time greater than √(n / (36 log n (S + 1))) for 288(S + 1) ≤ n, on the same kind of instances; Ω(√n / log n) rounds with O(log n)-bit registers | Lean |

For S = O(log n) registers this gives Ω(√(n / log n)) rounds on networks whose hop diameter is O(log n), and
stabilization within polylogarithmically many rounds needs registers of n / polylog(n) bits. The bound comes
from information alone: whatever the registers cannot store about the weights has to be read across a cut of few
edges, one register per edge and round.

## Model

A connected network of n nodes with unique identifiers. Each node v has constant inputs: its identifier, a bit
that says whether v is the source s, and the weights of its incident edges, which are integers in {1, ..., n} and
known at both endpoints. The mutable state of v is a register of at most S bits. In every round each node reads
its own register, its inputs and the registers of all its neighbours, and writes a new register. The output of v
is a function of its register and its inputs; for single-source shortest paths it must equal d(s, v).

An algorithm is self-stabilizing if from every configuration, that is, every assignment of registers, the outputs
eventually become correct and stay correct while the inputs do not change. Its stabilization time is the largest
number of rounds, over all configurations, until this happens. A configuration is stabilized if from it the outputs
are correct in every round.

The synchronous execution, in which every node moves in every round, is also an execution under the distributed
daemon, and in it every step is a round. So the bound below also holds for stabilization time in rounds under the
distributed daemon.

## Theorem

Let λ = ⌊log n⌋ and L = λ − 2.

**Theorem 1.** Let n ≥ 256 and 72(S + 1) ≤ n. For every deterministic self-stabilizing algorithm for exact
single-source shortest paths in the synchronous state model with registers of at most S bits there are an n-node
instance with weights in {1, ..., n} and hop diameter at most log n + 5, a configuration that is stabilized for it,
and one weight decrease, such that the algorithm, started from this configuration on the changed instance, has not
stabilized within

  ⌊√(n / (72(S + 1)))⌋  rounds.

In particular the stabilization time of the algorithm exceeds √(n / (72(S + 1))).

**Corollary 2.** With S = O(log n) the stabilization time is Ω(√(n / log n)) on graphs of hop diameter O(log n).
An algorithm that stabilizes within τ rounds on all instances of this family needs S + 1 > n / (72 τ²).

**Theorem 3 (shortest-path trees).** Let n ≥ 256 and 288(S + 1) ≤ n. Theorem 1 holds for algorithms in which the
output of every node v ≠ s is a neighbour of v on a shortest path from v to s, with weights in {1, ..., √n} and
stabilization time greater than

  √(n / (36 λ (S + 1))).

With S = O(log n) this is Ω(√n / log n).

## Proof

**The instance G(M).** This is the instance of the [batch-dynamic tradeoff](../batch-dynamic-sssp-space/). Choose
h ≥ 1, Y = ℓ + 1 = 2^h, p, N, W = 2^L and H = 2W + ℓ + 2, and a matrix M ∈ {0, ..., W − 1}^{N×p}.

- The public part P: p paths c_{j,0}, ..., c_{j,ℓ} with unit weights, a complete binary tree with leaves
  t_0, ..., t_ℓ, and an edge from t_c to every c_{j,c}. Tree and leaf edges have weight H.
- The private part Q: the source s, nodes v_1, ..., v_N and a_1, ..., a_p, and pendant padding nodes at s with
  weight 1. Edges s v_i of weight H, v_i a_j of weight W + M_ij for all i and j, and a_j c_{j,0} of weight 1.
- Update i lowers the weight of s v_i to 1. The outputs are read at x_j = c_{j,ℓ}.

Every input on P is independent of M and of i, and so is the topology.

**Lemma 1.** After update i, d(s, x_j) = W + M_ij + ℓ + 2 for every j. A path through an edge of weight H costs at
least H, which is more, and a path from v_i to a_j inside the bipartite part with three or more edges costs at
least 3W. So the p outputs reveal row i of M.

**Lemma 2 (one-way cut).** Let B_t contain the path nodes c_{j,c} with c ≥ t and the tree nodes whose leaf interval
reaches t or beyond. Then B_{t+1} ⊆ B_t, the set B_t contains no node of Q, and every edge from outside B_t into
B_{t+1} is a tree edge from a left child to its parent, at most h − 1 per round. A party that knows P, its inputs,
the registers of P in the starting configuration and, for each round t < T and each such edge, the register of
its outer endpoint after t rounds, computes the registers of B_t after t rounds for every t ≤ T ≤ ℓ. In particular
it computes the outputs at x_1, ..., x_p after T rounds. A register of at most S bits is one of fewer than 2^{S+1}
strings, so each of these reads costs S + 1 bits.

**Choice of the configuration.** For each M run the algorithm on G(M), with every s v_i of weight H, from a fixed
configuration until it is stabilized, and call the result C_M. It does not depend on i. Update i then starts the
algorithm from C_M.

**Counting.** Suppose that for every M and i the outputs at the nodes x_j are correct after T ≤ ℓ rounds. One
party holds M and computes every register in every round. The other receives the registers of P in C_M, fewer than
2^{(S+1)|P|} possibilities, and for each update i the T(h − 1)(S + 1) bits of Lemma 2, from which it recovers row i
by Lemma 1. The map from M to this information is injective, so

  N p L ≤ (S + 1)|P| + N T h (S + 1).

**Parameters.** Let Y be the largest power of two with 18(S + 1)Y² ≤ n, so Y ≥ 2 and Y² > n / (72(S + 1)). Let
p = ⌊n / (4Y)⌋ and N = ⌈4(S + 1)Y / L⌉, so that |P| + 1 = pY + 2Y. Then the instance has at most n nodes, the
registers of P hold at most half of the NpL bits of M, so pL ≤ 2Th(S + 1), and pL ≥ 2Yh(S + 1) since h ≤ L + 2. Hence
T ≥ Y > ℓ, which contradicts T ≤ ℓ. So for some M and i the outputs after ℓ rounds are not all correct, and
ℓ + 1 = Y > √(n / (72(S + 1))), so ℓ ≥ ⌊√(n / (72(S + 1)))⌋. The weights are at most 2W + Y + 1 ≤ n, and the hop diameter of G(M) is at most
2h + 6 ≤ log n + 5: a padding node reaches t_0 through s, v_1, a_1 and c_{1,0} in five hops,
any two tree nodes are at most 2h hops apart, and one leaf edge reaches any path node.

**Shortest-path trees (Theorem 3).** A parent pointer carries one bit about M, so take M ∈ {0, 1}^{N×p} and add
one public edge s t_ℓ, between the source and the last leaf of the tree. The edges v_i a_j have weight 2 if M_ij = 1
and 4 otherwise, the leaf edges t_ℓ x_j and the padding, path and a_j c_{j,0} edges weight 1, the edge s t_ℓ weight
ℓ + 4, and the other tree and leaf edges and the edges s v_i weight H = ℓ + 7. Update i lowers s v_i to 1. Then
d(s, a_j) is 3 or 5, since a detour through three edges of the bipartite part costs at least 7, and every path that
uses an edge of weight H costs more than ℓ + 6. So x_j is reached at cost ℓ + 4 along its own path if M_ij = 1, while
the route s t_ℓ x_j costs ℓ + 5, and at cost ℓ + 5 through t_ℓ if M_ij = 0, while its own path costs ℓ + 6. The
shortest path is unique in both cases, and the parent of x_j is c_{j,ℓ−1} if M_ij = 1 and t_ℓ otherwise. All
inputs on P, including the weight of s t_ℓ, are independent of M and i. The leaf t_ℓ lies in B_t for every t ≤ ℓ, so
the edge s t_ℓ adds one edge to the boundary of Lemma 2, which then has at most h edges per round. The counting gives

  N p ≤ (S + 1)|P| + N T h (S + 1).

Let Y = 2^h be the largest power of two with h ≥ 2 and 9h(S + 1)Y² ≤ n, p = ⌊n / (4Y)⌋ and N = 4(S + 1)Y. Then the
instance has at most n nodes, the registers of P hold at most half of the Np bits, and p ≥ 2Yh(S + 1), so T ≥ Y > ℓ
as before. By the choice of Y, 9(h + 1)(S + 1)(2Y)² > n with h + 1 ≤ λ, so Y² > n / (36λ(S + 1)). The largest weight
is Y + 6 ≤ √n.

**Why registers matter.** In the state model a register is both the memory of a node and what its neighbours see,
so S enters twice: the registers of P can hold (S + 1)|P| bits about M, and each boundary edge carries S + 1 bits
per round. Both are needed for the balance Y² ≈ n/S. Without the bound on the register, a node could store and
show all weights it has ever seen.

## Checks

- `sim/gadget.py` builds G(M) for five sizes up to 607 nodes and asserts Lemma 1 for every row by exact Dijkstra,
  the hop diameter bound, the boundary sets of Lemma 2 for every round, and that the one-way simulation reproduces
  the states of B_t of a generic deterministic algorithm whose message on an edge is any function of the sender's
  state, which includes reading the sender's register.
- `sim/params_ss.py` recomputes the parameter choice in exact integer arithmetic for 5707 settings of n (from 2^8 to
  2^64) and S and asserts the node count, the half-information condition, pL ≥ 2Yh(S + 1), the closed form
  Y² > n / (72(S + 1)) and the weight bound; for Theorem 3 it checks the same for 5339 settings, with
  p ≥ 2Yh(S + 1) and Y² > n / (36λ(S + 1)).
- `sim/parents.py` builds the instance of Theorem 3 for five sizes and twelve matrices each and asserts, for every
  update i and output j, that x_j has exactly one shortest-path neighbour, c_{j,ℓ−1} if M_ij = 1 and t_ℓ otherwise,
  that all weights are at most ℓ + 7, that the moving cut with the edge s t_ℓ has at most h boundary edges per
  round, and that the one-way simulation reproduces the states on B_t for t ≤ ℓ.
- `lean/`: Lean 4 library `Row`, with no assumed hypotheses; `lean/axioms.txt` shows that all theorems use only
  propext, Classical.choice and Quot.sound. The modules:
  - `Row/Model.lean`: the synchronous state model (registers of S bits, deterministic algorithms, stabilized
    configurations); `Alg.sim`: Lemma 2, the one-way simulation.
  - `Row/Counting.lean`, `Row/ParamsSS.lean`: the counting inequality (`count_inj`) and the parameter choice
    (`param_choice_ss`).
  - `Row/Core.lean`: `core`, the information argument for an abstract instance family `Gadget`: choice of the
    stabilized configuration, injectivity and counting.
  - `Row/Graph.lean`, `Row/Hop.lean`, `Row/Dist.lean`, `Row/Cut.lean`, `Row/Assemble.lean`: the instance G(M) of
    Theorem 1: nodes, weights and node count, hop diameter, Lemma 1 (`V.dist_path`), Lemma 2 (`V.nbr_V`), and
    `gadget_exists`, which builds the instance for all parameters in range.
  - `Row/Main.lean`: `theorem1` (Theorem 1 as stated above, with ⌊log n⌋ for the hop bound) and `corollary2`
    (the quantitative sentence: stabilization within τ rounds forces n < 72(S + 1)τ²).
  - `Row/Tree.lean`, `Row/Tree2.lean`, `Row/TreeGadget.lean`, `Row/Main3.lean`: the instance of Theorem 3
    (unique parents, `V.dist_x`, `V.dist_tl`, `V.dist_pre`, `gadget_exists3`), `theorem3` and `corollary3`
    (stabilization within τ rounds forces n < 36λ(S + 1)τ²).
  - Content checks: `selfStab_exists`, `selfStab3_exists` (self-stabilizing algorithms exist for n = 1),
    `theorem1_params_nonvacuous`, `theorem3_params_nonvacuous` (n = 2^40, S = 63), `gadget_nonvacuous`,
    `parentGood_nontrivial` (the parent predicate rejects wrong outputs).
  - `Row/Axioms.lean`: the `#print axioms` checks.

## Scope

- **Lean covers** Theorem 1, Theorem 3 and the quantitative forms of Corollary 2 and of its tree analogue
  (`corollary2`, `corollary3`), including the constructions of G(M) and of the instance of Theorem 3 and Lemmas 1
  and 2, with no assumed hypotheses.
- **Not formalized:** the asymptotic restatements (S = O(log n) gives Ω(√(n / log n)), and Ω(√n / log n) for
  trees) are not separate theorems; they follow from the explicit inequalities. Nodes read the registers of their
  neighbours through a total step function, the algorithm may depend on n, and "not stabilized within R rounds"
  means an incorrect output at some round t ≥ R. Outputs are natural numbers; in Theorem 3 the output is the
  index of a neighbour. The Lean files construct self-stabilizing algorithms only for n = 1
  (`selfStab_exists`, `selfStab3_exists`). For n ≥ 256, the range of the theorems, they do not show that the
  algorithm hypothesis, or the hypotheses on τ of `corollary2` and `corollary3`, can be satisfied.
- The theorem is stated for deterministic algorithms and for the synchronous execution.
- The weights are integers up to n. The bound says nothing about networks whose shortest paths have few hops.

## Files

- `README.md`: this page with the proof.
- `sim/gadget.py`, `sim/parents.py`, `sim/params_ss.py`: the checks above (Python 3, standard library only).
- `lean/Row/*.lean`, `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json`, `lean/axioms.txt`: the
  Lean library.

## References

1. S. Dolev, M. G. Gouda, M. Schneider. Memory requirements for silent stabilization. Acta Informatica 36, 1999.
2. L. Blin, L. Feuilloley, G. Le Bouder. Optimal space lower bound for deterministic self-stabilizing leader
   election algorithms. arXiv:1905.08563.
3. S. Devismes, D. Ilcinkas, C. Johnen. Self-stabilizing disconnected components detection and rooted
   shortest-path tree maintenance in polynomial steps. arXiv:1703.03315.
4. K.-T. Foerster, J. H. Korhonen, A. Paz, J. Rybicki, S. Schmid. Input-dynamic distributed algorithms for
   communication networks. Proc. ACM Meas. Anal. Comput. Syst. 5(1), 2021.

## Use of AI

The theorem, the proofs, the checks and this page were produced with Claude Opus 5.5.
