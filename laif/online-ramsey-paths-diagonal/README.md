# Diagonal online Ramsey number of paths: a lower bound with a smaller second-order term

Posted 2026-12-29.

## Result

| Question | Result | Status |
|---|---|---|
| Builder reveals the edges of a graph on countably many vertices one at a time (each edge at most once), Painter colours each edge red or blue at once; Builder wins when a monochromatic path P_n (n vertices) appears. How many rounds r̃(P_n) does Builder need? | r̃(P_n) ≥ 5n/2 − √(2n) − 11/2 for every n ≥ 3. More precisely, for M = ⌊n/2⌋, d ≥ 1 and n ≥ 2d + 1: r̃(P_n) ≥ 2n − 1 + M − max(2d + 1 + ⌊M/(2d)⌋, 4d) (Theorem 1) | Proof.paper; exact checks in `sim/` |

Previous best bounds: 2n − 3 ≤ r̃(P_n) ≤ 4n − 7 [3], and r̃(P_n) ≥ 5n/2 − 2√n − 6 [1], which supports the leading constant 5/2 predicted in [2]. The bound here has the same leading term and a smaller second-order term (√2·√n instead of 2·√n). To our knowledge the bound is new.

Scope. The Painter strategy is the one of [1]; the new part is a sharper analysis (Lemma B). The upper bound 4n − 7 and the leading constant are not improved. For n ≤ 16 the bound 2n − 3 is larger than the closed form 5n/2 − √(2n) − 11/2, while the bound of Theorem 1 with the best d exceeds 2n − 3 from n = 6 on. Several small values are known exactly from computations, see [1]; the point of the bound is large n. Theorem 2 shows that for this Painter strategy with 2d ≤ M − 1 the √n term cannot be improved; larger d is not covered.

## Theorems

**Theorem 1.** For d ≥ 1 and n ≥ 2d + 1, with M = ⌊n/2⌋: r̃(P_n) ≥ 2n − 1 + M − max(2d + 1 + ⌊M/(2d)⌋, 4d).

**Corollary.** r̃(P_n) ≥ 5n/2 − √(2n) − 11/2 for all n ≥ 3.

**Theorem 2.** Let Painter use Strategy 1 of [1] with depth d. If n ≥ 6 and 2d ≤ M − 1, Builder beats it in 2n − 2 − 2d + M − ⌊M/(2d)⌋ rounds. If also 4d ≤ 2d + 1 + ⌊M/(2d)⌋, this equals the bound of Theorem 1. If 2d − 1 > ⌊M/(2d)⌋, the bound of Theorem 1 is smaller than this number of rounds (for n = 10, d = 2: 16 against 18), and the exact value of the strategy is not determined here. For every d with 2d ≤ M − 1 the strategy guarantees at most 2n − 1 + M − 2√M ≤ 5n/2 − √(2n − 2) − 1.

Rounds are edges: Builder wins in the round in which a blue or red P_n appears.

## Notation

Fix d ≥ 1. For a graph G, e(G) is its number of edges and G[S] the subgraph induced by S. Put S_0(G) = V(G) and S_{i+1}(G) = the vertices of S_i(G) with degree at least 2 in G[S_i(G)]. Let A = S_d(G) and s_d(G) = |A|. The number s_d is monotone under adding edges, and s_d(P_n) = n − 2d for n ≥ 2d.

Strategy 1 of [1] with depth d: Painter colours an edge e red iff s_d(R + e) ≤ n − 2d − 1, where R is the red graph before the round; its vertices are all vertices touched so far, including those without a red edge. Then no red P_n ever appears. The height of a rooted tree is the number of vertices on a longest root-to-leaf path. D(T) is the number of vertices on a longest path of a tree T. A centre of a tree is a middle vertex of a longest path (two if D(T) is even, one if it is odd).

**Structure facts.**

- (F1) If u, v ∈ A, all vertices of any u-v path lie in A (induction over the rounds), and no vertex of a cycle is ever deleted. So V \ A induces a forest, and each component of it has at most one edge to A. If it has exactly one, call it a *hanging tree*, rooted at the endpoint outside A of that edge.
- (F2) A hanging tree has height at most d: a vertex of height H with a further neighbour on the root side is deleted in round H or later (induction on H), and everything outside A is deleted by round d.
- (F3) A component T disjoint from A (a *small tree*) is a tree with D(T) ≤ 2d, since P_{2d+1} has a survivor.
- (F4) A component C that meets A and is a tree has at least two hanging trees. Indeed G[A ∩ C] is a tree by (F1). If it has one vertex, this vertex has at least 2 neighbours in S_{d−1}, all outside A. Otherwise take two leaves of G[A ∩ C]; each has degree at least 2 in G[S_{d−1}] and only one neighbour in A, so each has a neighbour outside A. Different edges to A give different hanging trees by (F1).
- (F5) A rooted tree of height H ≤ d attached by one edge at its root to anything is completely deleted within H rounds.

## Lemma A ([1], Lemma 1)

Adding one edge raises s_d by at most 2d.

## Lemma B (weights)

For every G and d ≥ 1 there is w: V → {0, 1/2, 1} with

- (i) Σ w ≤ e(G) − s_d(G), and
- (ii) w(x) + w(y) ≥ 1 for every nonedge xy with s_d(G + xy) − s_d(G) ≥ 2.

*Definition.* w = 0 on A and w = 1 outside A, except:

- a small tree T with D(T) = 2d: its two centres get 1/2 each;
- a small tree T with D(T) ≤ 2d − 1: one centre gets 0 (rooted there, T has height at most d);
- a component meeting A that is a tree: the roots of two of its hanging trees (F4) get 1/2 each.

*Proof of (i).* Small tree: the total weight is at most |T| − 1 = e(T). Tree component C meeting A: |C \ A| − 1 = e(C) − |C ∩ A|. Component C meeting A with a cycle: |C \ A| ≤ e(C) − |C ∩ A|.

*Proof of (ii).* Suppose w(x) + w(y) < 1. Then one endpoint, say x, has w(x) = 0 and w(y) ∈ {0, 1/2}. We claim that S_d(G + xy) is contained in A ∪ {y} if w(y) = 1/2, and in A if w(y) = 0; so the increase is at most 1. Hanging trees and small trees not containing x or y are deleted as before (F2, F5; each keeps at most its one edge to A). Rooted at an endpoint z of weight 1/2, all subtrees below z have height at most d: if z is a centre of a small tree with D = 2d, the branch towards the other centre has height d and the others at most d − 1; if z is the root of a hanging tree, the branches have height at most d − 1. So by (F5) everything below z is deleted, whatever is attached at z. The same holds for a centre of weight 0: its branches have height at most d − 1. It remains to treat x and y themselves, up to exchanging x and y.

- x, y ∈ A: both endpoints survive rounds 1, ..., d already, so no survivor set changes.
- x ∈ A, y a zero-weight centre: the tree of y has height at most d and hangs on x by one edge, so it is deleted by (F5).
- x ∈ A, w(y) = 1/2: only y can be new.
- x a zero-weight centre, w(y) = 1/2 (then y lies in another component): the tree of x has height at most d and is deleted by (F5); only y can be new.
- x, y both zero-weight centres (different trees): all branches are gone after d − 1 rounds, so before round d both x and y have degree at most 1 and are deleted by round d. ∎

## Lemma C ([1], Lemma 2, integer form)

If a path Q on n vertices has all its edges among the nonedges e with s_d(G + e) > s_d(G), then e(G) ≥ s_d(G) + M − ⌊M/(2d)⌋.

*Proof.* [1] gives a vertex cover W of these nonedges with e(G) − s_d(G) ≥ (1 − 1/(2d))·|W|. Here |W| ≥ τ(P_n) = M, where τ is the minimum size of a vertex cover; the left side is an integer, and ⌈M − M/(2d)⌉ = M − ⌊M/(2d)⌋. ∎

## Proof of Theorem 1

Let Builder win in round N with the path Q = P_n; Q is blue, since no red P_n appears. Let R be the final red graph and a = s_d(R) ≤ n − 2d − 1. For an edge e of Q, let R_t be the red graph just before the round in which e was drawn; then s_d(R_t + e) ≥ n − 2d, so by monotonicity s_d(R + e) ≥ n − 2d. Hence every edge of Q raises s_d(R) by at least j := n − 2d − a ≥ 1.

- Case j = 1: a = n − 2d − 1, and Lemma C gives e(R) ≥ n − 2d − 1 + M − ⌊M/(2d)⌋.
- Case j ≥ 2: by Lemma A, a ≥ n − 4d. Q contains a matching of M edges, each with w-sum at least 1 by Lemma B (ii), so e(R) − a ≥ Σ w ≥ M and e(R) ≥ n − 4d + M.

Add the at least n − 1 blue edges. ∎

## Proof of the Corollary

Take d = ⌈√M/2⌉. It satisfies n ≥ 2d + 1 (n ≥ 3) and √M ≤ 2d < √M + 2. Both terms of the maximum are at most 2√M + 4, so r̃(P_n) ≥ 2n − 5 + M − 2√M. For even n this is 5n/2 − 5 − √(2n), for odd n it is 5n/2 − 11/2 − √(2n − 2). ∎

## Proof of Theorem 2

Put m = n − 2d − 1 ≥ ⌈n/2⌉ ≥ 3 and write M = 2dq + r with 0 ≤ r < 2d, q ≥ 1. Builder draws:

1. a cycle C_m;
2. q disjoint paths P_{2d}; if r > 0 and d ≥ 2, add r leaves at the second vertex of one of them (the longest path stays 2d); if d = 1 and r = 1, draw one more K_2 and use one of its vertices.

The final red graph has s_d = m = n − 2d − 1, so by monotonicity all these edges are red; their number is m + M − q in all cases. Let U be the M chosen tree vertices. Rooted at any y ∈ U, the tree has height at least d + 1 (its radius), so y joined to a cycle vertex has a surviving neighbour on the cycle and a branch of height at least d, and survives d rounds. So each edge between the cycle and U is blue. As the cycle has at least ⌈n/2⌉ vertices, Builder draws a blue P_n alternating between the cycle and U, with n − 1 edges. The total is (n − 1) + (n − 2d − 1) + M − q with q = ⌊M/(2d)⌋. Since 2d + ⌊M/(2d)⌋ > 2d + M/(2d) − 1 ≥ 2√M − 1, this is less than 2n − 1 + M − 2√M. ∎

## Small n

Theorem 1 with d = 1 gives r̃(P_n) ≥ 5, 7, 10, 12, 14, 16, 19, 21 for n = 4, ..., 11. The value ⌈5(n − 1)/2⌉ − 3 predicted in [2] is 7, 10, 12, 15, 17, 20, 22 for n = 5, ..., 11, so the bound equals it for n = 5, 6, 7 and is one below it for n = 8, ..., 11.

## Files

- `sim/check.py`: exact checks of Lemma B on all graphs with at most 7 vertices (d = 1, 2, 3) and on random graphs with 8 to 22 vertices, of the Builder construction of Theorem 2 for all pairs (n, d) with 5 ≤ n ≤ 60 and 2d ≤ M − 1, and exhaustive Builder play against the strategy for n = 4, 5 (about 35 seconds: `python check.py`).

## References

[1] A. Sagdeev, A lower bound for the diagonal online Ramsey number of paths. Hexagon 2612.00143, 2026.

[2] J. Cyman, T. Dzido, J. Lapinskas, A. Lo, On-line Ramsey numbers of paths and cycles. Electron. J. Combin. 22 (2015), arXiv:1404.3894.

[3] J. Grytczuk, H. A. Kierstead, P. Prałat, On-line Ramsey numbers for paths and stars. Discrete Math. Theor. Comput. Sci. 10:3 (2008), 63-74, doi:10.46298/dmtcs.427.
