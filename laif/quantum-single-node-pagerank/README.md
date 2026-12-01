# Quantum estimation of single-node PageRank

Written 1 Dec 2026.

Let G be a directed graph with n nodes and m edges in which every node has at least one outgoing edge, and let α ∈ (0, 1) be a constant decay factor. The PageRank π(t) of a node t is the probability that a walk started at a uniformly random node stops at t, where the walk stops with probability α before each step and otherwise moves to a uniformly random child. The task is to output an estimate within a factor 1 ± c of π(t) for a given node t, with probability at least 1 − p_f. Write Δ_in and Δ_out for the maximum in-degree and out-degree, and D = min(Δ_in, Δ_out, √m). In the arc-centric access model, the best classical bound is O(√(nD)) queries, with a matching lower bound when min(Δ_in, Δ_out) = Ω(n^{1/3}) and a lower bound smaller by a factor n^γ below that [1]. The upper bound combines the backward push of [3] with Monte Carlo walks. For small maximum in-degree the classical bound is Θ~(√n·min(Δ_in^{1/2} n^{-γ}, Δ_out^{1/2} n^{-γ}, m^{1/4})) with γ = 1/(2(2 max(log_{1/(1−α)} Δ_in, 1) − 1)), tight up to logarithmic factors [2]. If Δ_in ≥ n^δ for a constant δ > 0, then n^γ = O(1) and this is Θ~(√(nD)). Instance-optimal classical algorithms are given in [9]. Quantum walks on the Google matrix define other centrality measures [7]; they are a different problem. To our knowledge, no quantum algorithm or quantum lower bound for single-node PageRank in this model has been given before.

**Model.** The classical model is that of [1]: unit-cost queries indeg(v), outdeg(v), parent(v, i) (the i-th parent of v), child(v, i) (the i-th child) and jump() (a uniformly random node). In the quantum model each of the first four is a unitary oracle, for example |v, i, b⟩ ↦ |v, i, b ⊕ child(v, i)⟩, and jump() becomes an index oracle |j, b⟩ ↦ |j, b ⊕ σ(j)⟩ for a fixed bijection σ from {1, ..., n} to the nodes; n is known. Query complexity counts calls to these oracles. The upper bounds call parent only classically and the other oracles in superposition. The lower bounds hold even when all oracles are called in superposition and the node labels are known. Time counts quantum gates and classical operations. Theorem 1 states its time with and without quantum random access memory to classical data (QRACM) [8].

## Results

| Problem | Previous best bound | Quantum bound |
|---|---|---|
| π(t) within 1 ± c, Δ_in ≥ n^δ for a constant δ > 0 | classical Θ~(√(nD)) [1, 2] | O~(min(√n·c^{-1}, (nD)^{1/3}·c^{-2/3})) queries; the same time with QRACM, O~(√n·c^{-1}) time without (Theorem 1) |
| π(t) within any constant factor, D ≥ C_α n^{1/3} | classical Ω(√(nD)) [1] | Ω((nD)^{1/4}) queries (Theorem 2) |
| dense graphs, D = Θ(n) | classical Θ(n) [1] | Θ~(√n) queries (Theorems 1 and 2) |
| out-degree 1, maximum in-degree Θ(√n) | classical Θ(√n), upper bound [1], lower bound by the family of Theorem 2 | O~(n^{1/3}) (Theorem 1) and Ω(n^{1/4}) (Theorem 2) queries |

Here O~ hides factors polylogarithmic in n, 1/c and 1/p_f, and C_α depends only on α and the factor. The algorithm of Theorem 1 works on every graph; the comparison in the first row is for Δ_in ≥ n^δ, where the classical bound is Θ~(√(nD)).

### Preliminaries

For a target t, the backward push of [3] keeps a reserve p(v) and a residue r(v) for every node, starting from r(t) = 1. Pushing v moves αr(v) into p(v), adds (1 − α)r(v)/outdeg(u) to r(u) for every parent u of v, and sets r(v) = 0. The order of pushes is arbitrary. The following facts are from [3] and [1].

- (P1) Invariant: π(s, t) = p(s) + Σ_v π(s, v) r(v) for every node s, where π(s, v) is the probability that the walk from s stops at v. Averaging over s gives π(t) = R₀ + Σ_v π(v) r(v) with R₀ = (1/n) Σ_v p(v).
- (P2) Pushing every node with r(v) > ε until none is left costs at most K·nπ(t)·D/ε queries, with K = O(1/(α(1 − α))) [1, Theorem 1.1]. The three accountings behind the three terms of D bound the pushes on each node and the increments received by each node, so they hold for every push order. In particular, lowering ε in steps 1, 1/2, 1/4, ... continues a single run, and the total cost to reach ε is still at most K·nπ(t)·D/ε.

Let X be the stop node of a walk from a uniformly random node, so that Pr[X = v] = π(v). Then π(t) = R₀ + E[r(X)]. After a completed push to threshold ε, every residue lies in [0, ε].

**Amplitude estimation** [4, Theorem 12]. If a unitary A prepares a state whose good part has squared norm a, then for every M there is a procedure with M uses of A and A⁻¹ that outputs ã with |ã − a| ≤ 2π√(a(1 − a))/M + π²/M² with probability at least 8/π².

### Theorem 1

There is a quantum algorithm that outputs π̂ with |π̂ − π(t)| ≤ c·π(t) with probability at least 1 − p_f. In the worst case it uses O~(min(√n·c^{-1}, (nD)^{1/3}·c^{-2/3})) queries. Its time is of the same order with a QRACM of O((nD)^{1/3} c^{-2/3}) classical words, and O~(√n·c^{-1}) without QRACM. It needs no knowledge of D, of π(t), or of which of Δ_in, Δ_out and √m is smallest.

*Proof.* **Walk.** Let L = ⌈ln(10n/(cα))/ln(1/(1 − α))⌉. The unitary W prepares a uniform superposition over j, applies the index oracle, and runs L steps. Each step rotates a coin qubit to stop with probability α and, if the walk goes on, queries outdeg, prepares a uniform superposition over the child index and queries child. A walk that has not stopped after L steps stops where it is. The resulting law π_L of the stop node satisfies TV(π_L, π) ≤ (1 − α)^L, because the two walks differ only when the walk survives L steps. Each use of W costs O(L) queries.

**Estimator.** After a push, let r_max = max_v r(v) and Z = r(X)/r_max ∈ [0, 1]. A lookup writes r(X) and a controlled rotation puts amplitude √Z on a flag qubit. The good part then has squared norm a = E_L[r(X)]/r_max, and |r_max·a − Σ_v π(v) r(v)| ≤ r_max (1 − α)^L ≤ cα/(10n) ≤ cπ(t)/10, since π(t) ≥ α/n.

**Algorithm.** For B = 1, 2, 4, ... up to B_cap = 2⌈4/√α⌉√n/c:
1. Continue the push, halving the threshold while the total cost stays at most B. A stage that would exceed B is undone, so the residues are those of the last completed stage, and r_max ≤ 1.
2. For g = 1/2, 1/4, ... while g ≥ max(r_max/(cB)², α/(8n)): run amplitude estimation with M = ⌈C√(r_max/g)/c⌉ uses, C = 16π, R times; take the median ã and put π̂ = R₀ + r_max·ã. Stop and output π̂ if π̂ ≥ 2g.
3. If B = B_cap is reached without a stop, output the last π̂.

**Error.** By the bound of [4] and the walk bias, a successful run gives

  |π̂ − π(t)| ≤ 2π√(S·r_max)/M + π² r_max/M² + cπ(t)/10 ≤ (c/4)·max(π(t), g) + cπ(t)/10,

with S = Σ_v π(v) r(v) ≤ π(t), using √(Sg) ≤ max(S, g). If g > π(t), then π̂ < g(1 + c/4 + c/10) < 2g, so the algorithm does not stop. Every stop therefore has g ≤ π(t), and then |π̂ − π(t)| ≤ (c/4 + c/10)π(t) < cπ(t). There are O(log² n) pairs (B, g), and R = O(log(log n / p_f)) makes all medians correct with probability at least 1 − p_f.

**Termination.** Let B* = min(⌈4/√α⌉√n/c, (16KnD)^{1/3}c^{-2/3}), so that B* ≤ B_cap/2. Take a round with B ≥ B*. If B ≥ (16KnD)^{1/3}c^{-2/3}, then by (P2) the push completes a threshold ε_B ≤ 2KnπD/B, and r_max/(cB)² ≤ 2KnπD/(c²B³) ≤ π/8. If B ≥ ⌈4/√α⌉√n/c, then r_max/(cB)² ≤ 1/(cB)² ≤ α/(16n) ≤ π/16. Either way the guess g ∈ (π/8, π/4] is tried, and there π̂ ≥ (1 − c/4 − c/10)π(t) ≥ 2g, so the algorithm stops.

**Cost.** In round B the push costs at most B queries. The values M(g) grow geometrically as g decreases. The smallest g is r_max/(cB)², where M = O(B), so the round's estimation costs O(R·L·B) queries. Summing over the rounds up to 2B*, and using the cap for the worst case, gives O(R·L·B*) = O~(min(√n/c, (nD)^{1/3}c^{-2/3})).

**Time.** The push runs in time O(B) on a classical RAM and stores at most B nonzero residues. With QRACM each lookup costs O(log B), so the time matches the query count. Without QRACM, the run that never pushes (r(t) = 1, so Z is the indicator of X = t) needs no table, and its cost is O~(√n/c) queries and gates. ∎

The two terms come from the balance between push and estimation. With x = r_max/π(t), the push costs about nD/x and the estimation about √x/c. The optimum x = (cnD)^{2/3} is admissible only when x ≤ 1/π(t), and otherwise the plain estimate of Pr[X = t] is cheaper.

### Theorem 2

Fix α and a constant F > 1, and let κ = 3F²/(1 − α)³. Any quantum algorithm that outputs a value in [π(t)/F, F·π(t)] with probability at least 2/3 needs the following numbers of queries on suitable graphs.

(a) Ω(n^{1/4}) on graphs with n nodes, n edges, every out-degree equal to 1 and maximum in-degree Θ(√n). On the same graphs, randomized classical algorithms need Ω(√n) queries.

(b) Ω((nD)^{1/4}) on graphs with Θ(n) nodes, Θ(m) edges and maximum degrees Θ(Δ_in) and Θ(Δ_out), whenever D = min(Δ_in, Δ_out, √m) ≥ (κn)^{1/3}.

*Proof.* **Family G_x.** The parameters are d slots per middle node, K middle nodes, filler out-degree k ∈ {1, d} and y sources per slot. The slots are the pairs i = (a, j) with a ≤ K and j ≤ d, so there are N = dK of them, and x ∈ {0, 1}^N.

The nodes are the following:
- t, with a self-loop;
- middle nodes v_1, ..., v_K, each with the single edge v_a → t;
- fillers w: for k = d, a set of max(d, K) fillers with slot (a, j) served by filler (a + j) mod max(d, K); for k = 1, one filler per slot;
- for each slot i, a node s_i, a node z_i with a self-loop, and y sources with an edge to s_i;
- for k = d, d sink nodes with self-loops.

Slot i = (a, j) is wired as follows:
- if x_i = 0, the j-th parent of v_a is w(i), with the edges w(i) → v_a and s_i → z_i;
- if x_i = 1, the j-th parent of v_a is s_i, with the edges s_i → v_a and w(i) → z_i.

The slot entry keeps the same position in the child list of w(i). For k = d, each filler fills its remaining out-edges with fixed edges to the sinks, so that its out-degree is exactly d. Then the node set, every in-degree and out-degree, and every list position are the same for all x. An answer of parent or child at a position that belongs to slot i reads x_i and nothing else, and every other answer reads no bit. Hence one oracle call to G_x costs two queries to x, one to compute and one to uncompute.

**Gap.** Fillers and sources have in-degree 0 and PageRank α/n. Solving the PageRank equations for x = 0 and for x = e_i gives the following ratios, the same for every slot i:
- for k = d: π_x(t)/π_0(t) = 1 + (1 − α)²((1 − α)y + 1 − 1/d)/(1 + (1 − α)(2 − α)K);
- for k = 1 and K = 1: π_x(t)/π_0(t) = 1 + (1 − α)³y/(1 + (1 − α)(1 + (1 − α)d)).

With y = κK in the first case and y = κd in the second, both ratios exceed 1 + (1 − α)³κ/3 = 1 + F² > F². Then the intervals [π/F, Fπ] for x = 0 and for x = e_i are disjoint, so the algorithm computes the OR of N bits under the promise |x| ≤ 1. That needs Ω(√N) quantum queries [5, 6] and Ω(N) randomized classical queries.

(a) Take k = 1, K = 1 and y = κd. Then there are n = 2 + 3d + κd² nodes and n edges, every out-degree is 1, the maximum in-degree is κd = Θ(√n), and N = d = Θ(√n).

(b) Take k = d = D, K = ⌈√(n/(κD))⌉ and y = κK. There are Θ(κDK²) = Θ(n) nodes, and the in-degrees are D, K + 1 and y. The condition D ≥ (κn)^{1/3} gives y ≤ D. The core has O(n + D·max(D, K)) = O(n + m) edges, and an isolated padding subgraph brings the node count, edge count and maximum degrees to Θ(n), Θ(m), Θ(Δ_in) and Θ(Δ_out) as in [1, Theorem 7.1]. Padding multiplies π_0(t) and π_x(t) by the same factor. Here N = DK = Θ(√(nD/κ)), so Ω(√N) = Ω((nD)^{1/4}). ∎

The family G_x follows the hard instances of [1, Theorems 6.1 and 7.1]: a special parent hides among the many parents of a middle node. Here every slot has its own cluster of sources, which turns the hard pair into an exact reduction from OR. At D = Θ(n), part (b) gives Ω(√n), which matches Theorem 1 up to polylogarithmic factors, while the classical bound there is Θ(n) [1].

## Scope

- For general graphs the bounds of Theorems 1 and 2 differ: (nD)^{1/3} against (nD)^{1/4} for (κn)^{1/3} ≤ D ≤ √n, and √n against (nD)^{1/4} for √n < D < n. Matching bounds hold at D = Θ(n).
- Theorem 2 (b) needs D ≥ (κn)^{1/3}. For smaller D, and for graphs of bounded maximum in-degree, no quantum lower bound is stated. For Δ_in = n^{o(1)} the classical bound of [2] carries the factor n^{-γ} and can be below the bound of Theorem 1; for Δ_in ≤ 1/(1 − α) it is polylogarithmic.
- For out-degree 1 the bounds O~(n^{1/3}) and Ω(n^{1/4}) are apart.
- The c-dependence c^{-2/3} of Theorem 1 holds in the regime D ≤ √n/c. The lower bounds are for constant factors.
- Theorem 1 uses QRACM for its time bound in the (nD)^{1/3} regime. Without it, the time bound is O~(√n/c).

## Checks

- [sim/check_pagerank.py](sim/check_pagerank.py) asserts, on random and Zipf-skewed directed graphs with n from 400 to 1400 and thresholds from 10⁻¹ to 10⁻³, the push invariant (P1) for all sources (exact personalized PageRank by a sparse solve), the residue bound, the reserve bounds, the identity π(t) = R₀ + E[r(X)], the variance bound Var r(X) ≤ επ(t), and the cost bound (P2) with explicit constants. It runs the algorithm of Theorem 1 end to end on 30 graphs (random, skewed and out-degree 1, n from 300 to 2500, c = 0.2). Each amplitude estimation outcome is drawn from its exact outcome distribution for the mean under the truncated walk law, so the walk bias is part of the test. All 30 outputs lie within 1 ± c. For the family G_x it asserts that degrees and list lengths do not depend on x, that every list entry changed by x_i belongs to slot i, the gap, and the node and edge counts. It also asserts the identities of the out-degree 1 case and checks, on the hard pair of [1, Theorem 7.1], membership in the class and the gap.

**Not formalized:** Theorems 1 and 2 are Claims. The push facts (P1) and (P2) of [1, 3], amplitude estimation [4] and the OR lower bounds [5, 6] are used as stated there.

## References

1. H. Wang, Z. Wei, J.-R. Wen, M. Yang. Revisiting local computation of PageRank: simple and optimal. STOC 2024. arXiv:2403.12648.
2. M. Thorup, H. Wang, Z. Wei, M. Yang. PageRank centrality in directed graphs with bounded in-degree. arXiv:2508.01257.
3. R. Andersen, C. Borgs, J. Chayes, J. Hopcroft, V. Mirrokni, S.-H. Teng. Local computation of PageRank contributions. Internet Mathematics 5 (2008).
4. G. Brassard, P. Høyer, M. Mosca, A. Tapp. Quantum amplitude amplification and estimation. Contemporary Mathematics 305 (2002).
5. C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani. Strengths and weaknesses of quantum computing. SIAM Journal on Computing 26 (1997).
6. R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf. Quantum lower bounds by polynomials. Journal of the ACM 48 (2001).
7. G. D. Paparo, M. Müller, F. Comellas, M. A. Martin-Delgado. Quantum Google in a complex network. arXiv:1303.3891.
8. V. Giovannetti, S. Lloyd, L. Maccone. Quantum random access memory. Physical Review Letters 100 (2008).
9. M. Thorup, H. Wang. Instance-optimality of bidirectional PageRank estimation. arXiv:2512.16087.
