# The k-cap process on power-law graphs: a transition at exponent 3

24 December 2026

In the k-cap process on a graph, k vertices fire at each time, and the k vertices with the most edges from them fire at the next time. It is a basic model of a brain area with inhibition. In [1] it is studied on geometric random graphs, and it is asked there (Section 3) whether on a graph with a power-law degree distribution the process is likely to converge to vertices of high degree. We answer this for the Chung-Lu model without plasticity. For degree exponents 2 < τ < 3 the answer is yes: for √n ≤ k ≤ n^{1−c} and a random start, after a constant number of steps the firing set is, up to a share of the vertices that goes to 0 like a power of k/n, the set of the k heaviest vertices, and it stays there for ever. For τ > 3 and (ln n)² ≤ k ≤ n^{1−c} the answer is no: from no start does the process stay near this set.

| Exponent | Previous best bound | Here |
|---|---|---|
| 2 < τ < 3 | none stated | A_t agrees with the k heaviest vertices up to o(k) vertices for all t ≥ t_0(τ), with high probability, from a random start, if √n ≤ k ≤ n^{1−c} (Theorem 1) |
| τ > 3 | none stated | with high probability for every start and every t, if A_t contains almost all of the k heaviest vertices, then A_{t+1} contains only a small share of them, if (ln n)² ≤ k ≤ n^{1−c} (Theorem 2) |

To our knowledge these statements are new.

## Model

Let τ > 2, α = 1/(τ − 1) and d > 0 be constants. The vertices are 1, ..., n, with the weights w_i = (1 − α)d(n/i)^α, and W = Σ w_i = (1 + o(1))dn. So the number of vertices of weight at least y is proportional to y^{−(τ−1)}. Every edge {i, j}, i ≠ j, is present with probability p_{ij} = min(1, w_iw_j/W), independently.

A set A_0 of k vertices fires at time 0. At time t + 1 the set A_{t+1} of the k vertices with the most neighbours in A_t fires. Ties are broken in any way. Let H = {1, ..., k} be the set of the k heaviest vertices, r = n/k and L = ln n. For sets A, B let e(A, B) = Σ_{v ∈ B} e(A, v), where e(A, v) is the number of neighbours of v in A. "Whp" means with probability 1 − o(1). Constants c > 0 and C ≥ 1 depend on τ, d and the constant c_0 below only, and may change from line to line. Constants with an index are fixed and at least 1.

**Theorem 1.** *Let 2 < τ < 3 and 0 < c_0 < 1/2 be constants and √n ≤ k ≤ n^{1−c_0}. There is a number t_0, which depends on τ only, such that the following holds. Let A_0 be a uniformly random set of k vertices, independent of the graph. Then whp for all t ≥ t_0*

 |A_t \ H| ≤ Ck · (L · r^{−(3−τ)/(τ−1)})^{1/4}.

**Theorem 2.** *Let τ > 3 and c_0 > 0 be constants and (ln n)² ≤ k ≤ n^{1−c_0}. For every constant δ > 0 there is a constant ε > 0, which depends on τ and δ only, such that whp for every set A_0, also if it depends on the graph, and for every t ≥ 0*

 if |A_t ∩ H| ≥ (1 − ε)k, then |A_{t+1} ∩ H| ≤ δk.

*In particular, A_0 = H gives |A_1 ∩ H| = o(k), and of any two consecutive sets at least one misses a constant share of H.*

Status: Proof.paper, with simulations. Not formalized in Lean.

## Idea

A vertex of H has about w_kw(H)/W edges to H, which is of the order r^{2α−1}. This is a positive power of r exactly if α > 1/2, so if τ < 3. Then the vertices of H support each other, and since the number of edges between two sets of k vertices is close to its mean for all such sets at once, no other set can do much better. A random start gets there in a few steps: the heaviest vertices fire first, and each step brings in all vertices down to a much smaller weight. If τ > 3, most vertices of H have no neighbour in H at all, while more than k other vertices have one.

## Proof of Theorem 1

Here 1/2 < α < 1, r ≤ √n and w_k = (1 − α)d r^α. For y between a constant and n^{−c}w_1 let T_y be the set of all vertices of weight at least y. It has Θ(ny^{−(τ−1)}) elements, and so has T_y \ T_{2y}.

**Means.** Let μ(A, v) = Σ_{i ∈ A} min(1, w_iw_v/W) and μ(A, B) = Σ_{v ∈ B} μ(A, v). For fixed sets this is the mean of e(A, B), up to at most |B| for the terms i = v. For fixed A the number μ(A, v) does not decrease when w_v increases. So μ(A, B) ≤ μ(A, H) for all sets B of k vertices.

**All sets at once.** Whp for all sets A, B of at most k vertices

 |e(A, B) − μ(A, B)| ≤ C(√(μ(A, B)kL) + kL). (1)

Indeed, e(A, B) is a sum of independent bits, one for each pair of vertices, with coefficients at most 2, so its variance is at most 2μ(A, B). By Bernstein's inequality (1) fails for fixed A and B with probability at most e^{−5kL}, and there are at most e^{3kL} pairs of sets.

**Very heavy vertices.** Let U be the set of the vertices i with w_i ≤ W/(2w_k), and

 X_t = w_k w(A_t ∩ U)/W, s_t = |A_t \ U|.

For i ∈ U and w_v ≤ 2w_k we have w_iw_v/W ≤ 1. So

 μ(A_t, v) ≤ 2X_t + s_t if w_v ≤ 2w_k, and μ(A_t, H) ≤ Ck(X_t + s_t), (2)

where the second bound uses w(H) ≤ Ckw_k. If A_t contains T_y for some y ≤ W/(4w_k), then it contains all vertices of weight between W/(4w_k) and W/(2w_k), and their number is at least |V \ U| if V \ U is not empty: if V \ U = {1, ..., i_1}, then the vertices with i_1 < i ≤ 2^{1/α}i_1 have at least half of the weight W/(2w_k), and 2^{1/α} > 2. So then

 s_t ≤ CX_t. (3)

**If X_t is large, the next set is close to H.** Suppose that s_t ≤ CX_t and X_t ≥ L. Let 0 < η ≤ 1/2, and let m be the number of v ∈ A_{t+1} with w_v ≤ (1 − η)w_k. For w_u ≤ (1 − η)w_k and w_v ≥ w_k every vertex i ∈ A_t ∩ U contributes at least ηw_kw_i/W to μ(A_t, v) − μ(A_t, u), and the other vertices contribute at least 0. So this difference is at least ηX_t. At least m vertices of H are not in A_{t+1}, so μ(A_t, H) − μ(A_t, A_{t+1}) ≥ mηX_t. On the other hand e(A_t, A_{t+1}) ≥ e(A_t, H), by the choice of A_{t+1}. With (1) and (2) we get mηX_t ≤ C(k√(X_tL) + kL), so

 m ≤ (C_1/η) k √(L/X_t). (4)

**It stays there.** Let C_2 be a constant with C_2 ≥ (8C_1)². If X_t ≥ C_2L and s_t ≤ CX_t, then (4) with η = 1/2 gives m ≤ k/4. So A_{t+1} has at least 3k/4 vertices of weight at least w_k/2. At most |V \ U| of them are not in U. We have |V \ U| · W/(2w_k) ≤ w(V \ U) ≤ n^{−c}kw_k, because W/(2w_k) ≥ n^{c}w_k and α < 1. So |V \ U| ≤ k/4, and

 X_{t+1} ≥ (k/2)(w_k/2)w_k/W ≥ cr^{2α−1}, s_{t+1} ≤ 2n^{−c}kw_k²/W ≤ X_{t+1}. (5)

Since r^{2α−1} is larger than L by a power of n, the same holds for t + 2, t + 3, and so on. Now (4) with X_t ≥ cr^{2α−1} and η = (L/r^{2α−1})^{1/4} gives m ≤ Ckη. At most Cηk vertices outside of H have a weight of more than (1 − η)w_k. So if X_t ≥ C_2L and s_t ≤ CX_t hold for t = t^*, then |A_t \ H| ≤ Ckη for all t ≥ t^* + 2. Since 2α − 1 = (3 − τ)/(τ − 1), this is the bound of the theorem. It remains to show that X_t ≥ C_2L and (3) hold for some t that is bounded by a number that depends on τ only.

**The threshold while X_t is small.** Let X_t < C_2L and s_t ≤ CX_t, and let θ be the smallest number of neighbours in A_t of a vertex in A_{t+1}. At least k/2 vertices of A_{t+1} are not among the ⌊k/2⌋ heaviest ones, so their weight is at most 2w_k. Let B' be a set of ⌈k/2⌉ of them. By (1) and (2) θk/2 ≤ e(A_t, B') ≤ 2μ(A_t, B') + CkL ≤ CkL. So θ ≤ C_3L, and all vertices with more than C_3L neighbours in A_t are in A_{t+1}.

**The first step.** The set V \ U has at most Crn^{2−τ} elements, so whp A_0 contains none of them, since the expected number is at most Cn^{2−τ}. So s_0 = 0. All weights are at least (1 − α)d. If X_0 ≥ C_2L, we are done, with s_0 = 0. If not, let y_1 = C_4rL. For w_v ≥ y_1 the mean of e(A_0, v) is at least (k − 1)min(1, cy_1/n) ≥ 16C_3L if C_4 is large enough. Since A_0 is independent of the graph, by Chernoff's bound whp all these v have more than C_3L neighbours in A_0. So T_{y_1} ⊂ A_1. We have y_1 ≤ W/(4w_k), since r^{1+α}L ≤ Cn^{(1+α)/2}L is smaller than n by a power of n, and y_1 ≤ n^{−c}w_1, since α > 1/2.

**The next steps.** For t ≥ 1 let y_{t+1} = C_4Ly_t^{τ−2}. Suppose that T_{y_t} ⊂ A_t and X_t < C_2L. By (3) s_t ≤ CX_t. The set T_{y_t} does not depend on the graph. For w_v ≥ y_{t+1} the mean of e(T_{y_t}, v) is at least

 cn y_t^{−(τ−1)} · min(1, y_ty_{t+1}/W) ≥ cC_4L ≥ 16C_3L

if C_4 is large enough. Here C_4L ≤ y_t ≤ y_1 for all t: if y_t ≤ y_1, then y_{t+1} ≤ C_4Ly_1^{τ−2} ≤ y_1 for large n, since τ − 2 < 1 and y_1 is a power of n. So y_t ≤ W/(4w_k), as needed for (3), and y_ty_{t+1}/W ≤ CLy_1^{τ−1}/n ≤ 1, since y_1^{τ−1} is at most n^{(τ−1)/2} up to powers of L, and τ < 3. So by Chernoff's bound whp all these v have more than C_3L neighbours in T_{y_t} ⊂ A_t, and T_{y_{t+1}} ⊂ A_{t+1}.

Up to powers of L, y_t is r^{(τ−2)^{t−1}}. Let t_1 be the smallest t with (τ − 2)^{t−1} < α. If X_t < C_2L for all t < t_1, then T_{y_{t_1}} ⊂ A_{t_1}. But y_{t_1} is smaller than w_k by a power of n, so T_{y_{t_1}} has more than k elements, a contradiction. So X_t ≥ C_2L for some t < t_1, and for the first such t we have (3). This is the time t^* above, and the theorem holds with t_0 = t_1 + 1. ∎

## Proof of Theorem 2

Here 0 < α < 1/2. Let γ = 1 − 2α > 0. We have w(H) ≤ Ckr^α, so w(H)²/W ≤ Ckr^{−γ}. Let C_0 = 16/γ and ε = min(1/2, δ/(2C_0)).

**(a)** Whp e(H, H) ≤ kr^{−γ/2}, by Markov's inequality.

**(b)** Whp e(D, H) ≤ C_0εk for all sets D of at most εk vertices. For a fixed D the mean number of edges between D and H is at most w(H)²/W ≤ Ckr^{−γ}, because w(D) ≤ w(H). Every edge is counted at most twice in e(D, H). So the probability of the opposite is at most (Cr^{−γ}/ε)^{C_0εk/2} ≤ r^{−γC_0εk/4} = r^{−4εk} for large n, and there are at most (Cr/ε)^{εk} ≤ r^{2εk} sets D.

**(c)** Whp every set A' ⊂ H of at least k/2 vertices has neighbours in more than k vertices outside of H. By Chernoff's bound whp every vertex of H has at least cw_k neighbours, since w_k ≥ cn^{αc_0}. The mean of e(H, u) is at most Cr^{−γ} for u ∉ H, and r ≥ n^{c_0}. So whp all these numbers are at most a constant C_5. So A' has at least (ckw_k/2 − e(H, H))/C_5 neighbours outside of H, which is more than k.

Now let |A_t ∩ H| ≥ (1 − ε)k. By (c) more than k vertices have a neighbour in A_t, so all vertices in A_{t+1} have one. By (a) and (b), with D = A_t \ H, at most e(H, H) + e(D, H) ≤ (C_0ε + r^{−γ/2})k vertices of H have a neighbour in A_t. For large n this is at most δk, since C_0ε ≤ δ/2. The case A_t = H has D = ∅, so there only r^{−γ/2}k = o(k) vertices are left. With δ = 1/2 at least one of two consecutive sets misses at least a share min(ε, 1/2) of H. The statements (a), (b) and (c) are about the graph only, so this holds for all starts and all t. ∎

## Simulations

Two runs from a random start for each row, average degree d = 20. The table shows the share of the k vertices of largest degree (not of largest weight, as in the theorems) in the firing set when the process has reached a cycle (period 1 or 2):

| τ | n = 4000, k = 40 | n = 12000, k = 40 | n = 12000, k = 200 |
|---|---|---|---|
| 2.3 | 0.95, 0.90 | 0.85, 0.88 | 0.92, 0.92 |
| 2.7 | 0.80, 0.85 | 0.88, 0.85 | 0.85, 0.86 |
| 3.5 | 0.62, 0.55 | 0.40, 0.40 | 0.56, 0.56 |
| 5 | 0.05, 0.17 | 0.00, 0.00 | 0.08, 0.11 |

On larger graphs, with k = ⌊√n⌋, a random start and ties that go to the lighter vertex (one run each), the share |A_t \ H|/k, as the mean of the last two steps when a cycle is reached, is for n = 10⁴ / 10⁵ / 10⁶:

| τ | d = 20 | d = 5 |
|---|---|---|
| 2.2 | 0.08 / 0.05 / 0.03 | 0.17 / 0.11 / 0.07 |
| 2.5 | 0.14 / 0.11 / 0.07 | 0.27 / 0.19 / 0.16 |
| 2.8 | 0.20 / 0.17 / 0.17 | 0.45 / 0.36 / 0.39 |
| 3.2 | 0.38 / 0.41 / 0.39 | 0.71 / 0.86 / 0.87 |
| 3.5 | 0.52 / 0.54 / 0.63 | 0.85 / 0.97 / 0.99 |
| 4 | 0.79 / 0.80 / 0.96 | 0.90 / 0.98 / 1.00 |

For τ = 2.2 and 2.5 the share falls with n. Near τ = 3 the powers of n/k in the theorems are small, and these sizes do not show the limit: for τ = 2.8 the share hardly changes from 10⁵ to 10⁶.

Run: `python sim/power_law.py` and `python sim/power_law_large.py`

## Scope

- The case τ = 3 is not covered, and Theorem 1 needs √n ≤ k ≤ n^{1−c_0} and a random start. Some condition on the start is needed: whp the graph has more than k/2 edges that are components of their own, and for even k the k endpoints of k/2 of them fire for ever if A_0 consists of them.
- Theorem 1 does not say that one fixed set fires in the end. In the simulations the process mostly alternates between two sets.
- Theorem 2 says that the process does not stay near H. It does not say where it goes, and it does not exclude that a constant share of H fires again and again. For τ slightly above 3 and moderate n/k a large part of H can fire, as in the simulations for τ = 3.5.
- Both theorems are asymptotic, for the Chung-Lu model with constant average degree, without plasticity. In the simulations k is below √n in some rows.

## References

[1] M. Reid, S. S. Vempala. The k-cap process on geometric random graphs. COLT 2023, PMLR 195. arXiv:2203.12680
