# Consensus time of edge averaging: proofs

References [1], [2], ... are those of the [README](../README.md).

## 0. Setting

G = (V, E) is a connected graph, finite with n = |V| >= 2 vertices or infinite with bounded degree. Every edge has an independent Poisson clock of rate 1. When the clock of xy rings, the opinions at x and y are replaced by their average.
f_t(v) is the opinion at v at time t, osc(f) = sup |f(u) - f(v)|, and tau_eps is the first time t with osc(f_t) <= eps. The number osc(f_t) does not increase in t.
ln is the natural logarithm.

*Weights.* f_t(v) = sum_u w_t(v,u) f_0(u), where w_t(v,.) >= 0 depends only on the clocks and sums to 1. Each averaging step is a symmetric matrix, and the reversed order of the rings up to time t has the same law. So for fixed t and v
(compare Proposition 3.1 of [3]) the vector w_t(v,.) has the law of the averaging process at time t started from the indicator function of v. In Section 1 (w_t) is this process, w_0 = 1_v, and q_t = sum_u w_t(u)^2. So q_0 = 1.

*Dirichlet eigenvalues.* For r >= 1 let L(r) be the largest number with

    sum_(xy in E) (g(x) - g(y))^2 >= L(r) sum_x g(x)^2   for all g: V -> R that are nonzero at no more than r vertices.

L is nonincreasing, and L(r) > 0 for r < n. For 0 < q <= 1 let

    Phi(q) = int_q^1 ds / (s L(4/s)),   with the value +infinity if L(4/q) = 0.

Phi is nonincreasing in q, and Phi(1) = 0 if n > 4.

## 1. Theorem 1 (every graph)

The case of the function 1/q^2 in place of Phi, which fits every graph, is Lemma 2.2 of [1].

Let kappa = (1 - 1/e)/4 = 0.158... For every start v and every t >= 0

    E exp(-Phi(q_t)) <= e^(-kappa t),   so   P(Phi(q_t) <= kappa t/2) <= e^(-kappa t/2).

**Proof.** *One ring.* If xy rings, the sum of squares drops by delta_xy = w(x)^2 + w(y)^2 - (w(x)+w(y))^2/2 = (w(x)-w(y))^2/2.

*All rings together.* Let g = (w - q/4)_+. It is nonzero only where w > q/4, at fewer than 4/q vertices, since w sums to 1. Also g^2 >= w^2 - 2(q/4)w, so sum g^2 >= q - q/2 = q/2. As |g(x)-g(y)| <= |w(x)-w(y)|,

    sum_e delta_e >= (1/2) L(4/q) (q/2) = q L(4/q)/4.                                                  (1.1)

*Growth of X = Phi(q).* Suppose L(4/q) > 0. For s <= q we have s L(4/s) <= q L(4/q), so the ring of e raises X by at least x_e = delta_e/(q L(4/q)), possibly to +infinity. By (1.1) the numbers x_e sum to at least 1/4.
Since 1 - e^(-x) >= (1 - 1/e) min(x,1), either some x_e >= 1 or all are below 1, and in both cases sum_e (1 - e^(-x_e)) >= (1 - 1/e)/4 = kappa.
All clocks have rate 1, so in the state w the drift of e^(-X) is at most -kappa e^(-X). If L(4/q) = 0, then e^(-X) = 0 from then on.
Hence e^(kappa t) e^(-X_t) is a nonnegative supermartingale. (On an infinite graph w_t has finite support and only the edges that touch it matter; as the degrees are bounded there are finitely many rings of such edges in finite time, and one stops at the k-th of them and lets k tend to infinity.)
This gives the first claim, and Markov's inequality gives the second. QED

## 2. Theorem 2 (consensus time on finite graphs)

Let n be finite, 0 < eps <= 1, and let the f_0(v) be i.i.d. with values in [-1,1] and mean mu. Put q* = eps^2/(32 ln n). If 128 ln n/eps^2 < n, then

    E tau_eps <= 13 Phi(q*) + 52 ln n + 1.

**Proof.** Let t* = (2/kappa) max(Phi(q*), 4 ln n); 2/kappa < 13. As 4/q* < n, Phi(q*) is finite.

*One vertex.* The weights and the opinions are independent. By Theorem 1, for t >= t* the probability of Phi(q_t) <= Phi(q*) is at most e^(-kappa t/2) <= n^(-4), and otherwise q_t < q*. Given the clocks, f_t(v) - mu is a sum of independent centred terms with ranges of length at most
2 w_t(v,u). By Hoeffding's inequality P(|f_t(v) - mu| >= eps/2) <= n^(-4) + 2 exp(-eps^2/(8q*)) = 3 n^(-4). A sum over v gives P(tau_eps > t) <= 3 n^(-3) for every t >= t*.

*Long times.* Let S_t be the sum of the squares of f_t(v) - m, m the average of f_0, which does not change. Then d/dt E S_t <= -(1/2) lambda E S_t, where lambda is the spectral gap of the graph Laplacian. For g with sum 0 and |g(x)| maximal, g changes sign on a path from x with at most n-1 edges,
so g(x)^2 <= n sum_e (difference of g)^2 and lambda >= 1/n^2. With S_0 <= n (the sum of squares about the average is at most the sum of f_0(v)^2) and osc(f_t)^2 <= 2 S_t, P(tau_eps > t) <= (2n/eps^2) e^(-t/(2n^2)).

*Expectation.* Let t_1 = 2n^2 ln(2n^4/eps^2). Then E tau_eps <= t* + 3 n^(-3) t_1 + int_(t_1)^inf (2n/eps^2) e^(-t/(2n^2)) dt <= t* + 6 ln(2n^4/eps^2)/n + 2/n. The assumption gives n >= 866 and 1/eps^2 < n, so the last two terms are at most 0.3. QED

## 3. Corollary 3 (families of graphs)

Let n, eps and the opinions be as in Theorem 2.

(a) *Two-dimensional at small scales.* If L(r) >= a/r for all 1 <= r <= 128 ln n/eps^2, then E tau_eps <= (1700/a + 52) ln n/eps^2 + 1.

(b) *Dimension D.* If D > 0 and L(r) >= a r^(-2/D) for all 1 <= r <= 128 ln n/eps^2, then E tau_eps <= (7 D/a) (128 ln n/eps^2)^(2/D) + 52 ln n + 1.

(c) *Expanders.* If L(r) >= a for all 1 <= r <= 128 ln n/eps^2, then E tau_eps <= (13/a) ln(32 ln n/eps^2) + 52 ln n + 1.

(d) *All graphs.* L(r) >= 1/r^2 for r < n, so E tau_eps <= 7 (128 ln n/eps^2)^2 + 52 ln n + 1. For 128 ln n/eps^2 < n this is the upper bound of order ln^2 n/eps^4 of [1].

**Proof.** In (b) Phi(q) <= (4^(2/D)/a) int_q^1 s^(-1-2/D) ds <= (D/(2a)) (4/q)^(2/D), and 4/q* = 128 ln n/eps^2. Multiply by 13 and round up. (a) is D = 2: 13 * 128 = 1664 < 1700. (c): Phi(q) <= ln(1/q)/a.
(d): let g be nonzero on a set S of at most r < n vertices and |g(x)| maximal. A shortest path from x to the complement of S has at most r edges, so g(x)^2 <= r sum_e (difference of g)^2, and sum g^2 <= r g(x)^2. So a = 1 and D = 1 in (b). QED

**Remark (isoperimetry).** Let the degrees be at most Delta. If every set S of at most r vertices has at least h|S| boundary edges, then L(r) >= h^2/(2 Delta): by the co-area formula h sum g^2 <= sum_e |g(x)^2 - g(y)^2| <= (sum_e (g(x)-g(y))^2)^(1/2) (2 Delta sum g^2)^(1/2) for g >= 0,
and |g| has no larger differences than g. So (a) holds if |boundary of S| >= b |S|^(1/2) for all sets of at most 128 ln n/eps^2 vertices, with a = b^2/(2 Delta), and (c) holds for graphs with edge expansion h for sets of this size, with a = h^2/(2 Delta).

**Remark (spectral gap).** For graphs that expand at all scales the order ln n follows from a standard argument that needs no independence. Let lambda be the spectral gap of the Laplacian and f_0 any opinions in [-1,1]. As in the proof of Theorem 2, P(tau_eps > t) <= min(1, (2n/eps^2) e^(-lambda t/2)), and integration gives

    E tau_eps <= (2/lambda)(ln(2n/eps^2) + 1).

Compare Theorem 2.1 of [7] for a related process. On an expander lambda is bounded below, so this has order ln n + ln(1/eps). Part (c) asks for expansion of sets of at most 128 ln n/eps^2 vertices only, while lambda may tend to 0. On a torus of fixed dimension lambda has order n^(-2/d), and this bound does not give ln n.

## 4. Theorem 4 (grids)

Let d >= 1 be fixed, G = (Z/m)^d the discrete torus with m >= 3 and n = m^d vertices. There are positive numbers c, C, eps_0 that depend only on d such that for i.i.d. opinions, uniform on {-1,1}, every eps in (0, eps_0] and all n >= C eps^(-17)

    c (ln n + (ln n/eps^2)^(2/d)) <= E tau_eps <= C (ln n + (ln n/eps^2)^(2/d)).

The upper bound holds for all i.i.d. opinions in [-1,1]. Below, "large n" means n >= C eps^(-17) with C = C(d) large.

**Upper bound.** Every nonempty set S of at most n/2 vertices has at least b_d |S|^(1-1/d) boundary edges, b_d = 2(1 - 2^(-1/d)). For d = 1 there are at least 2. Let d >= 2 and let N_i be the number of lines in direction i that meet S.
By the inequality of Loomis and Whitney [2], |S|^(d-1) <= N_1 ... N_d, since N_i is the size of the projection of S along direction i. So N_i >= |S|^(1-1/d) for some i. At most |S|/m of these lines lie inside S, and |S|/m = |S|^(1-1/d) (|S|/n)^(1/d) <= 2^(-1/d) |S|^(1-1/d). Each of the other lines is a cycle that meets S and its complement, so it has at least 2 boundary edges. So for 1 <= |S| <= r <= n/2 the boundary has at least b_d r^(-1/d) |S| edges, and the isoperimetric remark with h = b_d r^(-1/d) and Delta = 2d gives L(r) >= a_d r^(-2/d), a_d = b_d^2/(4d). For large n, 128 ln n/eps^2 <= n/2, and (b) with D = d applies.

**Lower bound ln n.** Let t = ln n/(8d) and eps < 1. A vertex is untouched up to time t with probability at least e^(-2dt) = n^(-1/4). Choose at least c n vertices with pairwise distance at least 2. These events are independent for them, and independent of the opinions. So with probability tending to 1 there are an untouched vertex with opinion 1
and an untouched vertex with opinion -1, and then osc(f_t) = 2.

**Lower bound (ln n/eps^2)^(2/d).** Let p_t(v,u) = E w_t(v,u). It is the transition probability of the walk that crosses each edge at rate 1/2. With |p_t|^2 = sum_u p_t(v,u)^2 = p_(2t)(v,v) the classical bounds for the torus give, for 1 <= t <= m^2,

    |p_t|^2 >= c_2 t^(-d/2),   max_u p_t(v,u) <= C_3 t^(-d/2),   |p_t|^2 <= C_3 t^(-d/2).

Let t = c_1 (ln n/eps^2)^(2/d) with a small c_1 = c_1(d); t >= 1 and t <= m^2 for large n.

*Step 1 (unusual starts).* Let S = sum_u p_t(v,u) f_0(u) = E[f_t(v) | f_0]. Let k = 8 eps/|p_t|^2 and let P' be the product measure under which f_0(u) in {-1,1} has mean tanh(k p_t(v,u)). For eps <= eps_0 we have k max p_t <= 8 eps C_3/c_2 <= 1. As tanh(x) >= x/2 on [0,1], E' S >= (k/2)|p_t|^2 = 4 eps.
The variance of S under P' is at most |p_t|^2 <= C_3 eps^2/(c_1^(d/2) ln n), so P'(S >= 3 eps) >= 3/4 for large n. The relative entropy of P' to P is at most sum_u k p_t(v,u) tanh(k p_t(v,u)) <= k^2 |p_t|^2 = 64 eps^2/|p_t|^2 <= (64 c_1^(d/2)/c_2) ln n.
The entropy inequality P(A) >= exp(-(H(P'|P) + ln 2)/P'(A)) gives P(S >= 3 eps) >= n^(-1/4)/3 if c_1 is small enough.

*Step 2 (one vertex).* f_t(v) <= 1, so 3 eps <= E[f_t(v)|f_0] <= 2 eps + P(f_t(v) >= 2 eps | f_0) on the event S >= 3 eps. Hence P(f_t(v) >= 2 eps) >= eps n^(-1/4)/3.

*Step 3 (many vertices).* Let r = ceil(2d e^2 t + 2 ln n), and let F(v) be the opinion at v at time t if only the edges inside the ball of radius r about v are used. If F(v) is not f_t(v), then some walk of r edges (vertices may repeat) that starts at v has rings before time t in decreasing order of time along the walk. There are at most (2d)^r walks,
and each has this property with probability at most t^r/r!. So P(F(v) is not f_t(v)) <= (2d e t/r)^r <= e^(-r) <= n^(-2). For large n there are N >= n^(3/4) disjoint balls of radius r, since r is at most of order (ln n/eps^2)^(2/d) + ln n, which is at most a small multiple of n^(1/(4d)) for n >= C eps^(-17) and C large. The numbers F(v) at their centres are independent, and
P(F(v) >= 2 eps) >= eps n^(-1/4)/3 - n^(-2) >= eps n^(-1/4)/4. So with probability at least 1 - exp(-eps n^(1/2)/4) - n^(-1) some vertex has f_t(v) >= 2 eps.
The average m of the opinions does not change and has variance 1/n, so |m| < eps with probability tending to 1. Then some vertex has opinion at most m < eps at time t, and osc(f_t) > eps. So P(tau_eps > t) >= 1/2 and E tau_eps >= t/2 for large n. QED

**Special cases.** For fixed eps the order is ln^2 n for d = 1, which is the result of [1] for the cycle, and ln n for every d >= 2. In dimension 2 the order is ln n/eps^2. In dimension d >= 3 the dependence on eps disappears as long as eps^2 is at least of order (ln n)^(1-d/2).
