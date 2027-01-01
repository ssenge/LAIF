# Voter model with reordered updates: proofs

## Setting

G is a connected graph with n vertices, edge set E, degrees d_v, maximum degree Δ. Each step picks one of the 2|E| directed edges a→b uniformly, and b copies the opinion of a. Initial opinions are independent Bernoulli(p). Let f be the final common opinion. For t > 0 the sequence ω_t arises from the sequence ω of updates by swapping each two neighbouring entries at rate one up to time t. (With rate 1/2 per pair, as in the generator (2.12) of [1], t is replaced by t/2 in all bounds below.) An index k is pivotal if swapping the entries k and k+1 changes f. Lemma 3.2 of [1] states

(1) P(f(ω) ≠ f(ω_t)) ≤ t·E|Piv|, where Piv is the set of pivotal indices of ω.

L denotes the graph Laplacian and λ its smallest positive eigenvalue. For vertices u, v let h(u,v) be the expected number of steps until two walkers started at u and v meet, when a step picks a uniform directed edge a→b and moves every walker at b to a. So h(u,u) = 0.

## Lemma 1 (exact number of pivotal swaps)

E|Piv| = 2p(1-p)·Q with

Q = 1/(4n|E|²) · [ Σ_b Σ_{a≠c, a~b, c~b} h(a,c) + 2 Σ_b d_b Σ_{a~b} h(a,b) ].

*Proof.* Trace the final opinion backwards: an entry a→b moves the traced position from b to a and leaves every other position. Let X be the position after tracing all entries with index larger than k+1. It is a function of these entries only. It is uniform on the vertices: for each initial vertex, the probability that its opinion wins is 1/n, since the number of vertices that carry it is a martingale (its steps +1 and -1 are equally likely).

Let e, e' be the entries k, k+1. If the two orders of e, e' trace X to the same vertex, the swap is not pivotal. Otherwise they trace it to two vertices u ≠ v. The entries before k then trace u and v to initial vertices, which are equal exactly if the two walkers have met within k-1 steps. If they have not met, the two initial opinions are independent, and they differ with probability 2p(1-p). X, (e,e') and the entries before k are independent, and Σ_{k≥1} P(not met within k-1 steps) = h(u,v). So Q is the sum of h(u,v) over all ordered pairs (e,e') and all values of X, divided by n(2|E|)².

It remains to list the cases with u ≠ v. If neither entry has its head at the tail or head of the other, the two orders give the same map.
- e = a→b, e' = c→b with a ≠ c: only X = b matters, and {u,v} = {a,c}. This gives the first sum.
- e = a→b, e' = b→d. For X = d the order e, e' gives d → b → a and the other order gives b, so {u,v} = {a,b}. This holds also for d = a. For each a→b there are d_b choices of d. If d ≠ a, the position X = b is traced to a in both orders, and other positions do not move.
- e = b→d, e' = a→b: the same with the roles exchanged, again with {u,v} = {a,b}.
- If e = a→b and e' = b→a, both of the last two cases apply, one with X = a and one with X = b, and each contributes h(a,b).

The last two cases give the second sum. ∎

## Lemma 2 (meeting times)

h(u,v) ≤ 10 n|E|/λ for all u, v (n ≥ 2).

*Proof.* Let directed edges ring as independent Poisson processes of rate 1. The time in steps is 2|E| times the time in this clock, in expectation. Two walkers at different vertices never use the same ring. So until they meet they move as two independent walks with generator -L. The pair of independent walks is a symmetric chain on V×V with uniform stationary law π and spectral gap λ. Let A be the diagonal, π(A) = 1/n, and T its hitting time.

If g vanishes on A, then (E_π g)² ≤ (1-π(A)) E_π g², so Var g ≥ π(A) E_π g², and the Dirichlet form of g is at least λπ(A) E_π g². Hence P_π(T > s) ≤ e^{-λs/n} and E_π T ≤ n/λ.

For one walk, P_s(x,y) ≤ 1/n + e^{-λs}, which is at most 2/n for s = ln(n)/λ. So the pair has at time s a density of at most 4 with respect to π, and E_{u,v} T ≤ s + 4E_π T ≤ (ln n + 4n)/λ ≤ 5n/λ. Multiply by 2|E|. ∎

## Theorem 1

For every connected graph and every t > 0,

P(f(ω) ≠ f(ω_t)) ≤ (4t/λ) · Σ_v d_v² / |E|.

*Proof.* The bracket in Lemma 1 has at most Σ d_b² + 2Σ d_b² terms, each at most 10n|E|/λ. So Q ≤ 7.5 Σ d_v²/(λ|E|). Use 2p(1-p) ≤ 1/2 and (1). ∎

## Theorem 2 (a hub in an expander)

Let H_m be connected 4-regular graphs with m vertices and Laplacian gap at least λ_0 > 0 with λ_0 independent of m. Such graphs exist for all large m; random 4-regular graphs have this property with high probability [2]. Let 1 ≤ D ≤ m, and let G be H_m with one further vertex z joined to D vertices of H_m. Then G has n = m+1 vertices, |E| = 2m+D, and maximum degree max(D,5), with n·D/|E| ≥ D/3, and

P(f(ω) ≠ f(ω_t)) ≤ C t (1 + D²/n) for every t > 0, with C depending only on λ_0.

*Proof.* Gap of G: let g be a function on V(G), 𝓔 = Σ_{edges}(g(x)-g(y))², and let μ be the mean of g on H_m. Then Σ_{H_m}(g-μ)² ≤ 𝓔/λ_0. With S the set of neighbours of z, averaging over b in S gives

(g(z)-μ)² ≤ (2/D) Σ_{b∈S} (g(z)-g(b))² + (2/D) Σ_{b∈S} (g(b)-μ)² ≤ 2(1+1/λ_0) 𝓔.

So Σ_V (g-μ)² ≤ (2+3/λ_0) 𝓔, and the gap of G is at least λ_0/(3+2λ_0). Further Σ d_v² ≤ 25m + D² and |E| ≥ 2m. Insert this in Theorem 1. Finally nD/|E| ≥ mD/(3m) = D/3. ∎

## Corollary 3

Let D_n be integers with D_n → ∞ and D_n/n → 0. For n ≥ n_0 let G_n be the graph of Theorem 2 with n vertices and D = D_n, and for n < n_0 any connected graph with n vertices. Put M_n = max(1, D_n²/n) and t_n = (D_n M_n)^{-1/2}. Then

t_n·n·Δ_n/|E_n| → ∞ and P(f(ω) ≠ f(ω_{t_n})) → 0.

So Cov(f(ω), f(ω_{t_n})) → p(1-p), and not to 0: both values are Bernoulli(p), so the covariance is p(1-p) - P(f(ω) ≠ f(ω_{t_n}))/2.

If t_n is chosen with t_n·n·Δ_n/|E_n| → c in (0,∞), then also P(f(ω) ≠ f(ω_{t_n})) → 0.

If D_n ≤ √n, then sup_n n·Δ_n/|E_n| = ∞, and still P(f(ω) ≠ f(ω_t)) ≤ C't for all n and t, with one constant C': the consensus opinion is dynamically exclusion stable in the sense of Definition 1.3 of [1].

*Proof.* For large n, Δ_n = D_n. We have t_n D_n = (D_n/M_n)^{1/2} = min(√D_n, √(n/D_n)) → ∞, and t_n n Δ_n/|E_n| ≥ t_n D_n/3. By Theorem 2 the probability is at most 2C t_n M_n = 2C (M_n/D_n)^{1/2} = 2C·max(D_n^{-1/2}, (D_n/n)^{1/2}) → 0. In the second case t_n is of order 1/D_n, since nΔ_n/|E_n| lies between D_n/3 and D_n for large n, and t_n M_n is of order max(1/D_n, D_n/n) → 0. The third statement is Theorem 2 with D²/n ≤ 1 for n ≥ n_0. For the finitely many n < n_0 use (1), since E|Piv| is finite by Lemma 1. ∎

## Remark (relation to the bound with the maximum degree)

Let 𝓐 be the generator of two independent walks from Lemma 2. It is symmetric, so Σ_{u,v} (𝓐h)(u,v) = 0. Off the diagonal 𝓐h = -2|E|, and at (b,b) it is 2Σ_{a~b} h(a,b). This gives Σ over directed edges a→b of h(a,b) = |E|n(n-1). Also h(a,c) ≤ h(a,b) + h(b,c), since walkers that have met stay together. So

Q ≤ 1/(n|E|²) · Σ_b d_b Σ_{a~b} h(a,b) ≤ nΔ/|E|,

and the factor Δ is needed only if the first sum is dominated by vertices of large degree, as in a star.

## References

1. G. Amir, O. Angel, R. Baldasso, D. de la Riva. Voter model stability with respect to conservative noises. arXiv:2509.02717
2. J. Friedman. A proof of Alon's second eigenvalue conjecture and related problems. Memoirs of the American Mathematical Society 195, 910, 2008
