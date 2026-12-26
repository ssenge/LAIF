# Constant-round dominating sets on sparse graphs: the fractional optimum, and ratios below d + 1

Posted 26 Dec 2026. Status: Proof.paper, with the proofs below and numerical checks of single steps in [`sim/`](sim/).

## Result

The model is the deterministic LOCAL model: synchronous rounds, messages of unbounded size, unique identifiers of O(log n) bits. For a graph G let γ(G) be the smallest size of a dominating set and γ_f(G) ≤ γ(G) the optimum of its linear relaxation, the least x(V) over x ≥ 0 with x(N[v]) ≥ 1 for every vertex v. The maximum average degree mad(G) is the largest average degree of a subgraph, and ∇₁(G) is the largest ratio |E(J)|/|V(J)| over all depth-1 minors J of G, which arise by contracting disjoint connected sets of radius at most 1 and deleting vertices and edges. For d ≥ 2 and β ≥ 1 let C(d, β) be the class of all graphs with mad(G) ≤ d and ∇₁(G) ≤ β. Rounds are constant when they depend only on d, β and ε.

**Theorem 1.** For every ε ∈ (0, 1] a constant-round algorithm computes on every G in C(d, β) a fractional dominating set of total weight at most (1 + ε) γ_f(G).

On classes that exclude a fixed minor this was shown in [6], and for general covering programs with short messages in [2, Theorem A]. The classes C(d, β) also contain graphs outside every such class.

**Theorem 2.** For every ε ∈ (0, 1] a constant-round algorithm computes on every G in C(d, β) a dominating set of size at most (d + 1 + ε) γ_f(G).

**Theorem 3.** If d is not an even integer, there is a constant c_d > 0 and a constant-round algorithm that computes on every G in C(d, β) a dominating set of size at most (d + 1 − c_d) γ_f(G). For odd integers d, c_d = 1/(16d⁵) works.

**Theorem 4.** Let t ≥ 1. On the graphs in C(d, β) without a subgraph K_{2,t}, that is, in which any two vertices have fewer than t common neighbours, Theorems 1, 2 and 3 hold in broadcast CONGEST, where every vertex sends one message of O(log n) bits per round, the same to all neighbours. The number of rounds depends only on d, β, t and ε.

**Corollary 5.** Let d ≥ 3 be an odd integer and ρ ≥ 1 rational. On the graphs with mad(G) ≤ d in which every nonempty minor has at most ρ times as many edges as vertices, a constant-round algorithm in broadcast CONGEST computes a dominating set of size at most (d + 1 − 1/(16d⁵)) γ_f(G). The number of rounds depends only on d and ρ.

Every class that excludes a fixed minor has such a ρ. In [2, Section I, open problem 2] it is asked whether, for integers 2a, an excluded minor and a density of at most a in all subgraphs suffice for the ratio 2a + 1; Corollary 5 with d = 2a shows this for odd 2a. For planar graphs of girth at least 6, where d = 3, the ratio is 4 − 1/3888, compared with 4 in [2, Theorem C].

In [1] the ratio d + 1 + ε was obtained on these classes against γ(G), and five questions were stated, among them the following. Question 5.1 asks for the same ratio against γ_f(G); Theorem 2 gives it. Question 5.3 asks whether for every real d ≥ 2 some such class admits no constant-round algorithm with a ratio below d + 1. For even integers d this holds by the lower bound in [1, Section 3.9]; by Theorem 3 it does not hold for any other d ≥ 2. Question 5.4 asks whether ε can be removed from d + 1 + ε; by Theorem 3 it can for every d ≥ 2 that is not an even integer. For d = 2 it can be removed by [2, Theorem C], and for even d ≥ 4 on classes in which all minors have density at most d/2, again by [2, Theorem C]. Question 5.5 asks for the ratio d + 1 + ε in the CONGEST model; Theorem 4 gives it, against γ_f, for the graphs without a subgraph K_{2,t}.

| Class C(d, β) | Previous best bound | Here |
|---|---|---|
| every d ≥ 2, against γ_f | none stated for these classes; under excluded minors d + 1 if d is not an integer or all minors have density at most d/2 [2, Theorem C], and otherwise d + 1 + ε, implied by the same theorem | d + 1 + ε |
| odd d | d + 1 + ε against γ [1] | d + 1 − 1/(16d⁵) against γ_f |
| d not an integer | d + 1 + ε against γ [1]; below d + 1 under excluded minors, implied by [2, Lemma E.2] | below d + 1 against γ_f |
| even d | d + 1 + ε against γ, lower bound d + 1 [1] | d + 1 + ε against γ_f |

On graphs of maximum degree Δ whose vertices all have odd degree, a ratio of (Δ + 1)/2 follows from [3] with the weak 2-colouring of [4]. The odd case of Theorem 3 uses the same colouring on the part of the graph where the rounding is tight.

## Proof of Theorem 1

The algorithm is the one of [1, Section 3] with one change in the definition of the hard sets. Let r = ⌈d/2⌉. For a nonempty vertex set A let X(A) be the set of common neighbours of all vertices of A.

**Constants.** Let ρ ∈ (0, 1], η = ρ/(2(r + 2)), K = 1 + d + d/ρ, c = η/(4(K + 2)), Q = (4β + 6β/ρ)/c, Q′ = Q/η and m = ⌈Q′⌉. They depend only on d, β and ρ, and Q ≥ 1.

**Hard sets.** Let τ(A) be the least total weight of a function f ≥ 0 with f = 0 on A and f(N[u]) ≥ 1 for every u in X(A), and τ(A) = 0 if X(A) is empty. The set A is *hard* if |A| ≤ r and τ(A) > Q′. In [1] a set is hard if no q vertices outside A dominate X(A). Every u in X(A) may use weight on itself, so τ(A) is finite; it is a linear program on the vertices within distance 2 of A. Any two vertices of a hard set have a common neighbour.

**Fix y.** For the analysis let y ≤ 1 be a fractional dominating set of weight Y = γ_f(G). The algorithm does not use it.

**Step 1 (heavy vertices).** The set U of vertices u with y(N[u]) > K has at most ρY vertices. Take S at random, with each vertex w in S independently with probability y_w. For u in U the expected number of neighbours in S is y(N(u)) > K − 1. Counting degrees in G[U ∪ S], (K − 1)|U| ≤ E[2|E(G[U ∪ S])|] ≤ d(|U| + Y), so |U| ≤ dY/(K − 1 − d) = ρY.

**Step 2 (duality).** For a vertex v with at least one neighbour let P(v) be the least weight of a function g with 0 ≤ g ≤ y and g(N[u]) ≥ 1 − η for every u in N(v). The function y is feasible. Let T be the set of vertices v with P(v) > Q, and for v outside T with a neighbour let g_v be an optimal g, so g_v(V) ≤ Q. By linear programming duality P(v) is the maximum over z ≥ 0 on N(v) of

Φ(z) = (1 − η) z(V) − Σ_w y_w · max(0, z(N[w]) − 1).

For v in T take an optimal z and let O be the set of vertices w with z(N[w]) > 1. Then:

- (a) z(V) > Q ≥ 1, and v lies in O, since N[v] contains the support of z.
- (b) If z_u > 0, then y(N[u] ∩ O) ≤ 1 − η, since otherwise lowering z_u slightly would increase Φ. So y(N[u] \ O) ≥ η.
- (c) z_u ≤ 1 for every u, since z_u > 1 would put all of N[u] into O, against (b).

**Step 3 (few bad vertices).** |T| ≤ ρY. Take S at random, with each w in S independently with probability y_w/2. Build a depth-1 minor J: each s in S is the centre of a star; each vertex of (T ∪ U) \ S is a branch set of its own; every other vertex with a neighbour in S joins the star of one of these neighbours, chosen uniformly; the remaining vertices are deleted. Then |V(J)| ≤ |S| + |T| + |U| and |E(J)| ≤ β|V(J)|.

Fix v in T and condition on v ∉ S, which has probability at least 1/2. Then v is a branch set of its own. Call the branch set of a vertex u in N(v) *good* if it is a single vertex or a star whose centre is not in O. A good branch set carries weight at most 1 under z: for a single vertex by (c), and for a star with centre s ∉ O because it lies in N[s] and z(N[s]) ≤ 1. Every branch set that meets N(v) is adjacent to v in J, so deg_J(v) is at least the z-weight of the vertices in good branch sets.

Every u with z_u > 0 lies in a good branch set with conditional probability at least c:

- If u is in T ∪ U, it is outside S with probability at least 1/2 and then a branch set of its own.
- Otherwise y(N[u]) ≤ K. If u ∉ O and y_u ≥ η/2, then u is in S with probability at least η/4, and it is the centre of a star outside O.
- Otherwise M = N(u) \ O has y(M) ≥ η/2 by (b), and v ∉ M by (a). With probability at least 1/2 the vertex u is not in S. Independently of this, u joins a centre s in M with probability at least (y_s/2) · E[1/(1 + |S ∩ N(u) \ {s}|)] ≥ (y_s/2)/(1 + K/2), by Jensen's inequality; conditioning on v ∉ S only removes a competitor. The sum over s in M is at least y(M)/(K + 2) ≥ η/(2(K + 2)), and the product with 1/2 is at least c.

So Σ_{v∈T} E[deg_J(v) · 1(v ∉ S)] ≥ |T| cQ/2. The left side is at most 2E|E(J)| ≤ 2β(Y/2 + |T| + ρY) ≤ 3βY + 2β|T|. Since cQ/2 − 2β = 3β/ρ, |T| ≤ ρY.

**Step 4 (the hypergraph).** As in [1, Section 3.3], let H₀ be the hypergraph of the hard sets. For sizes r, r − 1, …, 2 in this order, add the nonempty kernel of every sunflower with m petals of hyperedges of this size. Let H consist of the inclusion-minimal hyperedges at the end. Every hyperedge A obtained after j stages, with the hard sets for j = 0, satisfies for every v in A \ T

g_v(A) ≥ 1 − 2η − jQ/m ≥ 1 − (2 + j)η.

For j = 0 let A be hard and v in A \ T. Every u in X(A) is a neighbour of v, so g_v(N[u] \ A) ≥ 1 − η − g_v(A). If g_v(A) < 1 − 2η, then g_v/η outside A shows τ(A) ≤ Q/η = Q′, a contradiction. For a kernel Z of A₁, …, A_m and v in Z \ T, the petals are disjoint and g_v has weight at most Q, so some petal A_i \ Z has g_v-weight at most Q/m ≤ η, and g_v(Z) ≥ g_v(A_i) − η.

There are at most r − 1 stages and g_v ≤ y, so every hyperedge e of H that is not contained in T has y(e) ≥ 1 − (r + 1)η ≥ 1 − ρ/2. Let y′ = (1 + ρ)y + 1_T. Then y′(e) ≥ 1 for every hyperedge e of H, y′ is a fractional dominating set, and its weight is at most (1 + 2ρ)Y.

As in [1, Claim 3.5], every hard set contains a hyperedge of H, every hyperedge has at most r vertices, any two of them with a common neighbour, and every vertex lies in at most B₁ = Σ_{j<r} j!(m − 1)^j hyperedges, by the sunflower lemma. The vertices with y′ ≥ 1/r meet every hyperedge and there are at most r(1 + 2ρ)Y of them, so |V(H)| ≤ r|E(H)| ≤ r²B₁(1 + 2ρ)Y.

**Step 5 (the residual set).** Let X be the union of the sets X(e) over the hyperedges e of H, and R₀ = V \ X. By [1, Claim 3.6] there is a number t, depending on d, such that G has no subgraph K_{r+1,t}. If |A| ≤ r and X(A) meets R₀, then A is not hard, since a hard set contains some e in H and X(A) ⊆ X(e). So some f on V \ A of weight at most Q′ dominates X(A) fractionally. Summing f(N[u]) ≥ 1 over u in X(A) ∩ R₀ gives a vertex w ∉ A with |N[w] ∩ X(A) ∩ R₀| ≥ |X(A) ∩ R₀|/Q′. With this in place of the pigeonhole step, the induction of [1, Claim 3.7] shows that every vertex has at most B₂ neighbours in R₀, for a constant B₂ that depends on Q′, r and t. Hence |R₀| ≤ Σ_{u∈R₀} y(N[u]) = Σ_w y_w |N[w] ∩ R₀| ≤ (B₂ + 1)Y.

**Step 6 (the linear program).** Consider the program that asks for x ≥ 0 with x(e) ≥ 1 for every hyperedge e of H and x(N[w]) ≥ 1 for every w in R₀. As in [1, Section 3.5], let G′ be the subgraph induced by V(H) ∪ R₀ and one representative for each nonempty neighbourhood in R₀ of the other vertices. By the neighbourhood bound [1, Proposition 3.8], there is a constant c_β with |V(G′)| ≤ |V(H)| + (1 + c_β)|R₀| ≤ κY, where κ = r²B₁(1 + 2ρ) + (1 + c_β)(B₂ + 1). Move the y′-weight of every vertex outside G′ to its representative, or drop it if the vertex has no neighbour in R₀. The result satisfies all constraints on G′ and has weight at most (1 + 2ρ)Y.

Let P be the set of vertices of degree above Γ = 2βκ/ρ in G′. Then |P| ≤ 2β|V(G′)|/Γ ≤ ρY. On F = G′ − P, keep the constraints of the hyperedges that avoid P and of the vertices w in R₀ outside N_{G′}[P]. This program has bounded degrees and a solution of weight at most (1 + 2ρ)Y, and the algorithm of [5], as used in [1, Lemma 3.15], finds in a constant number of rounds a solution x of weight at most (1 + ρ)(1 + 2ρ)Y.

**Output.** Extend x by 1 on P and by 0 on all other vertices, and cap it at 1. The result is a fractional dominating set of G. A vertex w in R₀ has a neighbour in P, is itself in P, or keeps its constraint. A vertex w outside R₀ is adjacent to all vertices of some hyperedge e of H, and x(e) ≥ 1, either because e meets P or by its constraint. The weight is at most (ρ + (1 + ρ)(1 + 2ρ))Y ≤ (1 + 6ρ)Y. Take ρ = ε/6. All sets are determined by balls of constant radius as in [1, Lemma 3.14]. ∎

## Proof of Theorem 2

Let x be the solution of Theorem 1 with error ε/(d + 1). The rounding of [1, Lemma 3.2], without hyperedges, takes all vertices with x_v ≥ 1/(d + 1) and all vertices that these do not dominate. On graphs with mad(G) ≤ d the result has at most (d + 1) x(V) vertices, which is at most (d + 1 + ε) γ_f(G). ∎

## Proof of Theorem 3

**d not an integer.** Choose a rational number d′ with d ≤ d′ < ⌊d⌋ + 1 that is not an integer; d′ = d if d is rational. Every subgraph of G has at most (d′/2) times as many edges as vertices. By [2, Lemma E.2], which uses only this bound on subgraphs, three further rounds turn a fractional dominating set x ≤ 1 into a dominating set of size at most (d′ + 1 − μ) x(V), for every rational μ > 0 below a bound μ_max(d′) > 0. This bound is continuous and positive on the open interval between ⌊d⌋ and ⌊d⌋ + 1, so for d′ close enough to d some μ > d′ − d is allowed. With ε small enough in Theorem 1, the ratio is below d + 1 by a constant that depends only on d.

**d odd.** So d ≥ 3. Let x ≤ 1 be the solution of Theorem 1 with weight at most (1 + δ) γ_f(G), δ = 1/(16d⁵(d + 1)).

*The rounding of [2, Section 7].* Let W be the set of vertices with x_v > 2/(d + 2), R = V \ N[W], and h(v) = |N[v] ∩ R| for v outside W. Let H be the set of vertices outside W with h(v) ≥ d + 1, U = R \ N[H], and D = W ∪ H ∪ U. The set D is dominating. Put Q = H ∩ R, L = R \ (H ∪ U), z = |H \ R|, w = |W|, ℓ = |L|, and p = Σ (d + 1 − h(v)) x_v over the vertices v outside W ∪ H. By [2, Lemma 7.1] with a = d/2, which uses only the density of subgraphs,

- Σ_{v∈H} (h(v) − d − 1) + (d/2 + 1) z ≤ (d/2) ℓ,
- |U| ≤ Σ h(v) x_v over the vertices v outside W ∪ H, so |U| ≤ d·p, since h(v) ≤ d there,
- (d + 1) x(V) − |D| ≥ s, where s = 2(w + ℓ)/(d + 2) + p.

*The colouring step.* Let Q* be the set of vertices of Q that have exactly d neighbours in R, all of them in Q. Let J = G[Q*], and let J⁺ be J with one additional virtual leaf attached to every vertex of even degree in J. All degrees in J⁺ are odd and at most d, so a weak 2-colouring of J⁺, in which every vertex has a neighbour of the other colour, is computed in a number of rounds that depends only on d [4]. Let Z be the set of vertices q in Q* such that every vertex within distance 2 of q in G[R] is in Q*, and Z₁ the set of vertices of colour 1 in Z. The output is D′ = D \ Z₁.

*D′ is dominating.* A vertex outside R is in N[W], and W is disjoint from Q. A vertex of R outside N[Z₁] keeps its dominator in D. Let u in R lie in N[q] for some q in Z₁. Then u is in Q*. If u has colour 0, it is in D′. If u has colour 1, all its d neighbours in R are within distance 2 of q in G[R], so they are in Q*; then u has degree d in J, which is odd, so it has no virtual leaf, and it has a neighbour of colour 0 in Q*, which is in D′.

*Size.* A vertex q in Q \ Q* has h(q) > d + 1 or has h(q) = d + 1 and a neighbour in L, because U has no neighbour in H. By the first inequality there are at most (d/2)ℓ vertices of the first kind. A vertex of L has at most d neighbours in R, so there are at most dℓ of the second kind. So |Q \ Q*| ≤ 2dℓ, and the vertices of Q \ Q* have together at most d · 2dℓ + (d/2)ℓ ≤ 3d²ℓ neighbours in R. Every vertex of Q* \ Z is within distance 2 in G[R] of Q \ Q*, through vertices of Q*, so |Q* \ Z| ≤ 3d²ℓ(1 + d) ≤ 4d³ℓ and |Q \ Z| ≤ 5d³ℓ.

A vertex of colour 0 in Z has degree d in J, so it has a neighbour of colour 1 in Q*, and every vertex of Q* has at most d neighbours in Q*. So |Z| ≤ |Z₁| + d(|Z₁| + |Q* \ Z|), and

(d + 1)|Z₁| ≥ |Z| − 4d⁴ℓ ≥ |Q| − 7d⁴ℓ.

Now |Q| = |D| − w − z − |U| with z ≤ ℓ, |U| ≤ d·p and |D| ≥ γ_f(G). So γ_f(G) ≤ (d + 1)|Z₁| + 8d⁴(w + ℓ) + d·p ≤ 8d⁵(|Z₁| + s), because s ≥ (w + ℓ)/d + p. Together,

|D′| = |D| − |Z₁| ≤ (d + 1) x(V) − s − |Z₁| ≤ ((d + 1)(1 + δ) − 1/(8d⁵)) γ_f(G) = (d + 1 − 1/(16d⁵)) γ_f(G). ∎

## Proof of Theorem 4

The constants ρ, η, Q and the sets U and T are those of Steps 1 to 3 above, which do not use the hypergraph. Let Δ₀ = ⌈Qt/η⌉ and let S₁ be the set of vertices of degree above Δ₀.

**High degrees.** Let v be in S₁ and not in T. Then g_v has weight at most Q and g_v(N[u]) ≥ 1 − η for every u in N(v). A vertex w ≠ v lies in N[u] for at most t of these u, since it has at most t − 1 common neighbours with v and may itself be in N(v). Summing over u gives (1 − η) deg(v) ≤ g_v({v}) deg(v) + Qt, so y_v ≥ g_v({v}) ≥ 1 − 2η ≥ 1 − ρ/2. Hence y′ = (1 + ρ)y + 1_T is at least 1 on all of S₁. As before, y′ is a fractional dominating set of weight at most (1 + 2ρ)Y.

**Few demands per vertex.** Let R = V \ N[S₁]. Every vertex v outside S₁ has a list L(v) = N[v] ∩ R of at most Δ₀ + 1 vertices, which it broadcasts in Δ₀ + 1 rounds. No vertex of S₁ is in N[u] for u in R, so |R| ≤ Σ_{u∈R} y(N[u]) ≤ (Δ₀ + 1)Y.

**Candidates.** For each nonempty list the vertex of smallest identifier with this list is its representative. All vertices with the same list are in N[w] for every w in the list, so w determines the representatives of all lists that contain w; let c(w) be their set. By the neighbourhood bound [1, Proposition 3.8] there are at most c_β|R| representatives outside R, so at most (1 + c_β)|R| in total. Every pair of a representative v and a vertex w ≠ v in L(v) is an edge of the subgraph induced by R and the representatives, and each edge gives at most two such pairs, so Σ_{w∈R} |c(w)| ≤ (d(2 + c_β) + 1)|R|. Let P be the set of vertices w in R with |c(w)| > Γ, for Γ = ⌈(d(2 + c_β) + 1)(Δ₀ + 1)/ρ⌉. Then |P| ≤ ρY.

**The linear program.** Let R₁ = R \ N[P]. The program asks for x ≥ 0 on the representatives with x(c(w)) ≥ 1 for every w in R₁. Moving the y′-weight of every vertex outside S₁ to the representative of its list, or dropping it if the list is empty, gives a solution of weight at most y′(V \ S₁). Every constraint has at most Γ variables, every variable is in at most Δ₀ + 1 constraints, and the vertices of R₁ broadcast their sets c(w) in Γ rounds. So the solver of [5] runs on a network of constant degree whose edges are edges of G or join a vertex to itself. After k rounds a vertex depends only on its ball of radius k there, which has a constant number of vertices and is collected with a constant number of broadcasts of O(log n) bits; the solver runs locally on this ball. It returns a solution of weight at most (1 + ρ) y′(V \ S₁).

**Output.** Set x to 1 on S₁ ∪ P, keep the solution on the other representatives, set 0 elsewhere, and cap x at 1. A vertex in N[S₁] or N[P] is dominated by weight 1, and every other vertex is in R₁. The weight is at most |S₁| + ρY + (1 + ρ) y′(V \ S₁) ≤ (1 + ρ)(1 + 2ρ)Y + ρY ≤ (1 + 6ρ)Y, since y′ ≥ 1 on S₁. This is Theorem 1.

**Rounding.** In the proofs of Theorems 2 and 3 every vertex decides from its own value x_v and from numbers of neighbours in given sets, which it learns from one-bit broadcasts. The colouring step runs on the vertices of Q*, each of which has at most d neighbours in Q*; the virtual leaves are simulated by their vertices, and a constant number of rounds on this graph of bounded degree is again carried out by broadcasting a constant number of identifiers and bits. ∎

Remark. The class contains the graphs obtained from arbitrary graphs by subdividing every edge three times, with d = 3, t = 2 and a common β, so it is not contained in any class with an excluded minor. For even d it contains the powers of paths of the lower bound in [1, Section 3.9], with t = d.

## Proof of Corollary 5

By [2, Theorem 6.13], the solver behind [2, Theorem A], a constant number of broadcast CONGEST rounds gives a fractional dominating set x ≤ 1 of weight at most (1 + δ) γ_f(G) with δ = 1/(16d⁵(d + 1)). The rounding for odd d in the proof of Theorem 3 uses only this and mad(G) ≤ d, and by the last paragraph of the proof of Theorem 4 it runs in broadcast CONGEST in a number of rounds that depends only on d; that paragraph does not use the condition on K_{2,t}. A planar graph of girth at least 6 has fewer than 3/2 times as many edges as vertices, and so has every subgraph. ∎

## Numerical checks

The scripts in [`sim/`](sim/) test single steps on small graphs and stop with an error if a bound fails. The constants of Theorem 1 are too large to run the whole algorithm.

- `sim/bad_vertices.py`: the probability bound of Step 3, computed exactly, with (a), (b) and (c), on stars, subdivided cliques, powers of paths, incidence graphs of projective planes, graphs with twins and random graphs.
- `sim/odd_rounding.py`: the odd case of Theorem 3 for d = 3, 5, 7 on regular graphs, regular graphs with deleted edges, glued blocks and pendant leaves, with the density checked by a maximum flow. The weak 2-colouring is computed centrally there.
- `sim/high_degree.py`: the lower bound of Theorem 4 on the weight at a vertex of high degree, on random graphs, with the least possible weight of g_v at v computed by linear programming.

## Scope

- The number of rounds depends on d, β and ε and is not optimized. Messages are unbounded except in Theorem 4.
- The constants c_d are not optimized. For d that is not an integer, the constant given by the proof tends to 0 as d approaches an integer.
- In general a bound on mad(G) alone is not enough for a constant ratio in a constant number of rounds. As noted in [1], a known lower bound shows this already for graphs of arboricity two.
- Cited and not proved here: [1, Claims 3.5 to 3.7, Proposition 3.8, Lemmas 3.2, 3.14 and 3.15] with the changes described above, [2, Lemmas 7.1 and E.2 and Theorem 6.13], the weak 2-colouring of [4] and the solver of [5].
- Not formalized in Lean.

## References

1. T. Picavet. Almost tight distributed approximation for domination in sparse graph classes. arXiv:2610.31203.
2. S. Amiri, S. Siebertz, W. Wawrzyniak. Paying for Fractional Error: Tight Constant-Round Approximation of Covering Problems with Short Broadcasts. arXiv:2611.02057.
3. M. Åstrand, V. Polishchuk, J. Rybicki, J. Suomela, J. Uitto. Local algorithms in (weakly) coloured graphs. arXiv:1002.0125.
4. M. Naor, L. Stockmeyer. What can be computed locally? SIAM Journal on Computing 24(6), 1995.
5. F. Kuhn, T. Moscibroda, R. Wattenhofer. The price of being near-sighted. SODA 2006.
6. S. Amiri, S. Siebertz. Almost Optimal Constant-Round Approximation of Dominating Set in Graph Classes with Excluded Minors. arXiv:2610.09618.
