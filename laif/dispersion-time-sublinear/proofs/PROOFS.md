# The smallest dispersion time of a connected graph: proofs

[1] is arXiv:1808.09219.

**Question** ([1], Section 7.2). "Conjecture 7.1. Let G be a connected n-vertex graph, then
t_seq(G) = Ω(n)." Here t_seq(G) = max_o E τ_seq^o(G).

**Result.** The smallest possible value is much smaller than n. With N the number of vertices and m the number of edges:

- **Theorem 1.** For all large N there is a connected simple graph on N vertices with t_seq(G) ≤ 700 √N ln²N.
- **Theorem 2.** Every connected simple graph with N ≥ 2 has t_seq(G) ≥ √m / (92(1+ln N)) ≥ √(N-1) / (92(1+ln N)).

So min t_seq over connected N-vertex graphs is √N up to a factor O(ln³N).

Known from [1]: t_seq = Ω(m/Δ) (Thm 3.7), t_seq ≥ 2n-3 for trees (Thm 3.8), and for every graph only
τ > (ln n)/14 w.h.p. (Lemma 3.11). Theorem 2 replaces log n by √n/log n in general.

Notation: d(x) degree, T_A hitting time of A, T_A^+ hitting time at times ≥ 1, H(x,v) = E_x T_v, R effective
resistance. Each particle has a fresh walk, independent of the past.

## 1. The counterexample

**Graph G.** b = ⌊√N⌋-1, n = N-1-2b, g = ⌊b/(5e ln N)⌋. Take a hub h with n leaves, and two disjoint cliques
Q1, Q2 with b vertices each. In each clique, g vertices ("ports") are joined to h. Let N be so large that g ≥ 1 and
n ≥ 2. As N ≥ (b+1)², n ≥ b². Also 2g ≤ b, so m = n + 2g + b(b-1) ≤ n + b² ≤ 2n.

**Lemma 1.** For every vertex x and every v in Q1 ∪ Q2, H(x,v) ≤ 8m/g ≤ 16n/g =: H*.

*Proof.* Let v ∈ Qj. Send a unit flow from h to v: 1/g to each port of Qj, then from each port p ≠ v directly to v.
Its energy is at most g/g² + g/g², so R(h,v) ≤ 2/g, and by the commute time identity H(h,v) ≤ 2mR(h,v) ≤ 4m/g.
For q in a clique Qi, the walk up to T_h stays in the subgraph Qi ∪ {h}, which has at most m edges, and the same
flow gives H(q,h) ≤ 4m/g. For a leaf, H = 1 ≤ 4m/g, since m ≥ g. Add the two parts. ∎

**Lemma 2.** Let o ∉ Q2. With probability at least 1-2n^(-4), Q2 still has a vacant vertex when all leaves are
occupied. The same holds for Q1 if o ∉ Q1.

*Proof.* Concatenate all walks. The successive choices made on leaving h are independent and uniform over the
neighbours of h, and can be continued to an infinite i.i.d. sequence. A leaf other than o is occupied from its first
choice on. Since o ∉ Q2, each particle that settles in Q2 has used a choice of a port of Q2. So the number settled in
Q2 when the leaves are full is at most W, the number of choices of Q2-ports before all leaves have been chosen.
Run independent Poisson clocks, rate 1 for each leaf and total rate g for the Q2-ports; their order of ringing has
the law of the choices restricted to these neighbours. Let M be the time when all leaves have rung, s = 5 ln n.
Then P(M > s) ≤ n e^(-s) = n^(-4). If M ≤ s, W is at most a Poisson variable with mean λ = gs, and
P(Poi(λ) ≥ eλ) ≤ e^(-λ) ≤ n^(-5). As b ≥ 5e g ln N ≥ eλ, P(W ≥ b) ≤ 2n^(-4). ∎

**Proof of Theorem 1.** Fix any o; it misses at least one clique, say Q2. Let F be the exceptional event of Lemma 2.
Off F, a clique vertex is vacant at the start of every particle: one in Q2 until the leaves are full; after that h is
occupied too (n ≥ 2, so some leaf was reached from h), and all vacancies are in Q1 ∪ Q2.

If at the start of particle i a clique vertex v is vacant, its number of steps is at most T_v. By Lemma 1 and Markov's
inequality, restarted every 2H* steps, P(T_v > t) ≤ 2^(-⌊t/2H*⌋). Summing over the N particles,
P(τ > t, F^c) ≤ N 2^(-⌊t/2H*⌋), so E[τ; F^c] ≤ 2H*(⌈log₂N⌉+2).

On F: the diameter is at most 4, so all hitting times are at most 2m·4 ≤ 16n, and P(τ > t) ≤ N 2^(-⌊t/32n⌋) always.
Hence E[τ; F] ≤ ∫ min(2n^(-4), N 2^(-⌊t/32n⌋)) dt = O(n^(-3) log n) → 0.

Now g = (1+o(1)) √N/(5e ln N), so H* ≤ (1+o(1)) 80e √N ln N, and
E τ ≤ (1+o(1)) (160e/ln 2) √N ln²N, with 160e/ln 2 < 628. This is uniform in o. ∎

*Remarks.* (i) Why it works: the last vacant vertex lies in a clique of degree about √N, which is found quickly from
everywhere, while the leaves, each slow to hit, are filled before it. Two cliques cover the case that o lies in one.
(ii) By Theorem 1 of [1], t_par = O(t_seq log n), so t_par(G) = O(√N log³N): the linear bound fails for the
parallel process too. By Theorem 2 of [1] the same holds for lazy and continuous-time sequential walks.

## 2. The lower bound

Fix o. The first particle settles at o. For 1 ≤ k ≤ N-1 let A_k be the vacant set when k vertices are vacant and y_k
the next vertex settled, so A_{k-1} = A_k \ {y_k} and A_1 = {V*}, with V* the last vertex. For A not containing o put
e_A(y) = P_o(X_{T_A} = y), h_A(z) = P_z(T_o < T_A) (0 on A, 1 at o), and κ_A = G_A(o,o)/d(o), where G_A(x,z) is the
expected number of visits to z before T_A from x.

**Lemma 3.** (a) For y ∈ A, e_A(y) = κ_A Σ_{z~y} h_A(z) = κ_A d(y) P_y(T_o < T_A^+).
(b) If A' ⊂ A \ {y} with y ∈ A, then κ_A' ≥ κ_A and h_A'(y) ≥ e_A(y)/(κ_A d(y)).
(c) For v ∈ A_j: e_{A_j}(v) ≥ Σ e_{A_k}(y_k)/d(y_k), over all k > j with y_k adjacent to v.

*Proof.* (a) Split by the last step: e_A(y) = Σ_{z~y, z∉A} G_A(o,z)/d(z). By reversibility
G_A(o,z)/d(z) = G_A(z,o)/d(o) = h_A(z)κ_A. The second form is the first step from y. (b) A smaller target gives more
visits to o. Also h_A'(y) = P_y(T_o < T_A') ≥ P_y(T_o < T_A^+), and apply (a). (c) Apply (a) to A_j and v, keep only
the neighbours y_k already settled, use (b) with A = A_k, A' = A_j, and κ_{A_j} ≥ κ_{A_k}. ∎

**Proposition 4.** Let L = 1+ln N and D = 46 √m L. For every origin o, P(d(V*) ≥ D) ≤ 1/2.

*Proof.* Fix v ≠ o with d(v) ≥ D; here D ≥ 24. Let δ = 4m/D. At most 2m/δ = D/2 vertices have degree ≥ δ. So the set
L_v of neighbours y ≠ o of v with d(y) < δ has ℓ ≥ D/2-1 ≥ D/4 elements. Let ε = 1/(4eL).

*Few slow neighbours.* Call k bad if y_k ∈ L_v and e_{A_k}(y_k) ≤ ε/k. Given the past, k is bad with probability
p_k = Σ e_{A_k}(y) over y ∈ L_v ∩ A_k with e_{A_k}(y) ≤ ε/k, so p_k ≤ ℓε/k and Σ_k p_k ≤ ℓεL = ℓ/(4e) =: μ.
For the number B of bad k, exp(θB - (e^θ-1)Σp_k) has mean at most 1 for θ ≥ 0, so
P(B ≥ a) ≤ (eμ/a)^a for a ≥ μ. With a = ℓ/2: P(B ≥ ℓ/2) ≤ 2^(-ℓ/2) ≤ 2^(-D/8).

*Then v is exposed.* Let S = Σ_{j=2}^{N-1} e_{A_j}(v), with terms set to 0 once v is settled. Suppose V* = v and
B < ℓ/2. All of L_v is settled before v, so more than ℓ/2 indices k have y_k ∈ L_v and e_{A_k}(y_k) > ε/k; at least
ℓ/2-2 of them have k ≥ 3 (k = 1 is v itself). By Lemma 3(c), such a k contributes at least ε/(kδ) to e_{A_j}(v) for each of the k-2
values 2 ≤ j < k. Since (k-2)/k ≥ 1/3,

S ≥ (ℓ/2-2) ε/(3δ) ≥ (D/4-3) · D/(48 e m L) ≥ D²/(384 e m L) ≥ 2L,

using D/4-3 ≥ D/8 and 46² = 2116 ≥ 768e.

*Exposed vertices do not survive.* Given A_j ∋ v, v survives the step with probability 1-e_{A_j}(v) ≤
exp(-e_{A_j}(v)). So 1[v vacant]·exp(partial sum of S) is a supermartingale, and P(V* = v, S ≥ 2L) ≤ e^(-2L).

Together P(V* = v) ≤ e^(-2L) + 2^(-D/8). Sum over at most N vertices: N e^(-2L) = e^(-2)/N, and as
D/8 ≥ 5.75 L (m ≥ 1), N 2^(-D/8) ≤ N e^(-3.9L) ≤ e^(-3.9). The total is below 1/2. ∎

**Proof of Theorem 2.** As in Theorem 3.7 of [1], choose o with H(o,v) ≥ H(v,o) for all v. Then
H(o,v) ≥ mR(o,v) ≥ m/d(v) for v ≠ o. The last particle walks from o until it hits V*, independently of V*, so
E τ ≥ E H(o,V*) ≥ m E[1/d(V*)] ≥ (m/D) P(d(V*) < D) ≥ m/(2D) = √m/(92L). ∎

*Consequence.* If m ≥ cN², then t_seq = Ω(N/log N): the conjecture holds up to a logarithm on dense graphs.

## 3. Checks (check.py)

- Lemma 3 (a), (b) for κ, (c), and the choice of o, by linear algebra along simulated runs on 150 random graphs.
- The constants of Proposition 4 on sample values of N and m, and Lemma 1 on three instances.
- Simulation of G with a smaller constant in b/g (1.5 in place of 5e), grouped by symmetry and compared with a plain
  step-by-step simulation on one small instance. Worst of three start types (hub, leaf, clique interior; a start at a
  port is not simulated), mean τ/N:

| n | 10⁴ | 10⁵ | 10⁶ | 10⁷ |
|---|---|---|---|---|
| τ/N | 2.10 | 1.06 | 0.49 | 0.21 |

  τ/(√n ln²n) stays between 2.5 and 2.6. There are 20 runs per start, 5 for n = 10⁷, so single long runs can influence these means. The simulation illustrates
  Theorem 1 and is not used in its proof.

## 4. Open questions

- The logarithms between √N/ln N and √N ln²N.
- Whether √m/polylog is attained for m much larger than N.
- A natural condition (beyond m/Δ = Ω(N) and trees) that restores t_seq = Ω(N).
