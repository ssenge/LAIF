# Optimal one-local algorithms for Max-Cut and Max-q-XORSAT at large degree

_10 December 2026_

A one-local algorithm sets the value X_u = ±1 of each vertex u from random coins in its closed neighbourhood: its own coin and the coins of its neighbours (for hypergraphs, the coins and signs of the clauses that contain u). On D-regular triangle-free graphs a one-local algorithm cuts a fraction 1/2 + C/√D of the edges in expectation. The threshold algorithm of [1] (analysed against depth-1 QAOA in [2]) reaches C → κ = 0.336493 as D → ∞, and depth-1 QAOA reaches 1/(2√e) = 0.303265 [4]. For one-local distributions in general, [4] states C ≤ 1/√2.

For Max-q-XORSAT on (D + 1)-regular q-uniform hypergraphs of large girth, the satisfied fraction is 1/2 + ν √(q/(2D)) + o(1/√D). For q ≥ 5, depth-1 QAOA has a larger ν than the threshold algorithm [3].

## Results

**Classical one-local rules.** Each vertex u draws an independent coin w_u from a fixed law. The output is X_u = f(w_u; w_{v_1}, ..., w_{v_D}), where v_1, ..., v_D are the neighbours of u. The same function f is used at every vertex. It may use private randomness, and it may depend on the order of the neighbours (port numbers). For Max-q-XORSAT, f sees for each clause e at u its sign J_e and the coins of the other q − 1 vertices of e, without their order inside the clause. Coins sit on vertices only.

**Theorem 1 (Max-Cut).** For every such rule on a D-regular triangle-free graph, the expected cut fraction is at most

  1/2 + κ/√D + 5/(2D),  κ = max_t 2φ(t)(2Φ(t) − 1) = 0.336493 (at t = 0.8769),

where φ and Φ are the standard normal density and distribution function. The bound is below 1/2 + 1/(2√D) (Theorem 4 for r = 1) once D > 234. The threshold algorithm reaches 1/2 + κ/√D + o(1/√D). So, among classical one-local algorithms, it is optimal as D → ∞.

**Theorem 2 (Max-q-XORSAT).** Take the signs J_e independent and uniform. On (D + 1)-regular q-uniform hypergraphs of girth at least 4 (two clauses share at most one vertex, and no three clauses form a cycle), every such rule has expected satisfied fraction (averaged over the signs) at most

  1/2 + (q/(2√(D+1))) (K_q + 2/√(D+1)) + (3^q − 1 − 2q)/(8(D + 1)),  K_q = max_t 2φ(t)(2Φ(t) − 1)^{q−1}.

So ν ≤ √(q/2) K_q + O_q(1/√D). The bound is an average over the signs: for fixed signs such as all J_e = +1, the constant assignment satisfies every clause. This is the value of the threshold algorithm for every q: 0.33649, 0.28377, 0.25420, 0.23407 for q = 2, 3, 4, 5.

**Theorem 3 (depth-1 QAOA above every classical one-local rule).** As D → ∞, depth-1 QAOA has

  ν₁(q) = √(2/q) · max over g, b of g · Im[(cos 2b + i e^{−2g²} sin 2b)^q],

independent of the signs. For every q ≥ 5, ν₁(q) > √(q/2) K_q:

| q | 5 | 6 | 7 | 8 | 10 | 40 | 10⁶ |
|---|---|---|---|---|---|---|---|
| depth-1 QAOA, ν₁(q) | 0.23825 | 0.22782 | 0.21929 | 0.21208 | 0.20035 | 0.13534 | 0.002195 |
| every classical one-local rule, at most | 0.23407 | 0.21902 | 0.20712 | 0.19736 | 0.18205 | 0.10879 | 0.001323 |

So for each q ≥ 5 there is a D₀(q) such that, for D ≥ D₀(q), depth-1 QAOA has a larger expected satisfied fraction than every classical one-local rule on every hypergraph of Theorem 2 (averaged over the signs). D₀(q) can be large: at q = 5 the margin 0.004 in ν dominates the explicit error terms only for D of order 10⁷ or more. That depth-1 QAOA is above the threshold algorithm for q ≥ 5 was shown in [3]; Theorem 2 extends the comparison to every classical one-local rule. For q ≤ 4 the threshold algorithm stays above depth-1 QAOA [3].

**Theorem 4 (invariant radius-r algorithms, quantum or classical).** Consider an algorithm of radius r whose output law is invariant under graph isomorphisms. This includes QAOA of depth r and the uniform commuting-gate circuits of [4]. On D-regular graphs of girth at least 4r + 2 it has

  C ≤ λ_{r+1}(D)/(2√D) < cos(π/(r + 2)),

where λ_{r+1}(D) is the largest zero of the polynomial q_{r+1} with q_0 = 1, q_1 = x, q_2 = x² − D and q_{k+1} = x q_k − (D − 1) q_{k−1}. For r = 1 this gives C ≤ 1/2 for every D. For r = 2 it gives C ≤ √(2D − 1)/(2√D) < 1/√2, which lies below the large-D optimum 0.7632 of random regular graphs. The bound holds for quantum one-local algorithms as well, and their constant at large D lies between depth-1 QAOA and 1/2.

## Proof sketches

**Theorem 1.** Fix an edge uv. Given w_u and w_v, the outputs X_u and X_v depend on disjoint sets of coins, because the graph is triangle-free. Let F(a, b) be the mean output of a vertex whose own coin is a and whose neighbour across the edge has coin b. Split F(a, b) = μ₀ + m(a) + n(b) + r(a, b) into centred parts. Then

  E[X_u X_v] = μ₀² + 2E[m n] + E[r(a, b) r(b, a)] ≥ 2E[m n] − 1/D,

since the D interaction parts of f with one neighbour each are orthogonal and have total variance at most 1. For port-numbered rules, n is replaced by its average over the ports. Every neighbour coin satisfies E[f · m(w_v)] = E[n m]. So −√D E[m n] = E[f S] with S = −Σ_v m(w_v)/√D, a sum of independent bounded terms of variance σ² = E[m²]. Given the own coin, f is a [−1, 1]-valued function of S and other coins, and its conditional mean is μ = μ₀ + m(w_u). Then E[f S | w_u] ≤ σ I(μ) + W₁(S, σG), with I(ν) = 2φ(Φ⁻¹((1 + ν)/2)) the largest correlation of a [−1, 1]-valued function of a normal variable with mean ν. (the quantile functions of S and σG have the same integral, so a partial integral of their difference is at most W₁/2), and the CLT bound of [6] with |m| ≤ 2 gives W₁ ≤ 2/√D. The function J(s) = I(√s) is concave and decreasing on [0, 1], because its derivative is −t/(2 erf(t/√2)), which falls as t grows. By Jensen, E[I(μ)] ≤ J(E[μ²]) ≤ J(σ²). So C ≤ σ I(σ) + 5/(2√D) ≤ κ + 5/(2√D).

**Theorem 2.** The same steps apply to one clause. Given the coins of the clause and its sign, its q outputs are independent. In the expansion of E[J Π_i F(a_i; J, a_{−i})], the term without n and r vanishes because E[J] = 0. Each r term vanishes because the other factors depend only on the clause. The terms with two or more factors from n and r are O(3^q/D). What remains is q E[n g] with g = J Π_j (μ₀ + m(b_j)), and √(D+1) E[n g] = E[f S] with Var S = s^{q−1}, s = E[μ²]. The maximum of s^{(q−1)/2} J(s) is K_q.

**Theorem 3.** The formula for ν₁(q) is the D → ∞ limit of the exact depth-1 value

  ⟨J_e Z_e⟩ = sin 2γ Σ_{k odd} C(q, k) cos^{q−k}(2β) sin^k(2β) (−1)^{(k−1)/2} cos^{Dk}(2γ),  γ = g/√D.

It gives 1/(2√e) for q = 2, and 0.27064 and 0.25169 for q = 3 and 4, the values of [5]. The inequality is proved for every q ≥ 5 in two ranges, both checked in Lean:
- 5 ≤ q ≤ 116: an explicit (g, b) and cells covering 0 ≤ t ≤ 3 on which both factors of K_q are monotone, checked in exact rational arithmetic, with alternating Taylor bounds for e^{−y} and for ∫₀ᵗ e^{−x²/2} and the bound 2φ(3) for t ≥ 3.
- q ≥ 117: with Q(t) = 1 − Φ(t), the tail bound Q(T) ≥ φ(T)(1/T − 1/T³) (from e^{−u²/2} ≥ 1 − u²/2 on [T, T + √2]) extends to Q(t) ≥ (1/T − 1/T³) φ(t) on [0, T], since Q − (1/T − 1/T³)φ is decreasing there. With 1 − x ≤ e^{−x} this gives K_q ≤ max(T³/(e(q − 1)(T² − 1)), 2φ(T)) at T = √(2 ln(q − 1)). For QAOA, tan 2b = tan(π/(2q))/e^{−2g²} makes the imaginary part equal to |z|^q ≥ exp(−π² e^{4g²}/(8q)), used at e^{4g²} = q/e².

**Theorem 4.** For an invariant algorithm of radius r, the covariance ρ_k of two outputs depends only on the distance k between the vertices. It vanishes beyond 2r. The covariance matrix is Σ_k ρ_k q_k(A), where A is the adjacency matrix and q_k(A) is the distance-k matrix. It is positive semidefinite on every graph of the class. Graphs of growing girth exist, and their spectra converge to the Kesten-McKay law [7]. So p(x) = Σ_k ρ_k q_k(x) ≥ 0 on [−2√(D−1), 2√(D−1)]. The q_k are orthogonal for that law, with ρ_0 = 1 and ρ_1 = ∫ x p/D. A nonnegative polynomial of degree 2r is integrated exactly by the (r + 1)-point Gauss rule, whose nodes are the zeros of q_{r+1}. This gives ∫ x p ≥ −λ_{r+1}(D). As D → ∞, q_k(2√(D−1) cos θ)/(D−1)^{k/2} tends to the Chebyshev polynomial U_k(cos θ), so λ_{r+1}(D)/(2√D) tends to cos(π/(r + 2)).

## Remark on the one-local bound of [4]

The proof of Theorem 4 in [4] uses, in Claims 6 and 8, that the outputs of two neighbours a and b of a vertex u are independent given X_u. For the threshold algorithm at D = 3 a Monte Carlo estimate gives E[X_a X_b | X_u] = 0.108, against the value μ² = 0.154 that Claim 8 asserts (standard error about 0.002). This hints at a possible gap in these two claims. For algorithms that are invariant under isomorphisms, Theorem 4 above gives C ≤ 1/2, which implies the bound 1/√2 of [4].

## Status

Claim: Theorems 1 to 4 have written proofs, with the Lean part below. Numerical checks in `sim/`:
- `thm2_check.py` and `thm3_check.py` check every identity and inequality of the proofs of Theorems 1 and 2 exactly, on random rules with small coin spaces.
- `relax.py` checks the concavity of J on a grid.
- `qaoa1_brute.py` compares the depth-1 formula with a statevector computation on hypertrees.
- `cert_q.py` and `cert_q2.py` check the inequality of Theorem 3 numerically up to q = 10⁶ and beyond, and `cert_lean.py` writes the rational data of `lean/OneLocal/CertData.lean` (5 40) and `lean/OneLocal/CertData2.lean` (41 116).
- `check_gauss.py`, `spec_r.py` and `spec_lim.py` compare the closed form of Theorem 4 with a linear program over the spectrum.
- `claim8.py` gives the Monte Carlo estimate of the remark.

Lean (`lean/OneLocal/Spectral.lean`, standard axioms only, `lean/axioms.txt`): the Gauss quadrature step of Theorem 4 for r = 1 and r = 2. If p is nonnegative on [−2√(D−1), 2√(D−1)] and D ≥ 2, then C ≤ 1/2 for r = 1 (`radius_one`) and C ≤ √(2D − 1)/(2√D) for r = 2 (`radius_two`), and √(2D − 1)/(2√D) < 1/√2 (`radius_two_lt`). Non-vacuity: `radius_one_attained` shows that the polynomial (x − √D)²/(2D) is nonnegative and gives equality, `radius_one_content` that the conclusion fails for ρ₁ = −1, and `radius_two_hyp_satisfiable` that the hypothesis of `radius_two` can hold.

Lean (`lean/OneLocal/Certificate.lean`, `CertMid.lean`, `CertLarge.lean`, data in `CertData.lean` and `CertData2.lean`): the inequality of Theorem 3 for every q ≥ 5 (`certificate_all`). For each such q there are g and β with √(q/2) |2Φ(t) − 1|^{q−1} 2φ(t) < √(2/q) g Im (cos 2β + i e^{−2g²} sin 2β)^q for every real t, where φ is the normal density and Φ is defined through ∫₀ᵗ e^{−x²/2}. The range 5 ≤ q ≤ 40 (`certificate`) and 41 ≤ q ≤ 116 (`certificate_mid`) uses finite rational checks evaluated by the kernel (`data_ok`, `data2_ok`), and q ≥ 117 (`certificate_large`) the analytic argument above. Non-vacuity: `certificate_fails_at_zero` shows that the comparison fails at g = 0.

Assuming: the Wasserstein CLT bound of [6] and the spectral limit of [7].

Not formalized: Theorems 1 and 2, the depth-1 formula of Theorem 3, Theorem 4 for r ≥ 3, and the step of Theorem 4 from the covariance matrix to the polynomial inequality.

## Use of AI

The results, proofs and scripts were developed with Claude Opus 5.5 (Anthropic).

## References

1. J. Hirvonen, J. Rybicki, S. Schmid, J. Suomela. Large cuts with local algorithms on triangle-free graphs. Electronic Journal of Combinatorics 24(4), P4.21 (2017), arXiv:1402.2543.
2. M. B. Hastings. Classical and quantum bounded depth approximation algorithms. arXiv:1905.07047.
3. K. Marwaha, S. Hadfield. Bounds on approximating Max kXOR with quantum and classical local algorithms. Quantum 6, 757 (2022), arXiv:2109.10833.
4. B. Barak, K. Marwaha. Classical algorithms and quantum limitations for maximum cut on high-girth graphs. ITCS 2022, arXiv:2106.05900.
5. J. Basso, E. Farhi, K. Marwaha, B. Villalonga, L. Zhou. The Quantum Approximate Optimization Algorithm at High Depth for MaxCut on Large-Girth Regular Graphs and the Sherrington-Kirkpatrick Model. TQC 2022, arXiv:2110.14206.
6. L. Goldstein. Bounds on the constant in the mean central limit theorem. Annals of Probability 38(4), 1672-1689 (2010).
7. B. D. McKay. The expected eigenvalue distribution of a large regular graph. Linear Algebra and its Applications 40, 203-216 (1981).
