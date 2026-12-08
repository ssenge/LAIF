# Quantum monotonicity testing on hypergrids

Written 8 Dec 2026.

A function f : [n]^d → {0, 1} is monotone if f(x) ≤ f(y) whenever x ⪯ y, that is x_i ≤ y_i for every coordinate i. It is ε-far from monotone if its value must be changed on at least εn^d points to make it monotone. A tester accepts monotone functions and rejects ε-far functions, each with probability at least 2/3, and makes queries x ↦ f(x).

For the hypercube (n = 2), a quantum tester with O(d^{1/4} ε^{-1/2} log d) queries is given in [1], from a feasible solution of the adversary bound that uses the edges of the hypercube and a regular subgraph of violating edges. On the hypergrid, the best classical testers make ε^{-2} d^{1/2+o(1)} queries with no dependence on n [2], and O(ε^{-2} n √d log⁵(nd)) queries [3], both with one-sided error. The analysis of [3] rests on a robust directed isoperimetric theorem and gives a violation subgraph of the fully augmented hypergrid with bounded degrees and many edges [3, Theorem 7.8]. This folder carries the construction of [1] over to hypergrids with that subgraph.

**Model.** Quantum query access to f through |x, b⟩ ↦ |x, b ⊕ f(x)⟩. Only queries are counted. N = n^d.

## Results

| Problem | Previous best bound | Ours |
|---|---|---|
| Monotonicity testing of f : [n]^d → {0, 1}, quantum, bounded error | classical ε^{-2} d^{1/2+o(1)} [2], O(ε^{-2} n √d log⁵(nd)) [3] and O((d/ε) log(d/ε)) [4], all one-sided; quantum: none stated to our knowledge for n ≥ 3; amplitude amplification of these testers gives O(ε^{-1} d^{1/4+o(1)}), O(ε^{-1} √n d^{1/4} log^{5/2}(nd)) and O((d log(d/ε)/ε)^{1/2}), and the embeddings of [5] into hypercubes of dimension d · poly(n) combined with [1] give poly(n) · d^{1/4} · ε^{-1/2} · polylog(dn); for n = 2, O(d^{1/4} ε^{-1/2} log d) [1] | O(√n · d^{1/4} · ε^{-1/2} · log(nd)) for all n, d and ε (Theorem 1) |

Theorem 1 is smaller than the amplified tester of [3] by a factor ε^{-1/2} log^{3/2}(nd) for all n, d and ε, smaller than the amplified tester of [2] whenever √n log(nd) ≤ d^{o(1)} ε^{-1/2} for the d^{o(1)} of [2], and smaller than the amplified tester of [4] whenever n log²(nd) ≤ √d. The factor √n comes from the number of comparable pairs at which a monotone function changes value (Lemma 2), so the bound is of interest for hypergrids of small side length.

## Definitions

The fully augmented hypergrid has an edge (x, y) for every pair x ≺ y that differs in exactly one coordinate i; it is then an i-edge. For g : [n]^d → {0, 1}, the edge (x, y) is violating if g(x) = 1 and g(y) = 0, and it is a (0, 1)-edge if g(x) = 0 and g(y) = 1. A violation subgraph G = (X, Y, E) of g has only violating edges, with g = 1 on X and g = 0 on Y. In the fully augmented hypergrid every point lies on at most (n − 1)d edges.

## Lemma 2 (pairs at which a monotone function changes value)

**Lemma 2.** Every monotone f : [n]^d → {0, 1} has M_f ≤ 2N · √(d(n² − 1)/12) ≤ N n √d/√3 (0, 1)-edges in the fully augmented hypergrid.

*Proof.* On a line in direction i, with the other coordinates fixed, f is 0 on the first a points and 1 on the last b = n − a points, so the line holds ab (0, 1)-edges. With c = (n + 1)/2, the sum of f(x)(x_i − c) over the line is Σ_{t=a+1}^{n} (t − c) = ab/2. Summing over all lines and directions gives M_f = 2 Σ_x f(x) S(x) with S(x) = Σ_i (x_i − c). By the Cauchy-Schwarz inequality and f ≤ 1, Σ_x f(x) S(x) ≤ √N · (Σ_x S(x)²)^{1/2} = N √(d(n² − 1)/12), since the coordinates are independent and uniform with variance (n² − 1)/12. ∎

## Lemma 3 (violation subgraph of bounded degree)

**Lemma 3 ([3, Theorem 7.8]).** There is an absolute constant C > 0 such that for every g : [n]^d → {0, 1} that is ε-far from monotone there are k ≥ 1, σ > 0 and a violation subgraph G = (X, Y, E) of the fully augmented hypergrid in which every point has degree at most k, |E| ≥ σkN/2, and σ√k ≥ Cε/log²(nd).

In [3] the subgraph is obtained from the robust directed isoperimetric theorem [3, Theorem 1.4], Ω(εN/log n) for every colouring of the violating edges, and the good-subgraph lemma for robust bipartite graphs of [6, Lemma 6.5]; [3, Theorem 7.8] also gives |X| = σN or |Y| = σN, which is not used here. Since every point has at most (n − 1)d edges, k ≤ nd may be assumed.

## Theorem 1

**Theorem 1.** For all n ≥ 2, d ≥ 1 and ε ∈ (0, 1], there is a bounded-error quantum algorithm that accepts every monotone f : [n]^d → {0, 1} with probability at least 2/3 and rejects every f that is ε-far from monotone with probability at least 2/3, with

O(√n · d^{1/4} · ε^{-1/2} · log(nd))

queries.

*Proof.* Let 𝒳 be the set of monotone functions and 𝒴 the set of ε-far functions. By [1, Theorem 2.1] and the results cited there, the bounded-error quantum query complexity of telling 𝒳 from 𝒴 is, up to a constant factor, the minimum of max_{h ∈ 𝒳 ∪ 𝒴} Σ_x X_x[h, h] over positive semidefinite matrices X_x, indexed by 𝒳 ∪ 𝒴, with Σ_{x : f(x) ≠ g(x)} X_x[f, g] = 1 for all f ∈ 𝒳 and g ∈ 𝒴. For every g ∈ 𝒴 fix the subgraph G_g = (X_g, Y_g, E_g) of Lemma 3, with parameters k_g, σ_g, m_g = |E_g| and degrees deg_g. Let K, L > 0.

1. *Vertex part.* For every point x let Y_x = ψ_x ψ_x^* with ψ_x[f] = 1/√K for f ∈ 𝒳 and ψ_x[g] = √K deg_g(x)/m_g for g ∈ 𝒴. For f ∈ 𝒳 and g ∈ 𝒴, Σ_{x : f(x) ≠ g(x)} Y_x[f, g] = Σ_{(x, y) ∈ E_g} ([f(x) ≠ g(x)] + [f(y) ≠ g(y)])/m_g.
2. *Edge part.* For every edge e = (x, y) of the fully augmented hypergrid let Z_e = φ_e φ_e^* with φ_e[f] = −1/√L if f ∈ 𝒳 and e is a (0, 1)-edge of f, φ_e[g] = √L/m_g if g ∈ 𝒴 and e ∈ E_g, and 0 otherwise. Put Z_e at the lower end x. A (0, 1)-edge of f in E_g has f(x) = 0 ≠ 1 = g(x), so Σ_{x : f(x) ≠ g(x)} Z_x[f, g] = −Σ_{e ∈ E_g} [e is a (0, 1)-edge of f]/m_g, where Z_x is the sum of the Z_e with lower end x.
3. *Feasibility.* Let X_x = Y_x + Z_x. For (x, y) ∈ E_g we have g(x) = 1, g(y) = 0 and f(x) ≤ f(y), so f differs from g at x or at y, and at both exactly when (x, y) is a (0, 1)-edge of f. Steps 1 and 2 then give Σ_{x : f(x) ≠ g(x)} X_x[f, g] = Σ_{e ∈ E_g} 1/m_g = 1.
4. *Objective.* For f ∈ 𝒳, Σ_x X_x[f, f] = N/K + M_f/L ≤ N/K + N b/L with b = n√d/√3, by Lemma 2. For g ∈ 𝒴, the handshake identity Σ_x deg_g(x) = 2m_g and deg_g ≤ k_g give Σ_x Y_x[g, g] = K Σ_x deg_g(x)²/m_g² ≤ 2K k_g/m_g ≤ 4K/(σ_g N) ≤ 4K √k_g log²(nd)/(CεN) ≤ K·A with A = 4 √(nd) log²(nd)/(CεN), using k_g ≤ nd. Also Σ_x Z_x[g, g] = L/m_g ≤ 2L/(σ_g k_g N) ≤ 2L log²(nd)/(Cε √k_g N) ≤ L·B with B = 2 log²(nd)/(CεN), using k_g ≥ 1.
5. *Balance.* With K = √(N/A) and L = √(N b/B), both sides are at most √(NA) + √(N b B) = (2 (nd)^{1/4} + (2/√3)^{1/2} √n d^{1/4}) log(nd)/√(Cε) = O(√n d^{1/4} ε^{-1/2} log(nd)). ∎

For n = 2, Lemma 2 is the bound O(√d) on the total influence of a monotone function used in [1], and Theorem 1 gives the bound O(d^{1/4} ε^{-1/2} log d) of [1, Theorem 1.1].

## Scope

- Theorem 1 counts queries only, has two-sided bounded error, and is not explicit: it follows from a feasible solution of the adversary bound. No bound on the number of gates is stated.
- Theorem 1 uses [3, Theorem 7.8] as stated there, and the characterization of quantum query complexity by the adversary bound as stated in [1, Theorem 2.1].

## Checks

- [sim/adversary_check.py](sim/adversary_check.py) checks the adversary solution and Lemma 2 in exact arithmetic.
  - Feasibility: with E_g the set of all violating edges, the constraint of step 3 equals 1 exactly for all 20 monotone functions on [3]² against the 288 of 300 random g that have a violating edge, and for all 980 monotone functions on [3]³ against 40 random g, 44960 pairs in all.
  - Lemma 2: the identity M_f = 2 Σ_x f(x) S(x) holds for every monotone function on [3]², [3]³ and [4]², and for all threshold functions of Σ_i x_i on [4]⁴, [5]⁵ and [6]⁶. The largest ratio M_f/(N n √d) is 0.2281, against the bound 1/√3 ≈ 0.5774.
  - The parameter choice of step 5 makes both sides equal to √(NA) + √(NbB).

**Not formalized:** Lemma 2 and Theorem 1 are Claims. Lemma 3 is [3, Theorem 7.8], used as stated there.

## References

1. A. Belovs, E. Blais. Quantum algorithm for monotonicity testing on the hypercube. Theory of Computing 11(16):403-412, 2015.
2. H. Black, D. Chakrabarty, C. Seshadhri. A d^{1/2+o(1)} monotonicity tester for Boolean functions on d-dimensional hypergrids. FOCS 2023. arXiv:2304.01416.
3. H. Black, D. Chakrabarty, C. Seshadhri. Directed isoperimetric theorems for Boolean functions on the hypergrid and an Õ(n√d) monotonicity tester. STOC 2023. arXiv:2211.05281.
4. P. Berman, S. Raskhodnikova, G. Yaroslavtsev. Lp-testing. STOC 2014.
5. M. Braverman, S. Khot, G. Kindler, D. Minzer. Improved monotonicity testers via hypercube embeddings. ITCS 2023, pages 25:1-25:24.
6. S. Khot, D. Minzer, S. Safra. On monotonicity testing and Boolean isoperimetric type theorems. FOCS 2015.
