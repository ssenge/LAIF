# Quantum monotonicity testing on hypergrids

Written 8 Dec 2026.

A function f : [n]^d → {0, 1} is monotone if f(x) ≤ f(y) whenever x ⪯ y, that is x_i ≤ y_i for every coordinate i. It is ε-far from monotone if its value must be changed on at least εn^d points to make it monotone. A tester accepts monotone functions and rejects ε-far functions, each with probability at least 2/3, and makes queries x ↦ f(x).

For the hypercube (n = 2), a quantum tester with O(d^{1/4} ε^{-1/2} log d) queries is given in [1], from a feasible solution of the adversary bound that uses the edges of the hypercube and a regular subgraph of violating edges. On the hypergrid, the best classical tester makes ε^{-2} d^{1/2+o(1)} queries, with one-sided error and no dependence on n [2]. Its analysis builds on the directed isoperimetric theorem of [3] and contains a nearly regular violation subgraph of the fully augmented hypergrid [2, Lemma 6.1]. This folder carries the construction of [1] over to hypergrids with that subgraph.

**Model.** Quantum query access to f through |x, b⟩ ↦ |x, b ⊕ f(x)⟩. Only queries are counted. N = n^d.

## Results

| Problem | Previous best bound | Ours |
|---|---|---|
| Monotonicity testing of f : [n]^d → {0, 1}, quantum, bounded error | classical ε^{-2} d^{1/2+o(1)} [2] and O((d/ε) log(d/ε)) [4], both one-sided and independent of n; quantum: none stated to our knowledge for n ≥ 3; amplitude amplification of these testers gives O(ε^{-1} d^{1/4+o(1)}) and O((d log(d/ε)/ε)^{1/2}), and the embeddings of [5] into hypercubes of dimension d · poly(n) combined with [1] give poly(n) · d^{1/4} · ε^{-1/2} · polylog(dn); for n = 2, O(d^{1/4} ε^{-1/2} log d) [1] | O(√n · d^{1/4 + O(1/log log d)} · ε^{-1/2}) for n ≤ poly(d) and ε ≥ 1/d (Theorem 1); smaller than the bounds on the left when n = d^{o(1)} and ε ≤ d^{-γ} |

For n = d^{o(1)} and ε ≤ d^{-γ} with a fixed γ > 0, Theorem 1 is smaller than both bounds from amplitude amplification by a factor d^{min(γ/2, 1/4) − o(1)}. For n ≥ d^{1/2}, the amplified tester of [4] is at least as good. The factor √n comes from the number of comparable pairs at which a monotone function changes value (Lemma 2), so the bound is of interest for hypergrids of small side length.

## Definitions

The fully augmented hypergrid has an edge (x, y) for every pair x ≺ y that differs in exactly one coordinate i; it is then an i-edge. For g : [n]^d → {0, 1}, the edge (x, y) is violating if g(x) = 1 and g(y) = 0, and it is a (0, 1)-edge if g(x) = 0 and g(y) = 1. A violation subgraph G = (X, Y, E) of g has only violating edges, with g = 1 on X and g = 0 on Y. As in [2, Definitions 3.2 and 3.3], Γ_i(x) is the number of i-edges of E at x, Φ(x) is the number of coordinates i with Γ_i(x) > 0, the degree of x is D(x) = Σ_i Γ_i(x), and Γ(X) = max_{x ∈ X, i} Γ_i(x), Φ(X) = max_{x ∈ X} Φ(x), with the same notation for Y. For a 2-colouring χ : E → {0, 1} and a point z, Φ_{G,χ}(z) is the number of coordinates i such that some i-edge e ∈ E at z has χ(e) = g(z). The Talagrand objective Tal(G) is the minimum over all χ of Σ_z √Φ_{G,χ}(z) [2, Definition 3.5], and m(G) = |E|.

## Lemma 2 (pairs at which a monotone function changes value)

**Lemma 2.** Every monotone f : [n]^d → {0, 1} has M_f ≤ 2N · √(d(n² − 1)/12) ≤ N n √d/√3 (0, 1)-edges in the fully augmented hypergrid.

*Proof.* On a line in direction i, with the other coordinates fixed, f is 0 on the first a points and 1 on the last b = n − a points, so the line holds ab (0, 1)-edges. With c = (n + 1)/2, the sum of f(x)(x_i − c) over the line is Σ_{t=a+1}^{n} (t − c) = ab/2. Summing over all lines and directions gives M_f = 2 Σ_x f(x) S(x) with S(x) = Σ_i (x_i − c). By the Cauchy-Schwarz inequality and f ≤ 1, Σ_x f(x) S(x) ≤ √N · (Σ_x S(x)²)^{1/2} = N √(d(n² − 1)/12), since the coordinates are independent and uniform with variance (n² − 1)/12. ∎

## Lemma 3 (regular violation subgraph)

**Lemma 3 ([2, Lemma 6.1 (a), (b)]).** Let c be a constant, let d ≥ d₀(c) and n ≤ d^{c−1}, so that nd ≤ d^c, let ε ≥ 1/d, and let δ > 1/log log(nd) be the reciprocal of an integer. For every g that is ε-far from monotone there is a violation subgraph G = (X, Y, E) of the fully augmented hypergrid with Tal(G) ≥ ε d^{−cδ} N and m(G) ≥ d^{−3cδ} max(|X| Φ(X) Γ(X), |Y| Φ(Y) Γ(Y)).

The proof in [2] starts from the directed isoperimetric theorem Tal ≥ Ω(εN/log n) of [3, Theorem 1.4] for the graph of all violating edges and removes edges by degree classes [2, Claims 6.2 and 6.4]; the parts (c) and (d) of [2, Lemma 6.1] are not used here. Section 6 of [2] also assumes that a walk-based influence of the function is at most 9√d; the proof of parts (a) and (b) does not use this assumption, which enters only through the persistence properties used for parts (c) and (d) and later sections.

**Consequences.** Colouring every edge 1, so that only points of X count, gives Tal(G) ≤ Σ_{x ∈ X} √Φ(x) ≤ |X| √Φ(X), so |X| ≥ Tal(G)/√Φ(X), and in the same way |Y| ≥ Tal(G)/√Φ(Y). With Lemma 3, writing ρ = d^{4cδ}/(εN),

- m(G) ≥ d^{−3cδ} Tal(G) √Φ(X) Γ(X) ≥ 1/ρ, since Φ(X), Γ(X) ≥ 1;
- D(x) ≤ Φ(X) Γ(X) ≤ ρ √Φ(X) m(G) ≤ ρ √d · m(G) for x ∈ X, and the same for y ∈ Y.

## Theorem 1

**Theorem 1.** Let c ≥ 2 be a constant. For every d ≥ d₀(c), every n ≤ d^{c−1} and every ε ≥ 1/d, there is a bounded-error quantum algorithm that accepts every monotone f : [n]^d → {0, 1} with probability at least 2/3 and rejects every f that is ε-far from monotone with probability at least 2/3, with

O(√n · d^{1/4 + O(1/log log d)} · ε^{-1/2})

queries, where the constant in O(1/log log d) depends on c.

*Proof.* Let 𝒳 be the set of monotone functions and 𝒴 the set of ε-far functions. By [1, Theorem 2.1] and the results cited there, the bounded-error quantum query complexity of telling 𝒳 from 𝒴 is, up to a constant factor, the minimum of max_{h ∈ 𝒳 ∪ 𝒴} Σ_x X_x[h, h] over positive semidefinite matrices X_x, indexed by 𝒳 ∪ 𝒴, with Σ_{x : f(x) ≠ g(x)} X_x[f, g] = 1 for all f ∈ 𝒳 and g ∈ 𝒴. Fix δ = 1/⌊log log(nd)/2⌋, the reciprocal of an integer with 2/log log(nd) ≤ δ ≤ 3/log log(nd) for d large, and for every g ∈ 𝒴 fix the subgraph G_g = (X_g, Y_g, E_g) of Lemma 3, with m_g = |E_g| and degrees deg_g. Let K, L > 0.

1. *Vertex part.* For every point x let Y_x = ψ_x ψ_x^* with ψ_x[f] = 1/√K for f ∈ 𝒳 and ψ_x[g] = √K deg_g(x)/m_g for g ∈ 𝒴. For f ∈ 𝒳 and g ∈ 𝒴, Σ_{x : f(x) ≠ g(x)} Y_x[f, g] = Σ_{(x, y) ∈ E_g} ([f(x) ≠ g(x)] + [f(y) ≠ g(y)])/m_g.
2. *Edge part.* For every edge e = (x, y) of the fully augmented hypergrid let Z_e = φ_e φ_e^* with φ_e[f] = −1/√L if f ∈ 𝒳 and e is a (0, 1)-edge of f, φ_e[g] = √L/m_g if g ∈ 𝒴 and e ∈ E_g, and 0 otherwise. Put Z_e at the lower end x. A (0, 1)-edge of f in E_g has f(x) = 0 ≠ 1 = g(x), so Σ_{x : f(x) ≠ g(x)} Z_x[f, g] = −Σ_{e ∈ E_g} [e is a (0, 1)-edge of f]/m_g, where Z_x is the sum of the Z_e with lower end x.
3. *Feasibility.* Let X_x = Y_x + Z_x. For (x, y) ∈ E_g we have g(x) = 1, g(y) = 0 and f(x) ≤ f(y), so f differs from g at x or at y, and at both exactly when (x, y) is a (0, 1)-edge of f. Steps 1 and 2 then give Σ_{x : f(x) ≠ g(x)} X_x[f, g] = Σ_{e ∈ E_g} 1/m_g = 1.
4. *Objective.* For f ∈ 𝒳, Σ_x X_x[f, f] = N/K + M_f/L ≤ N/K + N b/L with b = n√d/√3, by Lemma 2. For g ∈ 𝒴, Σ_x Y_x[g, g] = K Σ_x deg_g(x)²/m_g² ≤ K max_x deg_g(x)/m_g · 2 ≤ 2K ρ √d by the handshake identity Σ_x deg_g(x) = 2m_g and the consequences of Lemma 3, and Σ_x Z_x[g, g] = L/m_g ≤ L ρ. With a = 2√d, K = √(N/(ρ a)) and L = √(N b/ρ), both sides are at most √(Nρ)(√a + √b) = O(d^{2cδ} ε^{-1/2} (d^{1/4} + √n d^{1/4})).
5. *Constants.* d^{2cδ} ≤ d^{6c/log log(nd)} ≤ d^{6c/log log d}, which gives the stated bound. ∎

For n = 2, Lemma 2 is the bound O(√d) on the total influence of a monotone function used in [1], and Theorem 1 has the form of [1, Theorem 1.1] with d^{o(1)} in place of log d.

## Scope

- Theorem 1 counts queries only, has two-sided bounded error, and is not explicit: it follows from a feasible solution of the adversary bound. No bound on the number of gates is stated.
- The hypotheses nd ≤ d^c, d ≥ d₀(c) and ε ≥ 1/d are those of [2, Section 6]. For larger n, the domain reduction of [2, Theorem 2.5] brings n down to (d/ε)^8, which makes √n larger than the gain in ε.
- Theorem 1 uses [2, Lemma 6.1 (a), (b)] and [3, Theorem 1.4] as stated there, and the characterization of quantum query complexity by the adversary bound as stated in [1, Theorem 2.1].

## Checks

- [sim/adversary_check.py](sim/adversary_check.py) checks the adversary solution and Lemma 2 in exact arithmetic.
  - Feasibility: with E_g the set of all violating edges, the constraint of step 3 equals 1 exactly for all 20 monotone functions on [3]² against the 288 of 300 random g that have a violating edge, and for all 980 monotone functions on [3]³ against 40 random g, 44960 pairs in all.
  - Lemma 2: the identity M_f = 2 Σ_x f(x) S(x) holds for every monotone function on [3]², [3]³ and [4]², and for all threshold functions of Σ_i x_i on [4]⁴, [5]⁵ and [6]⁶. The largest ratio M_f/(N n √d) is 0.2281, against the bound 1/√3 ≈ 0.5774.
  - The parameter choice of step 4 makes both sides equal to √(Nρ)(√a + √b).

**Not formalized:** Lemma 2 and Theorem 1 are Claims. Lemma 3 is [2, Lemma 6.1 (a), (b)], used as stated there.

## References

1. A. Belovs, E. Blais. Quantum algorithm for monotonicity testing on the hypercube. Theory of Computing 11(16):403-412, 2015.
2. H. Black, D. Chakrabarty, C. Seshadhri. A d^{1/2+o(1)} monotonicity tester for Boolean functions on d-dimensional hypergrids. FOCS 2023. arXiv:2304.01416.
3. H. Black, D. Chakrabarty, C. Seshadhri. Directed isoperimetric theorems for Boolean functions on the hypergrid and an Õ(n√d) monotonicity tester. STOC 2023. arXiv:2211.05281.
4. P. Berman, S. Raskhodnikova, G. Yaroslavtsev. Lp-testing. STOC 2014.
5. M. Braverman, S. Khot, G. Kindler, D. Minzer. Improved monotonicity testers via hypercube embeddings. ITCS 2023, pages 25:1-25:24.
