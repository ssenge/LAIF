# Correlated interactions at and above the limit: typical communities do not stay bounded

[N] = typical-starts-negative.md, [G0] = unbounded-growth.md. q = 1+γ, γ ∈ (-1,1).
Setting. x_i' = x_i(r_i-x_i+K(Gx)_i), G elliptic (Var G_ij = 1/S, Cov(G_ij,G_ji) = γ/S, Var G_ii = q/S), r ∈ [0,R_0]^S, |r|² ≥ m_0S, x(0) ∈ [a,b]^S, a ≤ 1, 0 < a ≤ b, m_0 > 0, both independent of G. T* ∈ (0,∞] is the maximal time of existence.
"e.l." = with probability ≥ 1-Ce^{-cS}, C, c free of S, r, x(0) (they may depend on all other named parameters).

**Thresholds.** Let ζ, η be independent N(0,1). For γ ∈ (0,1) let F(γ) be the set of K ∈ (0,√2] for which there is a random variable p with
 p ≥ Kζ_+, E p² ≤ 1, u ≥ K(½+γ(E p ζ')_+), where u = E pζ_+, s = √2u, ζ' = (sζ+√(1-s²)η)/√2. (0)
(s ≤ 1 as E p² ≤ 1, E ζ_+² = ½.) Put K_+(γ) = √2/(1+γ) for γ ≤ 0 and K_+(γ) = max F(γ) for γ > 0.

**Theorem.** Let γ ∈ (-1,0] and K ≥ √2/(1+γ), or γ ∈ (0,1) and K > K_+(γ). There is C_1 = C_1(γ,K,a,b,R_0,m_0) such that for each B ≥ 1, with T = C_1(1+log B), with probability ≥ 1-Ce^{-cS} there is a time t < T*, t ≤ T, with |x(t)|² > BS. Here C, c > 0 depend on B and on γ, K, a, b, R_0, m_0.

It is enough to show that e.l. the following is false: the solution exists on [0,T] and |x|² ≤ BS there (if T* ≤ T, then |x(t)| → ∞ as t → T*).
For γ ≤ 0 and K < √2/(1+γ) the solutions from such starts converge to the unique uninvadable equilibrium with probability ≥ 1-Ce^{-cS} [typical-starts-full.md, Corollary 1]. So for γ ≤ 0 the value √2/(1+γ) separates the two regimes for typical starts.

**Lemma 0.** For γ ∈ (0,1) F(γ) is closed and not empty, and √2/(1+γ) < K_+(γ) < √2.
*Proof.* Let K_j → K, p_j as in (0). Replace p_j by E[p_j|ζ,η] (all relations persist). A subsequence converges weakly in L²(ζ,η); s_j converges, ζ'_j converges in L², so (0) passes to the limit. If K = √2, then E(√2ζ_+)² = 1 forces p = √2ζ_+, s = 1, E pζ' = ½, and (0) reads 1/√2 ≥ √2(½+γ/2), false for γ > 0. So max F < √2. For K > √2, p ≥ Kζ_+ contradicts E p² ≤ 1.
*Lower bound.* For α ∈ [π/4,π/2] let p = √2(sin α ζ_+ + cos α ζ_-). Then E p² = 1, u = sin α/√2, s = sin α, E pζ = (sin α-cos α)/√2 and E pζ' = sin α(sin α-cos α)/2 ≥ 0. So (0) holds if K ≤ √2 sin α and
 K ≤ K(α) := √2/D(α), D(α) = 1/sin α+γ(sin α-cos α);
the first condition follows from the second, as D(α) ≥ 1/sin α. Now K(π/2) = √2/(1+γ), and D'(π/2) = γ > 0, so K(α) > √2/(1+γ) for α slightly below π/2. Hence K_+(γ) ≥ K_low(γ) := max_α K(α) > √2/(1+γ). ∎

Values (floating point, sim/growth_threshold.py; not interval arithmetic).

| γ | 0.05 | 0.1 | 0.2 | 0.3 | 0.5 | 0.7 | 0.9 | 0.99 |
|---|---|---|---|---|---|---|---|---|
| √2/(1+γ) | 1.347 | 1.286 | 1.179 | 1.088 | 0.943 | 0.832 | 0.744 | 0.711 |
| K_+(γ) | 1.349 | 1.293 | 1.206 | 1.152 | 1.117 | 1.111 | 1.109 | 1.108 |
| K_low(γ) | 1.348 | 1.292 | 1.202 | 1.137 | 1.057 | 1.017 | 1.001 | 1.000 |

Order of constants: C_1; then B, T; the tolerance ε of Section 3; λ; the cap M; the tolerance ϵ' of Section 1, which may depend on M as in (6); the smoothing ϖ and the mesh of the coefficient; the grid step ϑ; the closeness in the laws; then S.

## 1. Reduction to an adapted vector

**Proposition 1.** Let B, T ≥ 1, ε > 0. There are, for each S, r, x(0), a grid scheme
 x̂(0) = x(0), x̂_i(t_{m+1}) = Λ_ϑ(x̂_i(t_m), r_i+Kc((Gx̂(t_m))_i)), t_m = mϑ ≤ T, (1)
Λ_ϑ(ξ,h) the value at time ϑ of the solution of y' = y(h-y), y(0) = ξ, c a C^1 cap with 0 ≤ c' ≤ 1, c' Lipschitz, c ≤ M+1, such that: either the event 𝓑 = {x exists on [0,T], |x|² ≤ BS there} has probability ≤ Ce^{-cS}, or e.l. on 𝓑
 |ξ-ξ̂| ≤ ε√S, ξ = T^{-1}∫_0^Tx dt, ξ̂ = the mean of x̂ over the grid. (2)
M, ϖ, ϑ and C, c depend on the parameters and B, T, ε only.

For γ = 0 this is [G0, Section 2]. There the tail of Gx̂ is Gaussian. For γ ≠ 0 it contains the memory, and a tail bound that beats e^{KMT} is needed. It is [N, Sections 2-5], applied to an auxiliary system for which the a priori bound [N, (5)] holds by construction.

*Auxiliary system.* 𝒢 = {‖G‖ ≤ 3} (e.l.). R = √B+b+1, A = 2+3K, c the smoothed cap of [N, Section 1]: c ≤ min(·,M), |c-min(·,M)| ≤ ϖ. For a deterministic function a(t) ∈ {1,A} let x̃ solve
 x̃_i' = x̃_i(r_i-a(t)x̃_i+Kc((Gx̃)_i)), x̃(0) = x(0). (3)
Take a mesh of [0,T] of width h so small (depending on M) that |x̃|²/S changes by ≤ 1 on 𝒢 within a step. a = 1 until the first mesh time τ_* with E[|x̃(τ_*)|²/S;𝒢] > 2R² (τ_* = T if there is none), and a = A after τ_*. So a and τ_* are deterministic (they depend on S, r, x(0), M, ϖ).
*A priori bound.* Let Y = E[|x̃|²/S;𝒢], E_1 = E[S^{-1}Σx̃_i;𝒢]. As c(s) ≤ s, on 𝒢 (Σx̃_i)' ≤ R_0Σx̃_i-(a-3K)|x̃|². Before τ_* Y ≤ 2R²+1; after τ_* a-3K = 2. So E_1' ≤ R_0E_1+3K(2R²+1) always, and after integration also ∫_0^TY ≤ D. Hence
 sup_{t≤T}E_1 ≤ D, ∫_0^TY dt ≤ D, D = D(K,b,R_0,B,T) free of M, ϖ. (4)
This is [N, (5)].
*Tail bound.* [N, Sections 2-5] apply to (3), with constants that depend on B as well, for all K > 0, γ ∈ (-1,1). They use the bound (4), 𝒢, Gaussian concentration, and the structure of the system. The deterministic bounded coefficient a(t) ≥ 1 changes: L(t) = -a D_x+K D_{c'}G D_x; the term -x_iη_i in [N, (10)] becomes -a x_iη_i, and [N, (11)] stays true as a ≥ 1; in [N, Lemma 6] log x_i+∫x_i ≤ log x_i+∫a x_i ≤ Ψ, and in [N, Lemma 7] -a x_i³ ≤ -x_i³. In Lemmas 2 to 4 only ‖L‖ ≤ C_M is used. So for each λ ≥ 1 there is C(T,B,λ), free of M and ϖ, with, for each fixed M, ϖ, e.l.
 sup_{t≤T}S^{-1}|(Gx̃(t)-M)_+|² ≤ C(T,B,λ)e^{-λM}. (5)
*Comparison on 𝓑, up to τ_*.* There a = 1. Let d = x-x̃, V = Σ(x_i-x̃_i-x̃_ilog(x_i/x̃_i)) ≥ 0, ĝ = r-x̃+Kc(Gx̃) ≤ R_0+K(M+1). As in [G0, (4)]
 V' ≤ -|d|²+K d·(Gd+Gx̃-c(Gx̃))+(R_0+K(M+1))V.
e.l. |x̃|² ≤ (2R²+2)S up to τ_* (concentration as in [N, Lemma 7]), so the small-set argument of [G0, Section 2] (‖G_{JJ}‖ ≤ η for |J| ≤ δS holds e.l. for the elliptic G, a combination of an independent matrix and its transpose) gives K d·Gd ≤ ¼|d|²+C_LV, C_L = C_L(T,B) free of M. With (5) and Gronwall's lemma for t ≤ τ_*
 V(t)+½∫_0^t|d|² ≤ S·C T e^{(C_L+R_0+K(M+1))T}(C(T,B,λ)e^{-λM}+ϖ²). (6)
Take λ = 2KT+2, then M large, then ϖ small: the right side is ≤ ϵ'S with ϵ' = c_2/(1+M), for any c_2 > 0 fixed before M, since e^{K(M+1)T-λM} decays faster than 1/(1+M).
*τ_* = T.* Suppose τ_* < T and P(𝓑) exceeds the probability of the exceptional events, so that there is a G in 𝓑 and in all e.l. events used. |x̃(τ_*)|² ≥ 1.9R²S by concentration, and (|x̃|²)' ≤ 2(R_0+K(M+1))|x̃|², so |x̃|² ≥ 1.8R²S on an interval of length ≥ c/(1+M) before τ_* (which does not reach 0, as |x̃(0)|² ≤ b²S). There |d| ≥ (√1.8R-√B)√S ≥ 0.3R√S. So ∫_0^{τ_*}|d|² ≥ cS/(1+M), against (6). So τ_* = T, and this is a statement about the deterministic number τ_*. Hence a = 1 on [0,T], and (6) holds on 𝓑 e.l. up to T.
*Grid.* For fixed M, ϖ all growth rates are bounded above, x̃ and x̂ are bounded, and the rates are Lipschitz functions of the state on 𝒢, and Gronwall's lemma for log x̃-log x̂ gives |x̃-x̂| ≤ C_{M,T}ϑ√S. With ∫_0^T|x-x̃|² ≤ 2ϵ'S this is (2). ∎

## 2. Adapted vectors for the elliptic matrix

Fixed data: r, x(0). Vectors p^1, p^2, …, p^n (n fixed), |p^k| ≤ C√S, are *adapted* if p^k is a function of the fixed data, of Gp^1,…,Gp^{k-1}, and of auxiliary randomness independent of G. Let q^1, q^2, … be the Gram-Schmidt vectors (if p^k lies in the previous span take any new adapted unit vector).

**Lemma 2.** There are vectors θ^1,…,θ^n, independent, each N(0,I/S), θ^l independent of the fixed data, of q^1,…,q^l and of θ^1,…,θ^{l-1}, such that for each ε e.l. for all l
 |Gq^l-θ^l-γΣ_{i<l}(q^l·θ^i)q^i| ≤ ε. (7)
*Proof.* For orthogonal O, OGOᵀ has the law of G. So by induction on l: given the past (Gq^i, i < l), the compression of G to the orthogonal complement of q^1,…,q^{l-1} is elliptic and independent of the past, and the numbers q^i·Gv (i < l, v ⊥ q^1..q^{l-1}) are jointly Gaussian with mean γ v·Gq^i, with independent centred parts √(1-γ²)N(0,1/S). Put v = q^l: Gq^l = γΣ_{i<l}(q^l·Gq^i)q^i+θ̂^l, where θ̂^l has independent centred Gaussian coordinates in a basis that contains q^1,…,q^l, with variances (1-γ²)/S (l-1 of them), q/S (one), 1/S (the others). With auxiliary randomness it differs from a vector θ^l ~ N(0,I/S), independent of the past, only in l ≤ n coordinates, so by ≤ ε e.l. As q^l ⊥ q^j (j < l), q^l·Gq^i = q^l·θ̂^i. ∎

For p, n in the span put ζ_p = Σ_l(p·q^l)θ^l and mem_p = Σ_l(p·θ^l)q^l.

**Lemma 3.** For each ε e.l., with errors ≤ ε in the natural scale:
 (a) Gp = ζ_p+γ mem_p, n·Gp = n·ζ_p+γ p·ζ_n for all p, n in the span of p^1..p^n of norm ≤ C√S;
 (b) emp(r_i,x(0)_i,√Sθ^1_i,…,√Sθ^n_i) is W_2-close to emp(r_i,x(0)_i)⊗N(0,I_n). In particular the law of (r_i,(ζ_p)_i,(ζ_n)_i) is close to ν_S⊗N(0,Σ), Σ the Gram matrix of (p,n) divided by S, uniformly in p, n.
*Proof.* (b) is the concentration of the empirical law of independent rows. (a) By (7) Gp = ζ_p+γΣ_i(Σ_{l>i}(p·q^l)(q^l·θ^i))q^i+O(ε), and |q^l·θ^i| ≤ ε e.l. for l ≤ i, since θ^i is independent of q^l. So the inner sum is p·θ^i+O(ε). Multiply by n: n·mem_p = Σ_i(p·θ^i)(n·q^i) = p·ζ_n. ∎

**Lemma 4 (nonnegative memory).** Let γ ≥ 0, x̂_k = x̂(t_k) from (1). For each ε e.l. for all k: |mem_{x̂_k}-Σ_{j<k}b_{kj}x̂_j| ≤ ε√S with numbers b_{kj} ≥ 0 (bounded, depending on the Gram matrix). So mem_{ξ̂} ≥ 0 up to a vector of norm ≤ ε√S.
*Proof.* Induction on k. Suppose it holds for j < k. By (1) and Lemma 3(a), x̂_k = f_k(r,x(0),ζ_0,…,ζ_{k-1}) coordinatewise up to a small error in norm, where ζ_j = ζ_{x̂_j} and f_k is defined by
 f_{j+1} = Λ_ϑ(f_j,r+Kc(Z_j+γΣ_{l<j}b_{jl}f_l)), f_0 = x(0). (8)
f_k is C^1 in Z = (Z_0,…,Z_{k-1}) with bounded derivatives. Λ_ϑ increases in both arguments (logistic equation), c' ≥ 0, γ ≥ 0, b_{jl} ≥ 0: so by induction ∂f_k/∂Z_j ≥ 0. Write ζ_j = Σ_lc_{jl}θ^l, x̂_j = Σ_lc_{jl}q^l. By Lemma 3(b) and Gaussian integration by parts, θ^l·x̂_k ≈ Σ_{j<k}c_{jl}E ∂f_k/∂Z_j =: Σ_{j<k}c_{jl}b_{kj}; for the l that enter after x̂_k both sides are ≈ 0. So mem_{x̂_k} ≈ Σ_{j<k}b_{kj}Σ_lc_{jl}q^l = Σ_{j<k}b_{kj}x̂_j. All closeness statements are uniform over the bounded coefficients. ∎

## 3. Proof of the Theorem

Let 𝓑 be the event of Proposition 1, not of probability ≤ Ce^{-cS}; work on 𝓑 and the e.l. events. e_i = log_+(x_i(T)/a), |e| ≤ C(1+log B)√S [G0, Section 1]. Integration of (log x_i)' gives, with x(0) ≥ a,
 ξ+e/T-r-KGξ ≥ 0 coordinatewise, ξ ≥ 0. (9)
Put ε_1 = C(1+log B)/T+Cε. ε_1 is as small as we like, for C_1 large and then ε small.
*Lower bound of the size.* m := |ξ̂|/√S. By (9) 0 ≤ r ≤ ξ+e/T-KGξ, so √m_0 ≤ (1+3K)m+Cε_1 and m ≥ c_0 = c_0(K,m_0) > 0.
*Test vector.* n := (ζ_ξ̂)_+. It is adapted if it is queried after the grid vectors, and n ≥ 0. By Lemma 3(b) |n|²/S = m²/2, n·ζ_ξ̂/S = m²/2, r·n/S = m Eρ/√(2π) ≥ c_1m, c_1 = m_0/(R_0√(2π)), up to ε. Let s = √2 n·ξ̂/(m²S); 0 ≤ s ≤ 1 up to an error.
Multiply (9) by n and use (2) and Lemma 3(a): with ψ := ξ̂·ζ_n/(m²S),
 s/√2 ≥ K(½+γψ)+c_1/m-Cε_1/m. (10)

**γ ≤ 0.** ζ_n has the empirical law N(0,|n|²/S) = N(0,m²/2), and ξ̂ ≥ 0. So
 ξ̂·ζ_n ≤ |ξ̂||(ζ_n)_+| = m√S·(m/2)√S up to Cε S, that is ψ ≤ ½+Cε. (11)
With γ ≤ 0 and s ≤ 1 (10) gives 1/√2 ≥ Kq/2+(c_1-Cε_1)/m. For Cε_1 < c_1/2 this is false if K ≥ √2/q. ∎ (γ ≤ 0; Lemma 4 is not used.)

**γ > 0.** ψ ≥ -Cε, as ξ̂·ζ_n = n·mem_ξ̂ and Lemma 4. Also (9), Lemma 3(a) and Lemma 4 give ξ̂ ≥ Kζ_ξ̂-(a vector of norm ≤ Cε_1√S), r ≥ 0.
Suppose the claim is false for some K > K_+(γ) and every C_1. Then there are sequences of S, r, x(0), B, matrices G and vectors as above with ε_1 → 0. Normalize: p = ξ̂/m, ζ = ζ_ξ̂/m, ζ' = ζ_n/m. As m ≥ c_0 all errors still tend to 0. The empirical laws of (p_i,ζ_i,ζ'_i) are tight; along a subsequence they converge weakly, s converges, and (ζ,ζ') is in the limit a Gaussian vector with E ζ² = 1, E ζ'² = ½, E ζζ' = n·ξ̂/(m²S) = s/√2, so ζ' = (sζ+√(1-s²)η)/√2 (with η an extra variable if s = 1). (ζ_i,ζ'_i) converge in W_2 and p is bounded in L², so the mixed moments E pζ_+, E pζ' converge, and E p² ≤ 1. The limit satisfies p ≥ Kζ_+, u = E pζ_+ = s/√2, and by (10) u ≥ K(½+γ(E pζ')_+). So K ∈ F(γ) (K ≤ √2 follows from p ≥ Kζ_+), against K > max F(γ). So some C_1 = C_1(γ,K,a,b,R_0,m_0) works for all B ≥ 1. ∎

(The compactness argument gives a deterministic ε_2(γ,K,R_0,m_0) > 0 such that no vectors satisfy these relations with all errors ≤ ε_2; C_1 is chosen after ε_2.)

## 4. Scope

- Proved: the Theorem. For γ ≤ 0 it is the full range K ≥ √2/(1+γ), including equality. For γ > 0 it holds for K > K_+(γ), where √2/(1+γ) < K_+(γ) < √2 (Lemma 0). The numbers for K_+ are floating point values.
- Not covered: γ > 0 with √2/(1+γ) ≤ K ≤ K_+(γ).
- B is fixed before S → ∞. Rates and starts do not depend on G.
- The variance (1+γ)/S of the diagonal entries is used for exact invariance under rotations. Another independent centred Gaussian diagonal of order 1/S in variance changes KG by a small operator norm e.l. and adds only small terms to (6) and (9).
- The Theorem says that solutions leave each ball |x|² ≤ BS by the time C_1(1+log B). It does not say that they cease to exist in finite time, that |x|² stays large, or that a community with a fixed number of species is unbounded.
- Quoted: [N, Sections 2-5] for the system (3) with the coefficient a(t); [G0, Section 1 and the small-set estimate]; Gaussian concentration.
