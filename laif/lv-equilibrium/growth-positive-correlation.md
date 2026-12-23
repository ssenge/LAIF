# Growth from typical starts for positive correlation, and time means above the limit

Quoted: [C] [unbounded-growth-correlated.md](unbounded-growth-correlated.md), [T] [growth-in-bounded-time.md](growth-in-bounded-time.md), [N] [no-equilibrium-rates.md](no-equilibrium-rates.md), [E] [explosion.md](explosion.md).
Setting: x_i' = x_i(1-x_i+K(Gx)_i), G elliptic (Var G_ij = 1/S, Cov(G_ij,G_ji) = γ/S, Var G_ii = q/S), q = 1+γ, K_c = √2/q, x(0) ∈ [a,b]^S, 0 < a ≤ 1, a ≤ b. r = 1 (the all-ones vector) unless said otherwise.
"e.l." = with probability ≥ 1-Ce^{-cS}, C, c independent of S and x(0).
X(t) = ∫_0^t x ds, P(t) = X(t)/t, v(t) = P-r-KGP, u(t) = |P(t)|/√S, N(t) = r·P(t)/S. Integration of (log x_i)' gives t v_i(t) = -log(x_i(t)/x_i(0)). (0)
For Λ ≥ 1 call t *admissible* if x exists on [0,t] and |x|² ≤ ΛS there. min(·,·), (·)_± are coordinatewise.

## Results

**Theorem 1 (cooperation inequality).** γ ∈ [0,1), K > 0, x(0) independent of G. For T, Λ, ε e.l. for all admissible t ≤ T:
  X(t)·GX(t) ≥ (1+γ)∫_0^t x·GX ds - εS.

**Definition.** F_1(γ) = set of K ∈ (0,√2] for which there are ρ ≥ 0, s ∈ [0,1], a random variable p, with ζ, η independent N(0,1), ζ' = (sζ+√(1-s²)η)/√2, φ_0 = (2π)^{-1/2}:
 p ≥ (Kζ+ρ)_+, E p² ≤ 1, E pζ_+ = s/√2, s/√2 ≥ K(½+γ(E pζ')_+)+ρφ_0, (a)
 E pζ ≥ (1-ρE p)/(2K). (b)
K_1(γ) = max F_1(γ). Without (b), and with ρ = 0, this is the set F(γ) of [C]. As ρ ≥ 0 only strengthens (a), K_1 ≤ K_+. And K_1 ≥ K_c (p = √2ζ_+, ρ = 0).

**Theorem 2 (growth).** γ ∈ (0,1), K > K_1(γ), x(0) independent of G. For each B there is T = T(B,γ,K,a,b) such that e.l. |x(t)|² > BS at some t ≤ T before the end of the interval of existence.

Values at ρ = 0, floating point (`sim/growth_positive.py`: search over K from above in steps of 0.0025, 0.0025 added, then rounded up; not certified):
| γ | 0.25 | 0.3 | 0.4 | 0.5 | 0.6 | 0.8 | 0.9 | 0.95 | 0.99 |
|---|---|---|---|---|---|---|---|---|---|
| K_c | 1.131 | 1.088 | 1.010 | 0.943 | 0.884 | 0.786 | 0.744 | 0.725 | 0.711 |
| K_1 | 1.175 | 1.150 | 1.103 | 1.058 | 1.018 | 0.935 | 0.880 | 0.835 | 0.763 |
| K_+ | 1.175 | 1.153 | 1.128 | 1.118 | 1.113 | 1.110 | 1.110 | 1.110 | 1.110 |

In these computations the range is larger than that of [C] for γ above about 0.3, and K_1 = K_+ at γ = 0.25. For γ = 0.4, 0.6, 0.8, 0.95 the values ρ = 0.02, 0.1, 0.3 gave nothing larger than ρ = 0.
Proved are only K_c ≤ K_1 ≤ K_+ and Theorem 3.

**Theorem 3 (the gap closes as γ → 1).** For each K > 1/√2 there is γ_0(K) < 1 such that for γ ∈ [γ_0,1) the conclusion of Theorem 2 holds. One may take 1-γ_0 = min(1/8, c_K/1800), where P(x = (1+KWx)_+ has a solution x ≥ 0) ≤ C_Ke^{-c_KS} for the symmetric matrix W (the case γ = 1).
(K_c(γ) → 1/√2 as γ → 1, while K_+(γ) stays near 1.11 numerically.)

**Theorem 4 (no near-equilibrium).** γ ∈ (-1,1), K > √2/(1+γ), r deterministic with law in 𝒦 as in [N]. There is η_0 = η_0(γ,K,𝒦) > 0 such that e.l. every x ∈ R^S∖{0} satisfies
  |min(x, x-r-KGx)| ≥ η_0|x|.

**Theorem 5 (the time means do not settle).** γ ∈ (-1,1), K > √2/(1+γ), r = 1. For each Λ there are κ, ε_0, θ > 0 and t_0 (depending on γ,K,Λ,a,b) such that e.l., for ALL starts x(0) ∈ [a,b]^S at once (they may depend on G) and all admissible t ≥ t_0 (no upper bound on t):
 (i) Σ_i P_i(t)²1{P_i(t) ≥ κ, x_i(t) ≤ x_i(0)e^{-κt}} ≥ κS;
 (ii) sup_{s∈[θt,t]}|P(s)-P(t)| ≥ ε_0√S.
So as long as |x|² ≤ ΛS, at each time t ≥ t_0 a set of species with a share of order one of the time mean is exponentially small, and the time mean moves by a fixed amount in every window [θt,t].
In particular no positive start has a bounded solution whose time means converge, and there is no probability measure with compact support in (0,∞)^S that is invariant under the dynamics. So with all species present there is no rest point,
no cycle and no stationary bounded chaotic state. For a fixed matrix this consequence also follows from [N] and the classical averaging argument; new here is that κ, ε_0, θ, t_0 do not depend on S, on the start in [a,b]^S, or on the time.
Rest points and cycles in which some species are absent are not excluded.

## 1. Proof of Theorem 4  (uses [N, Theorem])

Let 𝒜 = {G : x = (r+KGx)_+ has a solution x ≥ 0}; r ≠ 0, so solutions are ≠ 0. [N]: P(𝒜) ≤ Ce^{-cS}.
*From near solution to solution.* Let ‖G‖ ≤ 5 (e.l.), x ≠ 0, v = x-r-KGx, e = min(x,v), |e| ≤ η|x|, η ≤ ½. Put x̃ = x-e. If v_i ≤ x_i: x̃_i = x_i-v_i = (r+KGx)_i ≥ 0. If v_i > x_i: x̃_i = 0 and (r+KGx)_i = x_i-v_i < 0. So
 x̃ = (r+KGx)_+ = (r+KGx̃+Kg)_+, g = Ge, |g| ≤ 5η|x| ≤ 10η|x̃|. (1)
With w = x̃/|x̃| let D = (gwᵀ+wgᵀ-(g·w)wwᵀ)/|x̃|. D is symmetric, Dx̃ = g, |D|²_HS = (2|g|²-(g·w)²)/|x̃|² ≤ 2|g|²/|x̃|². (2)
So x̃ = (r+K(G+D)x̃)_+, that is G+D ∈ 𝒜, with |D|_HS ≤ 15η.
*Isoperimetry.* For symmetric V the Cameron-Martin norm of V for the law of G is (S/q)^{1/2}|V|_HS ([N, Section 1]). So G lies in the Cameron-Martin neighbourhood of 𝒜 of radius τ = 15η(S/q)^{1/2}. (𝒜 is a countable union of closed sets, as {(G,x): |x| ≤ n, x = (r+KGx)_+} is closed with compact fibres.) Write P(𝒜) = Φ(-λ). As Φ(-√(cS)) ≥ c'S^{-1/2}e^{-cS/2} > Ce^{-cS} for S ≥ S_0, λ ≥ √(cS). By the Gaussian isoperimetric inequality (classical; if P(𝒜) is smaller, apply it to a larger set)
 P(𝒜+radius τ) ≤ Φ(-λ+τ) ≤ Φ(-½√(cS)) ≤ e^{-cS/8} if 15η ≤ ½√(qc). (3)
Take η_0 = min(½, √(qc)/30). ∎

## 2. Proof of Theorem 5

Work on the event of Theorem 4 with ‖G‖ ≤ 5. All statements are deterministic there, so they hold for all starts and times. Let t be admissible, t ≥ 1.
*Size.* v_-: t(v_i)_- = log_+(x_i(t)/x_i(0)) ≤ log_+(x_i(t)/a), so |v_-| ≤ C_Λ√S/t. From r = P-KGP-v ≤ P-KGP+v_-, r ≥ 0: √S ≤ (1+5K)|P|+C_Λ√S/t, so u(t) ≥ c_0 := 1/(2(1+5K)) for t ≥ t_0.
(i) |min(P,v)|² ≤ Σmin(P_i,(v_i)_+)²+|v_-|². By Theorem 4 Σ_i min(P_i,(v_i)_+)² ≥ η_0²c_0²S-C_Λ²S/t² ≥ η_0²c_0²S/2 for t ≥ t_0. The terms with P_i < κ or v_i < κ contribute ≤ κ²S. For 2κ+2κ² ≤ η_0²c_0² the remaining i give ≥ κS, and there P_i ≥ κ and v_i ≥ κ, i.e. x_i(t) ≤ x_i(0)e^{-κt} by (0).
(ii) Suppose |P(s)-P(t)| ≤ ε_0√S for all s ∈ [θt,t]. By (0) and ylog(y/y_0) ≥ -y_0/e, x(s)·v(s) = -s^{-1}Σx_i(s)log(x_i(s)/x_i(0)) ≤ bS/(es). And |v(s)-v(t)| ≤ (1+5K)ε_0√S, |v(t)| ≤ C√S (C depends on K, Λ; |P| ≤ √(ΛS)). So
 tP(t)·v(t) = ∫_0^t x(s)·v(t)ds ≤ θt√Λ C S+t√Λ(1+5K)ε_0S+(b/e)log(1/θ)S.
So P·v ≤ δS at time t with δ small for θ, then ε_0 small, t_0 large. But P·v ≥ P·v_+-|P||v_-| ≥ Σmin(P_i,(v_i)_+)²-√ΛC_ΛS/t ≥ η_0²c_0²S/2-CS/t, a contradiction. ∎

## 3. Proof of Theorem 1  (uses [C, Lemmas 3, 4], [T, Lemma 3])

Let x̂_m = x̂(t_m), t_m = mϑ ≤ T, be the adapted grid scheme of [T, Lemma 3], X̂_m = ϑΣ_{j<m}x̂_j. Its proof gives, for each ε', M, ϖ, ϑ such that e.l. for all admissible t
 ∫_0^t|x(s)-x̂_{⌊s/ϑ⌋}|ds ≤ ε'√S: (4)
it bounds ∫_0^t|x-x̃|² ≤ 2ϵ'S and |x̃(t_m)-x̂_m| ≤ C_{M,T}ϑ√S, and x̃ is Lipschitz in time with a constant C_M√S. Let ‖G‖ ≤ 5.
For p, n in the span of the x̂_m let β(n,p) = n·ζ_p/S, bilinear. By [C, Lemma 3] e.l. n·Gp/S = β(n,p)+γβ(p,n)+small, and β(p,n) = p·ζ_n/S = n·mem_p/S+small. "Small" is as small as we like after M, ϖ, ϑ are fixed.
*Positivity.* By [C, Lemma 4] (here γ ≥ 0 is used) mem of each x̂_m and of each X̂_m is ≥ 0 up to a small vector. As x̂_m ≥ 0,
 β(X̂_m,x̂_m) = x̂_m·mem_{X̂_m}/S ≥ -small, β(x̂_m,x̂_m) ≥ -small. (5)
*Summation.* Let H_m = β(X̂_m,X̂_m). Then X̂_m·GX̂_m/S = qH_m+small, and
 H_{m+1}-H_m = ϑ[β(x̂_m,X̂_m)+β(X̂_m,x̂_m)]+ϑ²β(x̂_m,x̂_m) ≥ ϑ[β(x̂_m,X̂_m)+γβ(X̂_m,x̂_m)]-small = ϑx̂_m·GX̂_m/S-small,
because (1-γ)β(X̂_m,x̂_m) ≥ -small. Sum over the finitely many steps: X̂_n·GX̂_n ≥ qϑΣ_{m<n}x̂_m·GX̂_m-small·S. By (4), with |X| ≤ T√(ΛS), both sides differ from those for x and X by ≤ Cε'S, C = C(T,Λ,K). Choose ε', then the rest. ∎

(In continuous time: d/dt X·ζ_X = x·ζ_X+X·ζ_x, K-independent, and X·ζ_x ≥ 0 since past states respond with nonnegative sign to fields that are correlated with later states. For γ = 1 there is equality, d/dt X·GX = 2x·GX.)

## 4. The averaged consequence

**Lemma 6.** Let γ ∈ [0,1), B ≥ 1, κ > 0, t_1 ≥ 1. There is T = T(t_1,B,κ,b,K) such that e.l. the following holds if T is admissible with Λ = B: there is t ∈ [t_1,T] with
 KP·GP/S ≥ (q/2)(u²-N)-κ, equivalently P·v/S ≤ ((1-γ)/2)(u²-N)+κ (t = t(G)). (6)
*Proof.* Multiply (0) by x: x·X = s r·x+Kx·GX-Σx_ilog(x_i/x_i(0)) ≤ s r·x+Kx·GX+bS/e at time s. Integrate:
 K∫_0^tx·GX ds ≥ ½|X|²-∫_0^ts r·x ds-bSt/e = S[½t²u²-t²N+∫_0^tsN ds-bt/e], (7)
by partial integration (r·X(s) = sN(s)S). With Theorem 1, divided by t²S:
 KP·GP/S ≥ q[½u²-N+t^{-2}∫_0^tsN ds]-qb/(et)-Kε/t² for all t ∈ [t_1,T].
Average with the weight dt/t over [t_1,T], total mass ℓ = log(T/t_1). By Fubini
 ∫_{t_1}^Tt^{-3}∫_0^tsN ds dt ≥ ½∫_{t_1}^TsN(s)(s^{-2}-T^{-2})ds ≥ ½∫_{t_1}^TN ds/s-√B/4, as 0 ≤ N ≤ u ≤ √B.
So the average of KP·GP/S-(q/2)(u²-N) is ≥ -(√B+qb+Kε)C/ℓ ≥ -κ for T large. The second form follows from P·v = |P|²-r·P-KP·GP and q/2 = 1-(1-γ)/2. ∎

## 5. Proof of Theorem 2  (uses [C, Lemmas 3, 4], [T, Section 2])

*F_1 is closed.* If K_j → K with p_j, s_j, ρ_j (ρ_j is bounded, as E(Kζ+ρ)_+² ≤ 1), replace p_j by E[p_j|ζ,η], take a weak L² limit; ζ'_j converges in L², so (a), (b) pass to the limit. As in [C, Lemma 0], K ≤ √2.
Suppose the claim fails for some K > K_1(γ) and B. Take t_1 = j, κ = ε = 1/j, T = T_j from Lemma 6. The event 𝓑_j = {T_j admissible, Λ = B} does not have probability ≤ Ce^{-cS}, so for some S, x(0) there is G in 𝓑_j and in all e.l. events used below. Let t ∈ [t_1,T_j] be the time of (6) and P̂ = X̂(t)/t; |P-P̂| ≤ √S/j.
As in Section 2, |v_-| ≤ C_B√S/j and c_0 ≤ u ≤ √B. Put p = P̂_i/u, ζ = (ζ_P̂)_i/u, n = (ζ_P̂)_+, ζ' = (ζ_n)_i/u, μ = (mem_P̂)_i/u, ρ = 1/u, i uniform on {1..S}. With errors → 0 in L²: P ≥ r+KGP-v_- and Gp = ζ+γμ, μ ≥ 0 give
 p ≥ K(ζ+γμ)+ρ-o(1), p ≥ 0. (8)
So p ≥ (Kζ+ρ)_+-o(1). Multiply (8) by ζ_+: E ζ_+μ = E pζ'+o(1) ([C, Lemma 3]), so s/√2 := E pζ_+ ≥ K(½+γE pζ')+ρφ_0-o(1), and E pζ' = Eζ_+μ ≥ -o(1). The law of (ζ,ζ') is W_2-close to the Gaussian law with E ζ² = 1, E ζ'² = ½, E ζζ' = s/√2.
New: P̂·GP̂ = qP̂·ζ_P̂+o(S), so (6) divided by qu² reads K E pζ ≥ ½(1-ρE p)-o(1), as N/u² = ρE p+o(1).
Along a subsequence the laws converge weakly (second moments of p, μ bounded; those of ζ, ζ' converge), and ρ, s converge. The limit satisfies (a) and (b). So K ∈ F_1(γ), a contradiction. ∎

## 6. Proof of Theorem 3  (uses [E, Theorem 1] at γ = 1)

*The symmetric case.* For γ = 1 [E, Theorem 1] holds: e.l. all Nash points of KW-I have positive value if K > 1/√2. If x = (1+KWx)_+ then x ≠ 0 and x/|x|_1 is a Nash point of value ≤ 0 (as in [E, Corollary 4]; that step does not use γ < 1). So P(𝒜_W) ≤ C_Ke^{-c_KS}, 𝒜_W the set of symmetric W with a solution.
*Coupling.* Let β = √((1-γ)/2) ≤ 1/4. G = √(q/2)W+βA, W = (G+Gᵀ)/√(2q), A = (G-Gᵀ)/(2β). W has the law of the case γ = 1 (variance 1/S off the diagonal, 2/S on it), A is antisymmetric with variances 1/S. E.l. ‖G‖, ‖W‖, ‖A‖ ≤ 5.
Suppose T from Lemma 6 is admissible (Λ = B), with κ, 1/t_1 small depending on β, c_0, B. At the time t of (6): Σmin(P_i,(v_i)_+)² ≤ P·v_+ ≤ P·v+|P||v_-| ≤ S(β²u²+κ+C/t_1). So e = min(P,v) has |e| ≤ 2βu√S. By (1) x̃ = P-e satisfies x̃ = (1+KGx̃+KGe)_+, |x̃| ≥ (1-2β)u√S ≥ ½u√S. So x̃ = (1+KWx̃+Kg)_+ with
 g = (√(q/2)-1)Wx̃+βAx̃+Ge, |√(q/2)-1| = 1-√(1-β²) ≤ β², |g| ≤ (5β²+5β+20β)|x̃| ≤ 30β|x̃|.
With D from (2), W+D ∈ 𝒜_W, D symmetric, |D|_HS ≤ 30√2β. The Cameron-Martin norm for W is (S/2)^{1/2}|D|_HS ≤ 30β√S. As in (3), such W have probability ≤ Ce^{-c_KS/8} if 30β ≤ ½√c_K, i.e. 1-γ ≤ c_K/1800 (and β ≤ 1/4 is 1-γ ≤ 1/8). So T is not admissible e.l. ∎

## 7. Scope
- Not covered here: K_c < K ≤ K_1(γ) for fixed γ ∈ (0,1), and K = K_c. A lower threshold than K_1 is proved in [growth-lower-threshold.md](growth-lower-threshold.md). For all γ ≤ 0.163 the range K ≥ K_c is covered in [growth-memory-identity.md](growth-memory-identity.md), and for γ < 3-2√2 also for K_c ≤ K < 1/(2√γ).
- A time free of the level B, as in [T], is not proved here for K ≤ K_+.
- K_1 values are floating point. γ_0(K) is explicit only through c_K, which is not explicit.
- Theorems 1, 2, 3 need x(0) independent of G. Theorems 4, 5 do not.
- Theorem 5 does not say that |x|² leaves the level Λ.
- [E, Theorem 1] at γ = 1 uses a computer-assisted inequality; only Theorem 3 depends on it.
