# Growth from typical starts at and above the limit for correlation up to 0.163, and near the limit up to 3-2√2

Quoted: [V] [growth-velocity-comparison.md](growth-velocity-comparison.md), [S] [growth-small-correlation.md](growth-small-correlation.md), [W] [wandering-directions.md](wandering-directions.md), [M] [time-mean-bounded-solutions.md](time-mean-bounded-solutions.md), [C] [unbounded-growth-correlated.md](unbounded-growth-correlated.md), [P] [growth-positive-correlation.md](growth-positive-correlation.md).
Setting and notation of [V]: x_i' = x_i(1-x_i+K(Gx)_i), Var G_ij = 1/S, Cov(G_ij,G_ji) = γ/S, Var G_ii = (1+γ)/S, K_c = √2/(1+γ), x(0) ∈ [a,b]^S independent of G, 0 < a ≤ min(1,b). "e.l." = with probability ≥ 1-Ce^{-cS}, C, c free of S. φ_0 = (2π)^{-1/2}, φ_1 = √2φ_0, g := γ/(1+γ).

For s ∈ [0,1], τ = √(1-s²) let
 B_*(s) = s²-τ√(1+τ²/2+2sτ/π), K_s(γ) = √2 max_{s∈[0,1]} s/(1+γB_*(s)_+), κ_s(γ) = K_s/K_c-1 ≥ 0 (take s = 1).

**Theorem 1.** Let either
 (i) 0 < γ ≤ 0.163 and K ≥ K_c, or
 (ii) 0.163 < γ < 3-2√2 = 0.1715… and K ∈ [K_c, 1/(2√γ)) ∪ (K_s(γ),∞).
For each B ≥ 1 there is T = T(B,γ,K,a,b) such that e.l. |x(t)|² > BS at some t ≤ T before the end of the interval of existence.

In (ii) K = K_c and a right neighbourhood of K_c are included for every γ < 3-2√2, since 4K_c²γ < 1 there. Not covered in (ii): 1/(2√γ) ≤ K ≤ K_s(γ), an interval between 1.207 and 1.236. The proof is computer-assisted at (N0), (N1), (N2) of Section 4 (`sim/growth_memory_identity.py`).

*Idea.* In [V] the drift is bounded by a small multiple of the overlap m through the kernel of the memory and its total mass D. That constant is 0.264 at γ = 1/8 and grows fast. Here the kernel is not used for this step. Testing the memory with the positive part of the field gives a covariance with a new Gaussian variable, E M_tZ_{t+} = E X_tζ'.
X_t is a multiple of Z_{t+} up to an error of size √e, and ζ' is a multiple of Z_t up to a Gaussian error of size √e. So the loss is linear in e, with a coefficient that is absorbed for γ < 0.29. The constant in front of m is √2γ/(1+γ) up to a factor 1+φ_1q̂. The mass bound is only used for the passage to the limit system and to see that a species with field below -t/K cannot grow.

## 1. The limit system

**Proposition 1.** Let K ≥ K_c, 4K²γ < 1, and suppose the conclusion of Theorem 1 fails for (γ,K,B). Then there are Z, X, M, w as in [V, Proposition 1], that is (L1), (L2), (L3) with Λ = B and D = (1-√(1-4K²γ))/(2Kγ), and in addition
 (L5) for each t > 0 there is, on an extension of the probability space, a variable ζ'_t such that (Z_t,ζ'_t) is a centred Gaussian pair, E ζ'_t² = ½E Z_t², E Z_tζ'_t = E X_t(Z_t)_+, and E M_t(Z_t)_+ = E X_tζ'_t.
*Proof.* The proof of [V, Proposition 1] uses only 4K²γ < 1 (this is the condition of [W, Section 10] and of the two inductions in [S, Proposition 1]). It gives (L1) to (L3). For (L5) add to the proof of [S, Proposition 1], for a finite set 𝒯 of times, the vectors n_t = (ζ_X̂(t))_+, t ∈ 𝒯, to the list of adapted vectors, after all grid vectors.
They are functions of the earlier answers of G, so they are adapted, as in [C, Section 3] and [P, Section 5]. The answers to the n_t are independent of X̂, so mem_X̂ changes only by a small error and M is the one of [S]. [C, Lemma 3(a)] gives n_t·mem_X̂(t) = X̂(t)·ζ_{n_t} up to a small error, and by [C, Lemma 3(b)] the coordinates of (ζ_X̂(t),ζ_{n_t}) have a law close to the centred Gaussian law with E ζ_n² = E n², E ζ_X̂ζ_n = E X̂n; and E n² is close to ½E Z(t)².
So (L5) holds at t ∈ 𝒯 up to errors that are as small as we like after T, 𝒯 are fixed. In the scaling limit of [W, Section 10] (with [M, Section 6]) take in the k-th step 𝒯_k = λ_k·{first k positive rationals}∩[0,T_k]. The variables X^k(t)², M^k(t)² are uniformly integrable [W, Section 10] and the ζ' are Gaussian with bounded variance.
So for each rational t the laws of (X^k_t,Z^k_t,M^k_t,ζ'^k_t) converge along a subsequence, jointly with the system, and all second moments converge (a square-integrable limit times a Gaussian variable with bounded variance is uniformly integrable). This is (L5) for rational t. Since X, Z, M are continuous in t in L², the same argument with rational t_j → t gives it for all t. ∎

Notation at time t > 0 as in [V, Section 1]: σ = ‖X_t‖ = ‖Z_t‖, p = X_t/σ, Y = Z_t/σ, 𝓂 = M_t/σ, ρ = t/σ > 0, κ = K/K_c-1 ≥ 0, m = E pY_-, e = 1-√2E pY_+ ∈ [0,1], q_t = ρ_t+κ/φ_1. Further s := 1-e = √2E pY_+, τ := √(1-s²).
From X ≥ F: p ≥ ρ+K(Y+γ𝓂).

## 2. The drift against the overlap, without the kernel

This section uses only (L1), (L5), M ≥ 0, and holds for every γ ∈ (0,1), K ≥ K_c.

**Lemma A.** Let B := 2E𝓂Y_+. Then B ≥ 0, B ≥ B_*(s), and B ≥ s²-√2sm-√(3/2)τ². Moreover m ≤ τ/√2.
*Proof.* By (L5), √2ζ'_t/σ = sY+τη with η ~ N(0,1) independent of Y, and B = √2E p(sY+τη). (If τ = 0 the term with η is absent.) Put p' = p-√2sY_+. Then E p'Y_+ = 0 and ‖p'‖² = 1-2s²+s² = τ². On {Y < 0} p' = p ≥ 0. Let u = ‖p1{Y<0}‖, v = ‖p'1{Y>0}‖, u²+v² = τ².
 m = E p1{Y<0}Y_- ≤ u/√2 ≤ τ/√2.
 As E Y_+(sY+τη) = s/2: B = s²+√2E p'(sY+τη).
*First bound.* On {Y>0} the term E p'1{Y>0}sY vanishes, and E p'1{Y>0}η ≥ -v/√2. On {Y<0}, as p ≥ 0, E p(sY+τη)1{Y<0} ≥ -E p(sY_-+τη_-)1{Y<0} ≥ -u(s²/2+τ²/4+sτ/π)^{1/2}, because E Y_-² = ½, E η_-²1{Y<0} = ¼, E Y_-η_- = φ_0² = 1/(2π).
By Cauchy-Schwarz in (u,v) the sum is ≥ -τ(s²/2+τ²/4+sτ/π+τ²/2)^{1/2} = -τ(½+τ²/4+sτ/π)^{1/2}. Multiply by √2.
*Second bound.* E p'sY = -s E pY_- = -sm. And E p'η ≥ -v‖η1{Y>0}‖-u‖η_-1{Y<0}‖ ≥ -τ(½+¼)^{1/2}. So B ≥ s²-√2sm-√2(√3/2)τ². ∎

**Lemma 2.** (a) q_t ≤ κ_s(γ)/φ_1 for all t > 0; in particular K ≤ K_s(γ).
(b) Let q_t ≤ q̂ for all t, a := √2g, g_0 := g(1+√(3/2)), A := (1+φ_1q̂)a, c := ½-(1+φ_1q̂)g_0. If c > 0 then for all t
 φ_1q_t ≤ A m-2c m².
*Proof.* Multiply p ≥ ρ+K(Y+γ𝓂) by √2Y_+ and take E: s ≥ φ_1ρ+(K/√2)(1+γB), and K/√2 = (1+κ)/(1+γ). (2.1)
(a) By Lemma A, B ≥ B_*(s)_+. So (1+κ)(1+γB_*(s)_+)/(1+γ)+φ_1ρ ≤ s, and as (1+γB_*(s)_+)/(1+γ) ≤ 1, κ+φ_1ρ ≤ (1+γ)s/(1+γB_*(s)_+)-1 ≤ κ_s.
(b) Let T = g(1-B) ≤ g. Then (1+γB)/(1+γ) = 1-T, and (2.1) reads φ_1ρ+κ(1-T)+e ≤ T. As κ ≤ φ_1q̂: φ_1q_t = φ_1ρ+κ ≤ (1+φ_1q̂)T-e if T ≥ 0; T ≥ 0 because T ≥ e+φ_1ρ+κ(1-T) ≥ 0.
By Lemma A and s ≤ 1: 1-B ≤ τ²+√2m+√(3/2)τ², so T ≤ g_0τ²+a m. And τ² = 2e-e² ≤ 2e. So φ_1q_t ≤ A m-cτ², and τ² ≥ 2m². ∎

**Corollary (K_+ ≤ K_s).** The threshold K_+(γ) of [C] satisfies K_+(γ) ≤ K_s(γ).
*Proof.* Let K ∈ F(γ) of [C] with p, s, ζ, η, ζ' as there: p ≥ 0, E p² ≤ 1, s = √2E pζ_+, √2ζ' = sζ+√(1-s²)η, s/√2 ≥ K(½+γ(E pζ')_+). The proof of the first bound of Lemma A uses only p ≥ 0 and ‖p'‖² = E p²-s² ≤ 1-s²; it gives 2E pζ' ≥ B_*(s). So s ≥ (K/√2)(1+γB_*(s)_+). ∎

## 3. The overlap against the drift

[V, Sections 3 to 5] hold in the limit system of Proposition 1: they use (L1), (L2), K ≥ K_c, and (L3) only through (3.2) of [V], that is
 (P) for a.e. t: x_t = X_t' = 0 a.s. on {KZ_t < -t}.
(P) holds since KγD ≤ ½: where x_t > 0 one has X_t = t+K(Z_t+γM_t) and M_t ≤ DX_t. ([V, Section 7] states this scope for all γ with KγD < 1.) So if q_t ≤ q̂ for all t and d ∈ (0,1), d > 2c_ω*(q̂), then
 m(t) ≤ 𝓜(q̂) = 𝓜(q̂;λ,d) for all t, (3.1)
with the functional 𝓜 of [V, (5.2)]. It is nondecreasing in q̂ and nonincreasing in K_c, for fixed λ, d.

## 4. Numbers and end of the proof

Let γ̄ = 0.1716 > 3-2√2. All of κ_s(γ), a, g_0, 1/K_c(γ) are nondecreasing in γ (for κ_s: ∂_γ[(1+γ)/(1+γb)] = (1-b)/(1+γb)² ≥ 0 for b ≤ 1). So use their values at γ̄, for all γ < 3-2√2. Let A(q), c(q) be A, c of Lemma 2 with q̂ = q at γ̄; A increases and c decreases in q. Put
 F(q) = [A(q)𝓜(q)-2c(q)𝓜(q)²]/φ_1.
**(N0)** 4K_s(0.163)²·0.163 ≤ 0.9956 < 1, and κ_s(γ̄)/φ_1 < 0.03229 =: q_1.
**(N1)** With q_0 = 0.005, λ = 0.7, d = 0.08 and 𝓜' as in [V, (N1)]: A(q_0)𝓜'(q_0) ≤ 0.77φ_1q_0.
**(N2)** For q_1 > q_2 > … > q_8 > q_0, namely 0.03229, 0.02771, 0.02335, 0.01925, 0.01547, 0.01207, 0.00912, 0.00666, with λ = 0.7, d_i = 0.1630, 0.1470, 0.1317, 0.1174, 0.1041, 0.0922, 0.0819, 0.0733 (decimal parameters stand for the nearest double precision numbers): c(q_i) > 0, 𝓜(q_i) < A(q_i)/(4c(q_i)), F(q_i) < q_{i+1} for i < 8, F(q_8) < q_0. The largest F(q_i)/q_i is at most 0.857.

*Proof of Theorem 1.* As √γK_s(γ) = max_s √2s√γ/(1+γB_*(s)_+) is nondecreasing in γ (∂_γ log = 1/(2γ)-b/(1+γb) ≥ 0 for γb ≤ 1), (N0) gives 4K_s²γ < 1 for all γ ≤ 0.163.
If K > K_s(γ), then K > K_+(γ) by the Corollary and [C, Theorem] applies. In all remaining cases K ≥ K_c and 4K²γ < 1. Suppose the conclusion fails and take the system of Proposition 1. Let q̂ = sup_{t>0}q_t. As ρ_t > 0 and by Lemma 2(a), 0 < q̂ < q_1.
 *If q̂ ≤ q_0:* by [V, Section 6, "Small q"] 𝓜(q̂)/q̂ ≤ 𝓜'(q_0)/q_0. Lemma 2(b), without its negative term, and (3.1) give φ_1q_t ≤ A(q_0)𝓜(q̂) ≤ 0.77φ_1q̂ for all t. The supremum over t is a contradiction.
 *If q̂ ∈ (q_{i+1},q_i], q_9 := q_0:* m(t) ≤ 𝓜(q_i). The bound of Lemma 2(b) may be taken with q̂ replaced by q_i, and m ↦ Am-2cm² increases on [0,A/(4c)]. So q_t ≤ F(q_i) for all t, and q̂ ≤ F(q_i) < q_{i+1} < q̂, a contradiction. ∎

*The program* `sim/growth_memory_identity.py`. (N0): s = cos α, 20000 cells in α, ball arithmetic. (N1), (N2): the function M of `sim/growth_velocity_comparison.py`, unchanged except that K_c is taken at γ̄; its method is described in [V, Section 6].

## 5. A conditional statement for larger γ

**Proposition 3.** Let 0 < γ ≤ 0.185, K ≥ K_c, Λ ≥ 1. There are no Z, X, M ≥ 0 on [0,∞) with (L1), (L2), (L5) and (P).
*Proof.* Sections 2, 3 and the end of the proof in Section 4 use nothing else. The inequalities (N0) (second part), (N1), (N2) hold with γ̄ = 0.185 and another list of 17 points (`sim/growth_memory_identity.py 0.185`; the largest F(q_i)/q_i is at most 0.966). ∎

So beyond 3-2√2, up to 0.185, and for K ≤ K_s(γ), what is missing are two things: (1) the passage to a limit system, and (2) the property (P): a species whose own field KZ_t is below -t does not grow.

## 6. Scope
- The range γ ≤ 0.175, K ≥ K_c is proved in [growth-discounted-memory.md](growth-discounted-memory.md), with Lemma A and Lemma 2 of this file. There the passage to a limit system is proved for all γ ∈ (0,1), and (P) is replaced by a small error.
- Not covered: 1/(2√γ) ≤ K ≤ K_s(γ) for 0.163 < γ < 3-2√2 (empty for γ close to 0.163; for K > K_2(γ) see [growth-lower-threshold.md](growth-lower-threshold.md); there the bound for the kernel mass is lost), and K_c ≤ K ≤ K_2(γ) for γ ≥ 3-2√2. Proposition 3 is a statement on limit systems only.
- Lemma A and Lemma 2 hold for every γ ∈ (0,1); Lemma 2(b) is empty if c ≤ 0, that is for γ above about 0.29.
- T is not explicit. K = K_c is included.
- Computer-assisted: (N0), (N1), (N2).
