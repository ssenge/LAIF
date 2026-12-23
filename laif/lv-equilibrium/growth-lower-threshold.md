# Growth from typical starts for positive correlation: a lower threshold

Quoted: [C] [unbounded-growth-correlated.md](unbounded-growth-correlated.md), [T] [growth-in-bounded-time.md](growth-in-bounded-time.md), [P] [growth-positive-correlation.md](growth-positive-correlation.md), [S] [growth-small-correlation.md](growth-small-correlation.md).
Setting and "e.l.", "admissible" as in [P]: x_i' = x_i(1-x_i+K(Gx)_i), q = 1+γ, K_c = √2/q, x(0) ∈ [a,b]^S independent of G, X(t) = ∫_0^t x, φ_0 = (2π)^{-1/2}. K_1(γ) = max F_1(γ) is the threshold of [P, Theorem 2], K_c ≤ K_1 ≤ K_+ < √2.

## 0. Results

**The share α*.** For α ∈ [0,1/2] let g(α) = E Y²1{Y > z}, P(Y > z) = α, Y ~ N(0,1). g increases from 0 to 1/2. For K ≥ K_c, r ≥ 0 let α*(K,r) ∈ (0,1/2] be the solution of
 √α r + Kq√g(α) = 1. (0.1)
It exists and is unique (the left side is strictly increasing, 0 at α = 0, ≥ Kq/√2 ≥ 1 at α = 1/2). It is continuous, positive, and nonincreasing in K and in r.

**Feasible K.** Let ℓ(r) = α_0-βr, β ≥ 0. K ∈ [K_c,√2] is *ℓ-feasible* if there are ρ ∈ [0,17], s ∈ [0,1], and on one probability space N(0,1) variables ζ, η, independent, ζ' = (sζ+√(1-s²)η)/√2, and p ≥ 0, μ ≥ 0, p_k (k ≥ 2) in L² with
 (a) E p² ≤ 1, E pζ_+ = s/√2, p ≥ K(ζ+γμ)+ρ, E μζ_+ = E pζ', E μ² ≤ C(γ);
 (b) 0 ≤ p_k ≤ p, E(p-p_k)² ≤ 2/k, μ ≥ Kα*(K,kρ)p_k;
 (c) 2K E pζ ≥ 1-ρE p+K²(1-γ)ℓ(ρ).
C(γ) is the constant of [T, proof of Proposition 2], taken for ‖G‖ ≤ 5.

**Theorem 1.** Let γ ∈ (0,1), K_c < K ≤ √2, ℓ affine with ℓ ≤ α*(K,·) on [0,∞), and K not ℓ-feasible. For each B there is T = T(B,γ,K,a,b) such that e.l. |x(t)|² > BS at some t ≤ T before the end of the interval of existence.

**Theorem 2.** For every γ ∈ (0,1) with K_1(γ) > K_c there is K_2(γ) < K_1(γ) such that the conclusion of Theorem 1 holds for all K > K_2(γ).

(If K_1(γ) = K_c, [P] already gives the whole range K > K_c.) There is no smallness condition on γ. In the proof the memory kernel is only bounded from below, so no bound on its mass is needed.
K_2(γ) = K_c is not claimed. The numbers in Section 6 are floating point.

*Idea.* The energy inequality x·V' = 0 says that at each time the present x has to be close to a multiple of the positive part of its own field, if K is near K_c. So a definite share α* of all species is growing now. A species that is growing now remembers all earlier fields with weight ≥ K. So the memory of X(t) is at least Kα* times the X of a short time before.
This is used twice: in the inequality for X·GX, where [P, Theorem 1] dropped the term (1-γ)∫x·mem_X, and in the pointwise inequality for X(t).

## 1. Conventions

Let K_c < K ≤ √2 (above K_+ use [C]). Suppose Theorem 1 fails for K, B. Λ = B. Then for each T, ε' the event "T admissible" is not exponentially unlikely, so for suitable S, x(0) there is a G in it and in all the (finitely many) e.l. events used below. ‖G‖ ≤ 5.
x̂_m, X̂, ϑ, cap M_0 are the adapted grid scheme as in [P, Section 3], [S, Proposition 1]: ∫_0^T|x-x̂|ds ≤ ε'√S [quoted, P (4)], and |x̂_m|² ≤ C_1S at each time, C_1 = C_1(Λ,b) free of M_0 [quoted, C Section 1]. Of [S, Proposition 1] only these objects are used, not its part (e), so its condition γ ≤ 1/20 is not needed. For adapted n, p: Gp = ζ_p+γ mem_p, n·Gp = n·ζ_p+γp·ζ_n, n·mem_p = p·ζ_n (up to small errors) [quoted, C Lemma 3]. "Small" means as small as we like, after T is fixed, by choice of M_0, then ϑ, then S.
Write a² = |x|²/S ≤ Λ, σ = |X|/√S, ν = ΣX_i/S, n = ν' = Σx_i/S, u = σ/t, N = ν/t, H = X̂·ζ_X̂/S, b(s) = x̂·mem_X̂/S = X̂·ζ_x̂/S. σ is nondecreasing and σσ' = x·X/S, so 0 ≤ σ' ≤ a.
*Size* [quoted, P Section 2]: 1/17 < 1/(2(1+5√2))·(1+small) ≤ u ≤ √Λ for t ≥ t_0; so ρ_t := 1/u ≤ 17.
For ε ∈ (0,1/2] and s with σ_s(1-ε) ≥ σ_{t_0} let v(s) = v_ε(s) be the last time with σ_v = (1-ε)σ_s, J(s) = [v(s),s], r(s) = |J(s)|/(εσ_s) ≤ ρ_s/ε. As X(s) ≥ X(v) ≥ 0,
 |X(s)-X(v)|² ≤ |X(s)|²-|X(v)|² ≤ 2ε|X(s)|². (1.1)
For L ≥ 1 let α_{ε,L}(s) be the share of species i with X_i(s)-X_i(v(s)) ≥ L.

## 2. A share α* of the species is growing

**Lemma 1.** For ε, κ > 0, L ≥ 1 there is t_1, free of T, such that (T fixed, then e.l., on admissible T) α_{ε,L}(s) ≥ α*(K,r(s))-κ for all s ∈ [t_1,T].
*Proof.* Let J = [v,s], α = α_{ε,L}(s). If α ≥ 1/2 there is nothing to show. Summing the equation over i: n' = S^{-1}[x·1+Kx·Gx]-a², and 0 ≤ n ≤ √Λ, so
 ∫_Ja² ≤ ∫_J S^{-1}Σ_i x_i(1+K(Gx)_i) + √Λ.
Replace x by x̂ and use x̂·Gx̂ = q x̂·ζ_x̂ (Lemma 3 of [C] with n = p). So up to a small error the integrand is S^{-1}Σx̂_i(1+Kqζ_i), ζ = ζ_x̂ at that time. The empirical law of ζ is W_2-close to N(0,a²).
*Species with increment ≥ L* (share α): by Cauchy-Schwarz and since E Y_+²1_A ≤ g(P(A)), their part is ≤ a[√α+Kq a√g(α)]+small.
*The others:* ∫_Jx̂_i ≤ L+small. Split at ζ_i ≤ h: their part of the integral over J is ≤ L(1+Kqh)+Kq|J|√C_1 τ(h)+small, τ(h) = sup_{a²≤C_1}(E(aY)²1{aY > h})^{1/2} → 0 as h → ∞.
With ∫_Ja ≤ (|J|∫_Ja²)^{1/2} and ∫_Ja ≥ σ_s-σ_v = εσ_s, division by ∫_Ja² gives ∫_Ja/∫_Ja² ≤ |J|/∫_Ja ≤ r(s), and 1/∫_Ja² ≤ |J|/(εσ_s)². So
 1 ≤ √α r(s)+Kq√g(α)+|J|[L(1+Kqh)+√Λ+Kq|J|√C_1τ(h)+small]/(εσ_s)².
As |J| ≤ s and σ_s ≥ s/17·(1-small), the last term is ≤ C(L(1+Kqh)+√Λ)/(ε²s)+C_Λτ(h)/ε²+small. Take h large, then t_1 large. As r(s) ≤ 17/ε+1 stays in a compact set, monotonicity and continuity in (0.1) give the claim. ∎

## 3. Lower bound for the memory

**Lemma 2.** For ε, κ > 0 there is L such that (T fixed, e.l.) for all s ∈ [t_1,T], t_1 as in Lemma 1, coordinatewise up to a vector of small norm,
 mem_X̂(s) ≥ K(α_{ε,L}(s)-κ)_+X̂(v(s)). (3.1)
*Proof.* [C, Lemma 4 and proof]: mem_{x̂_k} = Σ_{l<k}b_{kl}x̂_l+small, b_{kl} = E ∂f(t_k)/∂ζ_l ≥ 0, where f is the one-species path f' = f(φ_m-f) on [t_m,t_{m+1}), φ_m = 1+Kc(Ġ_m), Ġ_m = ζ_m+γΣ_{l<m}b_{ml}f(t_l), and the law of (f(t_m))_m is close to the empirical law of (x̂_m)_m. So mem_X̂(t_m) = Σ_lβ_{ml}x̂_l+small, β_{ml} = E Σ_{k<m}ϑ∂f(t_k)/∂ζ_l ≥ 0. We bound β from below. (γ ≥ 0, c' ≥ 0, b ≥ 0, so all terms below are ≥ 0 and may be dropped.)
Fix l and let δ = ϑ^{-1}∂/∂ζ_l. Then δφ_k ≥ 0 for all k, and δφ_l = ϑ^{-1}Kc'(Ġ_l). So δF(s) := ∫_0^sδφ ≥ Kc'(Ġ_l) for s ≥ t_{l+1}. From (δ log f)' = δφ-fδ log f one gets, as in [S, (2)],
 ∫_0^tδf = ∫_0^tπ_t(s)δF(s)ds ≥ Kc'(Ġ_l)∫_{t_{l+1}}^tf(s)e^{-∫_s^tf}ds = Kc'(Ġ_l)(1-e^{-(X^f(t)-X^f(t_{l+1}))}), X^f = ∫f. (3.2)
*Riemann sums.* For s in the cell [t_k,t_{k+1}]: δ log f(t_{k+1}) ≥ e^{-∫_s^{t_{k+1}}f}δ log f(s) and f(t_{k+1}) ≥ f(s)e^{-∫(f+|φ|)}. f ≤ C_{M_0}, |φ_k| ≤ 1+K|Ġ_k|+K. E Ġ_k² ≤ C (it is the limit law of Gx̂_k, a vector of norm ≤ C√S by the bound for x̂ in Section 1). So P(max_k|Ġ_k| > ϑ^{-3/4}) ≤ (T/ϑ+1)Cϑ^{3/2} ≤ C_Tϑ^{1/2}. Off this event δf(t_{k+1}) ≥ (1-o(1))δf(s), o(1) → 0 as ϑ → 0, so
 Σ_{k<m}ϑδf(t_k) ≥ (1-o(1))∫_0^{t_{m-1}}δf.
Finally c'(Ġ_l) = 1 unless Ġ_l ≥ M_0-1, which has probability ≤ C/M_0² with C free of M_0. With β_{ml} = ϑE[Σ_{k<m}ϑδf(t_k)], for t_{l+1} ≤ v:
 β_{ml}/ϑ ≥ K(1-o(1))E[1-e^{-(X^f(t_{m-1})-X^f(v))}]-o(1) ≥ K(1-e^{-L/2})P(X^f(t_{m-1})-X^f(v) ≥ L/2)-o(1).
The probability is ≥ α_{ε,L}(t_m)-o(1), because the laws are close and X-X̂ is small in norm. Sum over l with t_{l+1} ≤ v. ∎
No upper bound for the b_{kl} was used.

## 4. The energy inequality with memory

Put c = K²(1-γ), h(t) = H(t)/σ_t².

**Lemma 3.** For κ > 0 there are t_1, C_1, free of T, such that e.l. on admissible T for all t ∈ [t_1,T]
 KH(t) ≥ ½(1+cα_0)σ_t²-tν(t)+∫_0^tν ds-cβ∫_0^tσ ds-κt²-C_1(1+t). (4.1)
*Proof.* As in [P, Section 3]: on the grid H_{m+1}-H_m = ϑS^{-1}[x̂·ζ_X̂+X̂·ζ_x̂]+ϑ²S^{-1}x̂·ζ_x̂, the last term ≥ -small, and S^{-1}x̂·GX̂ = S^{-1}[x̂·ζ_X̂+γX̂·ζ_x̂]. With b = X̂·ζ_x̂/S:
 H(t) ≥ ∫_0^tS^{-1}x·GX ds+(1-γ)∫_0^tb ds-small. (4.2)
([P, Theorem 1] is (4.2) with b ≥ 0 dropped.) By [P, (7)], K∫_0^tS^{-1}x·GX ≥ ½σ_t²-tν(t)+∫_0^tν-Ct.
*The memory term.* b ≥ -small everywhere. For s ≥ t_1, x̂ ≥ 0, (3.1), Lemma 1 and (1.1) give, with ε to be chosen,
 b(s) ≥ K(α_{ε,L}(s)-κ_1)_+·x(s)·X(v(s))/S-small, x(s)·X(v(s))/S ≥ σσ'-a√(2ε)σ,
 so b(s) ≥ K[(ℓ(r(s))-2κ_1)σσ'-√(2εΛ)σ]-small (α ≤ 1, σσ' ≥ 0, ℓ ≤ α*).
*The integral of r.* rσ = |J|/ε. If v(s) < y ≤ s then σ_y ≤ σ_s ≤ σ_y/(1-ε). By Fubini
 ∫_{t_1}^tr(s)σσ'ds = ε^{-1}∫dy∫_{s ≤ t}1{v(s) < y ≤ s}σ'(s)ds ≤ ε^{-1}∫_0^tσ_y((1-ε)^{-1}-1)dy = (1-ε)^{-1}∫_0^tσ. (4.3)
So K(1-γ)∫b ≥ c[½α_0σ_t²-β(1-ε)^{-1}∫_0^tσ]-c|α_0|σ_{t_1}²-c[κ_1σ_t²+√(2εΛ)∫_0^tσ]-small. As σ_s ≤ √Λs, the errors are ≤ κt²+C_1 for ε, κ_1 small, then L, then t_1. ∎

**Lemma 4.** For κ > 0, t_2 ≥ t_1 there is T such that e.l., if T is admissible, there is t ∈ [t_2,T] with
 2K h(t) ≥ 1-ρ_tN(t)/u(t)+cℓ(ρ_t)-κ. (4.4)
*Proof.* Divide (4.1) by t² (ν = sN, σ = su): Khu² ≥ ½(1+cα_0)u²-N+t^{-2}∫_0^tsN-cβt^{-2}∫_0^tsu-κ'-C_1(1+t)/t². Average with dt/t over [t_2,T], ℓ_T = log(T/t_2) → ∞. By Fubini
 ∫_{t_2}^Tt^{-3}∫_0^tsN ds dt ≥ ½∫_{t_2}^TN ds/s-C_Λ [quoted, P proof of Lemma 6], ∫_{t_2}^Tt^{-3}∫_0^tsu ds dt = ½∫_0^Tsu(max(s,t_2)^{-2}-T^{-2})ds ≤ ½∫_{t_2}^Tu ds/s+C_Λ.
So the average of Khu²-½(1+cα_0)u²+½N+½cβu is ≥ -κ'-C/ℓ_T, and at some t the function is ≥ -2κ'. Divide by u²/2 ≥ 1/600: 2Kh ≥ 1+cα_0-N/u²-cβ/u-1200·2κ', and 1/u = ρ_t. ∎

## 5. Proofs of the Theorems

**Theorem 1**. Suppose it fails for K, B. Take κ = 1/j and let t_2 be the maximum of j, of the t_1 of Lemma 3 for κ = 1/j, and of the t_1 of Lemmas 1 and 2 for ε = 1/k, 2 ≤ k ≤ j, κ = 1/j; all are free of T. Take T = T_j from Lemma 4, and G in all events used, t the time of (4.4). Let i be uniform on {1..S}, p = X̂_i(t)/σ, ζ = (ζ_X̂)_i/σ, ζ' = (ζ_{(ζ_X̂)_+})_i/σ², μ = (mem_X̂)_i/σ, p_k = X̂_i(v_{1/k}(t))/σ, σ = σ_t, ρ = ρ_t.
[P, Section 5] gives, with errors → 0 in L², p ≥ K(ζ+γμ)+ρ-o(1), μ ≥ -o(1), E ζ_+μ = E pζ'+o(1), and that the law of (ζ,ζ') is W_2-close to the Gaussian law with E ζ² = 1, E ζ'² = ½, E ζζ' = E pζ_+; E μ² ≤ C(γ) [T]. (1.1) gives E(p-p_k)² ≤ 2/k+o(1). Lemmas 1 and 2 with r(t) ≤ kρ_t give μ ≥ K(α*(K,kρ)-2/j)_+p_k-o(1). (4.4) is 2K E pζ ≥ 1-ρE p+cℓ(ρ)-o(1), since h = E pζ and N/u² = ρE p up to o(1).
Along a subsequence the joint laws of (p,ζ,ζ',μ,(p_k)_k) converge weakly and ρ converges. p, μ are bounded in L² and ζ, ζ' converge in W_2, so E pζ, E pζ_+, E pζ', E μζ_+, E p converge. The other relations are closed, by Fatou's lemma for E p² and E(p-p_k)², and by continuity of α*. Enlarge the space to have η if s = 1. So K is ℓ-feasible. ∎

**Theorem 2**. Let K_1 = K_1(γ) > K_c. Put ℓ(r) = η_0(34-r) with η_0 = α*(√2,34)/34 > 0. As α* is nonincreasing in both variables, ℓ ≤ α*(√2,r) ≤ α*(K,r) for all r ≥ 0 and K ∈ [K_c,√2], and ℓ(ρ) ≥ 17η_0 for ρ ≤ 17. Let F_2 be the set of ℓ-feasible K.
*(i) F_2 is closed*, by the compactness argument above. *(ii) F_2 ⊂ F_1:* (a) gives p ≥ (Kζ+ρ)_+, and after multiplication by ζ_+ s/√2 ≥ K(½+γE pζ')+ρφ_0, E pζ' = E μζ_+ ≥ 0; (c) implies (b) of [P]. (iii) *K_1 ∉ F_2* is shown below. Then F_2 ⊂ [K_c,K_1], closed, without K_1, so K_2 := max(K_c, max F_2) < K_1. For K_2 < K ≤ K_1 use Theorem 1, for K > K_1 [P, Theorem 2] (and [C] for K > K_+). 
*Proof of (iii).* Suppose K = K_1 ∈ F_2, with (ρ,s,p,ζ,ζ',μ,p_k). We construct an element of F_1 above K_1.
1. *μ > 0 a.s. on {p > 0}.* α*(K,kρ) > 0 for each k, p_k → p in L², so a.s. along a subsequence. In particular μ > 0 a.s. on {ζ > 0} (there p ≥ Kζ > 0), and ψ := E pζ' = E μζ_+ > 0.
2. *s < 1.* If s = 1, then E pζ_+ = 1/√2 and E p² ≤ 1 force p = √2ζ_+, ζ' = ζ/√2, ψ = ½, and 1/√2 ≥ K(½+γ/2)+ρφ_0 gives K ≤ K_c, a contradiction. Also s > 0, as s/√2 ≥ K/2.
3. *A direction.* There is a bounded measurable g with E gζ_+ = 0, E gζ' < 0, and E gp < 0 or E p² < 1, supported in {μ > 1/j} for some j, with g ≥ -jp·1 and g = 0 where p > j on {ζ ≤ 0}.
 Let U_j = {ζ > 1/j, μ > 1/j}; U_j increases to {ζ > 0} a.s. If for some j there is a bounded g supported in U_j with E gζ = 0, E gp < 0, E gζ' < 0, take it (g is bounded there and p ≥ K/j, so g ≥ -j'p). Otherwise the linear image {(E gζ,E gp,E gζ')} misses {0}×(-∞,0)², so for each j there are (b_j,c_j) ≥ 0, b_j+c_j = 1, and a_j with b_jp+c_jζ' = a_jζ a.s. on U_j. (a_j) is bounded (look at U_{j_0}), so in the limit bp+c'ζ' = aζ a.s. on {ζ > 0}, (b,c') ≥ 0, b+c' = 1. b = 0 would give ζ' = aζ on {ζ > 0}, impossible for s < 1. So p = a'ζ-c''ζ' on {ζ > 0}, c'' ≥ 0. As ζ' is unbounded above given ζ (s < 1) and p ≥ 0, c'' = 0. So p = a'ζ on {ζ > 0}, and a'/2 = E pζ_+ = s/√2 gives a' = √2s, E p²1{ζ > 0} = s² < 1.
 Let g_0 be bounded, supported in some U_j, with E g_0ζ = 0, E g_0ζ' = -1 (it exists as s < 1: ζ' is not a multiple of ζ on U_j). Then E g_0p = a'E g_0ζ = 0. If p = 0 a.s. on {ζ ≤ 0}, then E p² = s² < 1 and g = g_0 will do. If not, let U' = {ζ ≤ 0, p ≤ j, μ > 1/j}, with j so large that E p²1_{U'} > 0 (step 1), and g = -p1_{U'}+λg_0. E gζ_+ = 0, E gp = -E p²1_{U'} < 0, and E gζ' < 0 for λ large.
4. *Perturbation.* For small κ > 0 let K' = K+θκ, θ > 0 fixed later, and p' = max(p+κg, (K'ζ+ρ)_+).
 On {ζ ≤ 0}: (K'ζ+ρ)_+ ≤ (Kζ+ρ)_+, and where g ≠ 0, p+κg ≥ (Kζ+ρ)_+ since p ≥ Kζ+ρ+Kγ/j and p+κg ≥ 0. So p' = p+κg there.
 On {ζ > 0}: p ≥ Kζ+ρ+Kγμ, and g ≠ 0 only where μ > 1/j. So 0 ≤ p'-(p+κg) ≤ (θκζ+κ|g|-Kγμ)_+ ≤ κ(θζ+|g|)1{Kγμ < κ(θζ+|g|)}, whose L² norm is o(κ), because μ > 0 a.s. there.
 So p' = p+κg+o(κ) in L². Let s' = √2E p'ζ_+ = s+o(κ) and ζ'' = (s'ζ+√(1-s'²)η)/√2 = ζ'+o(κ) in L² (s < 1). Then
 E p'² = E p²+2κE gp+O(κ²)+o(κ) ≤ 1 for small κ in both cases of step 3;
 s'/√2-K'(½+γE p'ζ'')-ρφ_0 ≥ [s/√2-K(½+γψ)-ρφ_0]-θκ(½+γψ)+Kγκ|E gζ'|-o(κ) > 0 if θ is small, and E p'ζ'' > 0 for small κ by step 1;
 E p'ζ-(1-ρE p')/(2K') → E pζ-(1-ρE p)/(2K) ≥ K(1-γ)17η_0/2 > 0.
 And K' < √2 as K_1 ≤ K_+ < √2. So K' ∈ F_1 with K' > K_1 = max F_1, a contradiction. ∎

## 6. Numbers (floating point only, not certified)

For given K take ℓ(r) = α*(K,0)-βr, β the smallest slope with ℓ ≤ α*(K,·) on a grid of r ∈ [0,17], and use condition (c) with [P, (a)] only; the gain in the pointwise inequality is not used. The largest feasible K, with ρ ∈ {0, 0.05, 0.15, 0.4}, was at ρ = 0 in each case (`sim/growth_lower_threshold.py`).
| γ | 0.25 | 0.3 | 0.4 | 0.5 | 0.6 | 0.8 | 0.9 | 0.95 |
|---|---|---|---|---|---|---|---|---|
| K_c | 1.131 | 1.088 | 1.010 | 0.943 | 0.884 | 0.786 | 0.744 | 0.725 |
| K_1, same code | 1.175 | 1.150 | 1.102 | 1.058 | 1.017 | 0.935 | 0.879 | 0.834 |
| new | 1.169 | 1.135 | 1.078 | 1.032 | 0.992 | 0.915 | 0.862 | 0.820 |

Last two rows rounded up. In these computations about 12 to 26 percent of the interval (K_c,K_1) is gained. The step of the scan is 0.02 with four bisections, so the error is about 0.002, with more from the grids in s and ρ, on which feasible points can be missed.

## 7. Scope
- Not covered: K = K_c and K_c < K ≤ K_2(γ) for γ > 0.163. For γ ≤ 0.163 the full range K ≥ K_c is proved in [growth-memory-identity.md](growth-memory-identity.md), and for γ < 3-2√2 also for K_c ≤ K < 1/(2√γ).
- K_2 < K_1 comes from a compactness argument in Theorem 2; no explicit gain is proved, the table is numerical.
- T is not explicit.
- Quoted: [C, Lemmas 2 to 4], [T, Lemma 3 and proof of Proposition 2], [P, (4), (7), Sections 2, 3, 5, Theorem 2], [S, (2)] (elementary).
