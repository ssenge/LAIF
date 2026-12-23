# Convergence from typical starts with exponential probability, independent interactions (γ = 0), whole range 0 < K < √2

## 0. Setting and statements

[UG] = [uniqueness-general.md](uniqueness-general.md), [LS] = [law-stability-general.md](law-stability-general.md), [GC] = [global-convergence.md](global-convergence.md), [CG] = [convergence-general.md](convergence-general.md).

G is S x S with independent N(0,1/S) entries, 0 < K < √2. Fix 0 < a ≤ b, R_0, m_0 > 0. 𝒦 is the set of laws ν on [0,R_0] with ∫ρ²dν ≥ m_0; it is W_2-compact and δ_0 ∉ 𝒦. Rates r ∈ [0,R_0]^S with |r|² ≥ m_0S, so ν_S = S^{-1}Σδ_{r_i} ∈ 𝒦. r and x(0) ∈ [a,b]^S are deterministic.
For a real S x S matrix B and r̃ ∈ R^S the system (B,r̃) is x_i' = x_i(r̃_i-x_i+(Bx)_i). x* is the unique uninvadable equilibrium of (KG,r): x* = (u*)_+, u* = r+KGx*, A = supp x*, w = (u*)_-. For (B,r̃) near (KG,r), x*(B,r̃) is the uninvadable equilibrium of [CG, Theorem 2].
h(ξ,s) = ξ-s-s log(ξ/s) for s > 0, h(ξ,0) = ξ. V(x) = Σh(x_i,x*_i(B,r̃)) for the system (B,r̃), and V^0(x) = Σh(x_i,x*_i).

C, c > 0 depend on (K,a,b,R_0,m_0) only, never on S, r, x(0); further dependence is a subscript. "E.l.": with probability ≥ 1-Ce^{-cS}. If an event depends on further fixed parameters (M, T, ε, ...), C and c may depend on them. It is enough to treat S ≥ S0.

**Theorem 1.** There are ε_0, C, c > 0 depending on (K,a,b,R_0,m_0) only such that for each such r and x(0), with probability ≥ 1-Ce^{-cS} the following holds for all (B,r̃) and X(0) ∈ (0,∞)^S with
 ‖B-KG‖ ≤ ε_0, |r̃-r| ≤ ε_0√S, |X(0)-x(0)|+|log X(0)-log x(0)| ≤ ε_0√S   (1)
at once (B, r̃, X(0) may depend on G): the solution X of (B,r̃) from X(0) is global, X(t) → x*(B,r̃), and for all t ≥ 0
 V(X(t))+∫_t^∞|X-x*(B,r̃)|²ds ≤ CS/log(2+t).   (2)

So V(X(t)) ≤ εS for all t ≥ T_0(ε) := e^{C/ε}, for all ε > 0 on one event; the constants C, c in the probability do not depend on ε.

**Corollary 1 (many starts).** Let 𝒳 ⊂ [a,b]^S be a set of at most e^{cS/2} starts fixed independently of G. With probability ≥ 1-Ce^{-cS/2} the conclusion of Theorem 1 holds for all x(0) ∈ 𝒳 at once, so for all starts within the distance (1) of 𝒳. *Proof.* Union bound. ∎

**Corollary 2 (small correlation).** For K < √2 there is γ_0 = γ_0(K,a,b,R_0,m_0) > 0 such that for |γ| < γ_0 and an elliptic G with parameter γ, x(0) ∈ [a,b]^S deterministic, the solution of the model (KG,r) converges to its unique uninvadable equilibrium, with (2), with probability ≥ 1-Ce^{-cS}; here C, c may depend on γ too, only because of the word "unique". *Proof.* As [CG, Corollary 3b]: G = pΓ+qΓᵀ, p²+q² = 1, 2pq = γ, p ≥ |q|, Γ with independent N(0,1/S) entries, and e.l. ‖KG-KΓ‖ ≤ 3K(1-p+|q|) ≤ ε_0. Apply Theorem 1 to Γ. Let γ_0 be so small that K < √2/(1+γ_0). Then the equilibrium is the unique one by [UG, Theorem]. ∎

**Star at γ = 0.** For ν ∈ 𝒦, ρ ~ ν and N ~ N(0,1) independent, let F(v) = E(ρ+√v N)_+² and φ(v) = EΦ(ρ/√v). With u_* from [LS] put v_* = v_*(ν) = u_*^{-2}. Then v_* = K²F(v_*), z_* = 1, and K²φ(v_*) = β_*(ν). By [UG, Lemmas 5, 6] v_* lies in a compact subset of (0,∞) and β̄ := max_𝒦β_* < 1. Put κ = (1-β̄)/4 > 0.

## 1. Empirical laws

For vectors a_1,…,a_S let emp(a_i) = S^{-1}Σδ_{a_i}.

**Lemma 1.** Let 𝒞 be a W_2-compact set of laws on R^d. (a) For ε > 0 there are finitely many bounded Lipschitz functions h_1,…,h_N and ε' > 0 such that for μ ∈ 𝒞 and any law μ' on R^d with |∫h_jd(μ'-μ)| ≤ ε' (j ≤ N) and |∫|z|²d(μ'-μ)| ≤ ε' one has W_2(μ',μ) ≤ ε.
(b) For ε > 0 and n there are ε', C, c > 0 with: if μ ∈ 𝒞, a_1,…,a_S ∈ R^d are deterministic with W_2(emp(a_i),μ) ≤ ε', and ξ_1,…,ξ_S are independent N(0,I_n) vectors, then P(W_2(emp(a_i,ξ_i),μ⊗N(0,I_n)) > ε) ≤ Ce^{-cS}.

*Proof.* (a) Take a countable family (h_j) of bounded Lipschitz functions whose integrals determine weak convergence of tight sequences. If the claim fails there are μ_n ∈ 𝒞, μ'_n violating it with N = n, ε' = 1/n; along a subsequence μ_n → μ in W_2, the μ'_n have bounded second moments, so μ'_n → μ weakly and with second moments, and W_2(μ'_n,μ_n) → 0, a contradiction.
(b) {μ⊗N(0,I_n): μ ∈ 𝒞} is W_2-compact; use (a). For h bounded with Lipschitz constant L, S^{-1}Σh(a_i,ξ_i) is by Hoeffding's inequality e.l. within ε' of S^{-1}ΣH(a_i), H(a) = E h(a,ξ_1), and H is L-Lipschitz, so this is within Lε' of ∫H dμ. S^{-1}Σ|ξ_i|² is e.l. within ε' of n, and S^{-1}Σ|a_i|² is within C_𝒞ε' of ∫|a|²dμ (ε' ≤ 1). ∎

**Lemma 2 (law of u*; stated for all γ ∈ (-1,1), 0 < K < √2/(1+γ)).** With v_S = K²|x*|²/S and z_*, u_* from [LS], v_* = u_*^{-2}, put ĝ_i = (z_*x*_i-w_i-r_i)/√v_S. For each ε it is e.l. that |v_S-v_*| ≤ ε and W_2(emp(r_i,ĝ_i),ν_S⊗N(0,1)) ≤ ε.
For γ = 0, z_* = 1, so z_*x*-w-r = u*-r = KGx* and ĝ = √S Gx*/|x*|.

*Proof.* The first claim is in [LS, Theorem 1]. Let Y = ρ+√v_*N. By [LS, Theorem 1] (σ = √v_*/z_*), e.l. emp(r_i,z_*x*_i) is ε''-close in W_2 to law(ρ,Y_+), and ||A|/S-P(Y > 0)| ≤ ε''. By Lemma 1(a) it is enough to show e.l. closeness of S^{-1}Σh(r_i,z_*x*_i-w_i) to E h(ρ,Y) for h bounded Lipschitz and for h = y²; this gives closeness of emp(r_i,z_*x*_i-w_i) to law(ρ,Y), and then we apply (s,y) ↦ (s,(y-s)/√v_S).
*Species in A.* For 0 < a_1 ≤ 1 let χ(s) = min(s/a_1,1). Y has a density ≤ C, so #{i: 0 < z_*x*_i < a_1} = |A|-#{z_*x*_i ≥ a_1} ≤ S(Ca_1+C ε''/a_1). So for bounded Lipschitz h, as S^{-1}Σ_{i∈A}(1-χ)(z_*x*_i) ≤ Ca_1+Cε''/a_1, S^{-1}Σ_{i∈A}h(r_i,z_*x*_i) differs from S^{-1}Σ_{i≤S}(hχ)(r_i,z_*x*_i) by ≤ C_h(a_1+ε''/a_1), the latter from E hχ(ρ,Y_+) by ≤ C_hε''/a_1, and this from E[h(ρ,Y);Y > 0] by ≤ C_ha_1. Choose a_1, then ε''. In the same way S^{-1}Σ_{i∉A}H(r_i) is close to E[H(ρ);Y ≤ 0] for each Lipschitz H on [0,R_0] (for general 𝒦: H continuous and O(1+s²)). The second moments over A are those of emp(z_*x*_i).
*Species off A.* By [CG, (4)], given a solution x with support A, the numbers -w_i, i ∉ A, are independent with the law of r_i+√v_S N conditioned to be ≤ 0. Let H_v(s) = E[h(s,s+√v N) | s+√v N ≤ 0]. H_v(s) is Lipschitz in (s,v) for s ∈ [0,R_0] and v near v_*, also for h = y². The conditioned variables have uniformly Gaussian tails, so by the inequalities of Hoeffding and Bernstein S^{-1}Σ_{i∉A}(h(r_i,-w_i)-H_{v_S}(r_i)) is ≤ ε'' in modulus except with conditional probability ≤ Ce^{-c''S}. This event depends on (x,v) only, and in [CG, (4)] v is independent of G_AA, so the factor |det M_A| is integrated separately. The sum of H_{v_S}(r_i) is close to S·E[H_{v_*}(ρ);Y ≤ 0] = S·E[h(ρ,Y);Y ≤ 0].
*Transfer.* The expected number of solutions within the localization radius ϱ of the star is ≤ C_ηe^{ηS} with η = c''/2 for ϱ = ϱ(η) small [LS, Lemma 2], and outside it is ≤ Ce^{-cS} [LS, Lemma 1]. So by [CG, (4)] the exceptional conditional event occurs for some solution with probability ≤ Ce^{-cS}. (For general 𝒦 the same proof works, with uniform integrability of r_i² from compactness.) ∎

## 2. The matrix seen from the equilibrium, and adapted vectors

For x ∈ [0,∞)^S with support A, |A| ≥ 2, and w ≥ 0 vanishing exactly on A, P_{x,w} is the law of G given KGx = x-r-w. Put e = x/|x|, P = I-eeᵀ. The rows of G are Gaussian with covariance I/S, so Ge and GP are independent, and under P_{x,w}
 G = (Ge)eᵀ+G'P, Ge = (x-r-w)/(K|x|) fixed, G' with independent N(0,1/S) entries.   (3)
𝒩(ε') denotes the set of the pairs (x,w) that satisfy (N1) of [CG, Section 1] with a radius ϱ, and |v_S-v_*| ≤ ε', W_2(emp(r_i,ĝ_i),ν_S⊗N(0,1)) ≤ ε', with v_S = K²|x|²/S, ĝ = √S Ge.

**Lemma 3 (transfer).** Let ε' > 0 and let 𝖡 be a Borel set of triples with P_{x,w}((G,x,w) ∈ 𝖡) ≤ C_1e^{-c_1S} for all (x,w) ∈ 𝒩(ε'). If ϱ ≤ ϱ(c_1), then P((G,x*,w) ∈ 𝖡) ≤ C'e^{-c'S}, with C', c' depending on C_1, c_1, ε' and (K,R_0,m_0).
*Proof.* [CG, Lemma 1(b)] applied to 𝖡∩{(x,w) ∈ 𝒩(ε')} (for pairs outside 𝒩(ε') this set is empty; (N2), (N3) of [CG] are not needed, as the hypothesis holds on all of 𝒩(ε')), together with Lemma 2 and [CG, Lemma 1(a)], by which e.l. (x*,w) ∈ 𝒩(ε'). ∎

**Lemma 4 (adapted vectors).** Fix n, R, ε. There are ε', C, c > 0 depending on (n,R,ε,K,R_0,m_0) such that for (x,w) ∈ 𝒩(ε') the following holds under P_{x,w}. Let p^1,…,p^n ∈ R^S be random vectors, |p^j| ≤ R√S, |x| ≤ R√S, p^j a Borel function of (Gp^1,…,Gp^{j-1}) (and of the fixed data x, w, r, x(0)). Then with probability ≥ 1-Ce^{-cS}
 W_2(emp(r_i,(Gx)_i,(Gp^1)_i,…,(Gp^n)_i),ν_S⊗N(0,Γ)) ≤ ε, Γ = S^{-1}·(Gram matrix of x,p^1,…,p^n).
*Proof.* Let S ≥ n+2. Define orthonormal vectors q^1,…,q^n in e^⊥ step by step: q^j is the normalized component of p^j orthogonal to e,q^1,…,q^{j-1}; if this component is 0, q^j is the normalized component of the first coordinate vector not in the span of e,q^1,…,q^{j-1}. So p^j ∈ span(e,q^1,…,q^j). Put ξ^j = √S Gq^j = √S G'q^j.
*Claim: ξ^1,…,ξ^n are independent N(0,I_S) vectors.* p^1 and q^1 are fixed. Suppose that p^1,q^1,…,p^j,q^j are functions of ξ^1,…,ξ^{j-1}, and that given these ξ's the matrix G'P_j, P_j the projector on the complement of span(e,q^1,…,q^{j-1}), has the law of G''P_j, G'' a fresh matrix with independent N(0,1/S) entries (true for j = 1). Since q^j is in the range of P_j and is fixed by the conditioning, ξ^j = √S G'P_jq^j is N(0,I_S) given the past and independent of G'P_{j+1} = G'P_j(I-q^jq^{jᵀ}), which has the law of G''P_{j+1}. Gp^j is a linear combination of Ge,ξ^1,…,ξ^j with coefficients depending on p^j,q^1,…,q^j; so p^{j+1}, q^{j+1} are functions of ξ^1,…,ξ^j. This is the induction step.
By Lemma 1(b), with a_i = (r_i,ĝ_i), 𝒞 = {ν⊗N(0,1): ν ∈ 𝒦}, emp(r_i,ĝ_i,ξ^1_i,…,ξ^n_i) is e.l. ε''-close to ν_S⊗N(0,I_{n+1}). Finally
 (Gx)_i = (|x|/√S)ĝ_i, (Gp^j)_i = S^{-1/2}[(e·p^j)ĝ_i+Σ_{l≤j}(q^l·p^j)ξ^l_i].
This is the image under one linear map, the same for all i, with coefficients ≤ R, so with Lipschitz constant ≤ C(n,R). It maps ν_S⊗N(0,I_{n+1}) to ν_S⊗N(0,Γ), because the coefficients of x and p^j are their coordinates in the orthonormal system e,q^1,…,q^n, divided by √S. ∎

(The coefficients are random. No limit of Γ is needed, Γ may be degenerate, and no regularity of p^j as a function of the past is used.)

## 3. The capped system

For M ≥ 1 let x^M solve x_i' = x_i(r_i-x_i+K min((Gx)_i,M)), x^M(0) = x(0). Then 0 < x^M_i ≤ R_M := b+1+R_0+KM. In η = log x the drift is Lipschitz on {η ≤ log R_M}, so x^M is global. Let Γ(t) = S^{-1}·(Gram matrix of x*,x^M(t)).

**Lemma 5.** For fixed M, T, ε it is e.l. that for all t ≤ T
 W_2(emp(r_i,(Gx*)_i,(Gx^M(t))_i),ν_S⊗N(0,Γ(t))) ≤ ε.   (4)
*Proof.* Let ϑ > 0, T/ϑ an integer, t_m = mϑ, and let x̂ solve the capped system with the input Gx̂ frozen at the last grid time: x̂_i' = x̂_i(r_i-x̂_i+K min((Gx̂(t_m))_i,M)) on [t_m,t_{m+1}], x̂(0) = x(0). Again 0 < x̂_i ≤ R_M, and x̂(t_{m+1}) is a function of x̂(t_m) and Gx̂(t_m). So p^{m+1} = x̂(t_m), 0 ≤ m ≤ T/ϑ, are adapted as in Lemma 4.
Let ‖G‖ ≤ 3. As |min(s,M)| ≤ |s|, |x̂'|,|(x^M)'| ≤ C_M√S. For Δ = log x^M-log x̂, |x^M-x̂| ≤ R_M|Δ|, so |Δ|' ≤ (1+3K)R_M|Δ|+3KC_Mϑ√S and sup_{t≤T}|x^M-x̂| ≤ C_{M,T}ϑ√S. So for t ∈ [t_m,t_{m+1}], |x^M(t)-x̂(t_m)| ≤ C_{M,T}ϑ√S.
If p is replaced by p' the left law in (4) moves by ≤ 3|p-p'|/√S in W_2, and N(0,Γ) by ≤ |p-p'|/√S: with a standard Gaussian n in R^S, (x*·n,p·n)/√S has covariance Γ. Fix ϑ with 4C_{M,T}ϑ ≤ ε/2.
Let 𝖡 be the set of (G,x,w) for which ‖G‖ ≤ 3 and the bound of Lemma 4 with ε/2 for x and the vectors p^{m+1} fails. By Lemmas 3 and 4 it is e.l. that (G,x*,w) ∉ 𝖡; and ‖G‖ ≤ 3 is e.l. ∎

**Lemma 6 (Gaussian inequality).** For real U, U' let J(U',U) = (U'_+)²+(U_+)²-2U'U_+. (a) (X-U_+)(U'-X) ≤ -½(X-U_+)²+½J(U',U) for X ≥ 0. (b) Let (g,g') be centred Gaussian, independent of ρ ~ ν ∈ 𝒦, with variances v > 0, v' ≥ 0. Then E J(ρ+g',ρ+g) ≤ φ(v)E(g-g')².
*Proof.* (a) ½(X-U_+)²+½J-(X-U_+)(U'-U_+) = ½(X²+U'_+²-2XU') ≥ ½(X-U'_+)² ≥ 0, and (X-U_+)(U'-X) = (X-U_+)(U'-U_+)-(X-U_+)².
(b) Let q = E gg', U = ρ+g, U' = ρ+g', F_ρ(v) = E[U_+² | ρ]. Given ρ, integration by parts gives E U'U_+ = ρE U_++qΦ(ρ/√v) and F_ρ(v) = E U U_+ = ρE U_++vΦ(ρ/√v). So E J = F(v')-F(v)+2φ(v)(v-q). F_ρ'(v) = Φ(ρ/√v) is nonincreasing in v because ρ ≥ 0. So F is concave with F' = φ, F(v')-F(v) ≤ φ(v)(v'-v), and E J ≤ φ(v)(v+v'-2q). ∎

Let y = x^M-x* and E_M = S^{-1/2}|(Gx^M-M)_+|, the positive part taken in each coordinate.

**Lemma 7 (decay).** For fixed M, T and ε ∈ (0,1] it is e.l. that for t ≤ T
 S^{-1}(V^0(x^M))' ≤ -κ|y|²/S+C E_M+ε, and S^{-1}(V^0(x^M))' ≤ -(κ/2)|y|²/S+C, with C not depending on M, T, ε.   (5)
*Proof.* Let U_i = u*_i = r_i+K(Gx*)_i, so x*_i = (U_i)_+, and U'_i = r_i+K(Gx^M)_i. Then
 (V^0)' = Σy_i(U'_i-x^M_i)-KΣy_i((Gx^M)_i-M)_+ ≤ -½|y|²+½ΣJ(U'_i,U_i)+KΣx*_i((Gx^M)_i-M)_+,
by Lemma 6(a) and -y_i ≤ x*_i. |J(p)-J(p')| ≤ C(1+|p|+|p'|)|p-p'|, and for fixed M second moments are bounded by C_M, so S^{-1}ΣJ moves by ≤ C_MW_2 when the empirical law moves by W_2. So by Lemma 5 e.l. S^{-1}ΣJ(U'_i,U_i) is for all t ≤ T within ε of its expectation under ν_S⊗N(0,Γ(t)), which by Lemma 6(b) is ≤ φ(v_S)K²|y|²/S, v_S = K²|x*|²/S. E.l. v_S is as close to v_* as we like (Lemma 2), and φ = φ_ν(v) is Lipschitz in v near v_*, uniformly on 𝒦; so K²φ(v_S) ≤ (1+β̄)/2, and ½(1-K²φ(v_S)) ≥ κ. With |x*| ≤ C√S the first bound follows. For the second, E_M ≤ 3|x^M|/√S ≤ 3|y|/√S+C. ∎

**Lemma 8 (bounds free of M).** Let T ≥ 1. There is Y_T ≥ 1, depending on (K,a,b,R_0,m_0,T) but not on M, such that for each fixed M ≥ 1 e.l. for all t ≤ T
 |x^M(t)|² ≤ Y_TS, E_M(t)² ≤ τ_M := Y_Te^{-M²/(2Y_T)}.
*Proof.* E.l. V^0(x(0)) ≤ C_1S, as V^0_i ≤ b+x*_i(x*_i+|log a|+|log b|). By the second bound in (5) ∫_0^T|y|² ≤ C(1+T)S, so ∫_0^TY ≤ C(1+T) for Y(t) = |x^M(t)|²/S. Next 2s²(k-s) ≤ (8/27)k³ for s,k ≥ 0, so
 Y' = 2S^{-1}Σx_i²(r_i-x_i+K min((Gx)_i,M)) ≤ 2R_0Y+K³S^{-1}Σ(min((Gx)_i,M)_+)³ ≤ 2R_0Y+K³Y^{3/2}+1 e.l. for all t ≤ T,
by (4), since s ↦ (min(s,M)_+)³ is bounded and Lipschitz for fixed M and E ζ_+³ ≤ Y^{3/2} for ζ ~ N(0,Y). So Z = Y+1 satisfies (log Z)' ≤ C+K³Z^{1/2}, and ∫_0^TZ^{1/2} ≤ (T∫_0^TZ)^{1/2} ≤ C(1+T). So Z ≤ (b²+1)e^{C(1+T)} =: Y_T.
For ζ ~ N(0,σ²), E(ζ-M)_+² ≤ ½σ²e^{-M²/(2σ²)} (shift the integral), increasing in σ. With (4), ε small depending on M, T, the second bound follows. ∎

**Lemma 9 (a time free of S and M).** For δ ∈ (0,1] there is T_1 = T_1(δ,K,a,b,R_0,m_0) ≥ 1, and M_0 = M_0(δ), such that for each fixed M ≥ M_0 e.l. V^0(x^M(T_1)) ≤ δS. Also e.l. V^0(x^M(t)) ≤ CS on [0,T_1] and ∫_0^{T_1}|x^M|² ≤ C_{T_1}S.
*Proof.* Constants are taken in the order T, M_0(T,δ), M, ε. Let T ≥ 1 and take M_0(T,δ), and then ε (depending on M), with T(C√τ_M+ε) ≤ δ/2 for M ≥ M_0, and Tτ_M ≤ 1. By (5) and Lemma 8 V^0(t) ≤ V^0(s)+δS/2 for s ≤ t ≤ T, and ∫_0^T|y|² ≤ C_2S with C_2 = (C_1+1)/κ, free of T and M.
For i ∈ A, (log x_i)' = -y_i+K(Gy)_i-K((Gx^M)_i-M)_+, because r_i-x*_i+K(Gx*)_i = 0. So L_i(t) = log x_i(t)-log x_i(0) has Σ_{i∈A}L_i(t)² ≤ Ct(C_2+1)S.
*Upper bound of V^0.* Off A, V^0_i = |y_i|. For i ∈ A and x_i ≥ x*_i/2, V^0_i ≤ (x_i-x*_i)²/x_i ≤ |y_i|. For i ∈ A and x_i < x*_i/2, x*_i ≤ 2|y_i| and V^0_i ≤ x*_ilog(x*_i/x_i) ≤ 2|y_i|(x*_i+|log x_i(0)|+|L_i(t)|). By Cauchy-Schwarz
 V^0(x^M(t)) ≤ C√S|y(t)|(1+t)^{1/2}, t ≤ T.   (6)
*Choice of a time.* If T = 2^{j_0+1}, one of the intervals [2^j,2^{j+1}], 0 ≤ j ≤ j_0, has ∫|y|² ≤ C_2S/(j_0+1), and contains a t with |y(t)|² ≤ C_2S2^{-j}/(j_0+1). By (6) V^0(x^M(t)) ≤ C'(j_0+1)^{-1/2}S, C' free of T, M. Choose j_0 with C'(j_0+1)^{-1/2} ≤ δ/2 and T_1 = 2^{j_0+1}. ∎

## 4. Comparison

**Lemma 10.** Let δ, T = T_1(δ) as in Lemma 9 and ε > 0. There are M ≥ M_0(δ) and ε_0 > 0, depending on (K,a,b,R_0,m_0,δ,ε), such that e.l. for all (B,r̃), X(0) with (1) the solution X exists on [0,T], and for t ≤ T: |V^0(X(t))-V^0(x^M(t))| ≤ εS, |log X(t)|² ≤ C_TS, Σ_iX_i(t) ≤ C_TS.
*Proof.* E.l. ‖G‖ ≤ 3, and ‖KG_JJ‖ ≤ 1/8 for all |J| ≤ ηS, η = η(K) > 0 (for fixed J: E‖G_JJ‖ ≤ 2√(|J|/S)(1+o(1)) and Gaussian concentration; then a union bound). Let ε_0 ≤ 1/8, so ‖B_JJ‖ ≤ 1/4 and ‖B‖ ≤ C. Put x̃ = x^M, e = X-x̃, ℓ = log(X/x̃), β_i = h(X_i,x̃_i) = x̃_i(e^{ℓ_i}-1-ℓ_i) ≥ 0. Then
 ℓ' = -e+Be+q, q = K(Gx̃-M)_++(B-KG)x̃+r̃-r, β_i' = e_iℓ_i'+(x̃_i'/x̃_i)β_i, x̃_i'/x̃_i ≤ R_0+KM.   (7)
By Lemmas 8 and 9 ∫_0^T|q|² ≤ 3K²Tτ_MS+C_Tε_0²S. Also β_i ≤ e_iℓ_i, so Σβ_i(0) ≤ ε_0²S.
Constants C, C_3 below do not depend on M, T. Fix t ≤ T for which X exists on [0,t], let J = {i: sup_{s≤t}ℓ_i(s) ≥ 1}, J^c its complement, and suppose |J| ≤ ηS. For s ≤ t, with 𝔟 = Σβ_i and |e_J·B_JJe_J| ≤ ¼|e_J|²,
 (Σ_Jβ_i)' ≤ -½|e_J|²+C|e_{J^c}|²+C|q|²+(R_0+KM)Σ_Jβ_i, (Σ_{J^c}β_i)' ≤ ⅛|e_J|²+C|e_{J^c}|²+C|q|²+(R_0+KM)Σ_{J^c}β_i.
For ℓ ≤ 1, (e^ℓ-1)² ≤ 5(e^ℓ-1-ℓ): the difference has the derivative (e^ℓ-1)(5-2e^ℓ), so its minimum on (-∞,1] is the smaller of its values 0 at 0 and 0.63… at 1. So |e_{J^c}|² ≤ 5R_M𝔟, 𝔟' ≤ -(3/8)|e_J|²+C_3M𝔟+C_3|q|², and
 sup_{s≤t}𝔟+∫_0^t|e|² ≤ 𝒫 := C(1+T)M e^{C_3MT}(ε_0²S+∫_0^T|q|²).   (8)
𝒫/S ≤ C_T M e^{C_3MT}τ_M+C_{M,T}ε_0². The first term tends to 0 as M → ∞, since τ_M = Y_Te^{-M²/(2Y_T)} and Y_T, C_3 do not depend on M. So 𝒫/S is as small as we like if first M is chosen large and then ε_0 small.
*Closing.* While ℓ_i > 0, ℓ_i' ≤ |(Be)_i|+|q_i|. So Σ_isup_{s≤t}(ℓ_i^+)² ≤ 2ε_0²S+CT(𝒫+∫_0^T|q|²), and #{i: sup_{s≤t}ℓ_i ≥ ½} ≤ 4 times this, which is ≤ ηS/2 for M large and ε_0 small. By continuity of ℓ the condition |J| ≤ ηS, true at t = 0, persists as long as X exists. By (8) 𝔟 bounds X (S fixed), so X exists on [0,T] and (8) holds with t = T.
*Consequences.* β_i = ∫_{x̃_i}^{X_i}(s-x̃_i)s^{-1}ds ≥ e_i²/(2max(X_i,x̃_i)). So s = Σ|e_i| satisfies s² ≤ 2𝔟(s+Σx̃_i), s ≤ 2𝔟+(2𝔟Σx̃_i)^{1/2}, with Σx̃_i ≤ Y_T^{1/2}S. |ℓ(t)|² ≤ 2ε_0²S+CT(∫|e|²+∫|q|²). And V^0(X)-V^0(x̃) = Σe_i-Σ_Ax*_iℓ_i. All are ≤ (small)·S. Last, ∫_0^T|X|² ≤ C_TS, and log X_i(t)-log X_i(0) = ∫_0^t(r̃-X+BX)_i. ∎

## 5. Proof of Theorem 1

Let r_*, ε_*, C_6 ≥ 1 be the constants of [CG, Theorem 2] at γ = 0 for 𝒦 (C_6 for its three bounds). They depend on (K,R_0,m_0). E.l. for all (B,r̃) with ‖B-KG‖ ≤ ε_*, |r̃-r| ≤ ε_*√S the equilibrium x̃* = x*(B,r̃) exists, |x̃*-x*| ≤ C(‖B-KG‖+|r̃-r|/√S)√S, and every solution with V ≤ r_*S at some time s is global after s, converges to x̃*, and ∫_s^∞|X-x̃*|² ≤ C_6V(X(s)), V(X(t)) ≤ C_6V(X(s)) for t ≥ s.

*Choice.* Let r_1 = r_*/C_6, δ = r_1/4, T_1 = T_1(δ), and M, ε_0 ≤ ε_* from Lemma 10 with ε = r_1/4. Then e.l. V^0(X(T_1)) ≤ r_1S/2, for all data (1).
*Change of the reference point.* h(ξ,s')-h(ξ,s) = (s-s')(1+log ξ)+s'log s'-s log s and |s'log s'-s log s| ≤ C|s'-s|^{1/2}(1+s+s'). So with ξ = X_i(t), t ≤ T_1, by Cauchy-Schwarz and Lemma 10
 |V(X(t))-V^0(X(t))| ≤ |x̃*-x*|(√S+|log X(t)|)+C(√S|x̃*-x*|)^{1/2}·C√S ≤ C_{T_1}(ε_0+ε_0^{1/2})S ≤ r_1S/2,
after decreasing ε_0. So V(X(T_1)) ≤ r_1S, the solution is global and converges to x̃*, and V(X(s)) ≤ r_*S for all s ≥ T_1. Hence with f(s) = V(X(s))/S, y = X-x̃*, I(s) = S^{-1}∫_s^∞|y|²
 I(s) ≤ C_6f(s), f(t) ≤ C_6f(s) for t ≥ s ≥ T_1.   (9)
T_1, M, ε_0 are now fixed, functions of (K,a,b,R_0,m_0).

*Rate.* On supp x̃*, (log X_i)' = -((I-B)y)_i. So the derivation of (6), started at T_1, with |log X(T_1)|² ≤ CS, |x̃*|² ≤ CS and I(T_1) ≤ C, gives
 f(s)² ≤ C(1+s)|y(s)|²/S for s ≥ T_1.   (10)
So -I'(s) = |y(s)|²/S ≥ c f(s)²/(1+s) ≥ c I(s)²/(1+s), and I(s) ≤ C/log((1+s)/(1+T_1)) for s > T_1. For t with √t ≥ (2+T_1)², (9) and (10) give
 c f(t)²∫_{√t}^t(1+s)^{-1}ds ≤ ∫_{√t}^tC f(s)²(1+s)^{-1}ds ≤ C I(√t) ≤ C/log t,
and the integral on the left is ≥ c log t; so f(t) ≤ C/log t. For smaller t, V(X(t)) ≤ CS: on [0,T_1] by Lemmas 9, 10 and the change of the reference point, and for t ≥ T_1 by (9); and ∫_t^∞|y|² ≤ CS. This is (2). Finally V ≥ 0 and (2) give X(t) → x̃* (also stated in [CG, Theorem 2]).
Finitely many e.l. events were used, with the fixed parameters T_1, M, ε, ϑ. All of them depend on G, r, x(0) only, not on (B,r̃,X(0)), and their constants depend on (K,a,b,R_0,m_0) only. ∎

## 6. Scope

- γ = 0 for the reference matrix, Gaussian entries, rates in [0,R_0] with |r|² ≥ m_0S, starts near a point of [a,b]^S that does not depend on G. ε_0, C, c are not explicit; they degenerate as K → √2, a → 0, b → ∞, R_0 → ∞, m_0 → 0.
- (2) controls V, so S^{-1}Σ|X_i(t)-x*_i| ≤ C(log(2+t))^{-1/2}, and the time integral of |X-x*|². The bound |X(t)-x*| ≤ ε√S for each single large t is not claimed with exponential probability.
- The rate 1/log(2+t) is an upper bound. Its optimality is not claimed.
- Quoted: [CG, Lemma 1 and Theorem 2, with formula (4)], [LS, Theorem 1 and Lemmas 1, 2], [UG, Theorem and Lemmas 5, 6]; the inequalities of Hoeffding and Bernstein; Gaussian concentration.
