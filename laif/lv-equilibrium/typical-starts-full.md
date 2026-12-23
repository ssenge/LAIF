# Convergence from typical starts: the whole range for -1 < γ ≤ 0, and an explicit range for γ > 0

[N] = [typical-starts-negative.md](typical-starts-negative.md), [P] = [typical-starts-exponential.md](typical-starts-exponential.md), [CG] = [convergence-general.md](convergence-general.md), [LS] = [law-stability-general.md](law-stability-general.md), [UG] = [uniqueness-general.md](uniqueness-general.md), [GC] = [global-convergence.md](global-convergence.md).

## 0. Statement

Setting and notation of [N, Section 0], now with γ ∈ (-1,1): G elliptic, Var G_ij = 1/S, Cov(G_ij,G_ji) = γ/S, Var G_ii = (1+γ)/S; q := 1+γ; rates r ∈ [0,R_0]^S with |r|² ≥ m_0S; 𝒦 the set of laws ν on [0,R_0] with ∫ρ²dν ≥ m_0; x(0) ∈ [a,b]^S deterministic, 0 < a ≤ b; V, V^0, x*, x*(B,r̃), "e.l." as there. From [LS], for 0 < K < √2/q and ν ∈ 𝒦: u_* > 0, v_* = u_*^{-2}, α_* = EΦ(ρu_*), β_* = K²α_*, z_* with z_*²-z_*+γβ_* = 0, a_* = z_*-β_*/z_*. All are continuous on the compact set 𝒦, and by [UG, Lemma 6]

 max_𝒦 q²β_* < 1, z_* > 0, min_𝒦 a_* > 0.   (0)

Note z_* ≥ 1 for γ ≤ 0, and z_* ≤ 1 for γ ≥ 0. Put
 Λ(ν) = α_*(ν)+δ(z_*(ν)), δ(z) = (1-z)/(2(1+z)) for 0 < z ≤ 1, δ(z) = 0 for z ≥ 1,
and assume
 (1+γ)²K²Λ(ν) < 1 for all ν ∈ 𝒦.   (H⁺)

**Theorem 1.** Let γ ∈ (-1,1), 0 < K < √2/(1+γ) and (H⁺). There are ε_0, C, c > 0 depending on (γ,K,a,b,R_0,m_0) only such that for each such r and x(0), with probability ≥ 1-Ce^{-cS} the following holds for all (B,r̃) and X(0) ∈ (0,∞)^S with
 ‖B-KG‖ ≤ ε_0, |r̃-r| ≤ ε_0√S, |X(0)-x(0)|+|log X(0)-log x(0)| ≤ ε_0√S   (1)
at once: the solution X of (B,r̃) from X(0) is global, X(t) → x*(B,r̃), and for all t ≥ 0
 V(X(t))+∫_t^∞|X-x*(B,r̃)|²ds ≤ CS/log(2+t).   (2)
In particular the solution of the model (KG,r) from x(0) converges to the unique uninvadable equilibrium.

**Corollary 1 (γ ≤ 0: whole range).** For γ ∈ (-1,0] and every 0 < K < √2/(1+γ) the conclusion of Theorem 1 holds.
*Proof.* z_* ≥ 1, so δ = 0 and (H⁺) reads q²β_* < 1. This is (0). ∎

**Corollary 2.** With probability ≥ 1-Ce^{-cS/2} the conclusion holds at once for all x(0) in a set of at most e^{cS/2} starts in [a,b]^S fixed independently of G.

For γ > 0 and r = 1 (𝒦 = {δ_1}) (H⁺) holds exactly for K < K_new. Indeed β_* = K²α_* increases in K [GC, Lemma 0]. For γ > 0, z_* decreases in β_* and δ decreases in z, so K²δ(z_*) increases in K too. So (1+γ)²K²Λ is strictly increasing, and K_new is the point where it is 1. Floating point values, rounded down:

| γ | 0.05 | 0.1 | 0.2 | 0.3 | 0.4 | 0.5 | 0.6 | 0.7 | 0.8 | 0.9 |
|---|---|---|---|---|---|---|---|---|---|---|
| K_loc | 0.771 | 0.754 | 0.723 | 0.697 | 0.674 | 0.655 | 0.640 | 0.628 | 0.622 | 0.626 |
| K_new | 1.314 | 1.227 | 1.081 | 0.963 | 0.867 | 0.786 | 0.717 | 0.659 | 0.608 | 0.565 |
| √2/(1+γ) | 1.346 | 1.285 | 1.178 | 1.087 | 1.010 | 0.942 | 0.883 | 0.831 | 0.785 | 0.744 |

(K_loc: 2(1+γ)K²α_* = 1.) For γ close to 1, K_new < K_loc. For γ > 0 convergence of every positive start is proved in [GC] under a further condition (E), and up to some value above 1/√(2(1+γ)) in any case.

**The idea.** Let y = x-x* along a trajectory whose inputs depend on G only through earlier products Gx(s). Then Gy = ζ+m, where ζ has the empirical law of a centred Gaussian variable of variance |y|²/S and m is the memory term. The memory term is not small. But, up to o(S),
 y·m = γ y·ζ, so y·Gy = (1+γ) y·ζ.   (3)
So the memory acts, in the energy balance at one time, exactly like the factor 1+γ in front of the Gaussian term. The one-species Gaussian inequality of [P, Lemma 6] then applies with K replaced by (1+γ)K, which gives q²K²α_* < 1 instead of qK²α_* < 1. For γ ≤ 0 this is the whole range.

## 1. The matrix along adapted vectors

Let (x,w) be a good pair, (x,w) ∈ 𝒩(ε') of [P, Section 2]: |x|²/S is in a compact subset of (0,∞), |v_S-v_*| ≤ ε', W_2(emp(r_i,ĝ_i),ν_S⊗N(0,1)) ≤ ε', and a := x·r/|x|² is ε'-close to a_*. Here v_S = K²|x|²/S, ĝ = (z_*x-w-r)/√v_S. (The last closeness is an addition to 𝒩(ε'). It is (N1) of [CG], with radius ϱ ≤ ε'.) P_{x,w} is the law of G given KGx = x-r-w. Put e = x/|x|, P = I-eeᵀ, g* = Ge = (x-r-w)/(K|x|), which is fixed under P_{x,w}. By [CG, (2)], under P_{x,w}
 G = g*eᵀ+e d̂ᵀ+H, d̂ = γPg*+√((1-γ²)/S) Pζ°, H = PG°P,   (4)
G° elliptic with parameter γ, ζ° ~ N(0,I), independent. Put
 m_0 = e·g*/q, θ^0 = g*-γm_0e, so e·θ^0 = m_0.

**Lemma 1.** For ε > 0 one has |θ^0-S^{-1/2}ĝ| ≤ ε if ε' ≤ ε'(ε).
*Proof.* x-r-w = √v_S ĝ-(z_*-1)x and √v_S = K|x|/√S, so g* = S^{-1/2}ĝ-((z_*-1)/K)e. As x·w = 0, e·g* = (1-a)/K, which is close to (1-a_*)/K. By z_*-1 = -γβ_*/z_*, 1-a_* = 1-z_*+β_*/z_* = qβ_*/z_*. So γm_0 is close to γβ_*/(Kz_*) = -(z_*-1)/K. ∎

**Adapted vectors.** Fix n and R. As in [P, Lemma 4] let p^1,…,p^n be random vectors, |p^j| ≤ R√S, p^j a Borel function of (Gp^1,…,Gp^{j-1}) and of the fixed data x, w, r, x(0). Let q^0 = e and let q^1,…,q^n ∈ e^⊥ be the orthonormal vectors constructed there: q^j is a function of the data and of Gq^1,…,Gq^{j-1}, and p^j ∈ span(q^0,…,q^j).

**Lemma 2.** Let S ≥ n+3. On an extension of the probability space there are θ^1,…,θ^n such that √Sθ^1,…,√Sθ^n are independent N(0,I_S) vectors, and for each ε > 0, with P_{x,w}-probability ≥ 1-Ce^{-cS} (C, c depending on n, ε, γ, K, R_0, m_0), for all 1 ≤ j ≤ n
 |Gq^j-θ^j-γΣ_{l=0}^{j-1}(θ^l·q^j)q^l| ≤ ε,   (5)
 |θ^j·q^l| ≤ ε for 0 ≤ l ≤ j.   (6)
*Proof.* Let 𝓕_j = σ(Gq^1,…,Gq^j) (the data are fixed); so q^{j+1} is 𝓕_j-measurable. By (4) Gq^l = (d̂·q^l)e+Hq^l with Hq^l ∈ e^⊥, and d̂·q^l = γg*·q^l+√((1-γ²)/S)ζ°·q^l. So 𝓕_j is generated by Hq^l and ζ°·q^l, l ≤ j. Let Π_j be the projector onto the complement of span(e,q^1,…,q^j).
*Claim.* Given 𝓕_j: (i) Π_jHΠ_j has the law of Π_jH''Π_j, H'' a fresh elliptic matrix; (ii) for l ≤ j, Π_jHᵀq^l = γΠ_jHq^l+√((1-γ²)/S)Π_jν^l, with ν^l ~ N(0,I); (iii) Π_jζ° has the law of Π_jζ'', ζ'' ~ N(0,I); and the objects in (i), the ν^l in (ii) for l ≤ j, and (iii) are independent.
For j = 0 this is clear. Step from j to j+1 (in this proof the letter q without index is the vector q^{j+1}, not 1+γ): q := q^{j+1} is fixed given 𝓕_j and is in the range of Π_j. The law of an elliptic matrix is invariant under orthogonal conjugation. So, in an orthonormal basis of the range of Π_j that starts with q, the entries of Π_jHΠ_j are elliptic: the pairs of transposed entries are independent of each other, and Π_{j+1}Hᵀq = γΠ_{j+1}Hq+√((1-γ²)/S)Π_{j+1}ν^{j+1}, with ν^{j+1} independent of Π_jHq and of Π_{j+1}HΠ_{j+1}. The new information Gq is a function of Π_jHq, of q^l·Hq = (Π_jHᵀq^l)·q (l ≤ j), so of the numbers ν^l·q, and of ζ°·q. These are independent of Π_{j+1}HΠ_{j+1}, ν^{j+1}, Π_{j+1}ν^l (l ≤ j), Π_{j+1}ζ°, whose joint law does not change. This proves the claim.
*The vectors θ.* Let j ≥ 0, q = q^{j+1}. Given 𝓕_j, Π_jHq is centred Gaussian with covariance (Π_j+γqqᵀ)/S. With a fresh χ^{j+1} ~ N(0,I) put
 θ^{j+1} = Π_jHq-(1-q_γ)(q·Hq)q+S^{-1/2}(I-Π_j)χ^{j+1}, q_γ = (1+γ)^{-1/2}.
Given 𝓕_j and χ^1,…,χ^j, √Sθ^{j+1} is N(0,I). θ^1,…,θ^j are functions of these, so the √Sθ^j are independent N(0,I) vectors, and θ^{j+1} is independent of q^0,…,q^{j+1}. This gives (6), as θ^{j+1}·q^l ~ N(0,1/S) given 𝓕_j.
*(5).* The range of I-Π_j has dimension ≤ n+1, and q^{j+1}·Hq^{j+1} has variance (1+γ)/S; so e.l. |θ^{j+1}-Π_jHq^{j+1}| ≤ ε. For 1 ≤ l ≤ j by (ii) q^l·Hq^{j+1} = γHq^l·q^{j+1}+√((1-γ²)/S)ν^l·q^{j+1}, and the last term is e.l. ≤ ε. And e·Gq^{j+1} = d̂·q^{j+1} = γg*·q^{j+1}+√((1-γ²)/S)ζ°·q^{j+1}, where g*·q^{j+1} = θ^0·q^{j+1}, and the last term is e.l. ≤ ε by (iii). So up to C_nε
 Gq^{j+1} = θ^{j+1}+γ(θ^0·q^{j+1})e+γΣ_{1≤l≤j}(Hq^l·q^{j+1})q^l.
By induction Hq^l = PGq^l = θ^l+(a combination of e and q^i, i < l)+(error ≤ C_nε), so Hq^l·q^{j+1} is within C_nε of θ^l·q^{j+1}. Start with a smaller ε. ∎

**Proposition 3 (memory in the energy balance).** Fix n, R, ε. If ε' ≤ ε'(n,R,ε), then with P_{x,w}-probability ≥ 1-Ce^{-cS} the following holds for every j ≤ n and y = p^j-x: there is a vector ζ_y with
 |y·Gy-(1+γ)y·ζ_y| ≤ εS,   (7)
 W_2(emp(r_i,ĝ_i,(ζ_y)_i),ν_S⊗N(0,Σ)) ≤ ε, Σ_11 = 1, Σ_12 = e·y/√S, Σ_22 = |y|²/S.   (8)
*Proof.* y = Σ_{l=0}^jc_lq^l with Σc_l² = |y|² ≤ C_RS. Put ζ_y = Σ_lc_lθ^l. The θ^l, l ≤ n, have norm ≤ C e.l. By (5), Ge = θ^0+γm_0e and m_0 = θ^0·e, up to an error of norm C_nε√S
 Gy = ζ_y+γ[c_0(θ^0·e)e+Σ_{i≥1}c_iΣ_{l<i}(θ^l·q^i)q^l].
So, up to C_nεS, y·Gy = y·ζ_y+γ[c_0²θ^0·e+Σ_{l<i}c_ic_lθ^l·q^i]. On the other hand y·ζ_y = Σ_{i,l}c_ic_lθ^l·q^i, and by (6) the terms with l ≥ i, l ≥ 1 contribute ≤ C_nεS; so y·ζ_y = c_0²θ^0·e+Σ_{l<i}c_ic_lθ^l·q^i up to C_nεS. This is (7), after a change of ε.
(8): By [P, Lemma 1(b)] with a_i = (r_i,ĝ_i), emp(r_i,ĝ_i,√Sθ^1_i,…,√Sθ^n_i) is e.l. close to ν_S⊗N(0,I_{n+1}). By Lemma 1, ζ_y = S^{-1/2}(c_0ĝ+Σ_{l≥1}c_l√Sθ^l) up to a vector of norm ≤ Cε√S. Its coefficients c_l/√S are bounded, and Σc_l²/S = |y|²/S. So the linear map argument at the end of [P, Lemma 4] gives (8). ∎

The coefficients c_l, and hence Σ, are random; no limit of Σ is needed.

## 2. The one-species inequality

J(U',U) = (U'_+)²+(U_+)²-2U'U_+ as in [P, Lemma 6]. For z > 0 and real Y let s_z(Y) = Y/z for Y > 0, and s_z(Y) = Y for Y ≤ 0. If Y_i = z_*x_i-w_i with a good pair, then x_i-w_i = s_{z_*}(Y_i), and Y_i = r_i+√v_S ĝ_i.

**Lemma 4.** Let ν ∈ 𝒦, ρ ~ ν, (g,h) centred Gaussian, independent of ρ, Var g = v > 0, and φ(v) = EΦ(ρ/√v). Let z > 0, Y = ρ+g. Then
 E J(s_z(Y)+h,s_z(Y)) ≤ (φ(v)+δ(z))E h².
*Proof.* By [P, Lemma 6(b)] E J(Y+h,Y) ≤ φ(v)E h². So we compare J(s_z(Y)+h,s_z(Y)) with J(Y+h,Y). For Y ≤ 0 they are equal. Let Y > 0. For s > 0, J(s+h,s) = h²-(s+h)_-². So
 J(Y/z+h,Y/z)-J(Y+h,Y) = (Y+h)_-²-(Y/z+h)_-² =: 𝔡.
If z ≥ 1, then Y/z ≤ Y and 𝔡 ≤ 0. Let z < 1. 𝔡 = 0 if h ≥ -Y. If h < -Y put t = Y/|h| ∈ (0,1); 𝔡 = h²[(1-t)²-(1-t/z)_+²]. For t ≤ z the bracket is t(1/z-1)(2-t(1+1/z)), with maximum (1-z)/(1+z) at t = z/(1+z). For t ≥ z it is ≤ (1-z)² ≤ (1-z)/(1+z), as (1-z)(1+z) ≤ 1. So 𝔡 ≤ 2δ(z)h²1{h<0}, and E h²1{h<0} = ½E h². ∎

## 3. The energy inequality

x^M is the solution of the capped system, x_i' = x_i(r_i-x_i+K min((Gx)_i,M)), x^M(0) = x(0); y = x^M-x*, E_M = S^{-1/2}|(Gx^M-M)_+|, and κ := ⅛min_𝒦(1-q²K²Λ) > 0.

**Theorem A⁺.** Assume 0 < K < √2/(1+γ) and (H⁺). For fixed M, T and ε ∈ (0,1] it is e.l. that for all t ≤ T
 S^{-1}(V^0(x^M))' ≤ -2κ|y|²/S+C E_M+ε, and S^{-1}(V^0(x^M))' ≤ -κ|y|²/S+C, C free of M, T, ε.   (9)
*Proof.* As r_i+K(Gx*)_i-x*_i = -w_i,
 (V^0)' = Σy_i(r_i-x^M_i+K min((Gx^M)_i,M)) = 𝖥(x^M)-KΣy_i((Gx^M)_i-M)_+, 𝖥(p) := (p-x*)·(-(p-x*)-w+KG(p-x*)).   (10)
Since -y_i ≤ x*_i and |x*| ≤ C√S e.l., the last sum contributes ≤ CE_MS. It remains to bound 𝖥.
*Under P_{x,w}.* Let x̂ be the grid scheme of [P, Lemma 5] with step ϑ (input Gx̂ frozen at the last grid time). The vectors p^{m+1} = x̂(t_m), 0 ≤ m ≤ T/ϑ, are adapted, with |p| ≤ R_M√S. Let (x,w) ∈ 𝒩(ε') with ε' small depending on (M,T,ϑ,ε). Let 𝖥 be formed with (x,w) for (x*,w), let p be one of these vectors, y = p-x and h = qKζ_y with ζ_y from Proposition 3. By (7), up to an error ≤ CεS,
 𝖥(p) = Σy_i(-y_i-w_i+h_i) = Σ(p_i-x_i)(U'_i-p_i), U_i = x_i-w_i, U'_i = U_i+h_i.
As x = U_+ and p ≥ 0, [P, Lemma 6(a)] gives 𝖥(p) ≤ -½|y|²+½ΣJ(U'_i,U_i)+CεS. This is a pointwise inequality for each p_i ≥ 0. So only the law of (r_i,ĝ_i,(ζ_y)_i) is needed, not that of p_i. Here U_i = s_{z_*}(r_i+√v_S ĝ_i). J(U',U) is a function of (r_i,ĝ_i,h_i) that is locally Lipschitz with a constant growing linearly, and second moments are ≤ C_M; so by (8) S^{-1}ΣJ(U'_i,U_i) is within C_Mε'' of its value for ν_S⊗(Gaussian law), where E h² = q²K²|y|²/S. By Lemma 4
 S^{-1}𝖥(p) ≤ -½(1-q²K²(φ(v_S)+δ(z_*)))|y|²/S+ε.
K²φ(v_*) = β_*, and φ is Lipschitz near v_*, uniformly on 𝒦. So for ε' small S^{-1}𝖥(p) ≤ -3κ|y|²/S+ε, with P_{x,w}-probability ≥ 1-C_1e^{-c_1S}.
*Transfer.* The event 𝖡 that ‖G‖ ≤ 3 and this inequality fails for some grid vector is a Borel set of triples (G,x,w); the auxiliary variables of Lemma 2 do not occur in it. By [P, Lemma 3], whose proof holds for all γ, e.l. (G,x*,w) ∉ 𝖡; and ‖G‖ ≤ 3 is e.l.
*All times.* On ‖G‖ ≤ 3, |x^M(t)-x̂(t_m)| ≤ C_{M,T}ϑ√S for t ∈ [t_m,t_{m+1}] by the proof of [P, Lemma 5], and |𝖥(p)-𝖥(p')| ≤ C_M√S|p-p'|, ||p-x*|²-|p'-x*|²| ≤ C_M√S|p-p'|. Choose ϑ small depending on M, T, ε. This gives the first bound. For the second, E_M ≤ 3|x^M|/√S ≤ 3|y|/√S+C, so CE_M ≤ κ|y|²/S+C'. ∎

*Proof of Theorem 1.* It is the proof in [N] with Theorem A⁺ in place of [N, Theorem A]. In detail:
- [N, Lemma 1] uses only the second bound in (9), which is (E) of [N] and was proved above for every fixed M ≥ 1, and |x*|² ≤ CS, e.l. [LS, Theorem 1]. So it gives the a priori bounds [N, (5)] with D free of M.
- So the tail bound [N, Theorem 2], stated there for all γ ∈ (-1,1) under (E), holds: for T, λ ≥ 1 and each M ≥ 1, e.l. sup_{t≤T}E_M² ≤ C(T,λ)e^{-λM}, C(T,λ) free of M.
- [N, Section 6] uses the first bound in (9), this tail bound, ‖G‖ ≤ 3 and ‖KG_JJ‖ ≤ 1/8 for |J| ≤ ηS (both e.l. for all γ, by G = pΓ+p'Γᵀ, |p|+|p'| ≤ √2), and [CG, Theorem 2] for all γ ∈ (-1,1), K < √2/(1+γ). ∎

## 4. Scope

- γ ≤ 0: every K < √2/(1+γ), the whole range in which the unique uninvadable equilibrium is established. γ > 0: only (H⁺). For γ > 0 the range between K_new and √2/(1+γ) is not covered.
- Starts are fixed independently of G, up to (1) and Corollary 2. For starts depending on G nothing is claimed; (3) uses that the trajectory is adapted.
- ε_0, C, c are not explicit. They degenerate as q²K²Λ → 1, so in particular as K → √2/(1+γ), and as γ → -1, a → 0, b, R_0 → ∞, m_0 → 0. (2) bounds V by CS/log t; no better rate is claimed.
- The table is a floating point evaluation for r = 1 and is not used in the proofs.
- Quoted: [P, Lemmas 1 to 6, 9, 10, Section 5]; [N, Lemma 1, Sections 2 to 6]; [CG, (2), Lemma 1, Theorem 2]; [LS, Theorem 1 and Lemmas 1, 2]; [UG, Theorem, Lemmas 5, 6].
