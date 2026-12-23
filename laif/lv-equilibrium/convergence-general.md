# Convergence for correlated interactions and unequal rates: a basin on the whole range, stability under perturbations of the matrix, and all positive starts slightly beyond K_loc

## 0. Setting and statements

[UG] = uniqueness-general.md, [LS] = law-stability-general.md, [GC] = global-convergence.md, [TS] = typical-starts.md, [LS0] = local-stability.md, [UR] = uniqueness-rates.md.

γ ∈ (-1,1), 0 < K < √2/(1+γ), G elliptic: Var G_ij = 1/S, Cov(G_ij,G_ji) = γ/S, Var G_ii = (1+γ)/S. 𝒦: W_2-compact set of laws on [0,∞), δ_0 ∉ 𝒦. r ∈ [0,∞)^S deterministic with empirical law ν_S ∈ 𝒦.
For a real matrix B and r̃ ∈ R^S the system (B,r̃) is x_i' = x_i(r̃_i-x_i+(Bx)_i), x(0) ∈ (0,∞)^S. The model is (KG,r).
An uninvadable equilibrium of (B,r̃) is x* ≥ 0 with x* = (u*)_+, u* = r̃+Bx*. A = supp x*, w = (u*)_-, y = x-x*, f = By. Then
 x_i'/x_i = -w_i-y_i+f_i.   (1)
With h(ξ,s) = ξ-s-s log(ξ/s) for s > 0 and h(ξ,0) = ξ put V_i = h(x_i,x*_i), V = ΣV_i ≥ 0 (V refers to the x* of the system considered). By (1), V_i' = y_i(-y_i+f_i)-w_iy_i ≤ -y_i²+y_if_i.

C, c > 0 depend on (γ,K,𝒦) only, C_a also on a_1 (below). "E.l.": probability ≥ 1-Ce^{-cS}. "Whp": probability → 1.
**Neighbourhood** 𝔅(ε): all pairs (B,r̃), B a real S x S matrix, r̃ ∈ R^S, with ‖B-KG‖ ≤ ε and |r̃-r| ≤ ε√S. B and r̃ may depend on G.

**Theorem 1 (passive blocks).** There are η_3, c_0 > 0 such that e.l., x* being the unique uninvadable equilibrium of (KG,r): for all J ⊂ [S], |J| ≤ η_3S, N = A\J, and all λ, Re λ ≥ 0, with D_λ = diag(1+λ/x*_i)_{i∈N}, 𝒮(λ) = KG_JJ+KG_JN(D_λ-KG_NN)^{-1}KG_NJ:
 s_min(D_λ-KG_NN) ≥ c_0, Re⟨v,𝒮(λ)v⟩ ≤ (11/16)|v|² for v ∈ C^J.

**Theorem 2 (macroscopic basin; all γ, all rates, whole range).** There are ε_*, r_*, C > 0 such that e.l. the following holds for all (B,r̃) ∈ 𝔅(ε_*) at once. (B,r̃) has an uninvadable equilibrium x* = x*(B,r̃), the only one within a distance ϱ_1√S of x*(KG,r), ϱ_1 > 0 depending on (γ,K,𝒦), with |x*(B,r̃)-x*(KG,r)| ≤ C√S(‖B-KG‖+|r̃-r|/√S). For all x(0) ∈ (0,∞)^S with V(x(0)) ≤ r_*S, V defined with x*(B,r̃) (starts may depend on G, B), the solution is global, ∫_0^∞|x-x*|²dt ≤ CV(x(0)), V(x(t)) ≤ CV(x(0)) for t ≥ 0, x(t) → x*.
In particular (B = KG, r̃ = r) this is the basin theorem of the model for every γ ∈ (-1,1) and 0 < K < √2/(1+γ).

**Theorem 3 (typical starts, near γ = 0).** Let 0 < K < √2, 0 < a ≤ b, R_0, m_0 > 0, and let G^0 have γ = 0. Let r ∈ [0,R_0]^S with |r|² ≥ m_0S, and x(0) ∈ [a,b]^S independent of G^0. There is ε_0 = ε_0(K,a,b,R_0,m_0) > 0 such that whp, for all (B,r̃) with ‖B-KG^0‖ ≤ ε_0, |r̃-r| ≤ ε_0√S at once, the solution from x(0) is global and converges to the equilibrium x*(B,r̃) of Theorem 2 (its uniqueness among all x ≥ 0 is claimed only for the model). Moreover for each ε there is T_0(ε), not depending on S, B, r̃, such that whp
V(x(t)) ≤ εS for all t ≥ T_0(ε) and ∫_{T_0(ε)}^∞|x-x*|²dt ≤ εS. Convergence in probability is uniform over the laws of x(0) and over r.

**Corollary 3a (γ = 0, unequal rates).** [TS, Theorem 1, first part and (i)] holds for the rates r ∈ [0,R_0]^S, |r|² ≥ m_0S, for all K < √2. (Take ε_0 = 0. For part (ii) see Section 6.)
**Corollary 3b (small correlation).** For K < √2 there is γ_0 = γ_0(K,a,b,R_0,m_0) > 0 such that for |γ| < γ_0 and x(0) ∈ [a,b]^S independent of G the solution of the model converges whp to the unique uninvadable equilibrium, with the times T_0(ε) of Theorem 3. The same holds for all K' in a neighbourhood of K.

**Theorem 4 (all positive starts, slightly beyond K_loc; r = 1).** Let K_loc(γ) be the threshold of [GC, Lemma 0]. There is an open set 𝒰 ⊂ {(γ,K): |γ| < 1, 0 < K < √2/(1+γ)} containing all (γ,K) with γ ∈ (-1,0], 0 < K ≤ K_loc(γ), such that for (γ,K) ∈ 𝒰, with probability ≥ 1-C_{γ,K}e^{-c_{γ,K}S}, ALL solutions with x(0) ∈ (0,∞)^S (also starts depending on G) are global and converge to x*.
So for each γ ∈ (-1,0] there is ε(γ) > 0 such that this holds for K < K_loc(γ)+ε(γ). By [GC, Theorem 4] for K > K_loc(γ) no function V_d is nonincreasing near x*.

## 1. The solution seen from the conditioned matrix

For x ∈ [0,∞)^S with support A, |A| = k ≥ 2, and w ∈ [0,∞)^S with w = 0 on A, w > 0 off A, let P_{x,w} be the law of G given KGx = x-r-w. Put e = x/|x|, P = I-eeᵀ, c̄ = (x-r-w)/|x|. By the regression in [GC, Lemma 2] (it uses only KGx = given vector) under P_{x,w}, with G° elliptic of size S and ζ standard Gaussian in R^S, independent,
 KG = c̄eᵀ+e dᵀ+K PG°P, d = γPc̄+K√(1-γ²)S^{-1/2}Pζ.   (2)
Restricted to A x A this is [LS, (7)]: I-KG_AA = A_0-KX with b = r_A, and (a,τ) from (x,r_A).
As PG°P = G°-eeᵀG°-G°eeᵀ+(e·G°e)eeᵀ,
 KG = KG°+F, F = e f_1ᵀ+f_2eᵀ, f_1 = d-KG°ᵀe+K(e·G°e)e, f_2 = c̄-KG°e.   (3)

**Good pairs.** For parameters 0 < ε', η' < 1, 0 < a_1,h < 1, ϱ > 0 let 𝒩 be the set of (x,w) as above with: (N1) |A|/S, √S/(K|x|), (a,m) are ϱ-close to the star of ν_S, and (k,a,τ) ∈ 𝒢 [LS, Section 7]; |x|²+|w|²+|r|² ≤ CS, |x|² ≥ cS;
(N2) Σ_{i∈J}(x_i²+r_i²+w_i²) ≤ ε'²|x|² for all |J| ≤ η'S;
(N3) #{i ∈ A: x_i ≤ a_1 or x_i ≥ 1/a_1}+#{i ∉ A: w_i ≤ a_1} ≤ hS.

**Lemma 1.** (a) For all ε', h, ϱ there are η', a_1 (depending on these and (γ,K,𝒦)) such that e.l. the solution x* with w = (u*)_- has (x*,w) ∈ 𝒩. (b) Let 𝖡 be a Borel set of triples with P_{x,w}((G,x,w) ∈ 𝖡) ≤ C_1e^{-c_1S} for all (x,w) ∈ 𝒩. If ϱ ≤ ϱ(c_1), then P((G,x*,w) ∈ 𝖡) ≤ C'e^{-c'S}.

*Proof.* As in [LS, Section 10], [GC, (5)], with r_A for 1_A: for F ≥ 0
 E Σ_{solutions with support A}F(G,x,w) = ∫_{x>0}p_{M_Ax}(r_A)E_v{1{v ≤ 0}E[F|det M_A| | M_Ax = r_A, v]}dx,   (4)
v_i, i ∉ A, independent N(r_i,σ²), σ = K|x|/√S, independent of G_AA; given M_Ax = r_A and v, G has the law P_{x,w}, w = -v.
(a) (N1) is e.l. by [LS, Theorem 1, Lemma 1 and the end of Section 10]. *x and r.* By [LS, Theorem 1] the empirical law of (r_i,x_i) is e.l. ε''-close in W_2 to μ_{ν_S}, and {μ_ν: ν ∈ 𝒦} is W_2-compact, so its second moments are uniformly integrable; by an optimal coupling S^{-1}Σ_{i∈J}(x_i²+r_i²) ≤ 2ε''²+2ω(|J|/S), ω(0+) = 0. This is (N2) without w.
Under μ_ν, P(0 < X ≤ 2a_1) ≤ Ca_1 as the Gaussian has a bounded density. #{x_i > a_1}/S ≥ μ_ν(X ≥ 2a_1)-ε''²/a_1², and |A|/S is close to μ_ν(X > 0). So #{0 < x_i ≤ a_1} ≤ (Ca_1+ε''+ε''²/a_1²)S, and #{x_i ≥ 1/a_1} ≤ Ca_1²S. Choose a_1, then ε''.
*w.* On the localized set σ lies in a compact subset of (0,∞). Given x and v ≤ 0 the w_i, i ∉ A, are independent with density proportional to exp(-(w+r_i)²/(2σ²)) on w > 0. This density is at most (1+r_i/σ)/σ (Mills), so ΣP(w_i ≤ a_1) ≤ Ca_1Σ(1+r_i) ≤ C'a_1S, and Hoeffding gives P(#{w_i ≤ a_1} > (C'a_1+h/4)S) ≤ e^{-h²S/8}.
Also w_i is stochastically dominated by σ|g| (monotone likelihood ratio), so for small fixed θ, as log E exp(θσ²g²1{σ|g|>R}) → 0 for R → ∞, P(Σw_i²1{w_i>R} > ε''S) ≤ e^{-θε''S/2} for R = R(ε''); and Σ_Jw_i² ≤ R²|J|+Σw_i²1{w_i>R}.
These conditional probabilities are ≤ e^{-c''S}. Insert them in (4): the expected number of solutions in the localized set is ≤ C_ηe^{ηS} with η = c''/2 for small localization radius [LS, Lemma 2], and outside it ≤ Ce^{-cS} [LS, Lemma 1]. So the failure of (N2), (N3) has probability ≤ Ce^{-cS}.
(b) This is the argument of [GC, Lemma 1(b)]: for (k,a,τ) ∈ 𝒢 the bounds in the proof of [LS, Lemma 16], with δ²/(2κ_2²) = c_1/4 there, and Cauchy-Schwarz give E[1_𝖡|det M_A| | M_Ax = r_A,v] ≤ Ce^{-c_1S/4}E[|det M_A| | M_Ax = r_A]. By (4) the expected number of solutions with (x,w) ∈ 𝒩 and (G,x,w) ∈ 𝖡 is ≤ Ce^{-c_1S/4}·C_ηe^{ηS}, η = c_1/8, if ϱ is small. ∎

## 2. Resolvent bounds for one J and one λ

Let (x,w) ∈ 𝒩, J ⊂ [S], N = A\J, n = |N|, Re λ ≥ 0, D = D_λ = diag(1+λ/x_i)_{i∈N}. All constants in this section are uniform in S, r, (x,w) ∈ 𝒩, J, λ. β = K²k/S ≤ β_1 < (1+γ)^{-2}, β_N = K²n/S ≤ β.
Let η be the number of [LS, Lemma 10] for (D_i)_{i∈N}: η = γK²S^{-1}Σ_{i∈N}(D_i-η)^{-1}, Re(1-η), Re(D_i-η) ≥ ζ_0(β_N) ≥ ζ_0(β) ≥ 1/2 (z(β) is nonincreasing in β if γ ≥ 0; ζ_0 = 1 if γ < 0), K²S^{-1}Σ_{i∈N}|D_i-η|^{-2} ≤ β_N/z(β_N)² ≤ q_1 < 1, q_1 the maximum over [0,β_1].

**Lemma 2.** There are κ, C, c > 0 such that with probability ≥ 1-Ce^{-cS} each: (a) s_min(D-KG_NN) ≥ κ under P_{x,w}; (b) s_min(D-KG°_NN) ≥ κ; (c) s_min(diag(D,θ)-KG⁺) ≥ κ, for each fixed θ ∈ C with Re θ ≥ 9/16, G⁺ an elliptic matrix of size n+1 (variance scale 1/S).

*Proof.* This is [LS, Lemmas 12 to 14] with small changes. (b) is proved as (c), without the last index.
(c) Let 𝖱 = diag((D_i-η)^{-1}, (θ-η)^{-1}). As Re η ≤ 1/2, Re(θ-η) ≥ 1/16, so ‖𝖱‖ ≤ 16. For X = G⁺: E[XCX] = S^{-1}(Cᵀ+γ tr(C)I), E[X*CX] and E[XCX*] = S^{-1}(tr(C)I+γCᵀ). So with the notation of [LS, Lemma 13] T_f = diag(D,θ)⊗1-KX_f satisfies (1-K𝖫'𝖱)𝖱^{-1}(1-K𝖱𝖫) = T_f+Δ, Δ = K²E[X𝖱X]-η = γK²S^{-1}tr 𝖱-η+K²S^{-1}𝖱, ‖Δ‖ ≤ C/S,
and K²max(‖𝖱𝖫‖²,‖𝖫'𝖱‖²) ≤ q_1+C/S < 1. So ‖T_f^{-1}‖ ≤ C for S ≥ S0, and [LS, Lemma 14] (the matrix concentration bound (M) and Gaussian concentration) applies; σ(H)² ≤ C, v(H)² ≤ C/S as there.
(a) By (2) D-KG_NN = 1_N(Λ+A_0-KX)1_N on C^N, Λ, A_0, X from [LS, (7)]. Let 𝖭 = 1_N(Λ+A_0-ηP)1_N. For v ∈ C^N ⊂ C^A the computation in [LS, Lemma 12] gives Re⟨v,𝖭v⟩ ≥ ζ_0(β)|p|²-(1+γ)τ|c_1||p|+a|c_1|² ≥ c|v|², p = Pv, c_1 = ⟨ω,v⟩, by [LS, (9)] ((k,a,τ) ∈ 𝒢). So 𝖱 = 𝖭^{-1} (on C^N, extended by 0 to C^A; then tr(P𝖱) = tr 𝖱-ω·𝖱ω) has norm ≤ C, 𝖭-diag(D_i-η) has rank ≤ 2 and norm ≤ C, and as there |γK²S^{-1}tr(P𝖱)-η| ≤ C/S, K²S^{-1}‖𝖱‖²_HS ≤ q_1+CS^{-1/2}.
For X_N = 1_NX1_N and C on C^N, E[X_NCX_N] = 1_NE[XCX]1_N, and the same for the other two covariances; compression does not increase norms. So [LS, Lemma 13] holds for 1_NT_f1_N with Δ replaced by 1_NΔ1_N, and [LS, Lemma 14] follows as before. ∎

**Lemma 3.** For each s ∈ (0,1] there are ε', η_4, C, c > 0 depending on (γ,K,𝒦,s) such that, if (x,w) ∈ 𝒩 with this ε' and |J| ≤ min(η_4,η')S, then with P_{x,w}-probability ≥ 1-Ce^{-cS}: s_min(D-KG_NN) ≥ κ and Re⟨v,𝒮v⟩ ≤ (9/16+s)|v|² for all v ∈ C^J, 𝒮 = KG_JJ+KG_JN(D-KG_NN)^{-1}KG_NJ.

*Proof.* Let H = (D-KG_NN)^{-1}, H° = (D-KG°_NN)^{-1}, norms ≤ 1/κ by Lemma 2. "E.l." now refers to constants depending on s, ε' too, and η_4 is chosen last. C does not depend on ε', s.
*Step 1, the vectors.* (N2) gives |1_Je|, |1_Jc̄| ≤ Cε'. 1_JG°e, 1_JG°ᵀe, S^{-1/2}1_Jζ are Gaussian vectors in at most η_4S dimensions with covariance ≤ 2/S, so e.l. of norm ≤ ε' if η_4 is small compared with ε'². Also ‖G°‖ ≤ 5, |ζ| ≤ 2√S e.l. So |f_1|,|f_2| ≤ C, |1_Jf_i| ≤ Cε', and by (3) ‖F_JJ‖,‖F_JN‖,‖F_NJ‖ ≤ Cε'.
*Step 2, replacing H by H°.* H-H° = HF_NNH°, F_NN = e_Nf_{1,N}ᵀ+f_{2,N}e_Nᵀ. The blocks G°_JN, G°_NJ (which are correlated with each other) are independent of (G°_NN,ζ). If p ∈ C^N is a function of (G°_NN,ζ), |p| ≤ C, then pᵀG°_NJ is Gaussian given p, in at most η_4S dimensions with variances ≤ |p|²/S, so e.l. |pᵀG°_NJ| ≤ ε'. This applies to p = H°ᵀe_N.
And f_{1,N} = p_1+s_1e_N-K(G°_JN)ᵀe_J with p_1 = γ(Pc̄)_N+K√(1-γ²)S^{-1/2}ζ_N-K(G°_NN)ᵀe_N a function of (G°_NN,ζ), a bounded scalar s_1 (it contains the part of (Pζ)_N = ζ_N-(e·ζ)e_N along e_N), and a last term of norm ≤ Cε' (e is supported in A ⊂ N∪J). So |f_{1,N}ᵀH°G°_NJ| ≤ Cε', and ‖(H-H°)G°_NJ‖ ≤ Cε' e.l. With Step 1
 ‖𝒮-KG°_JJ-K²G°_JNH°G°_NJ‖ ≤ Cε'.
*Step 3, concentration.* E.l. ‖KG°_JJ‖ ≤ s/8 for η_4 small. For a fixed unit v ∈ C^J, given G°_NN, ⟨v,G°_JNH°G°_NJv⟩ is a quadratic form in Gaussian variables with mean γS^{-1}tr H° (E G°_aiG°_lb = γδ_ilδ_ab/S for a,b ∈ J, i,l ∈ N), whose matrix has Hilbert-Schmidt norm ≤ C‖H°‖_HS/S ≤ C/√S and norm ≤ C/S. By the Hanson-Wright inequality it is within s/(32K²) of the mean except with probability ≤ Ce^{-cs²S}. For a matrix Z on C^J
and a 1/8-net of the unit sphere (≤ 17^{2|J|} points), the numerical radius w(Z) satisfies w(Z) ≤ max_net|⟨v,Zv⟩|+(1/4)‖Z‖ and ‖Z‖ ≤ 2w(Z), so ‖Z‖ ≤ 4max_net. For η_4 small compared with s² we get e.l.
 ‖K²G°_JNH°G°_NJ-m I_J‖ ≤ s/8, m = γK²S^{-1}tr H°.
*Step 4, Re m < 9/16 e.l.* |m| ≤ K²·K_1, K_1 = 1/κ·(n/S) ≤ 1/κ. Let Θ be a finite κ/4-net of {Re θ ≥ 9/16, |θ| ≤ K²/κ}, contained in this set. Border G°_NN by a fresh Gaussian row, column and corner to an elliptic matrix G⁺ of size n+1, with border vectors g, g' (rows and columns) and corner g_0. By Lemma 2(b),(c), for each θ ∈ Θ, e.l. the matrix diag(D,θ)-KG⁺ and D-KG°_NN are invertible with inverses of norm ≤ 1/κ, and the corner entry of the inverse is the inverse of the Schur complement. So
 |θ-Kg_0-K²gᵀH°g'| ≥ κ. By Hanson-Wright, e.l. |K²gᵀH°g'-m| ≤ κ/4, and |Kg_0| ≤ κ/4. So |θ-m| ≥ κ/2 for all θ ∈ Θ. If Re m ≥ 9/16, some θ ∈ Θ has |θ-m| ≤ κ/4, a contradiction.
Together Re⟨v,𝒮v⟩ ≤ (9/16+s/4+Cε')|v|². Take ε' small. ∎

(m is the value of the self energy: 𝒮 is close to a multiple of the identity, and Re m < 9/16 is the statement 1-Re m ≥ ζ_0-o(1) of the cavity equations up to the margin 1/16.)

## 3. Proof of Theorem 1

Fix (x,w) ∈ 𝒩. Use Lemma 3 with s = 1/16; its probability bound is Ce^{-c_7S} with c_7 fixed. Let η_3 ≤ min(η_4,η') be such that Σ_{j≤η_3S}binom(S,j) ≤ Se^{c_7S/4}. For δ ∈ (0,1/2] let 𝒩_δ be the net of [LS, proof of Lemma 15]: |𝒩_δ| ≤ C_δS, and for each λ with Re λ ≥ 0 there is λ' ∈ 𝒩_δ with |(1+λ/x_i)^{-1}-(1+λ'/x_i)^{-1}| ≤ 2δ for all i ∈ A.
(Order of constants: s = 1/16, then ε' and c_7, then ϱ in Lemma 1(b), then η' and a_1, last η_3.) With P_{x,w}-probability ≥ 1-Ce^{-c_8S}, c_8 = min(c_7/2,c_G), c_G the rate for the bound of ‖KG‖, the conclusion of Lemma 3 holds for all J, |J| ≤ η_3S, and all λ' ∈ 𝒩_δ, and ‖KG‖ ≤ C_G.
Let E = D_λ^{-1} on N. D_λ-KG_NN = D_λ(I-KEG_NN), |E_i| ≤ 1, and (D_λ-KG_NN)^{-1} = (I-KEG_NN)^{-1}E. As in [LS, (11), (12)] s_min(D_λ-KG_NN) ≥ s_min(I-KEG_NN), and s_min(D_λ'-KG_NN) ≥ κ implies s_min(I-KE'G_NN) ≥ κ' := 1/(1+C_G/κ).
If 2δC_G ≤ κ'/2, then s_min(I-KEG_NN) ≥ κ'/2 =: 2c_0 for all λ, and ‖𝒮(λ)-𝒮(λ')‖ ≤ C(κ',C_G)δ ≤ 1/16 for δ small. So Re⟨v,𝒮(λ)v⟩ ≤ (9/16+2/16)|v|². The union of the bad events over J, λ is a Borel (its complement is given by closed conditions, by continuity in λ and compactness for λ → ∞) set 𝖡 of probability ≤ Ce^{-c_8S} under every P_{x,w}, (x,w) ∈ 𝒩. Lemma 1 gives Theorem 1. ∎

## 4. Neighbouring systems

Let x*, u*, A, w refer to (KG,r). For a_1 ∈ (0,1) let J_s(a_1) = {i: |u*_i| ≤ 2a_1 or u*_i ≥ 1/(2a_1)}. By (N3) (u* = x* on A, -w off A) for each h there is a_1 with e.l. |J_s(a_1)| ≤ hS.

**Lemma 4.** For each h_0 ∈ (0,η_3/2] there are a_1, ε_* > 0 such that e.l. for all (B,r̃) ∈ 𝔅(ε_*): there is an uninvadable equilibrium x̃ of (B,r̃) with ũ = r̃+Bx̃, |ũ-u*|, |x̃-x*| ≤ C√S(‖B-KG‖+|r̃-r|/√S), and there is J_0, |J_0| ≤ h_0S, such that with à = supp x̃
 (H1) ‖B‖ ≤ C; (H2) x̃_i ∈ [a_1,1/a_1] for i ∈ Ã\J_0, w̃_i ≥ a_1 for i ∉ Ã∪J_0;
 (H3) for all J ⊃ J_0, |J| ≤ η_3S, N = Ã\J, Re λ ≥ 0, D = diag(1+λ/x̃_i)_{i∈N}: s_min(D-B_NN) ≥ c_0 and Re⟨v,(B_JJ+B_JN(D-B_NN)^{-1}B_NJ)v⟩ ≤ (3/4)|v|².

*Proof.* Use the event of Theorem 1, where in fact s_min(I-KEG_NN) ≥ 2c_0 for E = D^{-1} (Section 3).
*A local expansion.* Let D' be a diagonal matrix with entries in [0,1], equal to 1_A off a set J, |J| ≤ η_3S. Claim: ‖(I-D'B)^{-1}‖ ≤ C for (B,r̃) ∈ 𝔅(ε_*), ε_* small. It is enough to treat B = KG. Let y = D'KGy+f, y,f real, N = A\J, R = [S]\(N∪J). y_R = f_R. Solve for y_N = (I-KG_NN)^{-1}(KG_NJy_J+KG_NRf_R+f_N) and insert: y_J = D'_J(𝒮(0)y_J+f̂)+f_J, |f̂| ≤ C|f|.
With p = y_J-f_J = D'_Jq, q = 𝒮(0)y_J+f̂: |p|² ≤ p·q (0 ≤ D' ≤ 1) = p·𝒮(0)p+p·(𝒮(0)f_J+f̂) ≤ (11/16)|p|²+C|p||f|. So |p| ≤ C|f| and |y| ≤ C|f|.
*Existence.* Ψ(u) = u-r̃-Bu_+. For |u-u*|,|u'-u*| ≤ ϱ_0√S, u_+-u'_+ = D'(u-u') with D' as above, J = {|u*_i| ≤ a}∪{|u_i-u*_i| > a}∪{|u'_i-u*_i| > a}, |J| ≤ (h(a)+2ϱ_0²/a²)S ≤ η_3S for a, then ϱ_0 suitable. As (I-BD')^{-1} = I+B(I-D'B)^{-1}D', |Ψ(u)-Ψ(u')| ≥ c'|u-u'| on this ball. By invariance of domain (as in [LS0, Step 3]) Ψ maps the ball onto a set containing the ball of radius c'ϱ_0√S around Ψ(u*) = (r-r̃)+(KG-B)x*, which has norm ≤ C√S(‖B-KG‖+|r̃-r|/√S). So for ε_* small Ψ has a zero ũ with the stated distance; x̃ = ũ_+. By the lower bound for |Ψ(u)-Ψ(u')| it is the only zero in the ball. If x' is an uninvadable equilibrium of (B,r̃) with |x'-x*| ≤ ϱ_1√S, then u' = r̃+Bx' satisfies |u'-u*| ≤ C(ϱ_1+ε_*)√S; so for ϱ_1, ε_* small x' = x̃. x*(B,r̃) denotes this equilibrium. Uniqueness of the uninvadable equilibrium of (B,r̃) among all x ≥ 0 is not claimed.
*J_0.* Let δ_2 ∈ (0,1/2] and J_0 = J_s(a_1)∪{|ũ_i-u*_i| > a_1δ_2/2}. |J_0| ≤ (h(a_1)+Cε_*²/(a_1δ_2)²)S ≤ h_0S for a_1, then ε_* small. Off J_0: signs of ũ_i, u*_i agree, (H2) holds, and |log(x̃_i/x*_i)| ≤ δ_2 on A\J_0 = Ã\J_0.
*(H3).* For J ⊃ J_0, N = Ã\J = A\J. The numbers (1+λ/x̃_i)^{-1} and (1+λ/x*_i)^{-1} differ by ≤ δ_2/2 (the derivative in the logarithm of x_i is ≤ 1/2 in modulus). So the matrices in (H3) are perturbations, of size C(δ_2+ε_*), of those in Theorem 1, as in Section 3. Fix δ_2 and ε_* small. ∎

**Lemma 5 (energy inequality).** There are C_2, c_1, r_1 > 0 and h_0, depending on (γ,K,𝒦) only, such that, on the event of Lemma 4 with this h_0, for every (B,r̃) ∈ 𝔅(ε_*), every solution of (B,r̃) and every interval [t_1,t_2] (of any length) in its existence interval, with Y² = ∫_{t_1}^{t_2}|y|²dt, 𝗏 = min(|y(t_1)|²,V(t_1)): if Y² ≤ r_1S and 𝗏 ≤ r_1S, then
 (i) Y² ≤ C_2V(t_1); (ii) V(t_2) ≤ V(t_1)-c_1Y²+C_2(𝗏+|y(t_2)|²).

*Proof.* This extends [TS, Section 6]. Write x*, A, w for x̃, Ã, w̃. ‖·‖ is the norm of L²([t_1,t_2]), ψ_i = log(x_i/x*_i) for i ∈ A. Let h_0 = η_3/4; then a_1 is fixed by Lemma 4. δ_1 ∈ (0,1/4] is fixed below, depending on the constants C only. Let
 J = J_0∪{i ∈ A\J_0: |ψ_i(t_1)| > δ_1 or ‖f_i‖ > δ_1√a_1}∪{i ∉ A∪J_0: x_i(t_1) > 1 or ‖f_i‖ > δ_1√a_1}.
If x*_i ≥ a_1 and |ψ_i(t_1)| > δ_1, then |y_i(t_1)| ≥ a_1δ_1/2 and V_i(t_1) ≥ a_1δ_1²/4; if i ∉ A, x_i(t_1) > 1, then y_i(t_1)² > 1 and V_i(t_1) > 1. ‖f‖ ≤ CY. So |J| ≤ (h_0+C(a_1,δ_1)r_1)S ≤ η_3S for r_1 small. N = A\J, Q = [S]\(A∪J).
*Q.* By (1) and w_i ≥ a_1, x_i(t) ≤ x_i(t_1)exp(-a_1(t-t_1)+√(t-t_1)δ_1√a_1) ≤ 2x_i(t_1)e^{-a_1(t-t_1)/2}. As x_i(t_1) ≤ 1, x_i(t_1)² ≤ min(y_i(t_1)²,V_i(t_1)). So ‖y_Q‖² ≤ C_a𝗏.
*N.* While |ψ_i| ≤ 1, (ψ_i²)' = -2x*_iψ_i(e^{ψ_i}-1)+2ψ_if_i ≤ -a_1ψ_i²+2ψ_if_i ≤ f_i²/a_1. So ψ_i² ≤ 2δ_1² on [t_1,t_2]. y_i = x*_i(e^{ψ_i}-1) satisfies y_i'/x*_i = -y_i+f_i+g_i, g_i = (e^{ψ_i}-1)(-y_i+f_i), ‖g_N‖ ≤ Cδ_1Y. Also |y_N(t_1)|² ≤ C_a𝗏.
*Fourier transform.* Shift t_1 to 0, extend y_J, y_Q, g_N by 0 to p_J, p_Q, g outside the interval. Let 𝖣 = diag(x*_N) and let ỹ solve 𝖣^{-1}ỹ' = -ỹ+B_NNỹ+B_NJp_J+B_NQp_Q+g on [0,∞), ỹ(0) = y_N(t_1). ỹ = y_N on the interval. By (H3) -𝖣(I-B_NN) has only eigenvalues with negative real part, so ỹ ∈ L². With 𝓡(ω) = (I+iω𝖣^{-1}-B_NN)^{-1},
 ŷ = 𝓡(ω)[B_NJp̂_J+B_NQp̂_Q+ĝ+𝖣^{-1}y_N(t_1)], ‖𝓡(ω)‖ ≤ min(1/c_0,(a_1|ω|-C)_+^{-1}).
So the last term has L² norm ≤ C_a√𝗏.
*J.* y_J·f_J = p_J·(B_JJp_J+B_JNỹ+B_JQp_Q). By Plancherel and (H3)
 ∫y_J·f_J ≤ (3/4)‖y_J‖²+‖y_J‖(Cδ_1Y+C_a√𝗏).   (5)
Also Y² = ‖y_J‖²+‖y_N‖²+‖y_Q‖² ≤ C‖y_J‖²+Cδ_1²Y²+C_a𝗏. Fix δ_1 with Cδ_1² ≤ 1/2: Y² ≤ C‖y_J‖²+C_a𝗏.   (6)
Integrate V_i' ≤ -y_i²+y_if_i over J: V_J(t_2)-V_J(t_1) ≤ -(1/4)‖y_J‖²+Cδ_1‖y_J‖Y+C_a‖y_J‖√𝗏. By (6), after decreasing δ_1 once more (depending on C only),
 V_J(t_2)-V_J(t_1) ≤ -3c_1Y²+C_a𝗏.   (7)
(Decreasing δ_1 changes only C_a, which may depend on δ_1.) *(i)*: V_J(t_2) ≥ 0, V_J(t_1) ≤ V(t_1), 𝗏 ≤ V(t_1). *(ii)*: V_Q(t_2)-V_Q(t_1) ≤ ∫y_Q·f_Q ≤ C‖y_Q‖Y ≤ c_1Y²+C_a𝗏. For i ∈ N, |ψ_i(t_2)| ≤ 1 gives V_i(t_2) ≤ x*_iψ_i² ≤ Cy_i(t_2)²/x*_i, so V_N(t_2)-V_N(t_1) ≤ C_a|y(t_2)|². Add. ∎

*Remark.* In (ii) the term C_2(𝗏+|y(t_2)|²) does not grow with the length of the interval, and V(t_1) may be arbitrarily large compared with S. This is used in Section 7.

**Proof of Theorem 2.** Lemma 4 gives x*(B,r̃). Let r_* = r_1/(2C_2+2). While Y² = ∫_0^t|y|² ≤ r_1S, Lemma 5(i) on [0,t] gives Y² ≤ C_2V(0) ≤ r_1S/2. By continuity this holds up to the existence time. V' ≤ |y|²(‖B‖-1)_+, so V(t) ≤ V(0)+CY² ≤ C'V(0). V bounds x, so the solution is global; ∫_0^∞|y|² < ∞ and ẏ is bounded, so y → 0. ∎

**Lemma 6 (time to reach V ≤ εS).** On the event of Lemma 4, let x solve (B,r̃) ∈ 𝔅(ε_*), with Σ(log x_i(t_0))² ≤ C_0S and ∫_{t_0}^∞|y|² ≤ C_0S. For each ε there is T(ε,C_0) with V(x(t)) ≤ εS for t ≥ t_0+T and ∫_{t_0+T}^∞|y|² ≤ εS.
*Proof.* [GC, Section 1(ii)] ("Upper bound of V", "Dyadic choice") uses only V_i = |y_i| off A, (log x_i)' = -((I-B)y)_i on A, |x*|² ≤ CS and the two bounds assumed here. It gives for each j a time t ≤ t_0+2^{j+1} with V(x(t)) ≤ C'j^{-1/2}S. Apply Theorem 2 from that time on. ∎

## 5. Proof of Theorem 3

Here γ = 0, G = G^0. 𝒦 = {ν: supp ν ⊂ [0,R_0], ∫ρ²dν ≥ m_0}, which is compact and does not contain δ_0. If a uniform statement "whp" fails, it fails along a sequence with ν_S → ν ∈ 𝒦; so we may assume that the joint empirical law of (x_i(0),r_i) converges, in particular ν_S → ν, and use [LS0, section "Unequal growth rates"] and [UR].

**5.1. The Gaussian inequality.** F(v) = E(ρ+√v N)_+², φ(v) = EΦ(ρ/√v), ρ ~ ν independent of N. F' = φ. For each fixed ρ ≥ 0, F_ρ' = Φ(ρ/√v) is nonincreasing in v; so F_ρ, and F = E F_ρ, are concave. v* = K²F(v*), K²φ(v*) ≤ (2+K²)/4 < 1 [LS0, Lemma 2′(c)].

**Lemma 7.** Let (g,g') be centred Gaussian, independent of ρ, with variances v > 0, v' ≥ 0 and covariance q, U = ρ+g, U' = ρ+g', J = (U'_+)²+(U_+)²-2U'U_+. Then E J = F(v')-F(v)+2φ(v)(v-q) ≤ φ(v)E(U-U')². [TS, Lemma 1(c)] holds with U' = ρ+Kζ, U'_M = ρ+K min(ζ,M).
*Proof.* Given ρ: E U'U_+ = ρE U_++qΦ(ρ/√v), F_ρ(v) = E U U_+ = ρE U_++vΦ(ρ/√v). Subtract, average over ρ, and use concavity: F(v')-F(v) ≤ φ(v)(v'-v). (c): for ζ > M ≥ 0, (ρ+Kζ)²-(ρ+KM)² ≥ K²(ζ-M)², as ρ ≥ 0; the rest is unchanged with F(v) = E U_+². ∎
Species with r_i = 0 need no special treatment (Φ(0) = 1/2).

**5.2. The capped system.** x_i' = x_i(r_i-x_i+K min((Gx)_i,M)), x(0) ∈ [a,b]^S, solution x^M. Changes in [TS, Sections 2, 3]:
- Bounds: 0 < x^M_i ≤ R_M := b+1+R_0+KM; growth rates ≤ R_0+KM. (Here bounded rates are used.)
- [TS, Lemma 2] is used with ϑ_i = (x_i(0),r_i) ∈ R². It is stated for side information in R^m. Its proof quotes [LS0, Lemma 3′], which contains the rates.
- [TS, Lemma 3]: the empirical law of (r_i,(Gx^M(t))_i,(Gx*)_i) is close to ν⊗N(0,Γ(t)). In the time step the logistic flow has the constant rate c_i = r_i+K min(·,M), and is Lipschitz in (x,c). x* is approximated by the iterates x^{*,0} = r, x^{*,s+1} = (r+KGx^{*,s})_+ [LS0, 8′, Step 3].
- [TS, Lemma 4(a)]: U = u*_i, U'_i = r_i+K min((Gx^M)_i,M); S^{-1}ΣJ_i is close to its expectation over ν⊗N(0,Γ), and Lemma 7 replaces [TS, Lemma 1(b),(c)]. κ := (1-K²φ(v*))/4 ≥ (2-K²)/16. v* is bounded above and below on 𝒦 by [LS0, Lemma 2′], so C_1, F(v*)+1, Y_T and T_1 are uniform in r.
- [TS, Lemma 4(b)]: in (1) there, A(t) = ∫(r_i+Kg_i), which gives the additional factor e^{R_0}.
- [TS, Lemma 5]: for i ∈ A, d/dt log x_i = -y_i+K(Gy)_i-K((Gx^M)_i-M)_+, because r_i-x*_i+K(Gx*)_i = 0. Unchanged.
Result: V^0 denoting V for (KG^0,r), for δ > 0 there is T_1 = T_1(δ), and M_0(δ), such that for each fixed M ≥ M_0 whp V^0(x^M(T_1)) ≤ δS. Also whp ∫_0^{T_1}|(Gx^M-M)_+|² ≤ 2T_1Y_{T_1}e^{-M²/(2Y_{T_1})}S, Y_{T_1} not depending on M.   (8)

**5.3. Comparison.** **Lemma 8.** Let T = T_1, ε > 0. There are M ≥ M_0 and ε_0 > 0 such that whp for all (B,r̃) with ‖B-KG^0‖ ≤ ε_0, |r̃-r| ≤ ε_0√S the solution X of (B,r̃) with X(0) = x(0) exists on [0,T], and |V^0(X(T))-V^0(x^M(T))| ≤ εS, Σ(log X_i(T))² ≤ C_TS, ∫_0^T|X|² ≤ C_TS.
*Proof.* x̃ = x^M, e = X-x̃, ℓ = log(X/x̃), B_i = x̃_i(e^{ℓ_i}-1-ℓ_i), 𝖡 = ΣB_i. Then
 ℓ' = -e+Be+q, q = K(Gx̃-M)_++(B-KG)x̃+r̃-r, B_i' = e_iℓ_i'+(x̃_i'/x̃_i)B_i, x̃_i'/x̃_i ≤ R_0+KM.
By (8), ∫_0^T|q|² ≤ π_MS+C_{M,T}ε_0²S, with π_M := 6K²TY_Te^{-M²/(2Y_T)}. This is the situation of [TS, Lemma 6] with D = I there (no second cap), Be in place of KGe and q in place of Kr'. Its proof applies:
whp ‖KG_JJ‖ ≤ 1/8, so ‖B_JJ‖ ≤ 1/4, for all |J| ≤ ηS. As there 𝖡_J' ≤ -½|e_J|²+C|e_{J^c}|²+C|q|²+CM𝖡_J, 𝖡_{J^c}' ≤ ⅛|e_J|²+C|e_{J^c}|²+C|q|²+CM𝖡_{J^c} and |e_{J^c}|² ≤ 5R_M𝖡 for J = {sup_{s≤t}ℓ_i ≥ 1}. So with J = {sup_{s≤t}ℓ_i ≥ 1}, as long as |J| ≤ ηS,
 𝖡(t)+∫_0^t|e|² ≤ 𝒫 := C(1+T)M e^{C_3MT}∫_0^T|q|².   (9)
While ℓ_i > 0, ℓ_i' ≤ |(Be)_i|+|q_i|, so #{sup_{s≤t}ℓ_i ≥ 1/2} ≤ C_T(𝒫+∫|q|²) < ηS if first M is large and then ε_0 is small depending on M, T. By continuity |J| ≤ ηS persists, (9) holds as long as X exists, and since it bounds X (S fixed), X exists on [0,T].
𝒫 is as small as we like (times S). |ℓ(T)|² ≤ CT(∫|e|²+∫|q|²), Σ|e_i(T)| ≤ C_T√(𝖡S)+2𝖡, and V^0(X)-V^0(x̃) = Σe_i-Σ_Ax*_iℓ_i. ∫_0^T|x̃|² ≤ C_TS by [TS, Lemma 4]; so ∫|X|² ≤ C_TS, and log X_i(T)-log x_i(0) = ∫_0^T(r̃-X+BX)_i. ∎

**5.4. Conclusion.** Apply Theorem 2 at γ = 0, with constants r_*, ε_*. Let δ = r_*/4, T_1 = T_1(δ), ε = r_*/4 in Lemma 8: whp V^0(X(T_1)) ≤ r_*S/2 for all (B,r̃) in the neighbourhood. Let x̃* = x*(B,r̃), V its function, x* that of (KG^0,r). For the function h, h(ξ,s̃)-h(ξ,s) = (s-s̃)(1+log ξ)+s̃ log s̃-s log s, and |s̃ log s̃-s log s| ≤ C|s̃-s|^{1/2}(1+s+s̃). So with ξ = X_i(T_1)
 |V(X(T_1))-V^0(X(T_1))| ≤ |x̃*-x*|·(√S+|log X(T_1)|)+CΣ|x̃*_i-x*_i|^{1/2}(1+x*_i+x̃*_i) ≤ C_{T_1}(ε_0+ε_0^{1/2})S ≤ r_*S/2
for ε_0 small (Cauchy-Schwarz and |x̃*-x*| ≤ Cε_0√S). So V(X(T_1)) ≤ r_*S, and Theorem 2 from time T_1 on gives convergence and ∫_{T_1}^∞|y|² ≤ CS. With Lemma 6 from t_0 = T_1 (Σ(log X_i(T_1))² ≤ C_{T_1}S) the statement with T_0(ε) follows. All events depend on G^0 and x(0) only. Uniformity in the start: all "whp" are uniform over deterministic x(0) ∈ [a,b]^S; condition on x(0). ∎

**Proof of Corollary 3b.** Let Γ have independent N(0,1/S) entries, G = pΓ+qΓᵀ with p²+q² = 1, 2pq = γ, p = (√(1+γ)+√(1-γ))/2 [UG, (Q1)]. G is elliptic with parameter γ. Given (G,x(0)), let Γ be drawn from its conditional law given G, independently of x(0); then x(0) is independent of (Γ,G). Whp ‖K'G-KΓ‖ ≤ 3(|K'p-K|+K'|q|) ≤ ε_0 if |γ|, |K'-K| are small. Apply Theorem 3 with G^0 = Γ, B = K'G, r̃ = r. x*(B,r) is the unique uninvadable equilibrium by [UG, Theorem] (decrease γ_0 so that K' < √2/(1+γ)). ∎

The same argument covers any perturbation of small operator norm: other correlation structures, non-Gaussian parts, a mean interaction B = KG^0+(μ/S)11ᵀ with |μ| ≤ ε_0.

## 6. The ℓ² bound for unequal rates, γ = 0

[TS, Theorem 1(ii)] also holds for r ∈ [0,R_0]^S, |r|² ≥ m_0S: for each ε there is T_0 such that for each fixed T ≥ T_0 whp sup_{[T_0,T]}|x-x*| ≤ ε√S. The remaining steps of [TS, Section 4] change as follows.
- [TS, Lemma 6]: growth rates of x̃ are ≤ R_0+KM; otherwise unchanged (the rates cancel in ℓ').
- [TS, Lemma 7]: R_Λ = b+1+R_0+KΛ, L = (R_Λ+R_0+1)(1+KΛ) (a bound of c' for S large), and c_0 solves c' = c(r_i-c). R_0 is fixed and Λ = (log S)^{2/3}, so all exponents S^{o(1)} are unchanged. r is deterministic, so x^{(i)} is independent of the i-th row.
- [TS, Lemma 8] and the proof of [TS, Proposition 3]: (1) there has the factor e^{R_0}. The law of x* is that of (ρ+√v*N)_+. The constants C_6 and N in that proof now depend on R_0, m_0 too. Otherwise unchanged. The basin theorem used is Theorem 2 above.

## 7. Proof of Theorem 4

r = 1. **Step 1, the form at K_1 ≤ K_loc.** For an uninvadable equilibrium x* of (KG,1) let Q(y) = |y|²-Ky·Gy+w·y, so V' = -Q(y), y ≥ -x* [GC, (4)].

**Lemma 9.** Let γ_1 ∈ (-1,0], 0 < K_1 ≤ K_loc(γ_1). For each ρ > 0 there is c(ρ) > 0 such that e.l. Q(y) ≥ c(ρ)|y|² for all y ≥ -x* with |y| ≥ ρ√S.
*Proof.* For K_1 < K_loc this is [GC, (3)]. Let K_1 = K_loc, so ω = 1 and K_1 ≥ K_old. In [GC, Section 3] region (I) (|y| ≥ R√S) uses only K < 1/√(1+γ), true at K_loc. Region (III) (δ√S ≤ |y| ≤ R√S) uses only that 𝒟(t,ρ') > 0 for t ≥ -1, ρ' ≥ 0, (t,ρ') ≠ 0. Take δ = ρ. The remaining region (II) is not needed. So it is enough to see that 𝒟 > 0 at ω = 1. In [GC, Section 4], ω ≤ 1 suffices for (F1) to (F4), for (16) (as M ≥ q²φ(u)/u for K ≤ K_loc by [GC, (14)]), (18) and Lemma 5.
- t < 0: 2𝒟 ≥ (1-ω)ρ'²+t²q²gap(u) = t²q²gap(u) > 0.
- t > 0: 2𝒟 ≥ t²M > 0.
- t = 0, ρ' > 0: by [GC, (15)] (at t = 0 this is μ = 1, λ = 0) 2𝒟 ≥ loss-off = ∫_0^∞[φ(h-u)E(κn-h/(uz))_+²-φ(h+u)E(κn-h/u)_+²]dh, κ > 0. As z ≥ 1 and φ(h-u) > φ(h+u) for h > 0, the integrand is > 0. ∎

**Step 2, neighbours.** Fix (γ_1,K_1) as in Lemma 9, G^1 = pΓ+qΓᵀ as in the proof of Corollary 3b with γ_1, and for (γ,K) near (γ_1,K_1) B = KG^γ built from the same Γ. E.l. ‖Γ‖ ≤ 3 and ‖B-K_1G^1‖ ≤ ε(γ,K), ε(γ,K) → 0 as (γ,K) → (γ_1,K_1). Use Theorem 2 and Lemmas 4, 5 at (γ_1,K_1), 𝒦 = {δ_1}. Let x̃*, w̃ belong to (B,1), and Q_B(y) = |y|²-y·By+w̃·y, V' = -Q_B(y) for y = x-x̃* ≥ -x̃*.
*Claim:* for each ρ > 0 there is ε(ρ) ∈ (0,ε_*] such that e.l. for ‖B-K_1G^1‖ ≤ ε(ρ)
 Q_B(y) ≥ c̃(ρ)|y|² for y ≥ -x̃*, |y| ≥ ρ√S; c̃(ρ) := c(ρ/2)/8.   (10)
Let y_1 = x-x* ≥ -x*. |y-y_1| = |x*-x̃*| ≤ Cε√S, |w̃-w| ≤ |ũ-u*| ≤ Cε√S. So |Q_B(y)-Q(y_1)| ≤ Cε(|y|²+|y|√S+S) ≤ C_ρε|y|², and |y_1| ≥ |y|/2 ≥ (ρ/2)√S for ε small. Lemma 9 gives (10).
Also Q_B(y) ≥ -C_8|y|² for all y ≥ -x̃* (w̃·y ≥ 0, since y_i = x_i ≥ 0 where w̃_i > 0).

**Step 3, choice of constants.** C_2, c_1, r_1 from Lemma 5. Put L = 32C_2/c_1, ρ_1² = r_1/(4L), c_9 = min(c_1r_1/8, c̃(ρ_1)r_1/2)/2, and then choose ρ ≤ ρ_1 with
 ρ² ≤ r_1, (C_8L+C_2)ρ² ≤ c_9, 3C_2ρ² ≤ c_9/2.   (11)
Let ε = min(ε(ρ),ε(ρ_1)). None of these constants depends on the start. Work on the (e.l.) event of all the statements above, fix B with ‖B-K_1G^1‖ ≤ ε, and any start in (0,∞)^S.
By (10): V' ≤ -c̃(ρ)|y|² ≤ 0 if |y| ≥ ρ√S; V' ≤ -c̃(ρ_1)|y|² if |y| ≥ ρ_1√S; V' ≤ C_8ρ²S if |y| < ρ√S.   (12)
V bounds x, and by (12) V' ≤ C_8ρ²S at all times, so V grows at most linearly and the solution is global.

**Step 4, steps in time.** *(A)* If |y(t)| > ρ√S at some time, there is a first later time at which |y| = ρ√S: until then V decreases at a rate ≥ c̃(ρ)ρ²S, and V ≥ 0. We begin with an (A) step if |y(0)| > ρ√S.
Now let t_k be a time with |y(t_k)| ≤ ρ√S, I(t) = ∫_{t_k}^t|y|². Define t_{k+1} as follows, as long as I ≤ r_1S.
- *(B1)* If min_{[t_k+L/2,t_k+L]}|y| ≤ ρ√S, t_{k+1} is a point of this interval where |y| is minimal. Then |y(t_{k+1})| ≤ ρ√S and |y(t_{k+1})|² ≤ (2/L)∫_{t_k+L/2}^{t_k+L}|y|².
- *(B2)* Otherwise t_{k+1} is the first t > t_k+L with |y(t)| = ρ√S. Then |y(t_{k+1})|² = ρ²S ≤ (2/L)∫_{t_k+L/2}^{t_k+L}|y|² too.
- *(C)* If I(t'') = r_1S for some t'' ≤ t_{k+1}, or before t_{k+1} can be defined, we do not use (B1), (B2). (If I ≤ r_1S on [t_k,t_k+L] and |y| > ρ√S from t_k+L/2 on for ever, I reaches r_1S. So one of the cases occurs.) After t'' perform an (A) step if |y(t'')| > ρ√S, and let t_{k+1} be its end; otherwise t_{k+1} = t''.
(If in case (B1) I exceeds r_1S only after t_{k+1}, the step is still (B1); should the solution not exist up to t_k+L, then I is unbounded there, and we use (C).)

*Drop in case (C).* Claim: V(t_{k+1}) ≤ V(t_k)-c_9S. By (12) it is enough to show it for t''. The times in [t_k,t''] with |y| < ρ√S lie in [t_k,t_k+L]; in total V increases there by at most C_8Lρ²S.
 (C1) t''-t_k ≤ 2L. The part of the integral I(t'') with |y| < ρ_1√S is ≤ 2Lρ_1²S = r_1S/2. So V(t'')-V(t_k) ≤ -c̃(ρ_1)r_1S/2+C_8Lρ²S ≤ -2c_9S+c_9S.
 (C2) t''-t_k > 2L. Let σ be a minimum point of |y| on [t''-L,t'']; |y(σ)|² ≤ r_1S/L. If I(σ) ≥ r_1S/4, Lemma 5(ii) on [t_k,σ] gives V(σ)-V(t_k) ≤ -c_1r_1S/4+C_2ρ²S+C_2r_1S/L ≤ -c_1r_1S/8+C_2ρ²S ≤ -2c_9S+c_9S, and V decreases on [σ,t''].
 If I(σ) < r_1S/4, the integral over [σ,t''] is ≥ ¾r_1S, and its part with |y| < ρ_1√S is ≤ Lρ_1²S = ¼r_1S. So V drops by ≥ c̃(ρ_1)r_1S/2 ≥ 2c_9S on [σ,t''], and V(σ) ≤ V(t_k)+C_8Lρ²S.

*Change in case (B).* By Lemma 5(ii) (|y(t_k)|² ≤ ρ²S ≤ r_1S), with Y_k² = I(t_{k+1}):
 V(t_{k+1}) ≤ V(t_k)-c_1Y_k²+C_2|y(t_k)|²+C_2|y(t_{k+1})|².   (13)

**Step 5, summation.** Sum over the steps k < k_0. Let t_{k+1} be the end of a (B) step. The term C_2|y(t_{k+1})|² occurs at most twice in the sum (end of this step, start of the next).
- If the next step is a (B) step, use |y(t_{k+1})|² ≤ (2/L)∫_{t_k+L/2}^{t_k+L}|y|². This interval lies in [t_k,t_{k+2}], because t_{k+2} ≥ t_{k+1}+L/2 ≥ t_k+L, so inside two consecutive (B) steps. For steps of type (B) these intervals cover each time at most twice, since t_{j+2} ≥ t_j+L. So the sum of these terms is ≤ 2·2C_2·(2/L)Σ_{(B)}Y_j² = ¼c_1Σ_{(B)}Y_j².
- If the next step is a (C) step, or k+1 = k_0, bound it by C_2ρ²S.
- The start term of a (B) step that follows a (C) step, or is the first step, is ≤ C_2ρ²S.
So each (C) step is charged at most 2C_2ρ²S ≤ c_9S/2, and
 V(t_{k_0}) ≤ V(t_0)+2C_2ρ²S-½c_1Σ_{(B),k<k_0}Y_k²-½c_9S·#{(C) steps, k < k_0}.
As V ≥ 0 and V(t_0) ≤ V(x(0)), the number of (C) steps is finite, and ΣY_k² over the (B) steps is ≤ 2(V(x(0))+2C_2ρ²S)/c_1. Each (C) step contributes at most r_1S to ∫|y|² before its (A) part. On (A) parts ∫|y|² ≤ (decrease of V)/c̃(ρ), and the total decrease of V on them is at most V(x(0)) plus the total increase elsewhere, which is ≤ C_8∫|y|² over the (B) steps and the first parts of the (C) steps. So
 ∫|y|²dt ≤ C(ρ)(V(x(0))+S)   (14)
over the existence time. Hence V is bounded, the solution is global (there are infinitely many steps, and all but finitely many have length ≥ L/2), x is bounded, ẏ is bounded, ∫_0^∞|y|² < ∞, and y → 0: x(t) → x̃*.

**Step 6.** For (γ,K) close to (γ_1,K_1) the matrix B = KG^γ satisfies ‖B-K_1G^1‖ ≤ ε e.l., and x̃* is the unique uninvadable equilibrium e.l. [UG]. This gives a neighbourhood of (γ_1,K_1) with the stated property. 𝒰 is the union of these neighbourhoods. ∎

*Time uniform in S.* If Σx_i(0) ≤ C_0S and Σ(log x_i(0))² ≤ C_0S, then V(x(0)) ≤ CS, and (14) with Lemma 6 (t_0 = 0) gives for each ε a time T(ε,C_0,γ,K), not depending on S, with V(x(t)) ≤ εS for all t ≥ T.

## 8. Scope

- Theorems 1 and 2: all γ ∈ (-1,1), 0 < K < √2/(1+γ), all rates r ≥ 0 with ν_S ∈ 𝒦 (unbounded rates allowed), Gaussian G, then all perturbations of small operator norm. r_*, ε_* are not explicit. Theorem 2 does not cover all starts with |x(0)-x*| ≤ c√S: V must be ≤ r_*S.
- Theorem 3: ε_0, γ_0 depend on the class of starts through a, b, and on R_0, m_0; they are not explicit. Rates of the reference system are bounded. Convergence whp, no rate.
- Theorem 4: r = 1. ε(γ) is not explicit. For γ > 0 it covers (γ,K) near the points (0,K), K ≤ K_loc(0) only. No statement for all starts up to √2/(1+γ).
- Not covered: typical starts for γ not small and K beyond K_loc(γ)+ε(γ).
- Quoted: [UG], [LS], [GC], [TS], [LS0], [UR]; the matrix concentration inequality (M) of [LS]; Gaussian concentration; the Hanson-Wright inequality (quadratic forms in independent standard Gaussians: P(|ξᵀMξ-E| > t) ≤ 2exp(-c min(t²/‖M‖²_HS, t/‖M‖))); invariance of domain; Plancherel.
