# Growth past a given level from typical starts at and above the limit, for correlation near 1, and the memory kernel for every positive correlation

Quoted: [D] [growth-discounted-memory.md](growth-discounted-memory.md), [S] [growth-small-correlation.md](growth-small-correlation.md), [C] [unbounded-growth-correlated.md](unbounded-growth-correlated.md), [W] [wandering-directions.md](wandering-directions.md).
Setting of [D]: x_i' = x_i(1-x_i+K(Gx)_i), Var G_ij = 1/S, Cov(G_ij,G_ji) = γ/S, Var G_ii = q/S, q = 1+γ, K_c = √2/q, x(0) ∈ [a,b]^S independent of G, 0 < a ≤ min(1,b). "e.l." = with probability ≥ 1-Ce^{-cS}. φ_0 = (2π)^{-1/2}. ‖·‖ is the L² norm of random variables.

**Theorem 1.** For each B ≥ 1 there is γ_1 = γ_1(B,a,b) < 1 such that for all γ ∈ (γ_1,1) and all K ≥ K_c(γ) there is T = T(B,γ,K,a,b) such that e.l. |x(t)|² > BS at some t ≤ T before the end of the interval of existence.

γ_1 depends on the level B. It is not explicit (compactness). For a fixed γ the theorem covers the levels B with γ_1(B) < γ; it is not shown that one γ_1 serves all B.

**Theorem 2 (memory kernel, every γ ∈ (0,1), K_c ≤ K ≤ √2).** In the setting of [D, Theorem 2] (limit systems arise if the growth fails for some level) every limit system satisfies, besides (l1) to (l5) of [D],
 (l6) there are measures w(t,·) ≥ 0 on (0,t], w(t,[v,t]) nondecreasing in t, jointly measurable, with
 M_t = ∫w(t,dv)X_v, E X_tZ_s = ∫w(t,dv)E Z_vZ_s for all s, t, ∫w(t,dv)σ_v ≤ C_6σ_t, C_6 = C_6(Λ,γ,K).
No mass sits at infinite lag. The condition 4K²γ < 1 is not needed.

**Theorem 3 (γ = 1).** Let K ≥ 1/√2 = K_c(1), Λ ≥ 1. No system (Z,X,M,w) with γ = 1 is a limit of rescaled finite systems with level Λ and parameters (γ_k,K_k) → (1,K), γ_k < 1, K_c(γ_k) ≤ K_k ≤ √2, errors → 0. (Such a limit has (l1), (l2), (l3) of [D, Proposition 1] with γ = 1, and (l6).)

*Idea.* Let V = X-F ≥ 0 and N = E X. The relations give φ(s,t) = E X_sV_t ≥ 0 for all s, t.
(1) The symmetric part of φ ≥ 0 bounds the growth of the memory operator on the cone spanned by the Z_t by 1/(Kq), with a definite margin. As 2Kγ/(Kq) = 2γ/(1+γ) ≤ 1, memory from the far past dies out.
(2) At γ = 1 the antisymmetric part of φ is uN_t-tN_u. So E X_tV_t = tN_t-2∫_0^tN, and t^{-2}∫_0^tN is a Lyapunov function. In the limit t → ∞ it is constant, and then φ = 0 for all pairs of times: the set A of growing species is fixed, and X = F on A at all times.
(3) Solve this linear equation for X on A. X_t is a Gaussian affine variable a_t on A, and a_t ≤ 0 off A. So A = {a_t > 0} is one half-space for all t. This fixes the direction of Z, and a fixed direction exists only for K < K_c.
(4) Compactness gives γ near 1.

## 1. Relations between two times

In a limit system put C(s,t) = E Z_sZ_t, B(t,s) = E X_tZ_s, N_t = E X_t, F(t) = t+K(Z_t+γM_t), V = X-F ≥ 0. By (l3), E X_uM_t·Kγ = E X_uX_t-C(u,t)+KγB(t,u), so
 φ(u,t) := E X_uV_t = C(u,t)-tN_u-K B(u,t)-KγB(t,u) ≥ 0 for all u, t. (1.1)
 Sum: Kq(B(t,s)+B(s,t)) ≤ 2C(s,t)-tN_s-sN_t. (1.2)
 Difference: φ(u,t)-φ(t,u) = uN_t-tN_u-K(1-γ)(B(u,t)-B(t,u)). (1.3)
Also N_t ≥ E(KZ_t)_+ = Kφ_0σ_t (X ≥ F, X ≥ 0, M ≥ 0), t ≥ Λ^{-1/2}σ_t, E X_sX_t ≤ C(s,t) by (l2), C ≥ 0. (1.4)

**Finite systems.** Let 𝒮 be one of the finite systems of [D, Section 1] on [0,T], level Λ. There V_t = X_t-F(t) = -log(x_t/x(0))+small ≥ -log_+(x_t/a)-small, of norm ≤ C_Λ, C(s,t) = E X_sX_t up to small errors and E M_tX_s = E X_tZ_s = B(t,s) exactly for the objects of [S, Proposition 1]. So (1.2) holds up to C_Λ(σ_s+σ_t)+small, and (1.4) up to C_Λ. Hence:
for each ε' > 0 there is t_1 = t_1(ε',Λ,a,b), free of 𝒮, γ and K ∈ [K_c(γ),√2] (K_c(γ) > 1/√2 is used for c_3), such that for s, t ∈ [t_1,T] (errors of 𝒮 small)
 Kq(B(t,s)+B(s,t)) ≤ 2C(s,t)-tN_s-sN_t+ε'σ_sσ_t, N_t ≥ c_3σ_t, t ≥ c_3σ_t, c_3 = c_3(Λ) > 0. (1.5)

## 2. The memory is given by the kernel up to a small error

Let f, R_t(·), w(t,·) = E R_t(·) be as in [D, Proposition 2]. That proposition holds for all γ ∈ (0,1). Its constants enter only through C_1(Λ,b), h_0 = 1/(8K²γC_1) and finite recursions with coefficients polynomial in K, γ, so they are bounded uniformly for γ → 1, K ≤ √2. (Cap, grid and S are chosen for each system separately and need no uniformity.) It gives M_t ≤ ∫w(t,dv)X_v+small.

**Lemma 1.** (a) ‖M_t-∫w(t,dv)X_v‖ is small, uniformly on [0,T]. (b) R_t([v,t]) is nondecreasing in t for each v. So if g ≥ 0 is nondecreasing, then H_t = ∫R_t(dv)g(v) and ∫w(t,dv)g(v) are nondecreasing in t, and
 H_t ≤ K[g(t)+γ∫w(t,du)H_u]. (2.1)
*Proof.* (b) Let G_s = K[1+γ∫w(s,du)R_u([v,u])] for s ≥ v. The solution of the Volterra equation is the increasing limit of the iterates that start with w = 0. In each step G is nondecreasing (by induction: w(s,[v',s]) is nondecreasing in s, R_u([v,u]) in u, so the integral, ∫_{v' ≤ s}w(s,[v',s])d_{v'}R_{v'}([v,v']) up to the first jump term, is).
R_t = ∫_v^tπ_t(s)G_sds ≤ G_t and R' = f(G-R) ≥ 0. Next ∫R_t(dv)g(v) = g(0)R_t([0,t])+∫R_t([v,t])dg(v). (2.1): H_t = ∫π_t(s)K[g(s)+γ∫w(s,du)H_u]ds, the bracket is nondecreasing in s, and ∫π_t ≤ 1.
(a) Notation of [D, proof of Proposition 2]: pulses P^j(t) = δ_jX^f(t), β(t,l) = E P^l(t)+O(C_Mϑ), R^j(t) = R_t([t_j,t]). There P^j ≤ R^j+small; so P^j ≤ C(T), β ≤ C(T), free of the cap M_0. We need the other direction. Without the cap (c' = 1) P^j and R^j satisfy the same equation up to C_Mϑ. The terms with c' < 1 change it by at most
 Err^j = K1{Ġ_j ≥ M_0-1}+C(T)∫_0^T1{Ġ_s ≥ M_0-1}ds,
as δ_jF ≤ K+KγC(T)² (sum by parts), and the coefficients b̃(s,l) ≤ E f_s sup δ_lF ≤ C(T) by [S, (2)]. E Err^j ≤ C(T)/M_0².
Let Δ^j = (R^j-P^j)_+ and use the cells I_1 < I_2 < … of [D, Proposition 2]; d_{ia} = sup_{j ∈ I_a}E sup_{t ∈ I_i}Δ^j(t). As ∫π_t ≤ 1,
 Δ^j(t) ≤ Err^j+C_Mϑ+Kγ sup_{s ≤ t}[∫w(s,du)Δ^j(u)+ϑΣ_l(w(s,[t_l,s])-β(s,l))_+δ_jf(t_l)].
Let j ∈ I_a, t ∈ I_i. In the first integral u ∈ I_i contributes ≤ ¼ sup_{I_i}Δ^j (as w(s,I_i) ≤ 1/(4Kγ)), u in cells before I_i at most C(T)Σ_{l'<i}sup_{I_{l'}}Δ^j. In the sum t_l ∈ I_{l'}, l' > a, contributes ≤ C(T)d_{il'}, and t_l ∈ I_a contributes ≤ Kγd_{ia}·(P^j on I_a), whose mean is ≤ ¼d_{ia}+small.
So d_{ia} ≤ C(T)(M_0^{-2}+Σ d_{i'l'})+C_Mϑ+½d_{ia}, the sum over a ≤ l' ≤ i' ≤ i, (i',l') ≠ (i,a) (this includes s in earlier cells). All these pairs have i'-l' < i-a. Induction on i-a: all d_{ia} are small if M_0 is large and then ϑ small. (This order is the one of [S].) Hence |β(t,l)-w(t,[t_l,t])| is small, and M_t = ϑΣ_lβ(t,l)x̂_l+small = ∫w(t,dv)X_v+small. ∎

So in finite systems ∫w(t,dv)C(v,s) = B(t,s) up to small errors.

## 3. The memory operator on the cone

**Lemma 2 (all γ ∈ (0,1)).** Let 3δ = c_3², c = (1-2δ)/(Kq), c' = (1-δ)/(Kq), ε' = δ in (1.5), t_1 = t_1(ε',Λ,a,b). There is C_5 = C_5(Λ), and for each 𝒮 with small enough errors a nondecreasing ψ on [t_1,T], with
 σ_t/c' ≤ ψ_t ≤ C_5σ_t, ∫_{[t_1,t]}w(t,dv)ψ_v ≤ c'ψ_t. In particular Kγc' ≤ (1-δ)/2. (3.1)
*Proof.* For a measure m ≥ 0 on [t_1,T] let |m| = ∫σdm, Q(m) = ‖∫Z_vm(dv)‖², (mW)(dv) = ∫m(dt)w(t,dv)1{v ≥ t_1}. As C ≥ 0 (up to small errors), the bilinear form of Q satisfies Q(mW,m) ≤ ∫∫m(dt)m(ds)B(t,s)+small, so by (1.5)
 2Q(mW,m) ≤ (2/(Kq))[Q(m)-∫t dm·∫N dm+(ε'/2)|m|²+small|m|²] ≤ (2/(Kq))[Q(m)-(3δ-δ)|m|²] ≤ 2cQ(m),
since ∫t dm·∫N dm ≥ c_3²|m|² and Q(m) ≤ |m|². W is a bounded operator (T is finite). For m_τ = me^{τW} ≥ 0 we get Q(m_τ)' = 2Q(m_τW,m_τ) ≤ 2cQ(m_τ), so Q(m_τ) ≤ e^{2cτ}Q(m).
And c_3|m| ≤ ∫N dm = E∫X dm ≤ Q(m)^{1/2}+small|m|. So |m_τ| ≤ (2/c_3)e^{cτ}|m|. Put ψ_t = ∫_0^∞e^{-c'τ}|δ_te^{τW}|dτ. Then σ_t/c' ≤ ψ_t ≤ 2σ_t/(c_3(c'-c)), and
 ∫w(t,dv)1{v ≥ t_1}ψ_v = ∫_0^∞e^{-c'τ}(d/dτ)|δ_te^{τW}|dτ = -σ_t+c'ψ_t.
W maps nondecreasing functions ≥ 0 on [t_1,T] to such functions (Lemma 1(b), with g = 0 before t_1). So all W^jσ and ψ are nondecreasing. c'-c = δ/(Kq) ≥ δ/(2√2). ∎

**Lemma 3 (no memory from far away).** For each ε > 0 there are H, L < ∞, depending on ε, Λ, a, b and locally uniformly on (γ,K) ∈ (0,1]×[K_c,√2], such that for all 𝒮 (errors small) and t ≥ Lt_1:
 ‖∫1{σ_v ≤ e^{-H}σ_t}w(t,dv)X_v‖ ≤ εσ_t. Moreover ∫_{v ≥ t_1}w(t,dv)σ_v ≤ C_6σ_t.
*Proof.* The last bound is (3.1).
*(i) Lags after t_1.* For y > 0 let h^y_t = ∫_{v ≥ t_1}w(t,dv)min(ψ_v,y), and m(x) = sup{h^y_t/ψ_t : t ∈ [t_1,T], y ≤ xψ_t} for x ≤ 1. m ≤ c'. The function g = 1_{[t_1,∞)}min(ψ,y) is nondecreasing, so the mean of (2.1) is h^y_t ≤ K[y+γ∫_{u ≥ t_1}w(t,du)h^y_u].
Let y ≤ xψ_t. For ψ_u ≥ √xψ_t: h^y_u ≤ m(√x)ψ_u. For ψ_u < √xψ_t: h^y_u ≤ c'ψ_u, and the integral of ψ_u over these u is ≤ h^{√xψ_t}_t ≤ m(√x)ψ_t. So
 m(x) ≤ Kx+2Kγc'm(√x) ≤ Kx+(1-δ)m(√x). (3.2)
m is nondecreasing, so m(0+) ≤ (1-δ)m(0+) = 0, at a rate that depends on δ, c' only. This is the claim for the part v ≥ t_1, as ‖X_v‖ ≤ σ_v+small ≤ c'ψ_v.
*(ii) Lags before t_1.* Let [0,t_1] be divided into the cells I_1 < … < I_n of [D, Proposition 2], α_j the left end of I_j, α_{n+1} = t_1, and ω^j_t = w(t,[α_j,t]). All masses R_u([0,u]), u ≤ t_1, are ≤ C = C(t_1). By (2.1) with g = 1_{[α_j,∞)}, for t ≥ t_1
 ω^j_t ≤ K+Kγ∫_{u ≥ t_1}w(t,du)ω^j_u+KγCω^{j+1}_t1{j ≤ n}+¼ω^j_t1{j ≤ n}, (3.3)
the last term because E sup_{u ∈ I_j}R_u(I_j) ≤ 1/(4Kγ). Let z_j = sup_{t ≥ t_1}ω^j_t/ψ_t, finite as T is finite. By (3.1) z_j ≤ C+½z_j+¼z_j+Cz_{j+1} (without the last two terms for j = n+1). So all z_j ≤ C', free of 𝒮.
Let E_j(Y) = sup{ω^j_t/ψ_t : t ≥ t_1, ψ_t ≥ Y}, for each 𝒮, and E_j its limsup over Y → ∞, uniformly in 𝒮. Split the integral in (3.3) at ψ_u = √ψ_t: for larger ψ_u use ω^j_u ≤ E_j(√Y)ψ_u and (3.1), for smaller ones z_jm(ψ_t^{-1/2})ψ_t. So E_j ≤ ½E_j+¼E_j+CE_{j+1}, and E_{n+1} ≤ ½E_{n+1}. Descending induction: all E_j = 0.
The part v < t_1 of the integral in the Lemma has norm ≤ ω^1_t(σ_{t_1}+small) = o(σ_t). ∎

*Proof of Theorem 2.* Take the scaled systems of [D, Section 1] and w^k(t,dv) = w(λ_kt,λ_kdv). By (3.1) and Lemma 3 (ii), w^k(t,[εt,t]) ≤ C(ε) for large k. Take vague limits on (0,t] along a subsequence for rational t; for other t the vague limit w(t,·) of w(t_j,·), t_j ↓ t rational, which exists because w^k(t,[v,t]) is nondecreasing in t. So w is jointly measurable. X^k → X, Z^k → Z locally uniformly, in law, so the integrals over v ≥ εt converge jointly, and by Lemma 3 the rest is small uniformly in k. With Lemma 1(a) this gives (l6) for rational t, and by continuity of M, Z, X in L² for all t. ∎

*Remarks.* (1) All this is uniform for systems 𝒮_k with parameters (γ_k,K_k), K_c(γ_k) ≤ K_k ≤ √2, that converge to (γ,K), γ ∈ (0,1]. (2) A limit of rescaled limit systems is again a limit system (diagonal sequence), with the same constants Λ, c_1, C_6 and the same rates in Lemma 3.

## 4. γ = 1: the Lyapunov function

Let γ = 1, and suppose a system as in Theorem 3 exists.

**Lemma 4.** E X_tV_t = tN_t-2∫_0^tN dr. So J(t) = t^{-2}∫_0^tN dr is nondecreasing.
*Proof.* X, Z, M are Lipschitz in L², the paths of X, M are nondecreasing and Z is Gaussian with ‖Z'‖ ≤ √Λ, so osc_{[t,t+h]}F ≤ h+K∫_t^{t+h}|Z'|+K(M_{t+h}-M_t) has norm ≤ C_1h. If X_{t+h} > X_t, then X_{t+h} = F(r) with r ∈ [t,t+h] and V_t = X_t-F(t) ≤ F(r)-F(t), V_{t+h} = F(r)-F(t+h). So E(X_{t+h}-X_t)V_t and E(X_{t+h}-X_t)V_{t+h} are ≤ C_1'h². Therefore
 φ(t+h,t+h)-φ(t,t) = [φ(t,t+h)-φ(t+h,t)]+O(h²) = tN_{t+h}-(t+h)N_t+O(h²) by (1.3).
Sum over a partition of [0,t] and let h → 0: φ(t,t) = ∫_0^t(r dN_r-N_rdr). And t³J'(t) = tN_t-2∫_0^tN = φ(t,t) ≥ 0. ∎

J ≤ √Λ/2. So J(t) → J_∞ > 0 as t → ∞. Rescale by λ → ∞ and take a limit system. It has J ≡ J_∞, that is N_t = nt, n = 2J_∞, and φ(t,t) = 0 for all t. For s ≤ t, 0 ≤ φ(s,t) ≤ φ(t,t) = 0, as X_s ≤ X_t; and φ(t,s) = φ(s,t)+tN_s-sN_t = 0. So in this system
 E X_sV_t = 0 for ALL s, t > 0. (4.1)

## 5. A fixed set of growing species

By (4.1) and continuity of paths, almost surely: if X_s > 0 for some s, then V_t = 0 for all t. Let A = {X_s > 0 for some s}. So
 on A: X_t = F(t) for all t; off A: X_t = 0 and F(t) ≤ 0 for all t. (5.1)
Let L_t = t+KZ_t. As M ≥ 0, off A also L_t ≤ 0 for all t.

**The resolvent.** For measures m ≥ 0 on (0,∞) with |m| = ∫σdm < ∞ let mW = ∫m(dt)w(t,·); |mW| ≤ C_6|m|. By (l6) and (1.2) with (1.4), now exact, Q(mW,m) ≤ (1/(2K))Q(m), and |m| ≤ Q(m)^{1/2}/(Kφ_0) (as (∫N dm)² ≤ ‖∫X dm‖² ≤ Q(m)). As in Lemma 2 |me^{τW}| ≤ Ce^{τ/(2K)}|m|. So S := K^{-1}∫_0^∞e^{-τ/K}e^{τW}dτ converges; S = 1+KWS = 1+KSW, S ≥ 1 is a nonnegative kernel S(t,dv) on (0,t], and ∫S(t,dv)σ_v ≤ Cσ_t.
Put a_t = ∫S(t,dv)L_v = ℓ_t+Kζ_t, ℓ_t = ∫S(t,dv)v > 0, ζ_t = ∫S(t,dv)Z_v. ζ_t is Gaussian with ‖ζ_t‖ ≥ σ_t, because C ≥ 0 and S ≥ 1.

**Lemma 5.** For each t almost surely A = {a_t > 0}, and X_t = a_t1_A.
*Proof.* On A, X_v-K(WX)_v = L_v for all v, by (5.1) and (l6) (almost surely for S(t,·)-almost all v, by Fubini). Integrate with S(t,dv); E∫S(t,dv)(X_v+(WX)_v) < ∞. As S-KSW = 1, X_t = a_t on A. Here X_t ≥ 0, so a_t ≥ 0, and a_t ≠ 0 almost surely. Off A, L_v ≤ 0 for all v, so a_t ≤ 0. ∎

**The direction is fixed.** For two times t, t' the jointly Gaussian variables a_t, a_{t'}, both nondegenerate, have the same sign almost surely. If the centred parts were not proportional, the pair would have a positive density on the plane, a contradiction. So ζ_{t'} = bζ_t, and b > 0, ℓ_{t'} = bℓ_t, because the signs agree.
Fix Y ~ N(0,1) with ζ_t = ς_tY, ς_t = ‖ζ_t‖, and r = ℓ_t/(Kς_t) > 0, free of t; by t = Krσ_t below, r = t/(Kσ_t) ∈ [Λ^{-1/2}/K, 1/(Kc_1)]. As 1 = S-KWS, Z_t = ζ_t-K∫w(t,dv)ζ_v is a multiple of Y; E Z_tZ_s ≥ 0, and ζ_t is a positive average, so Z_t = σ_tY. Then ς = Sσ, and t = ℓ_t-K(Wℓ)_t = Kr(ς_t-K(Wς)_t) = Krσ_t.

**Statics.** X_t = Kς_t(Y+r)_+ =: θσ_t(Y+r)_+. N_t = nt and t = Krσ_t show that ς_t, σ_t are multiples of t, so θ is a constant. Let P = P(Y > -r) = E Y(Y+r)_+, F_1 = E(Y+r)_+, F_2 = E(Y+r)_+² = P+rF_1. Let w̄ = σ_t^{-1}∫w(t,dv)σ_v.
 By (l6): σ_t²w̄ = E X_tZ_t = θσ_t²P, so w̄ = θP. By σ = ς-KWς: 1 = (θ/K)(1-Kw̄), that is θ = K+Kθ²P.
 By φ(t,t) = 0 and (1.1): σ_t² = tN_t+2K E X_tZ_t, that is 1 = Kθ(rF_1+2P) = Kθ(F_2+P).
 Multiply the last equation by θ and compare: Kθ²F_2 = K, θ = F_2^{-1/2}, so
 K = √F_2/(F_2+P) ≤ 1/(2√P) < 1/√2, because P = P(Y > -r) > ½. (5.2)
This contradicts K ≥ K_c(1) = 1/√2.

This proves Theorem 3. ∎

## 6. Proof of Theorem 1

For K > √2 use [C, Theorem] (K_+(γ) < √2). Suppose that Theorem 1 fails for some B. Then there are γ_k → 1, γ_k < 1, K_k ∈ [K_c(γ_k),√2] for which no T exists. A subsequence has K_k → K ≥ lim K_c(γ_k) = 1/√2. For each k the event that |x|² ≤ BS on [0,k] is not e.l. excluded, so as in [D, Section 1] there is a finite system 𝒮_k with parameters (γ_k,K_k), T_k = k, level Λ = B, and errors ≤ 1/k.
The constants C_Λ, c_1, those of [D, Proposition 2] on fixed times and those of Sections 1 to 3 are uniform in k. So with λ_k → ∞, T_k/λ_k → ∞ there is a limit system for (1,K) with (l1), (l2), (l3), (l6), by [D, Proposition 1] and Theorem 2 (Remark (1)). By Remark (2) its rescaled limits have the same properties. Sections 4 and 5 exclude this. ∎

## 7. What the relations give for γ < 1

For γ < 1 the proof of Lemma 4 gives, with D(r) = E x_rZ_r-E X_rz_r (x = X', z = Z'),
 E X_tV_t = tN_t-2∫_0^tN+K(1-γ)∫_0^tD, t³J'(t) = E X_tV_t-K(1-γ)∫_0^tD dr. (7.1)
J is bounded above and below by positive constants. So in every limit system the mean over log t of t^{-2}[E X_tV_t-K(1-γ)∫_0^tD] is 0: a limit system for γ < 1 needs, in the mean over log t, a circulation that pays exactly for E X_tV_t. An upper bound for this circulation is not given here.

## 8. Scope
- Theorem 1: γ_1 depends on B. Not covered: γ_1 free of B. By the proof, for B → ∞ and γ → 1 together the constants degenerate as t/σ_t → 0, where at K = K_c(1) the ray X_t = √2σ_tY_+ satisfies all relations.
- γ = 1 itself is not claimed for finite systems, since the quoted lemmas are stated for γ < 1.
- T and γ_1 are not explicit. No computer-assisted step.
- Quoted: [D, Section 1, Proposition 2], [S, Proposition 1 (a) to (d), (1), (2), (4)], [C, Theorem, Lemmas 3, 4], [W, Section 10].
