# Near the limit the time mean of a bounded solution stays below a constant that depends on the correlation only

Quoted: [W] [wandering-directions.md](wandering-directions.md), [S] [growth-small-correlation.md](growth-small-correlation.md), [L] [growth-lower-threshold.md](growth-lower-threshold.md), [P] [growth-positive-correlation.md](growth-positive-correlation.md), [C] [unbounded-growth-correlated.md](unbounded-growth-correlated.md).
Notation of [W]: q = 1+γ, K_c = √2/q, φ_0 = (2π)^{-1/2}, σ_t = ‖X_t‖, p = X/σ, Y = Z/σ, ρ = t/σ, u = σ/t = 1/ρ, ξ = p-√2Y_+, e = ½‖ξ‖², m = E pY_-, 𝓂 = M/σ, V̂ = p-ρ-K(Y+γ𝓂) ≥ 0, κ = K/K_c-1 ≥ 0. The clock is ℓ = log σ; "s-h" is the time with σ = e^{-h}σ_s.
(LS) is the limit system (L1)-(L4) of [W, Section 0] on (0,∞), with Lipschitz constant √Λ. We add
 (L5) w(t,[0,t]) ≤ W for all t.
For γ < 3-2√2 and 4K²γ < 1 the limits of finite systems satisfy (L5) with W = 2K [W, Section 10].
C, c > 0 depend on γ and W only, not on Λ.

## 0. Results

**Theorem 1.** For γ ∈ (0,1), W there are η, c, D > 0 (depending on γ, W only) such that for all K ≥ K_c, Λ and each (LS)+(L5): if e+m ≤ η on one interval [s_a,s_a+D] of ℓ, then e+m ≤ e^{-c(s-s_a)} for ALL later s ≥ s_a, and u ≥ c e^{c(s-s_a)}.
As u ≤ √Λ and σ_t ≥ c_1t, this is impossible. So no (LS)+(L5) has e+m ≤ η on any ℓ-interval of length D.

**Theorem 2 (bounded solutions: an upper bound for the time mean, free of Λ).** For γ ∈ (0,1), W there are κ_0, U_0 (depending on γ, W only) such that for K_c ≤ K ≤ K_c(1+κ_0) and all Λ each (LS)+(L5) has σ_t/t < U_0 for ALL t > 0.

**Theorem 3 (finite systems).** Let 0 < γ < 3-2√2, K_c ≤ K ≤ K_c(1+κ_0), x(0) ∈ [a,b]^S independent of G. For each Λ there are τ, L (depending on Λ, γ, a, b) such that for each T e.l.: if T is admissible (|x|² ≤ ΛS on [0,T]), then |X(t)| < U_0t√S for all t ∈ [τ,T/L].
It follows that e.l.: if the time mean satisfies |X(t)|/(t√S) ≥ U_0(γ) at one time t ≥ τ with 2Lt ≤ T, then |x|² > ΛS before the time 2Lt. (Use the first part for the finitely many T_j = 2^jLτ ≤ T. The time t lies in some [T_j/(2L),T_j/L], so T_j is not admissible, and T_j ≤ 2Lt.)
Growth without the condition on the time mean is proved for γ < 3-2√2 and K_c ≤ K < 1/(2√γ) in [growth-memory-identity.md](growth-memory-identity.md), whose passage to the limit system uses Section 6 of this file, for γ ≤ 0.175 and K ≥ K_c in [growth-discounted-memory.md](growth-discounted-memory.md), and for K > K_2(γ) in [L]. Theorem 2 holds for all γ ∈ (0,1).

**Proposition 4 (the static problems do not exclude a large time mean).** For every γ ∈ (0,1) there are c, ε_1 > 0 such that for 0 < ε ≤ ε_1 every K with K_c ≤ K ≤ K_c(1+cε) is ℓ-feasible in the sense of [L, Section 0], with drift ρ = cε, for every ℓ ≤ α*(K,·). So max F_2 > K_c for each such ℓ: the K_1- and K_2-type problems are feasible at K_c with every small drift r > 0, and there is no gap proportional to r.

*Idea of Theorem 1.* In the layer limit of [W] the exact velocity identity and the hull inequality combine to a function 𝓛 of the state at ONE time,
 𝓛 = (2/q)[(1-γ)(∫_{Y>0}P(P-Y)dy+∫_{Y<0}P²dy)+γΦ],
with 𝓛 ≥ 0 and (E𝓛)˙ ≤ -((1-γ)/q)∫E[ṙ²+2r²+2Y_+r]dy. The overlap m, which has the wrong sign, cancels exactly. [W] used the inequality on all of R, with ends on both sides. With 𝓛 ≥ 0 only the PAST is needed. So smallness in the past forces decay.

## 1. The potential is nonnegative

Notation of [W, Section 7]: U a path in W^{1,3}_loc(-∞,0], v = U̇, Y = y+U_s, P = sup_{h≥0}e^{-h}(y+U_{s-h})_+, r = P-Y_+, p = |{y: P>Y>0}|, 𝕄, Q = ∫_0^1m v²_{s+log m}|db(m)|, Φ = ½(Q-p³/3).

**Lemma 1.** Φ ≥ 0 for piecewise linear c = U+v.
*Proof.* For piecewise linear c = U+v as in [W, 7, Step 2]. With y = U_s-b(m) one has P = B(m)-m b(m), and P'(y) = m ∈ (0,1]. At a contact point of the hull, u = s+log m, B(m) = mU_u and v_u = b-U_u, so P = -m v_u. Hence m v_u² = P²/m, and with dy = |db| = dP/m
 Q = ∫_{y<p}(P²/m)dy = ∫_0^p(P²/m²)dP ≥ ∫_0^pP²dP = p³/3,
because P(p) = p at Y = p, and P → 0 as m → 0. (Linear pieces of the hull carry no |db|.) ∎

**Lemma 2 (one-sided).** For a.e. S_1 < S_2 ≤ 0
 ∫_{S_1}^{S_2}∫(r²+ṙ²+Yr)dy ds ≥ [Φ+∫_{P>Y}(P|Y|-P²)dy](S_2)-C𝕄(S_1)³ for piecewise linear c, and in general the same with Φ(S_2) replaced by 0.
*Proof.* [W, 7, Steps 1, 3, 4, 5]: the integrand is ≥ Φ̇+d/ds∫(P|Y|-P²). At S_1 use the bound C𝕄³ of [W], at S_2 keep the terms. Drop Φ(S_2) ≥ 0 and pass to the limit as in [W, 7, Step 2]. ∎

Put A = ∫_{Y>0}P(P-Y)dy, B = ∫_{Y<0}P²dy, m_L = ∫_{Y<0}P|Y|dy, all ≥ 0, and F = ∫P(P-Y)dy = A+B+m_L. Then ∫_{P>Y}(P|Y|-P²) = -A-B+m_L, and
 (2/q)F-2m_L+(2γ/q)(-A-B+m_L) = (2/q)(1-γ)(A+B), as 2/q-2+2γ/q = 0. (1.1)

## 2. Set-up for Theorem 1

**Claim.** There are η, c > 0 such that e+m ≤ η on [s_a,s_b] implies e+m ≤ e^{-c(s-s_a)} on [s_a,s_b].
*The Claim gives Theorem 1.* Let D = c^{-1}log(2/η). e, m are continuous in ℓ (‖ΔX‖ = ‖ΔZ‖). Let [s_a,s_b) be the largest interval with e+m ≤ η; s_b ≥ s_a+D. If s_b < ∞, then e+m ≤ η/2 at s_b, against maximality. So the bound holds for all s ≥ s_a. By [W, (1.3)]
 0 ≤ E V̂p = e+√2m-κ(1-e-√2m)-ρE p, so ρ+κ ≤ C(e+m) (η small), (2.1)
and u = 1/ρ. As σ_t ≥ c_1t → ∞, all s ≥ s_a occur, and u → ∞ against u ≤ √Λ. ∎

*Suppose the Claim is false.* Take η_k → 0, c_k → 0 and systems (LS)_k that violate it (K_k ≥ K_c, Λ_k arbitrary). (e+m)e^{c(s-s_a)} is < 1 at s_a. Let s_0 be the first point where it is 1, and ε³ := (e+m)(s_0) = e^{-c(s_0-s_a)} ≤ η_k. Then, with I = [s_a,s_0], d = |I|,
 e+m ≤ ε³e^{c(s_0-s)} on I, (e+m)(s_0) = ε³, d = (3/c)log(1/ε). (2.2)
So ε → 0, and on each bounded distance from s_0 e+m ≤ (1+o(1))ε³. As c → 0, e^{-d} ≤ ε^N for every N. The growth e^{c(s_0-s)} is weaker than every factor e^{-δh}, δ fixed, that appears below. In the estimates below s is at bounded distance from s_0, and (2.2) replaces "ē = sup over all times" of [W]. By (2.1) ρ(s), κ ≤ Cε³.
Times before s_a: X_v ≤ X_{s_a}, so by (L5) their part of 𝓂_s is ≤ W e^{-(s-s_a)}p_{s_a}, of norm ≤ ε^N: negligible. This is where (L5) and the choice (2.2) are used.

## 3. The estimates of [W], from the past only

**(a) Angles.** [S, Lemmas 3, 4] as in [W, 1(c)]: θ(s,s-h) ≤ C max(ε^{3/2},εh^{1/3}) for h ≤ log 2, ‖sup_{h≤j}|Y_{s-h}-Y_s|‖_{L³} ≤ C(1+j)e^{cj}ε. They compare times inside I only.
**(b) Memory near lag 0, pointwise.** D_s(h) = E1{Y_s>0}(√2-R_s^{s-h})_+, D*(h) its sup over s with s-h ∈ I near s_0. By [W, (2.2)] (from (L4), times in [s-h,s] only)
 D*(h) ≤ √2 sup P(X_s = X_{s-h/4},Y_s>0)+(γ/q)[D*(h/4)+D*(h/2)]+Cε.
If X_s = X_{s-h/4}, then p_s = e^{-h/4}p_{s-h/4}, so for Y_s > 0: (1-e^{-h/4})√2Y_s ≤ √2|Y_s-Y_{s-h/4}|+|ξ_s|+|ξ_{s-h/4}|, of norm ≤ Cε. As Y_s has bounded density, the probability is ≤ C(ε/h)^{2/3}, so ≤ C(ε/h)^{a'} for each a' ≤ 2/3. Choose a' = a'(γ) with (γ/q)(4^{a'}+2^{a'}) < 1 (possible, 2γ/q < 1). Then D*(h) ≤ C(ε/h)^{a'}, h ∈ (0,1]. (3.1)
As E 𝓂_sp_s ≤ 1/√2 and E p_{s-h}p_s ≥ 1-Cε²(1+h)²e^{ch} in I, and w̃_s(lags > j) ≤ We^{-j} by (L5), we have ∫w̃_s(dh)(1-E p_{s-h}p_s) ≤ Cε²∫w̃_s(dh)(1+h)²e^{ch}+Wε^N ≤ Cε². So the mass w̃_s(h < lag) is ≤ C(D_s(h)+h+ε²) for h ≤ 1. (3.2)
So w̃_s(lag > h) = o(1) for each h > 0, and N := w(s, lags ≤ 1) ≤ 1/√2+o(1), 1-KγN ≥ c. (Lags in (h,1] have w ≤ e·w̃.) (3.3)
**(c) Pointwise bound.** If X_s = F(r) with r ∈ I, then p_r = ρ_r+K(Y_r+γ𝓂_r). Split the memory at lag H; w(lags ≤ H) ≤ 1/√2+o(1) for fixed H, and the rest is ≤ We^{-H/2}sup_{h>H}e^{-h/2}p_{r-h}. For H large the rest is absorbed in sup_he^{-h/2}p_{s-h}:
 p_s ≤ C[sup_{0≤h≤s-s_a}e^{-h/2}(ρ+(Y_{s-h})_+)+e^{-(s-s_a)/2}p_{s_a}]. (3.4)
(3.3) is used here at all r ∈ I. There e+m ≤ η_k, so (a), (b), (3.2) hold at each r ∈ I with o(1) in place of the powers of ε, uniformly, as long as the times compared lie in I; for times v before s_a use E p_vp_r ≥ 0. If r-s_a ≥ h_0, then w(r, lags ≤ min(H,r-s_a)) ≤ 1/√2+o(1); if r-s_a < h_0, it is ≤ e^{h_0}(1/√2+o(1)). In both cases 1-Kγw ≥ c for small h_0. The part before s_a is ≤ We^{-(r-s_a)}p_{s_a}. If X_s = F(r) with r < s_a, then X_s = X_{s_a} and p_s = e^{-(s-s_a)}p_{s_a}, which is the last term of (3.4).
**(d) The set A_- = {x>0, Y<0}.** There V = 0, and with (3.3) |Y|+p ≤ C(ρ+𝓂^{old}), 𝓂^{old} = memory of lags > 1. For v = s-h: ‖p_v1{Y_s<0}‖ ≤ ‖√2Y_{v+}1{Y_s<0}‖+‖ξ_v‖ ≤ Cε^{3/2}(1+h)^{3/2}e^{ch}. So ‖𝓂^{old}1{Y_s<0}‖ = o(ε^{3/2}). (3.5)
*Elementary:* if g, Y are independent N(0,1) and χ ≥ 0 is any random variable, then E g²1{|Y|≤χ} ≤ C(Eχ²)^{1/3}, since g²1_B ≤ g²1{|Y|≤|g|/√λ}+λY²1_B gives C/√λ+λEχ²; optimize λ. The same holds for P(|Y| ≤ χ).
The speed v_s = Ẏ is Gaussian and independent of Y_s (E Yv = 0). With ω = ‖v‖:
 P(A_-) = o(ε), E v²1_{A_-} ≤ o(ε)ω². (3.6)
(This replaces the bounds (2.6), (3.2) of [W] at that point, without a logarithm.)
**(e) Memory in the mean.** As in [W, (2.3), (2.4)]: for a.e. v ∈ (s-h/4,s) P(X_s = X_{s-h/4},Y_v>0) ≤ P(x_v=0,Y_v>0) ≤ C(κ+κ̂_v)^{1/3}+P(A_-(v)), κ̂ = dt/(σdℓ), ∫κ̂dℓ ≤ Cε³ over unit intervals. Average over v and over s in a unit interval: there is no loss in h, so the means satisfy D̄(h) ≤ Cε+(γ/q)(D̄(h/4)+D̄(h/2)), D̄(h) ≤ Cε, and with (3.2)
 mean of w̃_s(lags > ε) ≤ Cε. (3.7)
**(f) Speed.** Clock τ, Sl, g as in [W, Section 5]; (5.1) and (5.2) there are identities or bounds at one time, so sup ω = o(1). In the integration of (5.2) over [S_1,S_2] ⊂ I at bounded distance from s_0:
 - |E vṗ1_{A_-}| ≤ δΨ+C_δo(ε)ω²; ∫ω²o(ε) ≤ o(1)(∫ω³+ε³);
 - |E vp1_{A_-}| ≤ o(ε)^{1/2}ω·o(ε^{3/2}) ≤ o(1)(ω³+ε³);
 - E Y_-x_τ ≤ ‖Y_-1_{A_-}‖·‖x_τ1{Y<0}‖ ≤ o(ε^{3/2})(Cε^{3/2}+Ψ^{1/2});
 - the terms on Sl (τ-length ≤ Cε²) and those with ρ̇, κ as in [W].
 So [W, (5.3)] holds:
 (1-o(1))∫Ψ+2∫f+2f(S_2)+2√2m(S_1) ≤ 2√2∫m+2√2m(S_2)+2f(S_1)+o(1)(ε³+∫ω³), f = E V̂p. (3.8)
 S_2 = s_0 is allowed: nothing after S_2 enters. As m, f ≤ Cε³ at EVERY time here, and ω³ ≤ C(Ψ+e) [W, proof of Lemma 5],
 ∫ω³ ≤ Cε³, ∫Ψ ≤ Cε³ on unit intervals up to s_0. (3.9)
**(g) e by m.** [W, (4.1)]: φ_0ρ+c e_s ≤ C m_s+C∫w̃_s(dh)|E(p_{s-h}-p_s)ξ_s|+ε^N. By (3.9) θ(s,s-h) ≤ Cε(h+ε²)^{2/3}, h ≤ 1. Lags ≤ ε give Cε^{5/3+3/2}; lags > ε give in the mean ≤ Cε·ε^{1-o(1)}·ε^{3/2}, by (3.7), (a). So
 ∫_J e ≤ C∫_J m+o(ε³), J a unit interval. (3.10)

## 4. The layer limit on the half line, and the contradiction

As in [W, Section 6], with s_0 at 0 and times in (-∞,0]: U^k_s = (Y_s-Y_0)/ε → U in law, U Gaussian, ∫_J‖U̇‖³ ≤ C for unit J ⊂ (-∞,0]. The upper bound of p/(√2ε) uses, by M_r ≤ M_s, p_s ≤ (1-KγN_s)^{-1}[ρ*+K sup_he^{-h}(Y_{s-h})_++Kγ𝓂_s^{old}] with E 𝓂^{old}_s1{|Y_s| ≤ Lε} ≤ o(1)C_Lε² for every s; the lower bound uses β(s,s-h) ≥ 1/√2-o(1). Both use the past only. So p/(√2ε) → P = sup_{h≥0}e^{-h}(y+U_{s-h})_+, and, in units 2φ_0ε³ [W, Section 6]:
 2√2m → 2E m_L (every s; domination below); liminf∫Ψ ≥ ∫∫E ṙ²; liminf 2f ≥ (2/q)E F at every time.
*Domination of m.* The terms of (3.4) with (Y_{s-h})_+ are dominated by (a), with all moments by Gaussian concentration. The ρ-term alone gives only O(ε³), so let Y_s < 0 < p_s, X_s = F(r), with lag j ≤ J. F(r) ≥ 0 and M_r ≤ M_s give |Y_s| ≤ sup_{h≤J}|Y_s-Y_{s-h}|+C(ρ_r+e^J𝓂_s), and ‖𝓂_s1{Y_s<0}‖ = O(ε^{3/2}) as in (3.5). So E(Y_s)_-1{p_s>0, j≤J} ≤ C_Jε, and the ρ-term gives ≤ C_Jε⁴. Lags j > J give Ce^{-J/2}ε³. Let k → ∞, then J → ∞. If X_s = F(r) with r < s_a, then p_s ≤ ε^N.
In (3.8) bound f(S_1) ≤ (e+√2m)(S_1), average over S_1 ∈ J_1 (unit interval) and use (3.10). For S_2 ≤ 0:
 Avg∫_{S_1}^{S_2}{∫E ṙ²+(2/q)E F-2E m_L}ds+(2/q)E F(S_2)-2E m_L(S_2) ≤ C∫_{J_1}E m_L. (4.1)
Subtract (2γ/q) times the mean of Lemma 2. By (1.1) and ∫Yr = ∫Y_+r-m_L, F = ∫(r²+Y_+r)+m_L:
 ((1-γ)/q)Avg∫_{S_1}^{S_2}∫E[ṙ²+2r²+2Y_+r]dy ds+(2/q)(1-γ)E(A+B)(S_2) ≤ C∫_{J_1}E(m_L+𝕄_1³)ds, (4.2)
𝕄_1 as in [W, (8.2)], m_L ≤ C𝕄_1³-type bounds as there. The right side is ≤ C for all J_1. So ∫_{-∞}^0∫E[ṙ²+2r²+2Y_+r] < ∞, and E|v|³ ≤ C∫E(ṙ²+r²)dy [W, Section 8] gives ∫_{-∞}^0E|v|³ds < ∞. By [W, (8.2)] the right side of (4.2) tends to 0 as J_1 → -∞. So r = 0, v = 0 on (-∞,0], and m_L = 0 there, also at s = 0.
Therefore m(s_0) = o(ε³), ∫_Jm = o(ε³) for unit J up to s_0, ∫_Je = o(ε³) by (3.10). Then (3.8), with S_2 = s_0 and S_1 averaged over [s_0-2,s_0-1], gives ∫_{s_0-1}^{s_0}Ψ = o(ε³). With ξ̇ = ψ, |√(2e(s_0))-√(2e(s))| ≤ ∫Ψ^{1/2} = o(ε^{3/2}), and the mean over s ∈ [s_0-1,s_0] gives e(s_0) = o(ε³). So (e+m)(s_0) = o(ε³), against (2.2). ∎

## 5. Proof of Theorem 2

Let K ≤ K_c(1+κ_0) and u(t_1) ≥ U_0. For t ≤ t_1 with σ_t ≥ e^{-D}σ_{t_1}:
 u(t) = σ_t/t ≥ e^{-D}σ_{t_1}/t_1 ≥ e^{-D}U_0 =: u_0. (5.1)
(σ is nondecreasing and t ≤ t_1.) So on the ℓ-interval of length D before t_1 the time mean is ≥ u_0. The argument of [W, Section 9] is for one time t: with A = √u_0 the velocities at all times with a ≥ A have directions within Cϖ^{1/4} of one Gaussian N, ϖ = κ_0+1/A, and the times with a < A contribute ≤ At ≤ σ_t/√u_0 to X_t and Z_t. So e(t) ≤ C(ϖ^{1/2}+1/u_0) on this interval, and m ≤ √e. For κ_0 small and U_0 large (depending on γ, W) e+m ≤ η there. Theorem 1 excludes this. ∎

## 6. Proof of Theorem 3

Let κ_0 be the minimum of the κ_0 of Theorem 2 for W = 2√2, of γ, and of a bound that gives 4K²γ < 1. Then K ≤ K_c(1+γ) = √2, so 2K ≤ 2√2. If the statement fails, then for each k (τ = L = k) there are T_k, K_k and, since the event is not exponentially small, S_k, x(0), G with all errors of [S, Proposition 1] ≤ 1/k (after T_k is fixed), T_k admissible, and t_k ∈ [k,T_k/k] with |X(t_k)| ≥ U_0t_k√S. Scale time and X, Z, M by λ_k = t_k. As t_k → ∞ and T_k/t_k → ∞, the compactness argument of [W, Section 10] gives an (LS) on (0,∞) with (L5), W = 2√2, K_c ≤ K ≤ K_c(1+κ_0), and σ_1 ≥ U_0. This contradicts Theorem 2. ∎

## 7. Proof of Proposition 4

Let ρ = cε, K = K_c(1+κ), 0 ≤ κ ≤ cε, c small depending on γ, then ε small; s_1 = √(1-ε²), and
 p = [√2(s_1ζ_++εζ_-)+2ρ]/(1+2ρ), μ = λζ+Kρ on ζ > 0, μ = (K/2)(√2ε|ζ|+2ρ) on ζ ≤ 0, p_k = p.
E p² ≤ 1 by the triangle inequality. s := √2E pζ_+ ∈ (0,1). p does not depend on η, so ψ := E pζ' = sE pζ/√2 = ½(1-ε)+O(ε²+ρ). Choose λ by E μζ_+ = λ/2+Kρφ_0 = ψ, so λ = 1-ε+O(ε²+cε).
- ζ > 0: p ≥ (1-2ρ)(√2s_1ζ+2ρ), and K(ζ+γμ)+ρ = √2(1+κ)(1-γ(1-λ)/q)ζ+(K²γ+1)ρ. The coefficients of ζ compare as 1-O(cε+ε²) ≥ 1-γε/q+O(cε+ε²), true for c, ε small. For the constants 2(1-2ρ) ≥ 1+K²γ, as K_c²γ = 2γ/q² ≤ ½.
- ζ ≤ 0: with A = √2ε|ζ|+2ρ, p ≥ (1-2ρ)A and K(ζ+γμ)+ρ ≤ (K²γ/2)A+ρ, K_c²γ/2 ≤ ¼; (1-2ρ-K²γ/2)A ≥ ρ, as A ≥ 2ρ.
- μ ≥ Kα*p: α* ≤ ½ and p ≤ √2(s_1ζ_++εζ_-)+2ρ; for ζ > 0 this needs K/√2 ≤ λ, true as K_c/√2 = 1/q < 1; for ζ ≤ 0 it holds by definition.
- Energy: 2K E pζ → 2/q as ε → 0, and 1-ρE p+K²(1-γ)ℓ(ρ) ≤ 1+K²(1-γ)/2 → 1+(1-γ)/q². As 2/q-1 = (1-γ)/q > (1-γ)/q², (c) of [L] holds for ε small. E μ² is bounded (< C(γ)). ∎

## 8. Scope
- Growth for K > K_c near K_c is not proved here for new γ: bounded solutions whose time mean stays below U_0(γ) for ever are not excluded.
- Theorem 1 is an exclusion: no (LS)+(L5) satisfies its hypothesis. For finite systems only Theorem 3 is proved.
- K ≥ K_c is needed: for K < K_c the rays X_t = tα(Y+r)_+ satisfy (L1)-(L5) with arbitrarily small e+m and large u as K → K_c.
- U_0, κ_0, η, D are not computed (compactness).
- For γ ≥ 3-2√2 Theorems 1, 2 concern limit systems with a finite kernel mass (L5); that limits of finite systems have it is not proved.
- Sections 2 to 6 depend on [W, Sections 1, 2 ((2.2)-(2.4)), 3, 4 ((4.1)), 5 ((5.1), (5.2), Lemma 5), 6, 7 (Steps 1-5), 8 ((8.2) and the bound of E|v|³), 9, 10]. Lemma 1, the identity (1.1) and Proposition 4 do not.
- No floating-point number is used in a proof.
