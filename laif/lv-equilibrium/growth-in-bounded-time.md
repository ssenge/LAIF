# Above the limit every level is passed before one fixed time

[C] = unbounded-growth-correlated.md. Notation and "e.l." as there; q = 1+γ.
Setting. x_i' = x_i(r_i-x_i+K(Gx)_i), G elliptic with correlation γ ∈ (-1,1) and Var G_ii = q/S. r ∈ [0,R_0]^S, x(0) ∈ [a,b]^S, 0 < a ≤ 1, a ≤ b, R_0 ≥ 0, both independent of G. No lower bound on |r| is needed. The parts of [C] used here (proof of Proposition 1, Lemmas 2 to 4) do not use m_0.
K_+(γ) = √2/(1+γ) for γ ≤ 0, and K_+(γ) as in [C] for γ ∈ (0,1).

**Theorem.** Let γ ∈ (-1,1) and K > K_+(γ) (strict). There is T_0 = T_0(γ,K,a) < ∞ such that for each Λ ≥ 1, with probability ≥ 1-Ce^{-cS}, |x(t)|² > ΛS at some time t < T_0 before the end of the interval of existence. Here C, c > 0 depend on γ, K, a, b, R_0, Λ.

So the time does not grow with the level (in [C] it is C_1(1+log Λ)). Let τ_Λ be the first time with |x|² > ΛS. For each fixed Λ we have P(τ_Λ < T_0) ≥ 1-Ce^{-cS}. By a diagonal choice there are levels Λ_S → ∞ with P(τ_{Λ_S} < T_0) → 1, uniformly in r and x(0): if C_j, c_j belong to Λ = j, take S_j increasing with C_je^{-c_jS} ≤ 1/j for S ≥ S_j, and Λ_S = max{j : S_j ≤ S}. This gives no rate for Λ_S.
Not claimed: that for a fixed S the solution ceases to exist in finite time.

## 1. The inequality for X(t) = ∫_0^t x ds
Let X = X(t), u = |X|/√S, N = S^{-1}ΣX_i, so N ≤ u and N' = S^{-1}Σx_i. Integration of (log x_i)':
 log(x_i(t)/x_i(0)) = r_i t-X_i+K(GX)_i, so with e_i = log_+(x_i(t)/a) ≥ 0:  X_i+e_i ≥ K(GX)_i, X ≥ 0. (1)

**Lemma 1.** Let K > K_+(γ). There is ε_2 = ε_2(γ,K) > 0 such that the following is impossible: random variables p ≥ 0, g, g', e ≥ 0 and s ∈ [0,1] with E p² ≤ 1 and, with n, n' independent N(0,1),
 W_2((g,g'),(n,(sn+√(1-s²)n')/√2)) ≤ ε_2, |E p g_+ - s/√2| ≤ ε_2, E e ≤ ε_2,
 p+e ≥ K(g+γμ)-θ with random variables μ, θ, E θ² ≤ ε_2, E μ² ≤ C, |E g_+μ - E p g'| ≤ ε_2 (if γ ≠ 0), and, if γ > 0, μ ≥ -θ' with E θ'² ≤ ε_2.
Proof. Otherwise there is a sequence with ε_2 → 0. We first take the limit and then multiply by g_+, because E eg_+ need not be small. Along a subsequence (p,g,g',μ) converges weakly in law and s converges; e, θ, θ' → 0 in probability. (g,g') converges in W_2; p, μ are bounded in L², so the moments E p g_+, E p g', E g_+μ converge. In the limit p ≥ K(g+γμ), p ≥ 0, E p² ≤ 1. Multiply by g_+ ≥ 0:
 s/√2 = E p g_+ ≥ K(E g_+²+γE g_+μ) = K(½+γE p g').  (2)
γ ≤ 0: p ≥ 0 gives E p g' ≤ (E p²)^{1/2}(E g'_+²)^{1/2} ≤ ½, so 1/√2 ≥ s/√2 ≥ Kq/2, against K > √2/q.
γ > 0: μ ≥ 0, so p ≥ Kg_+ and E p g' = E g_+μ ≥ 0. (2) says K ∈ F(γ) (K ≤ √2 from p ≥ Kg_+), against K > K_+ = max F(γ). ∎

**Proposition 2.** Let c_0 > 0, Λ, T ≥ 1. There is κ = κ(γ,K) > 0, free of c_0, Λ, T, such that e.l.: for all t ≤ T such that x exists on [0,t], |x|² ≤ ΛS on [0,t] and u(t) ≥ c_0,
 S^{-1}Σ_i log_+(x_i(t)/a) ≥ κu(t).  (3)

Proof of the Theorem from Proposition 2. By Jensen (log(1+·) concave) and log_+(s/a) ≤ log(1+s/a): S^{-1}Σlog_+(x_i/a) ≤ log(1+S^{-1}Σx_i/a). So (3) gives
 N'(t) = S^{-1}Σx_i(t) ≥ a(e^{κu(t)}-1) ≥ a(e^{κN(t)}-1).  (4)
*Start.* For t with x on [0,t], sum the identity before (1) over i. As r ≥ 0, N ≤ u and ‖G‖ ≤ 3 (e.l.): S^{-1}Σ_i log(x_i(t)/x_i(0)) ≥ -N-3Ku ≥ -(1+3K)u(t). By Jensen and x(0) ≥ a, N'(t) ≥ a e^{-(1+3K)u(t)}. (5)
u is nondecreasing, as X is nondecreasing in each coordinate. Let a_1 = a e^{-(1+3K)} ≤ 1. If u(1) ≤ 1, then N' ≥ a_1 on [0,1] by (5), so u(1) ≥ N(1) ≥ a_1. So in each case u(t) ≥ a_1 for t ≥ 1.
*End.* Take c_0 = a_1 in Proposition 2. By (4), for t ≥ 1: N' ≥ a_2 := a(e^{κa_1}-1) > 0, so N(2) ≥ a_2. For t ≥ 2, N' ≥ a(e^{κN}-1), so x cannot exist with |x|² ≤ ΛS up to
 T_0 := 2+(1/a)∫_{a_2}^∞ dy/(e^{κy}-1) = 2-log(1-e^{-κa_2})/(aκ) < ∞.
T_0 does not depend on Λ. Apply Proposition 2 with T = T_0+1. (If the solution ends at T* ≤ T_0, then |x| → ∞ there, so ΛS is exceeded before T*.) ∎

## 2. Proof of Proposition 2
Call t *admissible* if t ≤ T, x exists on [0,t] and |x|² ≤ ΛS on [0,t].

**Lemma 3.** For ε > 0 there is a grid scheme x̂ as in [C, (1)], with M, ϖ, ϑ depending on Λ, T, ε only, such that e.l. for all admissible t at once: |X(t)-X̂(t)| ≤ ε√S, X̂(t) = ϑΣ_{m: t_m<t} x̂(t_m).
Proof. This is the proof of [C, Proposition 1] with B = Λ. There the auxiliary system x̃, the deterministic function a(t) and the deterministic time τ_* do not refer to x, and the exceptional events are defined by G, r, x(0) only. So one event serves all admissible t. The comparison (6) there is a pathwise Gronwall estimate that uses |x|² ≤ ΛS on [0,t] only, so e.l. for all admissible t ≤ τ_*:
 ∫_0^t|x-x̃|² ≤ 2ϵ'S, ϵ' = c_2/(1+M).
If τ_* < T, then e.l. τ_* is not admissible: otherwise ∫_0^{τ_*}|x-x̃|² ≥ cS/(1+M), as shown there, a contradiction for small c_2. The admissible times form an interval that starts at 0. So e.l. all admissible t satisfy t ≤ τ_*, and there a = 1. Hence |X(t)-∫_0^tx̃| ≤ (2ϵ'T)^{1/2}√S, and |x̃-x̂| ≤ C_{M,T}ϑ√S, |x̂| ≤ R_M√S give the claim, with c_2 small, then M, ϖ, then ϑ. ∎

*Conclusion.* X̂(t) takes at most T/ϑ+1 values X̂_m. Query the grid vectors x̂(t_0), x̂(t_1), … and after them k_m := (ζ_{X̂_m})_+ for all m; these are adapted vectors, finitely many. By [C, Lemma 3] e.l. for all m, with errors ≤ ε in the natural scale,
 GX̂_m = ζ_{X̂_m}+γ mem_{X̂_m}, k_m·mem_{X̂_m} = X̂_m·ζ_{k_m} (an identity), and the empirical law of (ζ_{X̂_m},ζ_{k_m})_i is close to the Gaussian law with the Gram matrix of (X̂_m,k_m)/S.
Let t be admissible, u(t) ≥ c_0, X̂_m = X̂(t), û = |X̂_m|/√S; |û-u| ≤ ε ≤ c_0/2, so û ≥ u/2. Let i be uniform on {1..S} and
 p = (X̂_m)_i/û, g = (ζ_{X̂_m})_i/û, g' = (ζ_{k_m})_i/û, μ = (mem_{X̂_m})_i/û (for γ = 0 put μ = 0; the relation for μ in Lemma 1 is then not needed), e = e_i(t)/û, s = √2 E p g_+.
Then p ≥ 0, E p² = 1, E g² ≈ 1, E g'² = |k_m|²/(û²S) ≈ ½, E gg' ≈ X̂_m·k_m/(û²S) = s/√2, 0 ≤ s ≤ 1+small (replace by 1 if larger). For γ ≠ 0, |γ||mem| ≤ |GX̂_m|+|ζ_{X̂_m}|+small ≤ 5|X̂_m|, so E μ² ≤ C(γ). (1) gives p+e ≥ K(g+γμ)-θ with E θ² ≤ (Cε/c_0)². If γ > 0, mem of a combination of the x̂(t_m) with nonnegative coefficients is ≥ 0 up to ε√S [C, Lemma 4], so μ ≥ -θ'. All errors are ≤ ε_2 if ε is small, depending on c_0 and ε_2. So Lemma 1 forces E e > ε_2, that is S^{-1}Σe_i > ε_2û ≥ (ε_2/2)u. This is (3) with κ = ε_2/2. ∎
(Lemma 1 is used with the constant C = C(γ) for E μ², so ε_2 depends on γ, K only.)

## 3. Scope
- K > K_+(γ) strictly. At K = √2/(1+γ), γ ≤ 0, only the bound C_1(1+log Λ) of [C] is known.
- Λ is fixed before S → ∞. T_0 is not explicit (compactness in Lemma 1).
- Not covered: a solution that ceases to exist in finite time for a fixed S; γ > 0 with K ≤ K_+(γ).
- No condition on |r| from below: r = 0 is allowed.
