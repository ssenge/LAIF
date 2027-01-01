# Dynamic averaging with random matchings on arbitrary graphs: the expected gap

[1] is arXiv:2302.12201, the source of the model (SBal, D_RM(G), Theorem 3.1).

## 0. Setting

G is a connected simple graph, n >= 3. Each step: (i) m tokens go to independent uniform vertices; (ii) a random matching 𝓜 is drawn, independent of the past and of the tokens; (iii) every edge e={u,v} of 𝓜 moves β(x_u-x_v)/2 from u to v, β in (0,1]. So X' = A(X + tokens) + Σ_{e∈𝓜} ρ_e b_e, with b_e = e_u-e_v and A = I-(β/2)Σ_{e∈𝓜} b_e b_eᵀ.
ρ_e = 0 for divisible load. In the discrete process of [1], given the past, 𝓜 and the tokens, the ρ_e are independent, have mean 0, and each lies in an interval of length 1. All results hold for both processes.

σ = m/n. p_e = P(e∈𝓜) > 0 for all e, p_min = min p_e. L = Σ p_e b_e b_eᵀ, λ₂ its smallest nonzero eigenvalue, L⁺ its pseudoinverse, R(u,v) = (e_u-e_v)ᵀL⁺(e_u-e_v), R_max = max R, r* = max_{uv∈E} R(u,v).
X_t is the load minus its average, X_0 = 0 unless stated. Gap = max-min. log is natural.
For a vector θ: δ_e = θ_u-θ_v, x = ‖θ‖², 𝓔 = Σ p_eδ_e² = θᵀLθ, S₂ = Σ_{e∈𝓜}δ_e² (so E S₂ = 𝓔).

**Matching constant.** κ is the least number >= 0 with
 Var(Σ_e x_e 1[e∈𝓜]) <= κ Σ_e p_e x_e² for all real x. (K)
That is, Cov(1_𝓜) ≼ κ·diag(p). By 2|x_ex_f| <= x_e²+x_f², the condition Σ_f|Cov(1_e,1_f)| <= κ₀p_e of Proposition 8 of [PROOFS.md](PROOFS.md) implies κ <= κ₀. One edge per step has κ <= 1.

**Facts.** For zero-sum θ with ‖θ‖₁ = τ:
* (F1) A is symmetric with nonnegative entries and row sums 1, so Aθ has sum 0, ‖Aθ‖₁ <= τ, and ‖Aθ‖² = x - c S₂ with c = β(1-β/2) >= β/2 (the b_e, e∈𝓜, are orthogonal).
* (F2) |θᵀL⁺b_e| <= ½τ r* for every edge e (maximum principle: L⁺b_e has range R(u,v)).
* (F3) Since 𝓜 is a matching, Σ_{𝓜}|δ_e| <= τ and S₂ <= 2x. Also x <= τ²/2, as positive and negative part both have mass τ/2.
* (F4) θᵀL⁺θ = -½Σθ_uθ_vR(u,v) <= ¼τ²R_max. So x² = (θᵀLL⁺θ)² <= 𝓔·θᵀL⁺θ gives **𝓔 >= max(λ₂x, 4x²/(τ²R_max))**.
* (F5) Σp_eR_e = tr LL⁺ = n-1 and Σp_e = E|𝓜| <= n/2, so r* >= 2(n-1)/n >= 1. Also 1/λ₂ <= tr L⁺ = (1/n)Σ_{u<v}R(u,v) <= nR_max/2, so 2/(λ₂R_max) <= n.
* (F6) Resistances: R_max <= diam/p_min and r* <= 1/p_min.

**Noise.** If ‖θ‖_∞ <= 1, then given 𝓜 and the past, E exp(⟨Aθ, tokens - m/n⟩ + Σρ_eδ_e) <= exp(σ‖Aθ‖² + S₂/8): per token use e^z <= 1+z+z² for z <= 1, and for the rounding Hoeffding's lemma on each edge.

**From exponential moments to the gap.** Suppose E exp(λ⟨e_u-e_v,X_t⟩) <= e^{λ²V} for all u≠v and 0 < λ <= λ_max. Then for γ >= 0 (fewer than n² ordered pairs, λ = min(√(a/V),λ_max)):
 E Gap(X_t) <= 2√(2V log n) + 2log n/λ_max, (G1)
 P(Gap(X_t) > 2√((2+γ)V log n) + (2+γ)log n/λ_max) <= n^{-γ}. (G2)

**Initial load.** With X_0 ≠ 0 of gap K, add the term P_tX_0, P_t = A_t...A_1. By (F1), E‖P_tX_0‖² <= (1-βλ₂/2)^t‖X_0‖². Its expected gap is at most √(2n)K(1-βλ₂/2)^{t/2}, hence at most 1 for t >= 4log(√(2n)K)/(βλ₂). So every bound on the expected gap below holds with +1 after that time. For the bounds with probability 1-n^{-γ}, take t >= 4(log(√(2n)K)+γ log n)/(βλ₂) instead, by Markov's inequality, and add 1 to the gap and n^{-γ} to the probability.

## 1. Every matching distribution

**Theorem A.** For every connected G, every distribution of 𝓜 with p_e > 0 on all edges, all β∈(0,1], m >= 1, t >= 0:
 E Gap(X_t) <= 12 log n·√(m R_max/(nβ)) + 4log n + 2√(log n/β).
In particular E Gap(X_t) <= 12 log n·√(m·diam/(n p_min β)) + 4log n + 2√(log n/β). By (G2) the same order holds with probability 1-n^{-γ}, with constants depending on γ.
No condition on degrees or on the dependence between edges of 𝓜 is needed.

*Proof.* Fix τ with 0 < τ <= min(1,(σR_max)^{-1/2}). Let a(y) = 2σ min(1/λ₂, τ²R_max/(4y)), which is nonincreasing, H(x) = ∫_0^x a, and F(x) = (1/c)(x/8 + H(x)).
Claim: E exp⟨θ,X_t⟩ <= exp F(‖θ‖²) for all t and all zero-sum θ with ‖θ‖₁ <= τ. It is true for t = 0. For the step, Aθ is again admissible, and F is concave and increasing, so F(‖Aθ‖²) <= F(x) - cS₂F'(x) = F(x) - S₂/8 - a(x)S₂. As 𝓜 is independent of the past, conditioning on 𝓜 and using the noise bound gives
 E exp⟨θ,X_{t+1}⟩ <= E exp(σ‖Aθ‖² + S₂/8 + F(‖Aθ‖²)) <= e^{F(x)+σx} E exp(-a(x)S₂).
By (F3), 0 <= a(x)S₂ <= 2x·a(x) <= σR_maxτ² <= 1. For z∈[0,1], e^{-z} <= 1-z/2. So E exp(-aS₂) <= 1-½a(x)𝓔 <= exp(-½a(x)𝓔). By (F4) (with ‖θ‖₁ <= τ) 𝓔 >= max(λ₂x, 4x²/(τ²R_max)), so a(x)𝓔 >= 2σx. This proves the claim.
*Size of F.* With x₀ = λ₂τ²R_max/4, H(x) <= 2σ·(τ²R_max/4)(1+log⁺(x/x₀)), and x/x₀ <= (τ²/2)/x₀ = 2/(λ₂R_max) <= n. For θ = λ(e_u-e_v), take τ = 2λ, x = 2λ². As 1/c <= 2/β, F <= λ²V with V = (1/β)(½ + 4σR_max(1+log n)) <= (1/β)(½+8σR_max log n). This is valid for λ <= λ_max = ½min(1,(σR_max)^{-1/2}).
(G1): 2√(2V log n) <= 2√(log n/β) + 8log n√(σR_max/β) and 2log n/λ_max <= 4log n(1+√(σR_max)). Add, with β <= 1. ∎

*Remark.* Only independence of 𝓜_{t+1} from the past was used, not equal laws. The theorem holds for independent matchings with changing laws if P(e∈𝓜_t) >= p_e for all t, with L built from the p_e.

## 2. Matching distributions with bounded correlation

**Theorem B.** Let κ be as in (K) and s = (1+κ)σr*. For all t
 E Gap(X_t) <= 3√(m R_max log n/(nβ)) + 5√((1+s)log n/β) + 16√(1+s) log n.
For zero-sum θ with ‖θ‖₁ <= 1/(4√(1+s)): E exp⟨θ,X_t⟩ <= exp Φ(θ), Φ(θ) = (1/β)[σθᵀL⁺θ + (5/4+s)‖θ‖²].

*Proof.* Induction on t, with τ = ‖θ‖₁, τ² <= 1/(16(1+s)). Put S = Σ_𝓜δ_e·b_eᵀL⁺θ and Q = zᵀL⁺z, z = Σ_𝓜δ_eb_e. As in Theorem A, E exp⟨θ,X_{t+1}⟩ <= e^{Φ(θ)}E e^Y, where Aθ = θ-(β/2)z gives
 Y = σ‖Aθ‖² + S₂/8 + Φ(Aθ)-Φ(θ) <= σx + S₂/8 - σS + ¼σβQ - (5/4+s)(1-β/2)S₂ <= Z := -σ(S-x) + ¼σQ - hS₂, h = (1+s)/2,
since (5/4+s)/2 - 1/8 = h. We show E e^Z <= 1.
*Means.* E S = θᵀLL⁺θ = x. Write L⁺ = Σ_iψ_iψ_iᵀ. Then E Q = θᵀLL⁺Lθ + Σ_iVar(Σ_𝓜δ_eψ_iᵀb_e) <= 𝓔 + κΣ_ep_eδ_e²b_eᵀL⁺b_e <= (1+κr*)𝓔 <= (1+κ)r*𝓔, using r* >= 1. So E Z <= (s/4-h)𝓔.
*Second moments.* By (K) and (F2), E(S-x)² = Var S <= κΣp_eδ_e²(b_eᵀL⁺θ)² <= ¼κτ²r*²𝓔. As |b_eᵀL⁺b_f| <= r* (Cauchy-Schwarz), 0 <= Q <= r*(Σ_𝓜|δ_e|)² <= r*τ², so E Q² <= r*²τ²(1+κ)𝓔. And S₂ <= τ², so E S₂² <= τ²𝓔. Hence
 E Z² <= 3τ²[¼σ²κr*² + (1/16)σ²r*²(1+κ) + h²]𝓔 <= 3τ²[(5/16)s² + ¼(1+s)²]𝓔 <= [(15/256)s + (3/64)(1+s)]𝓔,
where σr* <= s was used.
*Sum.* E Z+E Z² <= [s/4 + 0.06s + 0.05(1+s) - ½(1+s)]𝓔 <= 0.
*Size.* |S| <= ½r*τ² and x <= ½τ² <= ½r*τ², so Z <= σr*τ²+¼σr*τ² <= 5/64 < 1. Since e^z <= 1+z+z² for z <= 1, E e^Z <= 1.
*Gap.* θ = λ(e_u-e_v), λ <= λ_max = 1/(8√(1+s)), V = (1/β)(σR_max+5/2+2s) <= (1/β)(σR_max + (5/2)(1+s)). In (G1), 2√2 < 3 and 2√5 < 5. ∎

For one edge per step (κ <= 1) this improves Theorem 6 of [PROOFS.md](PROOFS.md) for large m: the term 40(1+m r*/n)log n/√β there is linear in m, here it grows like √m.

## 3. The random matching model of [1]

**Lemma 1.** Let the edges be marked independently with probabilities q_e <= 15/64, and let 𝓜 be the set of marked edges with no marked neighbour. Then κ <= 6, for every graph and with no bound on the degrees.

*Proof.* Let h_a = Σ_{e∋a}q_e, and e~f if they share one vertex. p_e = q_eΠ_{g~e}(1-q_g). For e~f: P(e,f∈𝓜) = 0. For disjoint e≠f: P(e,f∈𝓜) = p_ep_f/Π_{g∈C(e,f)}(1-q_g), with C(e,f) the edges touching both; |C| <= 4. Since 1-Π(1-q_g) <= Σq_g, Cov(1_e,1_f) lies between 0 and c₄p_ep_fΣ_{g∈C(e,f)}q_g, c₄ = (64/49)⁴ < 2.92.
Put y_a = Σ_{e∋a}p_ex_e and ŷ_a = Σ_{e∋a}p_e|x_e|. Diagonal and adjacent pairs contribute Σp_e(1-p_e)x_e² - (Σ_ay_a² - 2Σp_e²x_e²) <= (1+15/64)Σp_ex_e².
In the disjoint pairs, g = {a,w} joins ordered pairs with one edge at a and the other at w, so they contribute at most
 c₄Σ_{g={a,w}}q_g·2ŷ_aŷ_w <= c₄Σ_g q_g(ŷ_a²+ŷ_w²) = c₄Σ_ah_aŷ_a².
Let P_a = Σ_{e∋a}p_e. By Cauchy-Schwarz ŷ_a² <= P_aΣ_{e∋a}p_ex_e². Moreover P_a <= P(exactly one marked edge at a) <= Σ_{e∋a}q_ee^{-(h_a-q_e)} <= h_ae^{-h_a}e^{15/64}. So h_aP_a <= 1.265·max_h h²e^{-h} = 1.265·4/e² < 0.69. Each edge has two ends, so the sum is at most 2·2.92·0.69·Σp_ex_e² < 4.03Σp_ex_e². In total κ < 1.24+4.03 < 6. ∎

**Marking rule.** In [1], G is d-regular, and each vertex marks each incident edge with probability 1/(8d). On a non-regular graph there are two natural readings, and both are covered (d_v the degree, Δ the maximum degree):
 (M1) each vertex uses 1/(8Δ); (M2) vertex v uses 1/(8d_v).
Each gives independent edge marks with q_e <= 1-(7/8)² = 15/64. For regular G both are the model of [1].

**Theorem C (D_RM(G), arbitrary connected G).** For (M1), (M2), and any other independent marking with q_e <= 15/64, for all t:
 E Gap(X_t) <= 3√(m R_max log n/(nβ)) + 5√((1+7m r*/n)log n/β) + 16√(1+7m r*/n) log n,
where R_max <= diam/p_min and r* <= 1/p_min. Explicitly:
 (a) (M1): p_min >= 1/(9Δ), R_max <= 9Δ·Res(G), r* <= 9Δ·Res*(G) <= 9Δ. Here Res, Res* are the largest unit-edge effective resistances over all pairs and over adjacent pairs, as in [1]. So with a universal constant C
 E Gap(X_t) <= C[√(mΔRes(G)log n/(nβ)) + √((1+mΔ/n)log n/β) + √(1+mΔ/n) log n].
 (b) (M2): with H = max_vΣ_{e∋v}q_e <= (1+Δ)/8: R_max <= 13n e^{2.4H} and r* <= 4.3Δe^{2.4H}.
 (c) (M1) or (M2), maximum degree at most a constant Δ: E Gap(X_t) <= C_Δ[√(m Res(G)log n/(nβ)) + √((1+m/n)log n/β) + √(1+m/n) log n]. As Res(G) <= n, this is O_Δ(√(m log n/β) + √(log n/β) + √(1+m/n)log n).

*Proof.* Theorem B with Lemma 1, 1+κ <= 7.
(a) q = 1/(4Δ)-1/(64Δ²) >= 15/(64Δ), and an edge has at most 2Δ-2 neighbours, so p_e >= q(1-2Δq) >= q/2 >= 1/(9Δ). By Rayleigh monotonicity, R <= 9Δ·Res.
(b) For a,b <= 1/8, a+b-ab >= (15/16)(a+b), so q_{uv} >= (15/128)c_{uv}, c_{uv} = 1/d_u+1/d_v. Since 1-q >= e^{-1.2q} for q <= 15/64, p_e >= q_ee^{-1.2(h_u+h_v)} >= (15/128)e^{-2.4H}c_e. For conductances c_e the largest resistance is at most 1.5n (Lemma 4 of [PROOFS.md](PROOFS.md): the degrees on a shortest path sum to at most 3n, and 1/c_{uv} <= (d_u+d_v)/4), and 1/c_e <= Δ/2. Also h_v <= (1/8)(1+Σ_{j~v}1/d_j) <= (1+Δ)/8.
(c) From (a). For (M2), p_e >= (15/128)e^{-2.4H}·2/Δ with H <= (1+Δ)/8, so again R_max <= C_ΔRes(G) and r* <= C_Δ. ∎

**Comparison with Theorem 3.1 of [1].** For a d-regular graph the theorem there reads, in expectation,
 O(log n(1+√((m/n)·t*_hit/n)) + √((log n/β)(m/n)T(G))), T(G) = min(t_hit log n/n, √(d/λ), 1/λ),
with λ the second smallest eigenvalue of the normalized Laplacian (the scaling used in its Lemma 3.12). Theorem C gives each term:
* r* <= 9dRes* <= 18 t*_hit/n, by the commute time identity t(u,v)+t(v,u) = nd·Res(u,v).
* R_max <= 72T(G). Indeed R_max <= 9dRes(G) <= 18t_hit/n <= 18 t_hit log n/n. Next, R_max <= 2/λ₂ <= 18/λ, as λ₂ >= dλ/(9d). Last, let ρ = Res(u,v) = Res(G), L_G the unit Laplacian, f = L_G⁺(e_u-e_v). Then f_u-f_v = ρ, so |f| >= ρ/2 at u or v, say at u. Since |f_u-f_w| <= Res(u,w) <= dist(u,w), |f| >= ρ/4 on the at least ρ/4 vertices at distance <= ρ/4 from u (there are enough since diam >= ρ). So ρ³/64 <= ‖f‖² and dλ‖f‖² <= fᵀL_Gf = ρ, which gives dρ <= 8√(d/λ).
* The remaining √(log n/β) is a rounding term, which appears in Lemma 3.3 of [1] and not in the displayed theorem. It is absorbed by the other terms if m >= n or β >= 1/log n. The remaining √(σr*log n/β) is at most √(σR_max log n/β).

So, if m >= n or β >= 1/log n, the bound of Theorem C is at most of the order of Theorem 3.1 for regular graphs, where the first entry of T(G) is used without its factor log n, and the same expression in (R_max, r*) holds on every connected graph.

**The expectation of [1].** The statement "our results carry over to arbitrary graphs, provided that there exists a lower bound on p_min" is confirmed for SBal with random matchings, in expectation and with high probability, in this sense: for every connected graph and D_RM under (M1) or (M2), Theorem C gives the bound of Theorem 3.1 with T(G) replaced by R_max <= diam/p_min and t*_hit/n replaced by r* <= 1/p_min, plus the rounding term √(log n/β). For any other law of the matching (independent over steps and of the arrivals) it holds with at most one further factor √log n in the main term (Theorem A). This concerns arrivals that are independent of the matching. For attached arrivals (ABal) a bound on p_min alone is not sufficient (Theorem 2 of [PROOFS.md](PROOFS.md)).

## 4. Lower bound

**Theorem D.** X_0 = 0, any matching distribution with all p_e > 0.
 (i) liminf_t Var(X_t(u)-X_t(v)) >= (m/n)(R(u,v)/β - 2) for all u≠v.
 (ii) If σR_max >= 4(1+(1+κ)σr*), then liminf_t E Gap(X_t) >= (1/600)√(m R_max/(nβ)).

So the first term of Theorem B has the right order up to √log n. For D_RM with maximum degree at most a constant Δ, p_e <= q_e < 1/4 gives R_max >= 4Res(G), and the order √(mRes(G)/(nβ)) is attained whenever (m/n)Res(G) >= C_Δ(1+m/n). On paths and cycles with m = n this is √(n/β), against the upper bound O(√(n log n/β)+log n).

*Proof.* (i) S_t(θ) = E⟨θ,X_t⟩² satisfies S_{t+1}(θ) >= E S_t(Aθ) + σE‖Aθ‖², since centred tokens have covariance m(I/n-J/n²) and the rounding has conditional mean 0. Let T(θ) = (σ/β)θᵀL⁺θ - σ‖θ‖². As Q >= 0, E T(Aθ)-T(θ) >= -σx + σc𝓔 = -σE‖Aθ‖². So S_{t+1}-T >= E(S_t-T)(Aθ), and by induction S_t(θ) >= T(θ) - E T(A_1...A_tθ). The last term tends to 0, as E‖A_1...A_tθ‖² <= (1-βλ₂/2)^t‖θ‖². Put θ = e_u-e_v.
(ii) Let u,v attain R_max and Z = X_t(u)-X_t(v). The assumption gives R_max >= 4r* >= 4, so E Z² >= σR_max/(2β) - o(1). In Theorem B, V <= (1/β)(σR_max+(5/2)(1+s)) <= 2σR_max/β and λ_max^{-2} = 64(1+s) <= 16σR_max/β. With λ = min(V^{-1/2},λ_max) and z⁴ <= 24e^{|z|}: E Z⁴ <= 24λ^{-4}·2e <= 24·256·2e(σR_max/β)² <= 33500(σR_max/β)². By Hölder E|Z| >= (E Z²)^{3/2}(E Z⁴)^{-1/2} >= (8·33500)^{-1/2}√(σR_max/β) - o(1), and 8·33500 < 600². Gap >= |Z|. ∎

## 5. Which condition is needed

* Dependence between edges **within** one matching cannot break the bound by more than √log n in the main term (Theorem A). So no law with P(e∈𝓜) >= p_min, independent over steps and of the arrivals, gives a counterexample beyond that factor.
* Independence **over steps** cannot be dropped. Let G be a cycle with n >= 4 even, let 𝓜_1 be one of its two perfect matchings with probability ½ each, and 𝓜_t = 𝓜_1 for all t. Then P(e∈𝓜_t) = ½ for every e and t, but the pairs of 𝓜_1 never exchange load. The difference D_t of the sums of two such pairs is a mean-zero random walk with variance 4mt/n, so E Gap(X_t) >= E|D_t|/2 -> ∞ like √(mt/n).
* Independence of the **arrivals** cannot be dropped either (attached arrivals, Theorem 2 of [PROOFS.md](PROOFS.md)).

## 6. Limits

* Open: whether the factor √log n between Theorem A and Theorem B is needed for matchings with large κ, and whether the √log n between Theorem B and Theorem D(ii) is needed.
* [1] defines D_RM for regular graphs only. Theorem C covers the readings (M1), (M2) and independent marks with q_e <= 15/64. Other rules need their own κ, or Theorem A.
* In (M2) a vertex with many low-degree neighbours makes p_min exponentially small in its degree. The explicit bounds in (b) then have the factor e^{2.4H}. The bound in terms of R_max and r* is not affected.
* For maximum degree Δ growing with n, (a) has the factor Δ in place of d, so it can be larger than the truth when few vertices have high degree.
* If σR_max is small, the terms √(log n/β) and log n dominate, and no matching lower bound is shown for them.
* The constants (12, 16, 1/600, κ <= 6) are not optimized. In the numerical instances the bounds are far above the simulated gap.
* Each step has the same number m of tokens, at uniform vertices.
