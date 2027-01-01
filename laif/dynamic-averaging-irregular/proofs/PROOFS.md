# Dynamic averaging on non-regular graphs: mean profile plus fluctuation

[1] is arXiv:2302.12201, as on the main page.

## 0. Setting

G is a connected simple graph with n >= 3 vertices, m edges, degrees d_v, maximum degree Δ, diameter diam.
Edge probabilities p_e > 0 on E with Σ p_e = 1, p_min = min p_e. For e = {u,v}: b_e = e_u - e_v, and δ_e(x) = x_u - x_v.
Balancing parameter β in (0,1], A_e = I - (β/2) b_e b_e^T (β = 1 is plain averaging).
L = Σ p_e b_e b_e^T, λ₂ its smallest nonzero eigenvalue, L⁺ its pseudoinverse, R(u,v) = (e_u-e_v)^T L⁺ (e_u-e_v), r_e = R(u,v) for e = {u,v},
r* = max r_e, R_max = max R. Always p_e r_e <= 1 (the edge itself is a path), so r* <= 1/p_min, and R(u,v) <= r* dist(u,v).
π_v = ½ Σ_{e∋v} p_e, so Σ π_v = 1. π_max, π_min are its extremes. X_t is the load minus its average, X_0 = 0. Gap = max - min.
Another start adds the term P_t X_0 in (2) below, which tends to 0 in L², so all statements on limits hold for every start.

One step: draw e ~ p, place tokens, then apply A_e.
* **Rule A (attached arrivals, ABal).** One token goes to a fair random endpoint of e.
* **Rule B (independent arrivals, SBal with one edge per step).** M >= 1 tokens go to independent uniform vertices, independent of e.

**Models.** (E) is rule A with p_e = 1/m. (V) is rule A with p_{ij} = (1/n)(1/d_i + 1/d_j), i.e. uniform vertex, uniform incident edge (ABal(D_A(G),β) of [1]).
For β = 1, A_e e_u = A_e e_v = ½(e_u+e_v), so "token to i", "token to a fair endpoint" and "half to each" are the same process for divisible load.

**Rounding.** In the discrete process of [1] the amount sent over e is rounded to one of the two neighbouring integers, with the right conditional mean.
This adds ρ b_e, where given the past, e and the token, ρ has mean 0 and lies in an interval of length 1. All results below hold for divisible load and for this discrete process.

Two facts used throughout.
(F1) 0 <= L <= 2I, since b_e b_e^T <= 2I.
(F2) If r sums to 0 and Ly = r, then |y_u - y_v| <= ½‖r‖₁ R(u,v). Indeed y_u - y_v = Σ_w r_w ψ_w with ψ = L⁺(e_u-e_v). By the maximum principle ψ has its maximum at u and its minimum at v, so its range is R(u,v).

## 1. The mean profile

**Lemma 1.** Rule A: let y¹ be the zero-sum solution of L y¹ = 2(π - 1/n), and y = y¹/β. Then E X_t = y - (I - βL/2)^t y, so E X_t -> y and ‖E X_t - y‖₂ <= (1-βλ₂/2)^t ‖y‖₂. Rule B: E X_t = 0 for all t.

*Proof.* A_e is independent of X_t. Rule A: the mean of A_e(token), given e, is A_e ½(e_u+e_v) = ½(e_u+e_v), because b_e ⟂ e_u+e_v. Hence E X_{t+1} = (I-βL/2) E X_t + π - 1/n, with fixed point y; use (F1).
Rule B: the centred arrival has mean 0 and is independent of A_e, so E X_{t+1} = (I-βL/2) E X_t. Rounding has mean 0. ∎

Explicitly, with unit-conductance Laplacian L_G:
* (E): L_G y¹ = d - 2m/n.
* (V): Σ_{j~v} c_{vj}(y¹_v - y¹_j) = Σ_{j~v} 1/d_j - 1 = Σ_{j~v}(1/d_j - 1/d_v), where c_{ij} = 1/d_i + 1/d_j.

**Corollary 2.** Rule A: liminf_t E Gap(X_t) >= gap(y) = gap(y¹)/β. (Jensen: gap is convex.)

**Corollary 3 (when the profile is flat).** y = 0 iff Σ_{e∋v} p_e = 2/n for every v. In (E) and in (V) this happens iff G is regular.
*Proof.* y = 0 iff π = 1/n. (E): π_v = d_v/2m. (V): π = 1/n iff Σ_{j~v} 1/d_j = 1 for all v. At v of maximum degree, each term is >= 1/d_v, so all neighbours have degree d_v; by connectivity G is regular. ∎

## 2. Lower bounds

**Theorem 1 (model E, gap n²).** For N >= 2 join the end of a path with N vertices to a corner of a ladder with N rungs. Then n = 3N, Δ <= 3, m = 4N-2, all edges have p_e = 1/m (the largest possible p_min for m edges), and
 liminf_t E Gap(X_t) >= (n² - 9)/(27β).

*Proof.* Let v_1,...,v_N be the path, v_N joined to the ladder, a = 2m/n = 8/3 - 4/(3N). Summing L_G y¹ = d - a over v_1..v_k (k < N) gives the flow over v_k v_{k+1}:
y¹(v_k) - y¹(v_{k+1}) = (2k-1) - ka = -1 - k(2N-4)/(3N).
So y¹(v_N) - y¹(v_1) = (N-1) + (N(N-1)/2)(2N-4)/(3N) = (N²-1)/3 = (n²-9)/27. Apply Corollary 2. ∎

**Theorem 2 (model V, gap n).** For K >= 1 take a spine s_0,...,s_{3K}, attach (i mod 3) leaves to s_i for 0 < i < 3K and one leaf to each of s_0, s_{3K}. The spine degrees are 2,3,4,2,3,4,...,2. This is a tree with n = 6K+3, Δ = 4, p_min = 7/(12n), and
 liminf_t E Gap(X_t) >= (n-3)/(630β).
Since a tree has n-1 edges, p_min <= 1/(n-1) for every edge distribution, so p_min here is the best possible up to a factor 12/7 + o(1).
Moreover, for β = 1 the gap is at least n/1300 with probability 1 - o(1) as n -> ∞, for all t >= t_0(n).

*Proof.* On a tree put y¹_v - y¹_j = (d_v-d_j)/(d_v+d_j) across each edge; this is consistent. Then c_{vj}(y¹_v-y¹_j) = 1/d_j - 1/d_v, so it solves the equation for (V). From degree 2 to 3 to 4 to 2, y¹ changes by 1/5 + 1/7 - 1/3 = 1/105. Hence y¹(s_{3K}) - y¹(s_0) = K/105 = (n-3)/630.
p on edges: 3-4 gives 7/(12n), 4-2 gives 3/(4n), 2-3 gives 5/(6n), leaf edges at least 5/(4n). The last claim follows from Theorem 5(i): here D <= 1, σ r* <= 8 and σR_max = O(n) (Lemma 4), so s_{3K} and s_0 differ from y by O(√n log n) with probability 1-o(1), once the initial term of (2) has decayed. ∎

**Consequence.** For regular graphs the gap is O(√n log n). For attached arrivals a lower bound on p_min alone is not sufficient for this: with p_min of order 1/n and Δ = 4, the gap in ABal(D_A(G),β) is of order n. For independent arrivals it does carry over (Theorem 6).

## 3. The worst mean profile

**Theorem 3.** (a) Any p, rule A: gap(y¹) <= 2R_max <= 2 diam/p_min.
(b) Model E: gap(y¹) <= 2m(n-1) for every graph, so O(Δn²). This is sharp up to constants: for bounded degree by Theorem 1, and for every n >= 8 and max(4,√n) <= k <= n/2 by the clique K_k joined to a path with n-k vertices, where gap(y¹) >= nm/64. With k = ⌊n/2⌋ this is of order n³, the maximum over all graphs.
(c) Model V: gap(y¹) <= √1.5 · n < 1.23 n for **every** graph, of any degrees. This is sharp up to a constant by Theorem 2.

*Proof.* (a) (F2) with ½‖2(π-1/n)‖₁ <= 2, and R(u,v) <= dist/p_min. (b) Upper: (a) with p_min = 1/m. Lower: let N = n-k, a = 2m/n; then m = k(k-1)/2 + N and a - 2 = k(k-3)/n. As in Theorem 1, y¹(v_N) - y¹(v_1) = Σ_{j<N} (ja - 2j + 1) = (N-1)(1 + N k(k-3)/(2n)). With N >= n/2, N-1 >= 3n/8 and k(k-3) >= k²/4 this is >= 3nk²/128. As m <= k²/2 + n <= 3k²/2, it is >= nm/64.
(c) is part of the next lemma. ∎

**Lemma 4 (model V, all graphs).** Let R^c = R/n be the resistance for conductances c_{ij} = 1/d_i+1/d_j. Then R^c(u,v) <= 1.5n; gap(y¹) <= √1.5 n; D := max_e |δ_e(y¹)| <= √(Δn/2), and D < 1 on trees; π_max <= (1+Δ)/(2n), π_min >= 1/(2n); π_max R_max <= 1.5Δn and π_max r* <= Δ²/2.

*Proof.* On a shortest path, every vertex of G is adjacent to at most 3 path vertices, so the degrees on the path sum to at most 3n. An edge has resistance d_id_j/(d_i+d_j) <= (d_i+d_j)/4, so the path has resistance at most ½·3n.
Put g_{vj} = 1/d_j - 1/d_v, an antisymmetric flow with divergence L^c y¹, L^c = nL. The energy 𝓔 = y¹ᵀL^c y¹ = Σ_e g_e δ_e(y¹) <= (Σ g_e²/c_e)^{1/2} 𝓔^{1/2}, so 𝓔 <= Σ g_e²/c_e <= Σ c_e = n. Then (y¹_u-y¹_v)² <= R^c(u,v) 𝓔 <= 1.5n².
For an edge, R^c <= 1/c_e <= Δ/2, which gives D² <= Δn/2. On trees see Theorem 2. The bounds on π follow from π_v = (1+Σ_{j~v}1/d_j)/(2n), and then π_max R_max <= (1+Δ)/(2n) · 1.5n² <= 1.5Δn, π_max r* <= (1+Δ)/(2n) · nΔ/2 <= Δ²/2. ∎

## 4. Upper bound: profile plus fluctuation

Put
* rule A: σ = π_max, D = max_e |δ_e(y¹)|;  rule B: σ = M/n, D = 0, y = y¹ = 0;
* Λ = 1 + σr* + D.

**Decomposition.** Let h be the centred arrival after balancing, plus (A_e - I)y, plus rounding. Then X_t - y obeys W ↦ A_e W + h. By linearity
 X_t = y - P_t y + W_t,  P_t = A_{e_t}...A_{e_1},  W_0 = 0,  W_{t+1} = A_{e_{t+1}} W_t + h_{t+1}.   (2)
Given the past, h has mean 0 (Lemma 1). Each A_e has nonnegative entries and row sums 1, so gap(P_t y) <= gap(y). Also E‖P_tᵀθ‖² <= (1-βλ₂/2)^t‖θ‖² for zero-sum θ, and the same for P_t, because ‖A_eθ‖² = ‖θ‖² - β(1-β/2)δ_e(θ)² and β(1-β/2) >= β/2. So P_t y -> 0 in L².

**Lemma 5 (moment generating function).** Let Φ(θ) = (1/β)[4σ θᵀL⁺θ + 4(1+σr*+D²)‖θ‖²]. For zero-sum θ with τ := ‖θ‖₁ <= 1/(8Λ): E exp⟨θ,W_t⟩ <= exp Φ(θ) for all t.

*Proof.* Induction on t. A_e keeps the sum and does not increase ‖·‖₁, so A_eθ is admissible. Write δ_e = δ_e(θ), δ_e' = δ_e(L⁺θ), 𝓔 = Σ p_eδ_e².

*Noise, rule A.* A_e(token) = ½(e_u+e_v) ± ½(1-β)b_e with a fair sign. So ⟨θ,h⟩ = s_e - ½δ_e δ_e(y¹) ± ½(1-β)δ_e + ρδ_e, with s_e = ½(θ_u+θ_v). By Hoeffding's lemma, first over ρ given everything else and then over the sign, the last two terms contribute at most exp(δ_e²/8 + δ_e²/8).
*Noise, rule B.* ⟨θ,h⟩ = ⟨A_eθ, tokens - M/n⟩ + ρδ_e. For zero-sum x with ‖x‖_∞ <= 1, (1/n)Σ e^{x_v} <= 1 + ‖x‖²/n, so the tokens contribute at most exp(M‖A_eθ‖²/n) <= exp(σ‖θ‖²).

The edge e is independent of the past, so E exp⟨θ,W_{t+1}⟩ <= exp(Φ(θ)) Σ_e p_e e^{Y_e}, where
Y_e = N_e + Φ(A_eθ) - Φ(θ), with N_e = s_e - ½δ_eδ_e(y¹) + ¼δ_e² (rule A), N_e = σ‖θ‖² + δ_e²/8 (rule B).
We show Σ p_e e^{Y_e} <= 1. Let K = 4(1+σr*+D²), so K <= 4Λ². Since A_eθ = θ - (β/2)δ_e b_e,
Φ(A_eθ) - Φ(θ) = -4σδ_eδ_e' + σβ r_eδ_e² - K(1-β/2)δ_e².
So Y_e <= N'_e + Q_e - Z_e, where N'_e = s_e - ½δ_eδ_e(y¹) or σ‖θ‖², Q_e = ¼δ_e² - 4σδ_eδ_e' + σr_eδ_e², and Z_e = (K/2)δ_e². (This uses β <= 1 and K(1-β/2) >= K/2; replacing Y_e by the right-hand side only increases it.)

*Means.* Σp_eδ_eδ_e' = θᵀLL⁺θ = ‖θ‖². In rule A, Σp_e s_e = ⟨π,θ⟩ and ½Σp_eδ_eδ_e(y¹) = ½θᵀLy¹ = ⟨π,θ⟩, which cancel. So the mean of the bound is at most
 (rule A) -4σ‖θ‖² + (¼ + σr* - K/2)𝓔;  (rule B) the same plus σ‖θ‖².
*Squares.* |δ_e| <= τ, and |δ_e'| <= ½τ r* by (F2). So |Q_e| <= τ|δ_e|(¼ + 3σr*) <= 3Λτ|δ_e|. Also Σp_e s_e² <= ½Σp_e(θ_u²+θ_v²) = Σπ_vθ_v² <= σ‖θ‖². With (a+b+c+d)² <= 4(a²+b²+c²+d²), the mean square is at most
 (rule A) 4σ‖θ‖² + [D² + 36Λ²τ² + K²τ²]𝓔;  (rule B) 4σ²‖θ‖⁴ <= (1/16)σ‖θ‖² in place of 4σ‖θ‖², because σ <= σr* <= Λ (Σp_er_e = n-1 gives r* >= 1) and ‖θ‖² <= τ² <= 1/(64Λ²).
As τ² <= 1/(64Λ²): 36Λ²τ² <= 0.5625, and K²τ² <= K·4Λ²/(64Λ²) = K/16.
*Sum.* The ‖θ‖² terms total <= 0 in both rules. The coefficient of 𝓔 is at most 0.8125 + σr* + D² - (7/16)K = 0.8125 - 1.75 - 0.75(σr*+D²) < 0.
*Size.* The upper bound for Y_e is at most ½τ + ½Dτ + 3Λτ² <= 1/16+1/16+3/64 < 1 in rule A and σ/(64Λ²) + 3/64 < 1 in rule B. Since e^y <= 1+y+y² for y <= 1, Σp_ee^{Y_e} <= 1. ∎

**Theorem 5.** Let V(u,v) = (1/β)[4σR(u,v) + 8(1+σr*+D²)]. For all t:
 (i) P(|⟨e_u-e_v, W_t⟩| >= s) <= 2 exp(-min(s²/(4V(u,v)), s/(32Λ))).
 (ii) E Gap(W_t) <= F := 6√(σR_max log n/β) + 40Λ (log n)/√β.
 (iii) E Gap(W_t) <= F' := C[√(σr*n/β) + Λ(log n)²/√β], C universal.
 (iv) E Gap(X_t) <= 2gap(y) + min(F,F') for all t, and limsup_t E Gap(X_t) <= gap(y) + min(F,F').

*Proof.* θ = λ(e_u-e_v) with 0 < λ <= 1/(16Λ) gives E e^{λ⟨e_u-e_v,W⟩} <= e^{λ²V}. Markov with λ = min(s/2V, 1/16Λ) gives (i).
For a maximum of N such variables with V <= V₀, E max <= (log N)/λ + λV₀, and λ = min(√(log N/V₀), 1/16Λ) gives E max <= 2√(V₀ log N) + 16Λ log N. (3)
(ii) N <= n² and V₀ <= (1/β)(4σR_max + 8Λ²): 2√(2V₀ log n) <= 6√(σR_max log n/β) + 8Λ√(log n/β), using 2√8 < 6; add 32Λ log n and use log n >= 1.
(iii) Let S_j be a maximal set with pairwise distances > n4^{-j}, S_0 a single vertex, up to J = O(log n) with S_J = V. If |S_j| >= 2, the balls of radius n4^{-j}/2 around S_j are disjoint and each holds more than n4^{-j}/2 vertices by connectivity, so |S_j| <= 2·4^j. Link each vertex of S_j to a nearest vertex of S_{j-1}, at distance <= 4n4^{-j}, where R <= 4r*n4^{-j}. Apply (3) with absolute values (2|S_j| variables) at each level and sum: Σ_j √(σr*n4^{-j}(j+1)/β) = O(√(σr*n/β)) and Σ_j Λ(j+1)/√β = O(Λ log²n/√β). The gap is at most twice the sum over levels.
(iv) is (2) with gap(P_ty) <= gap(y) and P_ty -> 0. ∎

**Theorem 6 (independent arrivals: the regular-graph bound carries over).** Rule B, any connected G, any p, M tokens per step, all t:
 E Gap(X_t) <= 6√(M R_max log n/(nβ)) + 40(1 + M r*/n)(log n)/√β.
 In terms of p_min, R_max <= diam/p_min and r* <= 1/p_min. So for M = 1 and p_min >= c/n the gap is O(√(diam·log n/(cβ)) + (1+1/c)(log n)/√β), and by (iii) also O_c(√n/√β).
 For the distribution D_A(G) of model V on an arbitrary graph, M = 1: E Gap <= 8√(n log n/β) + 40(1+Δ/2)(log n)/√β, with no regularity. 
*Proof.* Theorem 5 with y = 0, D = 0, σ = M/n. For D_A(G), σR_max <= 1.5n and σr* <= Δ/2 by Lemma 4; 6√1.5 < 8. ∎

**Theorem 7 (attached arrivals).** Limsup over t, C universal:
 * (V), every graph: E Gap <= 1.23n/β + C β^{-1/2}[√(Δn log n) + (√(Δn) + Δ²) log n]. Over graphs of maximum degree at most a constant Δ >= 4 the worst case is therefore Θ(n) (fixed β).
 * (V), trees: E Gap <= gap(y) + C_Δ√n/√β.
 * (E), every graph: E Gap <= gap(y) + Cβ^{-1/2}[√(ΔR^G_max log n) + (Δ + D) log n], R^G the unit-resistance metric, D <= 2m. Worst cases for fixed β: Θ(n²) over graphs of maximum degree at most a constant Δ >= 3, Θ(nm) over graphs as in Theorem 3(b), Θ(n³) over all graphs.
 * Any p with Σ_{e∋v}p_e = 2/n for all v: y = 0, σ = 1/n, and the bounds of Theorem 6 with M = 1 hold, in terms of R_max and r*, or of p_min. So **equal vertex activity**, not regularity, is the sufficient condition for attached arrivals.
*Proof.* Theorem 5 with Lemma 4; in (E), σR = (Δ/2m)·mR^G = ΔR^G/2 and r_e^G <= 1. For trees in (V), D < 1 and F' applies. In (E), D <= 2m by (F2) with r_e <= m, and the fluctuation is O(nm) since log n <= n and Δ, R^G_max <= n. ∎

**Which assumption decides.** For bounded degree, fixed β and c/n <= p_e <= C/n for all edges, rule A satisfies the regular-graph bound O(√n polylog n) if and only if gap(y) = O(√n polylog n). "If": here σ = π_max <= ΔC/(2n) and r* <= n/c, so σr* and σR_max/n are bounded by constants depending on c, C and Δ, and D <= gap(y¹); use Theorem 5. (For (E) and (V) the condition on p_e holds on graphs of bounded degree.) "Only if": Corollary 2. A bound on p_min alone is not enough (Theorem 2). With a bounded number of tokens at uniform vertices, independent of the edge, one edge per step and p_min >= c/n, the bound always holds (Theorem 6).

**Proposition 8 (SBal with random matchings, second moment).** Let each step use a random matching 𝓜, i.i.d. over steps, independent of the M uniform arrivals, with A = I - (β/2)Σ_{e∈𝓜}b_eb_e^T, p_e = P(e∈𝓜), L = Σp_eb_eb_e^T connected, rounding independent over edges, and Σ_f |Cov(1_e,1_f)| <= κp_e for every e. Then E X_t = 0 and
 Var(X_t(u)-X_t(v)) <= (1/β)[(M/n)(R(u,v) + 1 + κr*) + 1] for all t.
For matchings built from local marks on a graph of bounded degree, κ = O_Δ(1).
*Proof.* Let T(θ) = aθᵀL⁺θ + k‖θ‖², a = M/(nβ), kβ = (M/2n)(1+κr*) + ½. With L_𝓜 = Σ_{𝓜}b_eb_e^T, E θᵀL_𝓜L⁺L_𝓜θ = θᵀLθ + Σ_{e,f}Cov(1_e,1_f)δ_eδ_f b_eᵀL⁺b_f <= (1+κr*)𝓔, as |b_eᵀL⁺b_f| <= r* and |δ_eδ_f| <= ½(δ_e²+δ_f²). So E T(Aθ) - T(θ) <= -aβ‖θ‖² + (aβ²/4)(1+κr*)𝓔 - (kβ/2)𝓔. The arrival noise is at most (M/n)‖θ‖² and the rounding noise at most ¼𝓔. The total is <= 0 by the choice of a, k. By induction E⟨θ,X_t⟩² <= T(θ); take θ = e_u-e_v. For local marks, the covariance vanishes unless e, f are within bounded distance, and |Cov| <= p_e. ∎

## 5. Characterization

**Theorem 9 (variance from below).** Rule A, all pairs u ≠ v:
 liminf_t Var(X_t(u)-X_t(v)) >= (1/β)[½π_min R(u,v) - ½ - D²].
 Rule B: liminf_t Var(X_t(u)-X_t(v)) >= (M/(nβ))(R(u,v) - 2).
*Proof.* S_t(θ) = E⟨θ,W_t⟩² satisfies S_{t+1}(θ) = Σp_eS_t(A_eθ) + E⟨θ,h⟩², since E W_t = 0 and e_{t+1} and the past are independent and h has conditional mean 0 given the past. (For rounding and signs the conditional mean is 0 given e as well, so they only add variance.)
Rule A: E⟨θ,h⟩² >= E(s_e - ½δ_eδ_e(y¹))² >= ½E s_e² - ¼D²𝓔, and E s_e² = Σπ_vθ_v² - ¼𝓔 >= π_min‖θ‖² - ¼𝓔.
Let T(θ) = aθᵀL⁺θ - k‖θ‖² with aβ = ½π_min, kβ = ¼ + ½D². Then E T(A_eθ) - T(θ) >= -aβ‖θ‖² + (kβ/2)𝓔 >= -E⟨θ,h⟩². So S_t(θ) >= T(θ) - E T(P_tᵀθ), and the last term tends to 0. For θ = e_u-e_v, T = aR - 2k. The initial term P_ty in (2) tends to 0 in L², so X and W have the same limits.
Rule B: the noise is at least (M/n)E‖A_eθ‖² = (M/n)(‖θ‖² - β(1-β/2)𝓔) >= (M/n)(‖θ‖² - ½𝓔), since β(1-β/2) <= ½; use aβ = kβ = M/n. ∎

**Theorem 10.** Rule A, β = 1, q = π_min/π_max. There are universal c, C > 0 with
 c·max(gap(y), q^{3/2}√(π_max R_max)) - C(1+π_max r*) <= liminf_t E Gap(X_t) <= limsup_t E Gap(X_t) <= gap(y) + 6√(π_max R_max log n) + 40(1+π_max r*+gap(y)) log n.
 Also liminf_t (E Gap(X_t) + E Gap(X_{t+1})) >= ½, for divisible load and for integer tokens.
 So in model (E), and in model (V), with maximum degree Δ, the long-time average of E Gap is, up to constants depending on Δ and one factor log n,
 **max(1, gap(y), √R^G_max)**, where R^G_max is the largest effective resistance of G with unit resistances.

*Proof.* Upper: Theorem 5 and D <= gap(y).
Lower: E Gap >= gap(y) >= D in the limit. Let u,v attain R_max, and Z = W_t(u)-W_t(v). If π_minR_max <= 8Λ², then q^{3/2}√(π_maxR_max) <= √(π_minR_max) <= 3Λ. Otherwise Theorem 9 gives, for large t, E Z² >= ¼π_minR_max (as ½+D² <= Λ²). Lemma 5 and z⁴ <= 24λ^{-4}e^{λ|z|} with λ = min(V^{-1/2}, 1/(16Λ)) give E Z⁴ <= C max(V², Λ⁴) <= C(π_maxR_max)², since here Λ² <= π_maxR_max/8. By Hölder E|Z| >= (E Z²)^{3/2}(E Z⁴)^{-1/2} >= c q^{3/2}√(π_maxR_max). For mean-zero Z, E|a+Z| >= ½E|Z|, because |a| <= E|a+Z|. So in both cases c q^{3/2}√(π_maxR_max) <= E Gap + CΛ + o(1), and Λ <= 1 + π_maxr* + E Gap + o(1).
For the ½: after a step on {u,v}, both loads are at least min + ½, where min is the old minimum, and a third vertex has load at most the old maximum. So Gap(X_{t+1}) >= ½ - Gap(X_t) for divisible load. With integer tokens, one of two consecutive totals is not divisible by n, and then the gap is at least 1. 
In (E), q >= 1/Δ, π_maxR = (Δ/2m)mR^G, π_maxr* <= Δ/2. In (V), q >= 1/(1+Δ), π_maxr* <= Δ²/2, and R/n is within a factor Δ of R^G, so π_maxR_max is within a factor depending on Δ of R^G_max. The additive constants are absorbed by the ½. ∎

## 6. Limits

* The upper bound in Theorem 10 has a factor log n that the lower bound lacks. Whether it is needed is open. In the upper bound log n multiplies 1 + σr* + D, where D is the largest drop of the profile over one edge, and the resistance term has a factor √log n.
* The constants depend on Δ through q and σr*. For unbounded degree, lower and upper bound need not match, and in (V) the term Δ² log n is useful only for Δ up to about √(n/log n).
* Theorem 10 is for β = 1. The lower bounds on expectations (Corollary 2) and variances (Theorem 9) hold for all β in (0,1].
* For random matchings, this file shows only the flat mean and a pairwise second moment (Proposition 8). Bounds on the expected gap are in [MATCHINGS.md](MATCHINGS.md).
* The bounds are in expectation. Pairwise tails are in Theorem 5(i).
* Constants 1/27, 1/630, 1.23 are not optimized.
* Each step adds the same number of tokens. Time-varying weights w_t in [0,1] are not treated.
