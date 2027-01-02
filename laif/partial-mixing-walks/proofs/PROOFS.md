# Two notions of mixing for k random walks

## 0. Setting and results

Definitions are those of [1]. G is a finite connected simple graph with n ≥ 3 vertices, P the **lazy** walk (stay 1/2, else uniform neighbour), π(v) = deg(v)/2m. Separation: s(t) = max_{x,y}(1 − P^t(x,y)/π(y)). For integers 1 ≤ k̃ < k put δ = k̃/k ∈ (0,1). Both quantities depend on (k̃,k) only through δ:

- t_mix(δ) := t_mix^{(k̃,k)} = inf{t ≥ 1 : s(t) ≤ 1−δ} = inf{t ≥ 1 : P^t(x,y) ≥ δπ(y) for all x,y}.
- t_hit(δ) := t_large-hit^{(k̃,k)} = min{t ≥ 1 : P_u(τ_S ≤ t) ≥ δ for all u and all S with π(S) ≥ 1/4}.

t_cov^{(k)} is the expected cover time of k independent walks from the worst starts, t_cov^{(k)}(π) the one from independent stationary starts. The two sides of the min-max characterization of [1], without their constants, are

- U = U(G,k) = min_{1≤k̃<k} max(t_mix^{(k̃,k)}, t_cov^{(k̃)}(π)). Theorem 4.7: t_cov^{(k)} ≤ 12U.
- L = L(G,k) = max_{1≤k̃<k} min(t_hit^{(k̃,k)}, 1/(k̃π_max)). Theorem 4.8: t_cov^{(k)} ≥ L/16. For regular G, also t_cov^{(k)} ≥ C(η)·L_η with L_η = max_{n^η≤k̃<k} min(t_hit^{(k̃,k)}, (n log n)/k̃).

C, c, c_0, K denote positive universal constants that may change from line to line.

**Theorem 1 (all graphs, n ≥ 3, all 1 ≤ k̃ < k).**
(a) t_hit^{(k̃,k)} ≤ 18·t_mix^{(k̃,k)}.
(b) t_mix^{(k̃,k)} ≤ C·√(k/k̃)·t_hit^{(k̃,k)}. C = 9600 works. For k̃/k ≥ 63/64 even t_mix ≤ 16·t_hit.

**Theorem 2' (an explicit graph on which (b) is sharp).** Let n ≥ 4 and join two cliques A, B on n vertices to a clique C on 4n vertices by one edge each, with different end points in C. Then for all δ = k̃/k with 1/(256n²) ≤ δ ≤ 1/64: t_hit(δ) ≤ 1280·δn² and t_mix(δ) ≥ √δ·n². So t_mix/t_hit ≥ δ^{-1/2}/1280 for all these δ on the same graph.

**Theorem 2 (3-regular graphs; (b) is sharp).** There are c, c_0 > 0 such that for all k̃ < k with δ = k̃/k ≤ c_0 and all large enough n of the form in Section 3 (n ≥ Cδ^{-1}log(1/δ) suffices) there is a connected simple 3-regular graph on n vertices with t_mix^{(k̃,k)} ≥ c√(k/k̃)·t_hit^{(k̃,k)}.

So the two notions are not equivalent up to constants, and for every δ the worst ratio sup_G t_mix(δ)/t_hit(δ) is Θ(δ^{-1/2}), already on cubic graphs. They are equivalent whenever k̃ ≥ εk for fixed ε > 0.

**Theorem 3 (3-regular graphs; gap in the min-max bounds).** Let k and ℓ satisfy C log n ≤ k ≤ n and 1 ≤ ℓ ≤ (k/log n)^{1/3}. For all large n of the form in Section 3 there is a connected simple 3-regular graph on n vertices with

- c·n·k^{-1/3} ≤ t_cov^{(k)} ≤ C·n·(log n/k)^{1/3},
- U ≥ c·ℓ^{1/3}·n·k^{-1/3},
- L ≤ C(n·k^{-1/2} + ℓ² + log n), and L_η ≤ C(n·(log n/k)^{1/2} + ℓ² + log n) for every η.

Consequences for k = n:
- ℓ = ⌊(n/log n)^{1/3}⌋: U/t_cov^{(n)} ≥ c·n^{1/9}(log n)^{-4/9}.
- ℓ = ⌊n^{1/4}⌋: U/t_cov^{(n)} ≥ c·n^{1/12}(log n)^{-1/3} and t_cov^{(n)}/max(L,L_η) ≥ c·n^{1/6}(log n)^{-1/2}. Both bounds are polynomially far from the truth on the same cubic graph.

**Theorem 4 (irregular graphs, maximum degree Θ(√n)).** For all large n of the form N+2+2m with m = ⌊√N/4⌋ and all C log n ≤ k ≤ n there are graphs on n vertices with U/t_cov^{(k)} ≥ c·k^{1/6}(log n)^{-1/2}; for k = n this is n^{1/6−o(1)}.

**Outside facts used.**
(F1) Spectral theorem for reversible chains. Lazy chains have eigenvalues 1 = λ_1 > λ_2 ≥ … ≥ 0.
(F2) Levin, Peres, Wilmer, *Markov Chains and Mixing Times*, Lemma 19.3: reversible chains satisfy s(2t) ≤ 1 − (1 − d̄(t))², where d̄(t) = max_{x,y}‖P^t(x,·) − P^t(y,·)‖_TV ≤ 2d(t). Also s(t+u) ≤ s(t)s(u).
(F3) Cheeger inequality: 1 − λ_2 ≥ Φ²/2.
(F4) For some h ∈ (0,1], every even m ≥ 4 has a connected simple cubic graph H_m on m vertices with |∂S| ≥ h|S| for all |S| ≤ m/2 (random cubic graphs have this with probability bounded below for large m; for the finitely many small m, lower h).
(F5) Electrical networks with unit resistors, lazy walk: the expected number of visits to w, time 0 included, before hitting z is 2deg(w)R(w,z); P_z(τ_y < τ_z^+) = 1/(2deg(z)R(z,y)); E_wτ_z + E_zτ_w = 4|E|R(w,z).

## 1. Upper bounds: proof of Theorem 1

Write ‖·‖ for the norm of L²(π).

**Lemma 1 (from hitting to density).** Let t ≥ 1 and p ∈ (0,1] satisfy P_u(τ_S ≤ t) ≥ p for all u and all S with π(S) ≥ 1/4. Let T = 64t. Then for every u the set L_u = {y : P^T(u,y) < (p/20)π(y)} has π(L_u) < 0.35. Hence P^{2T}(x,y) ≥ 0.00075·p²·π(y) for all x,y.

*Proof.* Suppose π(L) ≥ 0.35 for L = L_u. Put f = 1_L, h = f − π(L), so ‖h‖² ≤ 1/4. Let g = P^T f. Its mean is π(L) and 0 ≤ g ≤ 1, so π(g ≥ 1/10) ≥ (0.35 − 0.1)/0.9 > 0.2777.

*Oscillation.* For s ∈ [T−t, T], |P^s f − P^T f| ≤ Σ_{r=T−t}^{T−1}|P^r(I−P)h|. By Cauchy-Schwarz and max_{0≤λ≤1}λ^r(1−λ) ≤ 1/(r+1),
‖sup_{T−t≤s≤T}|P^s f − P^T f|‖² ≤ t·Σ_r ‖P^r(I−P)h‖² ≤ t²·(63t)^{-2}/4 = 1/(4·63²).
By Chebyshev this supremum exceeds 1/20 on a set of measure at most 400/(4·63²) < 0.0253.

So S = {z : P^s f(z) ≥ 1/20 for all s ∈ [T−t,T]} has π(S) ≥ 0.2777 − 0.0253 > 1/4. By the strong Markov property at τ_S, P^T(u,L) ≥ P_u(τ_S ≤ t)/20 ≥ p/20. But P^T(u,L) < (p/20)π(L) ≤ p/20 by definition of L, a contradiction.

For the last claim, reversibility gives P^{2T}(x,y)/π(y) = Σ_z P^T(x,z)P^T(y,z)/π(z) ≥ (p/20)²·π(L_x^c ∩ L_y^c) ≥ (p²/400)·0.3. ∎

**Proof of (b).** Let t = t_hit(δ). Splitting time into m blocks of length t, P_u(τ_S ≤ mt) ≥ 1 − (1−δ)^m for all u and all S with π(S) ≥ 1/4.

*Case δ ≤ 1/6000.* Take m = ⌈74δ^{-1/2}⌉. Then mδ ≤ 74√δ + δ ≤ 1, so p := 1 − (1−δ)^m ≥ 1 − e^{−mδ} ≥ mδ/2 ≥ 37√δ. By Lemma 1, P^{128mt}(x,y)/π(y) ≥ 0.00075·37²·δ ≥ δ. So t_mix(δ) ≤ 128mt ≤ 128·75·δ^{-1/2}t = 9600δ^{-1/2}t.

*Case 1/6000 ≤ δ ≤ 63/64.* Take m = ⌈ln 64/δ⌉. Then 1 − (1−δ)^m ≥ 63/64, so t_hit(63/64) ≤ mt, and the next case gives t_mix(δ) ≤ t_mix(63/64) ≤ 16mt ≤ 16·(5.16/δ)·t ≤ 6400δ^{-1/2}t, since δ^{-1/2} ≤ 77.5.

*Case ε := 1−δ ≤ 1/64.* First, λ_2^t ≤ ε. Indeed let φ be an eigenfunction for λ_2, with sign chosen so that S = {φ ≤ 0} has π(S) ≥ 1/2, and let x maximise φ (φ(x) > 0). If λ_2 = 0 there is nothing to show. Otherwise optional stopping of the martingale λ_2^{−j}φ(X_j) at t∧τ_S gives φ(x) ≤ λ_2^{−t}φ(x)P_x(τ_S > t), because φ ≤ 0 on S. So λ_2^t ≤ P_x(τ_S > t) ≤ 1 − δ.
Hence the least s_0 ≥ 1 with λ_2^{s_0} ≤ ε³ satisfies s_0 ≤ 3t.
Fix a set A and h = 1_A − π(A), ‖h‖² ≤ 1/4. Let w_j = 2^j s_0. For s ∈ [w_j, 2w_j], |P^s h| ≤ |P^{w_j}h| + Σ_{r=w_j}^{2w_j−1}|P^r(I−P)h|. On [0,λ_2] and for r ≥ w we have λ^r(1−λ) ≤ λ_2^{w/2}·λ^{r−w/2}(1−λ) ≤ λ_2^{w/2}·2/w. So
‖sup_{w_j≤s≤2w_j}|P^s h|‖² ≤ (2λ_2^{2w_j} + 2w_j²·λ_2^{w_j}·4/w_j²)‖h‖² ≤ (10/4)λ_2^{w_j}.
Summing over j, ‖sup_{s≥s_0}|P^s h|‖² ≤ (5/2)Σ_j ε^{3·2^j} ≤ 5ε³. By Chebyshev, S_A = {z : |P^s 1_A(z) − π(A)| ≤ ε for all s ≥ s_0} has π(S_A) ≥ 1 − 5ε > 1/4. So S_A is hit by time t with probability at least 1−ε, and P^{t+s_0}(u,A) ≥ (1−ε)(π(A) − ε) ≥ π(A) − 2ε. As A and u are arbitrary, d(t+s_0) ≤ 2ε. By (F2), s(2(t+s_0)) ≤ 2d̄(t+s_0) ≤ 8ε, so s(4(t+s_0)) ≤ 64ε² ≤ ε. Thus t_mix(δ) ≤ 4(t+s_0) ≤ 16t. ∎

**Proof of (a).** Let t = t_mix(δ), π(S) ≥ 1/4.

*Case δ ≤ 3/4.* P^t(x,S) ≥ δ/4 for every x, so P_u(τ_S ≤ 8t) ≥ 1 − (1−δ/4)^8 ≥ 1 − e^{−2δ} ≥ δ. The last step is concavity: it holds at δ = 0 and at δ = 3/4, where 1 − e^{−3/2} > 0.776. So t_hit(δ) ≤ 8t.

*Case ε = 1−δ < 1/4.* P^t = (1−ε)Π + εR with R stochastic and Π(x,·) = π. Applied to an eigenfunction φ of λ_2, which Π kills, this gives λ_2^t ≤ ε. Since P has trace n/2, λ_2 ≥ (n/2 − 1)/(n−1) ≥ 1/4 for n ≥ 3. Next, P_π(τ_S > j) ≤ θ^j, where θ is the top eigenvalue of P restricted to S^c. For f supported on S^c with ‖f‖ = 1, ⟨f,Pf⟩ ≤ λ_2 + (1−λ_2)(∫f dπ)² ≤ λ_2 + (1−λ_2)π(S^c), so θ ≤ 1 − (1−λ_2)/4 and log(1/θ) ≥ (1−λ_2)/4. By convexity, log(1/λ_2) ≤ (4/3)(log 4)(1−λ_2) < 2(1−λ_2) on [1/4,1]. So θ^{8t} ≤ λ_2^t ≤ ε. Therefore P_u(τ_S > 9t) ≤ ε + P_π(τ_S > 8t) ≤ 2ε for every u, and P_u(τ_S > 18t) ≤ 4ε² ≤ ε. So t_hit(δ) ≤ 18t. ∎

Remark. n ≥ 3 is needed: on K_2 the lazy walk has s(1) = 0, so t_mix(δ) = 1 for all δ, while t_hit(δ) → ∞ as δ → 1. The proof of (b) works for every reversible irreducible chain with nonnegative eigenvalues.

**Proof of Theorem 2'.** The total degree is 𝒱 = 18n² − 6n + 4 ≥ 16n², and π(A) = π(B) ≤ 1/16.

*Hitting.* Let π(S) ≥ 1/4. Then π(S ∩ C) ≥ 1/8, and as degrees in C are at most 4n, |S ∩ C| ≥ 2n²/(4n) = n/2. So from every vertex of C the walk is in S after one step or at once with probability at least 1/32. From A or B, two steps reach C with probability at least 1/(4n²) (to the vertex with the outgoing edge, then along this edge). With j = ⌈256δn²⌉ we get P_u(τ_S ≤ 2j+1) ≥ (1/32)(1 − e^{−64δ}) ≥ δ for δ ≤ 1/64, by concavity. And 2j+1 ≤ 512δn² + 3 ≤ 1280δn², since 256δn² ≥ 1.

*Mixing.* Let x ∈ A and y ∈ B be vertices without outgoing edge. By symmetry, at each time before A is left the walk from x is at the vertex with the outgoing edge with probability at most 1/(n−1), and it then leaves with probability 1/(2n). So P_x(τ_C ≤ t) ≤ t/(2n(n−1)). In the same way, from the entry point of C the walk is at the other attachment vertex with probability at most 1/(4n−1) at each time before B is hit, so P(τ_B ≤ t) ≤ t/(8n(4n−1)). By symmetry among the vertices of B without outgoing edge, P^t(x,y) ≤ P_x(τ_B ≤ t)/(n−1). With π(y) = (n−1)/𝒱 and 𝒱 ≤ 18n²,
P^t(x,y)/π(y) ≤ 18n²·t²/(16n²(n−1)³(4n−1)) ≤ 0.72·t²/n⁴ for n ≥ 4.
This is less than δ for t ≤ √δ·n². ∎

## 2. Walks on an expander piece with few exits

A *piece* is a graph F obtained from H_m (m ≥ 12 even) by subdividing at most three distinct edges; the new vertices (degree 2) are its *exits*. Let f = |F|. The *reflected walk* X' on F is the lazy walk with a loop at each exit: every vertex moves along each of its 3 edge-ends with probability 1/6 and stays with probability 1/2. It is symmetric with uniform stationary law.

**Spectral gap.** X' has gap at least a constant g > 0. Let S ⊂ F, 0 < |S| ≤ f/2, S_0 = S ∩ V(H_m). If S_0 = ∅ then |∂S| ≥ 1 ≥ |S|/3. Otherwise |∂S| ≥ |∂_{H_m}S_0| ≥ h·min(|S_0|, m−|S_0|). Here |S| ≤ |S_0| + 3 ≤ 4|S_0|, and m − |S_0| ≥ |F∖S| − 3 ≥ m/2 − 3 ≥ m/4 ≥ |S|/4, using |S| ≤ (m+3)/2 ≤ m. So |∂S| ≥ h|S|/4, Φ ≥ h/24, and (F3) applies.

Consequently |P'^j(x,y) − 1/f| ≤ (1−g)^j. With r = r(F) = 2⌈log(2f)/g⌉,
(2.1) 1/(2f) ≤ P'^j(x,y) ≤ 3/(2f) for j ≥ r/2;  (2.2) Σ_{j=0}^{s}P'^j(x,y) ≤ 2 + 1/g =: κ for s ≤ f − 1, and ≤ κ+1 for s ≤ f.

If F sits in a larger graph G in which each exit has one further edge, leaving F, then the walk on G started in F equals X' up to the first loop move of X', which becomes the step leaving F.

**Lemma 2.** There is c > 0 such that for 2r ≤ s ≤ f:
(i) for u,y ∈ F, the walk on G from u hits y within s steps, before leaving F, with probability at least cs/f;
(ii) for u ∈ F and S' ⊂ F with |S'| ≥ f/16, the walk on G from u is in S' at time r and has not left F, with probability at least c.

*Proof.* Let W be the number of steps before time s (in (ii): before time r) in which X' stays at an exit. Given the trajectory of X', each such stay is a loop move with probability (1/6)/(2/3) = 1/4, independently. So for any event E determined by the trajectory, Jensen's inequality gives
(2.3) P(E, no loop move) = E[1_E(3/4)^W] ≥ P(E)(3/4)^{E[W1_E]/P(E)}.

(ii) E = {X'_r ∈ S'} has P(E) ≥ 1/32, and E[W] ≤ 3(κ+1).

(i) Let V = #{j ∈ [r,s] : X'_j = y}, E = {V ≥ 1}. By (2.1) EV ≥ (s−r+1)/(2f) ≥ s/(4f), and EV² ≤ 2(κ+1)EV by (2.2), so P(E) ≥ (EV)²/EV² ≥ s/(8(κ+1)f). Also E[W1_E] ≤ E[WV] ≤ Σ_z Σ_{i≤s}Σ_{r≤j≤s}P(X'_i = z, X'_j = y) over the exits z. For i ≤ j and i ≤ r/2 we have j−i ≥ r/2, so the factor P'^{j−i}(z,y) is at most 3/(2f); for i ≤ j and i > r/2, P'^i(u,z) ≤ 3/(2f); for i > j, P'^j(u,y) ≤ 3/(2f). In each case the other factor sums to at most κ+1 over one index, and the remaining index has at most s+1 values. So E[WV] ≤ 3·3·(3/(2f))(κ+1)(s+1) ≤ C·P(E), and (2.3) gives the claim. ∎

**Corollary.** For an exit a of F and 2r ≤ s ≤ f, the walk on G from any u ∈ F leaves F within s+1 steps with probability at least cs/f. (It hits a by (i), then leaves with probability 1/6.)

## 3. The cubic graphs and proof of Theorem 2

**Construction** G = G(M,ℓ,e_B). M is even and large, N = 16M, 1 ≤ ℓ ≤ M^{1/3}.
- *Core* F_0: H_N with three distinct edges e_A, e_B, e_D subdivided by new vertices z_A, z_B, z_D.
- *Traps* A, B: two copies of H_M, each with one edge subdivided by a new vertex a, respectively b. Join a to z_A and b to z_B.
- *Tail* D: diamonds i = 1..ℓ with vertices p_i,q_i,r_i,s_i and edges p_ir_i, p_is_i, r_is_i, r_iq_i, s_iq_i; edges q_ip_{i+1}; a cap, which is K_4 with one edge subdivided by w; the edge q_ℓw. Join p_1 to z_D.

G is simple, connected, 3-regular, with n = 18M + 4ℓ + 10 vertices, |A| = |B| = M+1, |D| = 4ℓ+5, |F_0| = N+3, and N ≤ n ≤ 2N. We fix e_A, e_D arbitrarily and choose e_B below.

**Lemma 3 (reaching B from A).** For any two times t_1,t_2 ≥ 1, e_B can be chosen such that, for i = 1,2, P_{π_A}(τ_B ≤ t_i) ≤ t_i²/(MN), where π_A is uniform on A.

*Proof.* Let G° be the graph without B and with e_B not subdivided. Up to the first visit to an endpoint of e_B, the walks on G and G° from A agree, and B cannot be reached earlier. On G° let R be the set of vertices of H_N visited in steps 1..t. Since the reflected walk on A is stationary, P_{π_A}(walk leaves A by t) ≤ t/(6(M+1)), so E|R| ≤ t·t/(6(M+1)). Each vertex lies on at most 3 of the 3N/2 − 2 edges other than e_A, e_D. So the average over e_B of P_{π_A}(endpoint of e_B visited by t) is at most 3t²/(6(M+1)(3N/2−2)) = t²/((M+1)(3N−4)) =: α(t) ≤ t²/(2MN). The average of Σ_i P(…t_i)/α(t_i) is at most 2, so some e_B has both terms at most 2. ∎

**Lemma 4.** (i) If e_B satisfies Lemma 3 for the time t = ⌊½√δ·M⌋ ≥ 1, then t_mix(δ) > t. (ii) t_hit(δ) ≤ C(log n + ℓ² + δn) for δ ≤ c_0.

*Proof.* (i) If P^t(x,y) ≥ δ/n for all x,y, then δ(M+1)/n ≤ P_{π_A}(X_t ∈ B) ≤ t²/(MN), so t² ≥ δM²N/n ≥ δM²/2, contradicting t ≤ ½√δM. As s is nonincreasing, t_mix(δ) > t.

(ii) Let |S| ≥ n/4. Then S' = S ∩ F_0 has |S'| ≥ 4.5M − 2(M+1) − (4ℓ+5) ≥ 2M ≥ |F_0|/16 for large M. Start in F_0: S is hit within r(F_0) ≤ C log n steps with probability ≥ c, by Lemma 2(ii). Start in D: by (F5) in the graph D ∪ {z_D}, which has 6ℓ+8 edges and resistances at most 2ℓ+3 ≤ 5ℓ, E τ_{z_D} ≤ Cℓ², so z_D ∈ F_0 is reached within 2Cℓ² steps with probability ≥ 1/2. Start in A or B: for 2r ≤ s ≤ M, the walk enters F_0 within s+1 steps with probability ≥ cs/n (Corollary). So P_u(τ_S ≤ C(log n + ℓ²) + 2s) ≥ c's/n in all cases. Take s = max(2r, ⌈δn/c'⌉), which is at most M for δ ≤ c_0. ∎

**Proof of Theorem 2.** Take ℓ = 1 and e_B from Lemma 3. If √δM ≥ 4, then t_mix(δ) ≥ c√δ·n. If also δn ≥ log n, then t_hit(δ) ≤ Cδn. The ratio is at least cδ^{-1/2}. Both conditions hold for n ≥ Cδ^{-1}log(1/δ). For δ ≥ c_0 the Θ(δ^{-1/2}) statement follows from Theorem 1(a),(b). ∎

## 4. Proof of Theorem 3

Same graph, with 1 ≤ ℓ ≤ (k/log n)^{1/3} and C log n ≤ k ≤ n. Put k* = ⌈ℓ^{2/3}k^{1/3}⌉ ≤ 2ℓ^{2/3}k^{1/3}; since ℓ ≤ k^{1/3}, k* ≤ 2k^{5/9} < k. Choose e_B by Lemma 3 for the two times t_1 = ⌊½√(k*/k)·M⌋ and t_2 = ⌊(M²N/(2k))^{1/3}⌋.

**4.1 Upper bound on t_cov^{(k)}.** Let s = ⌈K·n(log n/k)^{1/3}⌉. For K large and k ≥ C(K)log n: s ≤ M, s ≥ 2r for all pieces, and s ≥ Kℓ², because ℓ² ≤ (k/log n)^{2/3} and s/ℓ² ≥ Kn·log n/k ≥ K log n.

*Claim: for all u,y, P_u(τ_y ≤ 6s) ≥ q := c·min((s/n)³, (s/n)²/ℓ).*
- From u, the walk reaches F_0 within s+1 steps with probability ≥ cs/n (probability ≥ 1/2 from D).
- From a vertex of F_0, each given vertex of F_0, in particular z_B, z_A or z_D, is hit within s steps with probability ≥ cs/n (Lemma 2(i)).
- y ∈ B: from z_B step to b (probability 1/6), then hit y within s steps with probability ≥ cs/n. In total c(s/n)³. The same holds for y ∈ A.
- y ∈ D: from z_D, the probability to step into D and hit y before returning to z_D is 1/(6R(z_D,y)) ≥ 1/(30ℓ) by (F5). The expected length of an excursion from z_D into D is at most |D|+1 ≤ 10ℓ (Kac's formula on D ∪ {z_D} with two loops at z_D). So the probability that an excursion into D lasts longer than s without hitting y is at most 10ℓ/s ≤ 1/(60ℓ), as s ≥ 600ℓ². So y is hit within s steps of z_D with probability ≥ 1/(60ℓ). In total c(s/n)²/ℓ.

Now k(s/n)³ ≥ K³log n, and k(s/n)²/ℓ ≥ K²k^{1/3}(log n)^{2/3}/ℓ ≥ K²log n. For K large, kq ≥ 3log n, so a given vertex is missed by all k walks during 6s steps with probability at most n^{-3}. From any positions, all vertices are covered within 6s steps with probability at least 1/2. Hence t_cov^{(k)} ≤ 12s. ∎

**4.2 Lower bound on t_cov^{(k)}.** Start all k walks independently from π_A. The expected number of pairs (walk, time ≤ t_2) with the walk in B is at most kt_2·P_{π_A}(τ_B ≤ t_2) ≤ kt_2³/(MN) ≤ M/2. Covering B needs at least M+1 such pairs, so P(cover by t_2) ≤ 1/2, and t_cov^{(k)} ≥ t_2/2 ≥ cnk^{-1/3}. ∎

**4.3 Lower bound on U.** *Case k̃ ≤ k*.* t_cov^{(k̃)}(π) is nonincreasing in k̃, so consider k*. The network between w and z_D is a series of ℓ+1 bridges and ℓ diamonds of resistance 1 each (r_is_i carries no current), so R(w,z_D) = 2ℓ+1. By (F5) the walk from w makes 6(2ℓ+1) expected visits to w before hitting z_D. Let t = ⌊nℓ/k*⌋. Since E_wτ_{z_D} ≤ Cℓ² and t/ℓ² ≥ cn/(ℓ^{5/3}k^{1/3}) ≥ cn^{1/9}, we get P_w(τ_{z_D} > t) ≤ 1/2 for large n. The expected number of visits after time t and before τ_{z_D} is at most half of the total, so at least 6ℓ expected visits happen by time t. Therefore 6ℓ·P_π(τ_w ≤ t) ≤ Σ_{j=0}^{2t}P_π(X_j = w) = (2t+1)/n ≤ 3t/n, and k* stationary walks hit w by time t with probability at most k*t/(2nℓ) ≤ 1/2. So t_cov^{(k*)}(π) ≥ t/2 ≥ cℓ^{1/3}nk^{-1/3}.

*Case k̃ > k*.* By monotonicity and Lemma 4(i), t_mix^{(k̃,k)} ≥ t_mix^{(k*,k)} > t_1 ≥ cM√(k*/k) ≥ cℓ^{1/3}nk^{-1/3}. (√(k*/k)M ≥ cnk^{-1/3} → ∞, so the floor only costs a constant.) Both cases together give the bound on U. ∎

**4.4 Upper bounds on L and L_η.** π_max = 1/n. For k̃ ≤ c_0k, Lemma 4(ii) gives min(t_hit, n/k̃) ≤ C(log n + ℓ²) + min(Cnk̃/k, n/k̃) ≤ C(log n + ℓ² + nk^{-1/2}). For k̃ > c_0k, n/k̃ ≤ n/(c_0k). With n log n/k̃ in place of n/k̃ the middle term becomes n(log n/k)^{1/2}, and for k̃ > c_0k we use log n/k ≤ (log n/k)^{1/2}. ∎

The consequences for k = n follow by inserting ℓ. In the second one, t_cov ≥ cn^{2/3} and max(L,L_η) ≤ C(n log n)^{1/2}.

## 5. Proof of Theorem 4

**Graph.** Core F_0: H_N with two edges e_A,e_B subdivided by z_A,z_B. Traps A,B: cliques K_m with m = ⌊√N/4⌋, a fixed vertex a (b) joined to z_A (z_B). Let v = m(m−1)+1 be the degree sum of a trap, so N/20 ≤ v ≤ N/16 for large N. The total degree is 𝒱 = 3(N+2) + 2v ≤ 4N, and N ≤ n ≤ 2N.

**Reaching B.** Let π_A be π conditioned on A. The reflected walk on A (a loop at a replacing the edge az_A) is stationary for π_A, so P_{π_A}(leave A by t) ≤ t·(m/v)·(1/2m) = t/(2v). As in Lemma 3, for a given t some e_B has P_{π_A}(τ_B ≤ t) ≤ 3t²/(2v(3N/2−1)) ≤ 2t²/(vN). If P^t(x,y) ≥ δπ(y) for all x,y, then δv/𝒱 ≤ 2t²/(vN), so t² ≥ δv²/8. So with e_B chosen for t = ⌊0.35√δ·v⌋ we have t_mix(δ) > t.

**U.** Let k* = ⌈k^{1/3}⌉ and choose e_B for δ = k*/k. For k̃ > k*, t_mix^{(k̃,k)} ≥ c√(k*/k)N ≥ cNk^{-1/3}. For k̃ ≤ k*, k̃ walks visit at most k̃(t+1) vertices by time t, so t_cov^{(k̃)}(π) ≥ n/k* − 1 ≥ cNk^{-1/3}. So U ≥ cNk^{-1/3}.

**t_cov^{(k)}.** Let s = ⌈KN(log n/k)^{1/2}⌉. For K large and k ≥ C(K)log n: s ≤ N, s ≥ 2r(F_0), and s ≥ 16m.

*Leaving a trap within s steps has probability ≥ cs/N.* From any vertex of A, a is reached after at most 2(m−1) expected steps. Each time the walk leaves a (sojourn mean 2), it goes to z_A with probability 1/m, independently of the lengths of sojourns and excursions; otherwise it returns to a after 2(m−1) expected steps. So the first j departures, with the returns between them, take at most 2m(j+1) expected steps. With j = ⌊s/(4m)⌋ − 1 ≥ s/(8m), this time is at most s with probability ≥ 1/2, and independently one of the j departures is an exit with probability 1 − (1−1/m)^j ≥ min(1/2, j/(2m)). The product is at least min(1/4, s/(32m²)) ≥ cs/N.

*Inside a trap, each y is hit within s steps with constant probability.* As long as the walk has neither hit y nor left, each step hits y with probability ≥ 1/(2m) and leaves with probability ≤ 1/(2m). So y is hit before leaving with probability ≥ 1/2, and neither happens within s ≥ 4m steps with probability ≤ e^{-2}. This gives at least 1/2 − e^{-2} > 1/3.

With Lemma 2(i) for F_0 and the step z_B → b (probability 1/6), every y is hit from every u within 4s+2 steps with probability at least c(s/N)² ≥ cK²log n/k. For K large, as in 4.1, t_cov^{(k)} ≤ Cs ≤ CN(log n/k)^{1/2}.

So U/t_cov^{(k)} ≥ ck^{1/6}(log n)^{-1/2}. ∎

## 6. Numerical checks

`check.py` (one core, seconds) asserts: the spectral inequalities of Section 1 and Theorem 1 on 40 random graphs with 3 to 9 vertices, with the hitting probability minimized over all sets; Lemma 1 on the same graphs; the numerical constants; 3-regularity, vertex count and R(w,z_D) = 2ℓ+1 for the cubic graph with M = 60, N = 960, ℓ = 3; the averaged bounds on P_{π_A}(τ_B ≤ t) and the lower bounds on t_mix(δ) for both constructions. These sizes are too small to show the asymptotic exponents, because log n dominates δn there; the exponents rest on the proofs.

## 7. Scope

- Theorem 1 determines the order δ^{-1/2} of the worst ratio, not the constant. C = 9600 is not optimized.
- In Theorem 2 the cubic graph is chosen after δ, in contrast to Theorem 2'. The edge e_B is chosen by averaging, so the graphs are not fully explicit.
- The exponents 1/9 (cubic graphs) and 1/6 (general graphs) in the gaps of the min-max bounds are not shown to be optimal, and no general upper bound on these gaps is given.
- t_cov^{(k)} in Theorem 3 is determined up to (log n)^{1/3}.

## References

[1] Multiple random walks on graphs: mixing few to cover many. ICALP 2021, LIPIcs 198, 107. Combinatorics, Probability and Computing 32, 594-637, 2023. Theorem numbers refer to the arXiv version of the journal paper, arXiv:2011.07893.
