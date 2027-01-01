# Small Gaussian embeddings: which latents are kept, and does a nonlinear predictor change it?

Written 27 Dec 2026.

LeJEPA trains an encoder so that the embeddings of two consecutive observations are close while the embedding is standard normal (the SIGReg constraint). In a normal world with N latent factors and an embedding of the same size, the threshold at which the linear encoders stop being locally optimal is known [2, 3]. Two cases go beyond this. One is an embedding with M < N coordinates, where "which subspace is kept, and when the system resorts to superposition" was left open [1, Section 6.5]. The other is a learned nonlinear predictor, which [2] leaves open for a stronger constraint on consecutive embeddings and which is studied here under normality of each single embedding. This page treats both at the level of exact optima. The local answer is complete away from one boundary, and the learned predictor has the same boundary with ρ_i replaced by ρ_i².

**Setting.** z ∼ N(0, I_N), z′_i = ρ_i z_i + √(1 − ρ_i²) η_i with independent standard normal η_i and persistences 1 > ρ_1 ≥ ... ≥ ρ_N > 0. An encoder is a measurable map h: ℝ^N → ℝ^M, 1 ≤ M ≤ N, with h(z) ∼ N(0, I_M). Call the set of these F. All norms are in L² of the law of z.

- *Identity predictor.* E|h(z′) − h(z)|² = 2M − 2S_ρ(h), with S_ρ(h) = E⟨h(z′), h(z)⟩.
- *Learned predictor.* The best measurable predictor f(h(z)) leaves E|h(z′) − f(h(z))|² = M − J(h), with J(h) = E|E[h(z′) | h(z)]|².

For weights κ = (κ_1 ≥ ... ≥ κ_N) in (0, 1) let T_κ be the operator with T_κH_α = κ^α H_α on the normalized Hermite polynomials H_α, κ^α = Πκ_i^{α_i}, and S_κ(h) = Σ_{i≤M} ⟨h_i, T_κh_i⟩. By Mehler's formula this agrees with S_ρ above for κ = ρ. Put

    r = κ_1,  s = κ_M,  S*_κ = κ_1 + ... + κ_M,  ρ_*(r) = r(2r − 1)/(2 − r),  Λ = diag(κ).

Let 𝒰 be the set of M×N matrices U with UUᵀ = I and tr(UΛUᵀ) = S*_κ, the best linear encoders, and d(h) = min_{U ∈ 𝒰} ‖h − Uz‖. The set 𝒰 depends only on the ties among the κ_i, so it is the same for κ = ρ and κ = ρ² := (ρ_i²).

## Results

**Proposition 0 (linear encoders).** Uz is in F iff UUᵀ = I. The best ones, U ∈ 𝒰, are those whose row space contains every e_i with κ_i > κ_M and lies in the span of the e_i with κ_i ≥ κ_M. So if κ_M > κ_{M+1}, the M most persistent latents are kept up to a rotation and the others do not enter at all. If all κ_i are equal, every M-dimensional subspace is equally good, and no nonlinear encoder reaches the same score.

**Theorem 1 (local optimality).** Let M = 1, or M ≥ 2 and κ_M > ρ_*(κ_1). There are c, δ > 0, depending on κ and M, with S_κ(h) ≤ S*_κ − c d(h)² for every h ∈ F with d(h) < δ.

**Theorem 2 (instability).** Let M ≥ 2 and κ_M < ρ_*(κ_1). For every U ∈ 𝒰 and ε > 0 there is an h ∈ F with sup_z |h(z) − Uz| < ε and S_κ(h) > S*_κ. It can be taken as h = OΦ(z̃_A), where Uz = Oz̃_A, z̃_A are the kept latents after a rotation inside ties, O is orthogonal and Φ is a smooth diffeomorphism of ℝ^M.

So the boundary is κ_M = ρ_*(κ_1) for every N ≥ M. The latents that are left out neither create nor remove an instability, and for κ_1 ≤ 1/2 the best linear encoders are always strict local optima.

**Theorem 3 (global optimality).** Let M = 1, or M ≥ 2 and

    (i) κ_M ≥ κ_1²κ_2,   (ii) 2 Σ_{j≤M} (κ_iκ_j − κ_M)_+ ≤ κ_i − κ_M  for every i ≤ M.

Then S_κ(h) ≤ S*_κ on F, with equality iff h(z) = Uz almost surely with U ∈ 𝒰. Both conditions hold if κ_M ≥ max(κ_1κ_2, 2κ_1² − κ_1), and for M = 2 if κ_2 ≥ 2κ_1² − κ_1.

**Theorem 4 (learned nonlinear predictor).** For h ∈ F, J(h) ≤ S_{ρ²}(h), with equality for h = Uz, U ∈ 𝒰, and for the encoders of Theorem 2. Hence Theorems 1, 2 and 3 hold for J in place of S_κ with κ = ρ². In particular, for M ≥ 2 the best linear encoders are strict local optima if ρ_M² > ρ_*(ρ_1²), and are not local optima if ρ_M² < ρ_*(ρ_1²).

**Corollary 5 (what the predictor changes).** Let M ≥ 2.
(a) The instability region of the learned predictor is strictly contained in that of the identity predictor: √(ρ_*(ρ_1²)) < ρ_*(ρ_1) for ρ_1 > 1/√2, and for 1/2 < ρ_1 ≤ 1/√2 only the identity predictor has one. At ρ_1 = 0.9 the boundaries are ρ_M = 0.6496 and 0.6545, so the gain is small.
(b) The positive statements (Theorems 1 and 3 with κ = ρ²) hold for every class of predictors that contains the linear maps.

**Theorem 6 (actions, M = N).** Let z′ = Az + Ba + ξ with (z, a) jointly normal and centred, z and z′ standard normal, ξ normal and independent of (z, a), and let the predictor see h(z) and a. Let κ be the eigenvalues of R = Cov(Az + Ba), all in (0, 1). Then with J(h) = E|E[h(z′) | h(z), a]|² and the encoders Qz, Q orthogonal, as the best linear ones, the conclusions of Theorems 1, 2 and 3 hold with M = N. In particular, the linear encoders are the only optima if κ_N ≥ max(κ_1κ_2, 2κ_1² − κ_1), which is implied by the condition κ_N > κ_1² of [4, Theorem 1].

**Scope.** Exact normality of the embedding, exact population optima and normal latents. Finite SIGReg weights and training dynamics are not covered, and which nonlinear encoder is best once the linear ones fail is open. Between Theorems 1 and 3 the best linear encoders are strict local optima, and whether they are global is open; for M = N = 2 and the identity predictor it is known that they are global on a part of this range [2, Theorem 3] and not just above the boundary when ρ_1 is large [2]. On the boundary itself they are not local optima for ρ_1 > 0.863 when M = N = 2 [2]. In the experiment of [1] with M < N all persistences are equal, where every subspace ties.

**Relation to earlier work.** Let M = N first. For distinct persistences the constraint on the tangent vectors, the block decomposition of the second variation and its meaning for smooth curves are in [3, Appendix B.5], for a diagonal linear predictor with arbitrary positive weights, which includes the identity predictor. The closed form ρ_* of the threshold, the unstable field and the core of the proof of Lemma 2 (at most one positive index, Cauchy-Schwarz, the inequality of means) are due to [2, Theorem 2]. For M = N = 2 and the identity predictor [2] also settles the global question on a large range: the linear encoders are the only optima for ρ_2 ≥ 2ρ_1² − ρ_1 [2, Proposition 2], and even for ρ_2 ≥ (4(2ρ_1² − ρ_1) + ρ_*(ρ_1))/5 if ρ_1 > 1/2 [2, Theorem 3], and strict local optimality over measurable encoders is shown there down to ρ_*(ρ_1). The half-space argument of Lemma 3 is from the proof of that Proposition 2. For every N a version of Theorem 3 with constant 4 in (ii), including uniqueness with ties, is [2, Proposition 1], and with an additional penalty strict local optimality over measurable encoders is [2, Theorem 11(2)], with a compactness argument like the one in our proof of Theorem 1. With a learned nonlinear predictor the linear encoders are the only optima for κ_N > κ_1² [4, Theorem 1], and the inequality at the beginning of the proofs of Theorems 4 and 6 is the first step in the proof of [4, Lemma 2]. For equal persistences, recovery up to rotations is [1, Theorem 1], extended to other latent spaces in [6, Theorem 4.3]. For M < N, whitened embeddings are treated in [2, Theorem 1], and for M = 1 and N = 2 with a free predictor, [5, Proposition 9] shows that the optimal codes are ± the more persistent latent, even if only mean and variance of the code are fixed. New here to our knowledge are the case 2 ≤ M < N under exact normality, the strict local statement over all measurable encoders without a penalty for every M ≥ 2 apart from M = N = 2, Theorem 3 with the weaker conditions (i) and (ii) apart from M = N = 2, and the exact local boundary for learned nonlinear predictors.

## Proofs

Write T = T_κ, A = {1, ..., M}, B = {M + 1, ..., N}, z_A = (z_i)_{i ∈ A}. T is self-adjoint with 0 ≤ T ≤ 1, and it is compact because κ^α → 0.

**Identity (1).** For h ∈ F and d = h − z_A, S_κ(h) − S*_κ = Σ_{i≤M} ⟨d_i, (T − κ_i)d_i⟩. This holds since E h_i² = 1 gives S_κ(h) − S*_κ = Σ⟨h_i, (T − κ_i)h_i⟩, and (T − κ_i)z_i = 0.

**Symmetry.** For O ∈ O(M) and R ∈ O(N) with RΛ = ΛR, the map h ↦ Oh(R⁻¹·) preserves F, S_κ and d.

### Proposition 0

Uz ∼ N(0, UUᵀ). For the projector P = UᵀU of rank M, 0 ≤ P_ii ≤ 1, ΣP_ii = M, and tr(PΛ) − S*_κ = −Σ_{i∈A}(κ_i − s)(1 − P_ii) − Σ_{b∈B}(s − κ_b)P_bb ≤ 0, with equality iff P_ii = 1 where κ_i > s and P_ii = 0 where κ_i < s. For a projector, P_ii = 1 means e_i ∈ range P and P_ii = 0 means e_i ⊥ range P. If all κ_i equal ρ, then κ^α ≤ ρ for α ≠ 0, strictly for |α| ≥ 2, and E h = 0. So S_κ(h) ≤ ρM with equality iff h is linear. ∎

Consequently every U ∈ 𝒰 has the form O[I 0]R with O, R as in the symmetry above: rotate the eigenspace {κ_i = s} by R so that the row space becomes the span of e_1, ..., e_M.

### Theorem 1

**Lemma 1 (tangent vectors).** Let h_k ∈ F, d_k = h_k − z_A, t_k = ‖d_k‖ → 0, t_k > 0, and d_k/t_k → v weakly. With v_i = Σ_α v̂_{i,α}H_α,

    Σ_{i: β_i ≥ 1} √β_i v̂_{i,(β − e_i, 0)} = 0  for all β ∈ ℕ^M, β ≠ 0.   (2)

*Proof.* For g ∈ C_c^∞(ℝ^M), 0 = E g(h_k) − E g(z_A) = E⟨∇g(z_A), d_k⟩ + O(t_k²). Dividing by t_k gives E⟨∇g(z_A), v⟩ = 0. With a smooth cutoff this extends to polynomials g. Take g = H_β and use ∂_iH_β = √β_i H_{β−e_i}. ∎

**Lemma 2 (quadratic form).** Let v satisfy (2), Q(v) = Σ_{i≤M}⟨v_i, (T − κ_i)v_i⟩, and M = 1 or κ_M > ρ_*(κ_1). Then Q(v) ≤ 0, with equality iff v = Kz_A + Lz_B with K antisymmetric and L_ib = 0 unless κ_i = κ_b = κ_M.

*Proof.* Q(v) = Σ_{i,α}(κ^α − κ_i)v̂²_{i,α}.

*Modes with α_b ≥ 1 for some b ∈ B* do not occur in (2). Here κ^α ≤ κ_b ≤ κ_M ≤ κ_i, so they contribute at most 0, and 0 only if α = e_b and κ_b = κ_M = κ_i. This gives L.

*Modes in A only.* Put y_i = √β_i v̂_{i,β−e_i} for β_i ≥ 1. Each pair (i, α) occurs once, with β = α + e_i. The constraint is Σy_i = 0 and the contribution is Q_β = Σ c_iy_i²/β_i with c_i = κ^β/κ_i − κ_i. If only one index is active, y = 0; for M = 1 this is every β. For β = e_i + e_j, i ≠ j, y_i = −y_j and c_i + c_j = 0, so Q_β = 0; this gives K. Let |β| = m + 1 ≥ 3. We show Q_β < 0 unless y = 0.

If β_j ≥ 2, then κ^β < κ_j² and c_j < 0. If c_j ≥ 0, then β_j = 1, and for every other active i the number P_i = κ^β/(κ_jκ_i) satisfies 0 < P_i ≤ q := r^{m−1} < 1 and κ_iP_i ≥ κ_j, so κ_i > κ_j and c_i = κ_jP_i − κ_i < 0. So at most one c_j is nonnegative. If there is none, we are done. If c_j = 0, then Q_β = 0 forces y_i = 0 for i ≠ j, and then y_j = 0. Let c_j > 0. By Cauchy-Schwarz,

    Q_β ≤ (Σ − 1) Σ_{i≠j}(−c_i)y_i²/β_i,  Σ = Σ_{i≠j} β_i f(κ_i, P_i),  f(x, P) = (xP − κ_j)/(x − κ_jP).

On x > κ_j, 0 < P < 1, f increases in x, since the sign of ∂_xf is that of κ_j(1 − P²), and in P, since the sign of ∂_Pf is that of x² − κ_j². So f(κ_i, P_i) ≤ (rq − κ_j)/(r − κ_jq), and as Σ_{i≠j}β_i = m, Σ < 1 follows from κ_j > τ_m := r(mq − 1)/(m − q). For m = 2, τ_2 = ρ_*(r) < κ_M ≤ κ_j. For m ≥ 3, if mq ≤ 1 then τ_m ≤ 0. If mq > 1, then τ_m < ρ_*(r) by

    (2r − 1)(m − q) − (mq − 1)(2 − r) = (1 − r)[(m + 1)G − (m − 2)(1 + q)],  G = Σ_{k=1}^{m−2} r^k,   (3)

which follows from (1 − r)G = r − q. Indeed G ≥ (m − 2)x with x = √q by the inequality of arithmetic and geometric means, so the bracket is at least (m − 2)[(m + 1)x − 1 − x²]. The concave function (m + 1)x − 1 − x² is positive at x = 1 and at x = m^{−1/2}, hence between them. So Σ < 1, and Q_β = 0 forces y = 0. ∎

*Proof of Theorem 1.* Otherwise there are h_k ∈ F with t_k = d(h_k) → 0, t_k > 0, and S_κ(h_k) > S*_κ − t_k²/k. 𝒰 is compact, so a nearest U_k exists, and by symmetry U_k = [I 0]. Let d_k = h_k − z_A and u_k = d_k/t_k → v weakly along a subsequence.

*Nearest point.* The curves [I 0]e^{εK′} stay in 𝒰 if K′ is antisymmetric and acts inside A, or K′ = E_ib − E_bi with i ∈ A, b ∈ B, κ_i = κ_b = κ_M. Since ‖h_k − Uz‖ is minimal at ε = 0, d_k is orthogonal to the fields Kz_A and, in the tied case, z_be_i. These span the null space W of Lemma 2. So v ⊥ W.

*Limit.* By (1), −1/k < Σ⟨u_{k,i}, Tu_{k,i}⟩ − Σκ_i‖u_{k,i}‖². T is compact, so the first sum converges to Σ⟨v_i, Tv_i⟩. Along a further subsequence ‖u_{k,i}‖² → m_i ≥ ‖v_i‖², Σm_i = 1. Hence 0 ≤ Q(v) − κ_M(1 − ‖v‖²). By Lemmas 1 and 2, Q(v) ≤ 0, so ‖v‖ = 1 and Q(v) = 0, so v ∈ W. This contradicts v ⊥ W. ∎

### Theorem 2

By symmetry U = [I 0]. For η > 0 let ψ = −x_1e^{−η|x|²/2} on ℝ² and V = (∂_2ψ − x_2ψ, −∂_1ψ + x_1ψ) = e^{−η|x|²/2}((1 + η)x_1x_2, 1 − (1 + η)x_1²). V and its derivatives are bounded and e^{−|x|²/2}V is divergence free. So the flow φ_t is complete, smooth and preserves the standard normal law. Let Φ_t act by φ_t on (z_1, z_M) and as the identity on the other kept coordinates, h_t = Φ_t(z_A). Then h_t − z_A = tV + O(t²) uniformly, and by (1) S_κ(h_t) − S*_κ = t²[⟨V_1, (T − r)V_1⟩ + ⟨V_2, (T − s)V_2⟩] + O(t³). As η → 0, V → (z_1z_M, 1 − z_1²) in L², and the bracket tends to (rs − r) + 2(r² − s) = 2r² − r − (2 − r)s, which is positive exactly for s < ρ_*(r). Fix η small, then t small. ∎

### Theorem 3

For M = 1, κ^α ≤ κ_1 for α ≠ 0, and equality in S_κ(h) ≤ κ_1 leaves only linear modes. Let M ≥ 2. For f ∈ L² put p(f) = |E[hf]|², the squared norm of the projection of f onto the span of h_1, ..., h_M (orthonormal), p_α = p(H_α), D(f) = 1 − p(f) for f = ⟨u, z⟩ with |u| = 1, and D_i = D(z_i). Then Σp_α = M, p_0 = 0, S_κ(h) = Σκ^αp_α.

**Lemma 3.** For X = ⟨u, z⟩, |u| = 1: Σ_{k≥1} p(H_k(X))/k ≤ 1. Hence p(H_2(X)) ≤ 2D(X), strictly if D(X) > 0.

*Proof.* Let φ be the normal density and b(t) = E[h1_{X>t}]/φ(t). For a unit vector w, G = ⟨w, h⟩ ∼ N(0, 1) and (G − t)(1_{X>t} − 1_{G>t}) ≤ 0, and the two events have equal probability, so E[G1_{X>t}] ≤ E[G1_{G>t}] = φ(t). Thus |b(t)| ≤ 1. From H_k(X) − H_k(0) = √k∫H_{k−1}(t)(1_{X>t} − 1_{t<0})dt, E h = 0 and Fubini's theorem, E[hH_k(X)] = √k∫H_{k−1}bφ dt. Parseval's identity gives Σp(H_k(X))/k = ∫|b|²φ ≤ 1. If p(H_2) = 2D(X), then p(H_1) + p(H_2)/2 = 1, so b(t) = b_0 + b_1t with |b| = 1 almost everywhere, so b_1 = 0 and p(H_2) = 0 = D(X). ∎

**Lemma 4.** For i ≠ j, p(z_iz_j) ≤ 2(D_i + D_j), strictly if D_i + D_j > 0.

*Proof.* With X_± = (z_i ± z_j)/√2, z_iz_j = (H_2(X_+) − H_2(X_−))/√2, so p(z_iz_j) ≤ p(H_2(X_+)) + p(H_2(X_−)) ≤ 2(D(X_+) + D(X_−)) = 2(D_i + D_j) by the parallelogram identity. ∎

*Main estimate.* Subtracting s from every weight,

    S_κ(h) − S*_κ = −Σ_{i∈A}(κ_i − s)D_i − Σ_{b∈B}(s − κ_b)p_{e_b} + Σ_{|α|≥2}(κ^α − s)p_α.   (4)

Modes with an index in B have κ^α ≤ s. Modes in A of degree at least 3 other than H_k(z_1) have κ^α ≤ κ_1²κ_2 ≤ s by (i). Moreover k(r^k − s)_+ ≤ 2(r² − s)_+ for k ≥ 3, strictly if r² > s. This is clear if r² ≤ s. If r² > s, (ii) with i = 1 gives s ≥ 2r² − r, and we need kr^k − 2r² < (k − 2)s. For r < 1/2 the left side is negative, since kr^{k−2} ≤ k2^{2−k} < 2. For r ≥ 1/2 it is enough that g(r) = kr^{k−1} + k − 2 − (2k − 2)r < 0, which holds on [1/2, 1) because g is convex, g(1) = 0 and g(1/2) = k2^{1−k} − 1 < 0. With Lemmas 3 and 4,

    S_κ(h) − S*_κ ≤ Σ_{i∈A} D_i[2Σ_{j∈A}(κ_iκ_j − s)_+ − (κ_i − s)] ≤ 0.

*Equality.* First, D_i = 0 whenever κ_i > s. If κ_iκ_j ≤ s for all j ∈ A, the bracket is −(κ_i − s) < 0. Otherwise rκ_i > s, so r² > s. For i = 1, strictness for k ≥ 3 forces p(H_k(z_1)) = 0 for k ≥ 3, and then p(H_2(z_1)) = 2D_1, so D_1 = 0 by Lemma 3. For i ≥ 2, D_1 = 0 and equality in Lemma 4 for (1, i) force D_i = 0. Now let |α| ≥ 2. If κ^α < s, then p_α = 0 by (4). If κ^α ≥ s, every active index i has κ_i > s, so z_i lies in the span of h. Any element G of that span is then jointly normal with these z_i, so E[G | those z_i] is linear and E[GH_α] = 0. So p_α = 0 for all |α| ≥ 2, h is linear, and Proposition 0 applies.

*Special cases.* If κ_1κ_2 ≤ s, (i) holds and in (ii) only (r² − s)_+ can be nonzero, for i = 1. It is needed that 2(r² − s)_+ ≤ r − s, which follows from s ≥ 2r² − r. For M = 2, κ_1κ_2 < κ_2 = s. ∎

### Theorems 4 and 6

*Theorem 4.* By the tower property, E[h(z′) | h(z)] = E[E[h(z′) | z] | h(z)], so J(h) ≤ E|E[h(z′) | z]|² = Σ‖T_ρh_i‖² = Σ⟨h_i, T_ρ²h_i⟩ = S_{ρ²}(h), with equality iff E[h(z′) | z] is a function of h(z) almost surely. For U = O[I 0]R ∈ 𝒰, E[Uz′ | z] = O diag(ρ_1, ..., ρ_M)(Rz)_A is a function of Uz. For h = OΦ(z̃_A) with z̃ = Rz, E[h(z′) | z] is a function of z̃_A only, because the coordinates of z̃ evolve independently, and h is an injective function of z̃_A. So equality holds in both cases, and J(Uz) = S*_{ρ²}. Theorems 1 and 3 give upper bounds for S_{ρ²} ≥ J, and Theorem 2 gives encoders with J = S_{ρ²} > S*_{ρ²}. If J(h) = S*_{ρ²} in the setting of Theorem 3, then S_{ρ²}(h) = S*_{ρ²}, so uniqueness carries over. ∎

*Corollary 5.* (a) With x = ρ_1, ρ_*(x²) < ρ_*(x)² is equivalent to (2x² − 1)(2 − x)² < (2x − 1)²(2 − x²), and the difference of the two sides is 6(x − 1)³(x + 1) < 0. (b) The score of a class is at most J(h), and linear predictors attain J at Uz. ∎

*Theorem 6.* Let w = Az + Ba. Then E[h(z′) | z, a] = E[h(z′) | w]. If z″ = w + ξ′ with an independent copy ξ′ of ξ, then J(h) ≤ E|E[h(z′) | w]|² = E⟨h(z′), h(z″)⟩, where (z′, z″) is normal with standard marginals and cross-covariance R. In an eigenbasis of R this is S_κ. Equality holds if h is injective, in particular for Qz and for the encoders of Theorem 2, which are diffeomorphisms for M = N. The rest is as for Theorem 4, and κ_N > κ_1² implies κ_N > κ_1κ_2 and κ_N > 2κ_1² − κ_1. ∎

## Reproduce

`python sim/check.py` (one core, a few seconds; needs numpy, scipy and sympy) computes the second variation on the tangent space, for Hermite degrees up to 3 or 5 and without using its block form, and compares its sign with the threshold for (M, N) = (2, 3), (2, 4), (3, 4), (1, 3) and 60 random spectra each, locates the boundary by bisection, checks the dimension of the null space and identity (3), evaluates S_κ for the encoders of Theorem 2 by quadrature with κ = ρ and κ = ρ², and checks Corollary 5(a) exactly.

## References

1. D. Klindt, Y. LeCun, R. Balestriero. When does LeJEPA learn a world model? arXiv:2605.26379.
2. M. Marchesi. When does LeJEPA lose fast variables? Temporal alignment in multi-timescale and non-Gaussian worlds. Zenodo, 2026, doi:10.5281/zenodo.25311262.
3. C. Wang, X. Gao. Resolving rotational ambiguity in JEPA world models with anisotropic predictors. arXiv:2612.24874.
4. X. Zhang, Y. Guan, B. Zhang, H. Li, Y.-Q. Zhang, S. E. Li. On the identifiability of controlled world models. arXiv:2607.22430.
5. T. Chen. Why JEPA and LeJEPA can fail at every global optimum. arXiv:2612.26987.
6. L. Nicollier, E. Meinhardt-Llopis, M. Pic, P. Musé, G. Facciolo. Beyond Gaussian worlds: latent geometry matters for JEPAs. arXiv:2609.21656.
