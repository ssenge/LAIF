# One change among N sites, probed by m quantum particles

Numbers in square brackets refer to the list at the end.
Labels: PROVED (complete proof here), NUMERICAL, OPEN. Exact and numerical checks: the program sim/check.py.

## 0. Setting

N sites hold bits x_1,...,x_N. Hypothesis "none" (x = 0) has weight c > 0. Hypothesis "site i" (only x_i = 1) has weight w_i > 0. The task is to decide between "none" and "some site". Weights are prior probabilities up to a common factor.

**Definition (admissible strategy).** A strategy with m particles consists of the following.
1. *Preparation.* Any joint quantum state, not depending on x, of at most m particles spread over the N sites and any number of reference arms (paths that meet no device), of a reference system held by the decoder, and of memories K_1,...,K_N held at the sites. Superposed particle numbers, any internal dimension, and any entanglement or shared randomness between these systems are allowed.
2. *Encoding.* Site i applies a quantum channel (completely positive and trace preserving; no post-selection), depending on x_i only, to the particle modes at site i and to K_i. It does not raise the particle number. In particular an empty site stays empty.
3. *Decoding.* The decoder receives the particle modes, the reference arms and the reference system, and applies any measurement. It never receives the memories K_i or anything else from the sites.

The last sentence is necessary: if a memory were handed over, x_i could be written into it without any particle.

The particles may be distinguishable, bosons or fermions. For fermions "tensor product over sites" means the graded product.

Relation to [1]: there m = 1, the particle has N paths and internal dimension d, and the sites apply unitaries. This is a subset of the class above.

**Relation to search.** A search oracle in phase form acts as O|i> = (−1)^(x_i)|i> and leaves an idle state |R> unchanged. For m = 1 the problem is therefore: one query to this oracle, with an idle arm, to decide between "no marked item" and "exactly one marked item" (each item equally likely). For general m it is m parallel queries. Theorem 1 gives the exact optimum of this decision problem for every N, every m and every prior weight c. It also shows that no other local device does better than the phase oracle with an idle arm (Corollary 3). The case of one query may be contained in older work on search (see README).

**Condition (H).** There are commuting projectors P_1,...,P_N ("site i is occupied") with sum n̂ ≤ m on the space that supports all the vectors below. The state is a unit vector ψ under "none" and a unit vector ψ_i under "site i", with (1−P_i)ψ_i = (1−P_i)ψ.

Since both are unit vectors, |P_iψ_i| = |P_iψ|.

**Value.** Let T = c|ψ><ψ| − Σ w_i|ψ_i><ψ_i|. It is a rank-one positive term minus a positive operator, so it has at most one positive eigenvalue (Weyl). The best decision accepts "none" on the positive part of T, so

 P_success = (Σw_i + M_+)/(c + Σw_i), M = max over unit φ of c|<φ|ψ>|² − Σ w_i|<φ|ψ_i>|².

For c = w_i = 1 the fingerprinting inequality of [1] says that P_success ≤ N/(N+1) for N−1 classical particles. Its violation is δ = M_+/(N+1).

**Lemma 1 (every strategy reduces to (H)). PROVED.** The success probability of every admissible strategy is at most the maximum over models with (H).

*Proof.*
1. The optimal success probability is convex in the prepared state, so a pure state suffices; a purification held by the decoder only helps.
2. Fix site i and x_i. Dilate the operation to an isometry V_i^x from (site i) ⊗ K_i to (site i) ⊗ K_i ⊗ E_i, where E_i is an environment that the decoder does not receive. For fermions the operations respect parity, and the dilation is chosen even (it commutes with the total parity) by letting E_i carry a parity as well.
3. An empty site stays empty, so V_i^x(|vac>⊗|k>) = |vac> ⊗ W_i^x|k> with an isometry W_i^x from K_i to K_i ⊗ E_i. After enlarging E_i there is a unitary on K_i ⊗ E_i, depending on x_i, that maps W_i^x|k> to |k>|e_0> for all k. For fermions this unitary can be chosen even, after enlarging E_i. Apply it. It acts only on systems the decoder does not receive, so the success probability is unchanged. Now V_i^x(|vac>⊗|k>) = |vac>|k>|e_0> for both settings.
4. Let P_i be the projector "site i is not empty" before the encoding, and Π_i the projector onto the complement of |vac> ⊗ K_i ⊗ |e_0> after it. The isometry V_i^x maps the empty sector onto the range of 1−Π_i, hence the occupied sector into the range of Π_i. So Π_iV_i^x = V_i^xP_i, and V_i^0, V_i^1 agree on the range of 1−P_i.
5. Let ψ_0 be the output with all settings 0 and ψ_i the output with setting 1 at site i only. By step 4, (1−Π_i)ψ_i = (1−Π_i)ψ_0. The Π_i commute, and all outputs lie in the span of their joint eigenspaces with at most m occupied sites, since at most m particles occupy at most m sites.
6. Handing all K_i and E_i to the decoder after step 3 only helps. This gives a model with (H), with ψ = ψ_0. ∎

Step 3 comes before step 6 for a reason: without it, the environment of an empty site could record x_i.

## 1. The key inequality

**Lemma 2. PROVED.** Assume (H). Let φ be a unit vector in the support space with A = <φ|ψ> ≥ 0 (choice of phase). Put a_i = <φ|P_iψ>, b_i = <φ|P_iψ_i>, t_i = |P_iφ||P_iψ|, s_i = Re a_i + t_i. Then |a_i|, |b_i| ≤ t_i, s_i ≥ 0,

 (1) Σ s_i ≤ m(1+A),
 (2) |<φ|ψ_i>| = |A − a_i + b_i| ≥ (A − s_i)\_+.

*Proof.* The bounds on a_i and b_i are Cauchy-Schwarz with |P_iψ_i| = |P_iψ|. For (2), take real parts: Re(A − a_i + b_i) ≥ A − Re a_i − t_i.

For (1), let H = m − n̂ ≥ 0, x = <φ|n̂φ>, y = <ψ|n̂ψ>. Then Σ Re a_i = mA − Re<φ|Hψ> ≤ mA + √((m−x)(m−y)), and Σ t_i ≤ √(xy). Finally √((m−x)(m−y)) + √(xy) ≤ m by Cauchy-Schwarz in the plane, with equality iff x = y. ∎

## 2. Equal site weights: the exact optimum

**Theorem 1 (contains Conjecture 1 of [1]). PROVED.** Let w_i = 1. The maximum of M over all admissible strategies with m particles is

| range | M(N,m,c) | optimal A |
|---|---|---|
| N ≤ 2m | c (perfect discrimination) | 1 |
| N > 2m, cN ≤ (N−m)(N−2m) | c m² / ((N−m)² − cN) | m(N−m)/((N−m)² − cN) |
| N > 2m, cN ≥ (N−m)(N−2m) | c − (N−2m)²/N | 1 |

For N > 2m it is reached with the N sites alone, one common unitary at all sites, and internal dimension d = 2 (in the third row d = 1).

*Upper bound.* M ≤ c is clear. Let N > 2m. By (2), then convexity and monotonicity of x ↦ x_+² with (1),

 Σ|<φ|ψ_i>|² ≥ Σ(A − s_i)\_+² ≥ N(A − m(1+A)/N)\_+² = ((N−m)A − m)\_+²/N.

So M ≤ max over 0 ≤ A ≤ 1 of G(A) = cA² − ((N−m)A − m)\_+²/N.
- For A ≤ m/(N−m) < 1, G = cA² is increasing.
- Beyond that point, N G'(A)/2 = cNA − (N−m)((N−m)A − m).
- If cN ≥ (N−m)(N−2m), then G' ≥ 0 on the whole range, because (N−m) − m/A ≤ N−2m. The maximum is at A = 1.
- Otherwise G is concave beyond that point, with its zero of G' at the listed A, which is at most 1. Insertion gives the value.

*Attainment, N > 2m.* Let A be the optimal value and U = −Z = diag(−1, 1) at every site. Let |S> mean "one particle at each site of S", with |S| = m, and

 ψ = C(N,m)^(-1/2) Σ_S |S> ⊗ (α|0...0> + β|1...1>), α² = (1+A)/2, β² = (1−A)/2.

Only the particle at site i meets the device i, so ψ_i has the sign of the |0...0> component reversed for S containing i. Take φ equal to ψ with β replaced by −β. Then <φ|ψ> = α² − β² = A and <φ|ψ_i> = A − 2α²m/N = A − m(1+A)/N ≥ 0. So M ≥ G(A). For A = 1, β = 0 and the common unitary is the phase −1.

*Attainment, N ≤ 2m.* Split the sites into two disjoint sets S, S' of size at most m. Take ψ = (|S> + |S'>)/√2 and U = −1, and put the m − |S| or m − |S'| spare particles into a reference arm, so that both terms have exactly m particles. Each site has weight 1/2, so <ψ|ψ_i> = 0 for all i, and measuring ψ decides without error.

Without a reference arm and for distinguishable particles or bosons, N ≥ 2: use U = diag(−1, 1), one particle in internal state |0> at each site of the set, and the spare particles in internal state |1> at one of these sites. They are not affected by U. ∎

**Corollary 1 (the conjecture). PROVED.** With m = 1, c = 1, the maximal violation of the fingerprinting inequality (20) for every d ≥ 2 is

 δ_N = 1/((N+1)(N² − 3N + 1)) for N ≥ 4, δ_3 = 1/6, δ_2 = 1/3,

reached with d = 2 and equal unitaries. Nothing in the class of Section 0 improves it: mixed inputs, general site operations, entanglement shared beforehand among particle, sites and decoder, or superposed particle number. For N = 3 the optimum has A = 1 and is reached with d = 1. For N ≥ 4, A = (N−1)/(N²−3N+1) < 1.

**Corollary 2 (m particles). PROVED.** For c = 1, N > 2m and N ≤ (N−m)(N−2m): δ = m²/((N+1)((N−m)² − N)).

**Corollary 3 (a reference arm replaces the internal degree of freedom). PROVED.** The devices act trivially on the components |S>|1...1>. They can be replaced by one component |R> in which all m particles sit in a reference arm that carries no bit:

 ψ = √((1+A)/2) C(N,m)^(-1/2) Σ_S|S> + √((1−A)/2)|R>, phases −1 at the sites.

The same computation gives the same M. So phase encoding with one empty reference arm already reaches the d ≥ 2 optimum.

**Corollary 4 (more than two values per site). PROVED.** Let site i take a nonzero value v with weight w_{iv}. The bound (2) holds for each v separately, so M is the value of the problem with w_i = Σ_v w_{iv}. It is reached by using the same unitary for all nonzero values.

**Remark (second-order bound).** Theorem 2 of [1] gives M = 2/((N−1)(N−2)) for general second-order interference. The ratio of the quantum optimum to it tends to 1/2.

## 3. Comparison with classical particles for every prior

With K < N classical particles the extreme strategies are K-juntas [1]: deterministic answers that depend on at most K of the N bits. A K-junta that answers "none" on x = 0 also answers "none" on at least N−K of the single-change inputs. So the classical value is (c − r)\_+, r = N−K ≥ 1, w_i = 1.

**Theorem 2. PROVED.** Let N > 2m and K* = 4m(1 − m/N), so that N − K* = (N−2m)²/N.
- (a) If K < K*, m quantum particles are strictly better than K classical ones for every prior weight c > 0.
- (b) If K* ≤ K < N, they are strictly better exactly for c < c_K, where c_K is the smaller root of c² − (N−2m+r)c + r(N−m)²/N = 0.
- For m = 1, K = N−1 and N ≥ 4: c_K = (N−1)/2 · (1 − √(1−4/N)).

*Proof.* Let Q(c) be the quantum value and κ = (N−m)(N−2m)/N. Q(c) > 0 always, so consider D(c) = Q(c) − (c − r). Q is a maximum over A of functions linear in c with slope A² ≤ 1, so D is nonincreasing. It is strictly decreasing for c < κ, where the optimal A is below 1. For c ≥ κ, D = r − (N−2m)²/N.

(a) This constant is positive, so D > 0 everywhere.

(b) The constant is ≤ 0. Also D(0+) = r > 0, so D has one zero in (0, κ], and D > 0 exactly before it. There c m² = (c−r)((N−m)² − cN), which is N times the stated quadratic. At κ the quadratic is ≤ 0, so κ lies between its roots and the zero is the smaller root. For c ≤ r the classical value is 0 and the quantum value is larger, in agreement with D > 0. ∎

Example. N = 4, m = 1, K = 3: c_K = 3/2, and for every c ≥ 3/2 one quantum particle ties exactly with three classical ones.

## 4. Unequal site weights

**Theorem 3. PROVED.** For N > 2m and any w_i > 0,

 M = max over 0 ≤ A ≤ 1 of [ cA² − min_p Σ w_i (A − (1+A)p_i)\_+² ], p_i ≥ 0, Σp_i = m.

It is reached with one common unitary. For N ≤ 2m, M = c. If W = Σ1/w_i satisfies W·min w_i ≥ N − 2m, the inner minimum is ((N−m)A − m)\_+²/W and M is Theorem 1 with cN replaced by cW:
c m²/((N−m)² − cW) if cW ≤ (N−m)(N−2m), else c − (N−2m)²/W.

*Proof.* Upper bound: Lemma 2 with p_i = s_i/(1+A). A sum below m can be raised to m without raising the cost.

Attainment: for A < m/(N−m) the inner minimum is 0 and cA² increases, so an optimal A is at least m/(N−m). Then NA ≥ m(1+A), and some minimiser has p_i ≤ A/(1+A) ≤ 1/2 for all i. A vector in [0,1]^N with sum m is the marginal vector of a distribution P_S on m-subsets. Use the state of Theorem 1 with amplitudes √P_S. Then <φ|ψ_i> = A − (1+A)p_i ≥ 0, which gives the value.

Closed form: by Cauchy-Schwarz Σ w_i y_i² ≥ (Σy_i)²/W, with equality for y_i = λ/w_i, λ = ((N−m)A − m)/W. This needs p_i ≥ 0, that is λ ≤ A w_i, which follows from N − m − m/A ≤ N − 2m ≤ W min w_i. The maximisation over A is the one in Theorem 1. ∎

## 5. All optimal strategies

**Theorem 4. PROVED.** Let w_i = 1, N > 2m, and let A* be the optimal A of Theorem 1. Under (H), ψ, ψ_i is optimal iff there is a unit φ with <φ|ψ> = A* and
- (E1) P_iψ_i = −P_iφ and |P_iφ| = |P_iψ| for all i,
- (E2) √H φ = −√H ψ, H = m − n̂,
- (E3) <φ|P_iψ> is real and <φ|P_iψ> + |P_iψ|² = m(1+A*)/N for all i.

*Proof.* The maximiser of G is unique, so A = A*.

If the mean of A − s_i is positive, equality in the convexity step forces all A − s_i to be equal and Σs_i = m(1+A). This is the case: at A* the mean is (A*(N−m) − m)/N, which is positive because A* > m/(N−m).

Equality in (1) forces x = y, then |P_iφ| = |P_iψ| for all i, and √Hφ = −√Hψ (norms √(m−x) = √(m−y)). Equality in (2) with a positive right side forces Im a_i = Im b_i and Re b_i = −t_i, so b_i = −t_i, a_i is real, and P_iψ_i = −P_iφ. Conversely, (E1) and (E3) give <φ|ψ_i> = A* − m(1+A*)/N ≥ 0 for all i, hence the value G(A*). (E2) is not needed for this direction. It follows from (E1) and (E3): with y = <ψ|n̂ψ>, summing (E3) gives <φ|n̂ψ> = m(1+A*) − y, so −<φ|Hψ> = m − y = |√Hφ||√Hψ|. ∎

**Corollary 5 (one particle, no reference arm). PROVED.** Let m = 1, all weight on the N sites, 0 < c < (N−1)(N−2)/N. The optimal strategies are exactly these: numbers α_i in (−1, 1] with Σ 1/(1+α_i) = N/(1+A*), weights p_i = (1+A*)/(N(1+α_i)), site vectors χ_i^(0) (setting 0) and χ_i^(1) = −φ_i with <φ_i|χ_i^(0)> = α_i.
- The optimal input need **not** be uniform. Example N = 4, c = 1: p = (4/15, 4/15, 7/30, 7/30), α = (1/2, 1/2, 5/7, 5/7), A* = 3/5, M = 1/5.
- With a common input vector and equal unitaries all α_i agree, so p_i = 1/N is forced.
- For c ≥ (N−1)(N−2)/N: A* = 1, φ = ψ, p_i = 1/N and χ_i^(1) = −χ_i^(0) are forced.

**Corollary 6 (d = 1 is strictly worse). PROVED.** For exactly one particle on the N sites (no reference arm, no superposition with the empty state), d = 1, phases only, and 0 < c < (N−1)(N−2)/N, the maximum of M is strictly below Theorem 1.

*Proof.* The d = 1 maximum is attained (compact set). If it were equal, α_i would be a real phase in (−1, 1], hence α_i = 1 for all i and A* = 1, a contradiction. ∎

## 6. Phases only (exactly one particle on the N sites, d = 1, w_i = 1)

In this section exactly one particle is present and it is at one of the N sites with certainty. There is no reference arm. A superposition with the empty state is excluded, since the empty component would act as the reference arm of Corollary 3. The sites apply phases. Entanglement with a reference system held by the decoder may be allowed: it leaves |b_i| = |a_i| and Σ|a_i| ≤ 1, and so formula (3), unchanged.

Let M₁(N,c) be the maximum here. Dividing by A: with z_i = a_i/A,

 (3) M₁ = max over z in C^N, Σz_i = 1, of [c − Σ g_i²]/(Σ|z_i|)², g_i = |1−z_i| − |z_i|,

whenever the right side is positive.

*Proof of (3).* |b_i| = |a_i| and b_i has a free phase, so the least value of |A − a_i + b_i| is ||A−a_i| − |a_i||. Also Σ|a_i| ≤ 1 gives A ≤ 1/Σ|z_i|, with equality for p_i = |φ_i|² = |z_i|/Σ|z_j|. ∎

**Theorem 5 (one site different from the rest). PROVED.** Let N ≥ 4, c = 1. Among phase strategies in which N−1 of the N phases are equal, with arbitrary weights p_i, the maximum is

 M = (N−1)/(4(N−1)(N−2)(N−3) − 1), that is 3/23, 4/95, 5/239, 6/479 for N = 4, 5, 6, 7.

Hence M₁(N,1) is at least this. For 0 < c < 1 and N ≥ 5 the maximum in the class is, with k = (N−2)/c, (Nk − N + 2)/(k(4(N−1)k(k−1) − 1)).

*Proof.* Let n = N−1, let site 0 be the special one, and let e^{iθ} be the common phase of the others.

1. For fixed Z = Σ_{i≥1} z_i, the cost Σ_{i≥1}|1 − (1−e^{iθ})z_i|² depends on the z_i only through Z and Σ|z_i|². Both Σ|z_i|² and Σ|z_i| are least at z_i = Z/n. So take z_i = w = (1−z_0)/n.
2. Put g = |1−z_0| − |z_0|, h = |1−w| − |w|, R = |z_0| + |1−z_0|. The value is at most ε²/R² with ε² = c − g² − nh², if this is positive.
3. Squaring |1−z_0| = |z_0| + g gives 2Re z_0 = 1 − gR. Squaring |1−w| = |w| + h with n|w| = (R+g)/2 gives n − 2 + 2Re z_0 = nh² + h(R+g). Together: R(g+h) = n − 1 − nh² − gh.
4. Insert n − 1 = k(ε² + g² + nh²): R(g+h) = kε² + q, q = kg² − gh + n(k−1)h². The form q is positive definite, with matrix Q = [[k, −1/2], [−1/2, n(k−1)]].
5. So R(g+h) ≥ 2ε√(kq) and (g+h)² ≤ q·(1ᵀQ⁻¹1), hence ε²/R² ≤ (1ᵀQ⁻¹1)/(4k). This is the stated value.
6. Equality needs (g,h) proportional to Q⁻¹1, which is proportional to (n(k−1)+1/2, k+1/2), and kε² = q. This fixes g, h > 0 and R. A point z_0 exists if R ≥ 1 and g ≤ 1, and it determines w and h' = |1−w| − |w|. Both h and h' solve the quadratic equation of step 3 in h. The sum of its roots is −(R+g)/n = −2|w|. If h' were not the positive root h, then h' = −2|w| − h < −2|w|, which contradicts h' ≥ −|w|. So h' = h.
7. g < 1 since g² < c ≤ 1. For n ≥ 4: nh² + gh + g + h < 1 + 1 + 2/√n ≤ 3 ≤ n−1, so R > 1. For n = 3, c = 1: ε² = 69/193 and M = 3/23, so R² = 529/193 > 1. ∎

**Theorem 6 (upper bound for all phase strategies). PROVED.** For 0 < c < N−2,

 M₁(N,c) ≤ c²/(2(N−2)(N−2−c)), in particular M₁(N,1) ≤ 1/(2(N−2)(N−3)).

*Proof.* Squaring |1−z_i| = |z_i| + g_i gives 1 − 2Re z_i = g_i² + 2g_i|z_i|. Summing, 2Σg_i|z_i| = N − 2 − Γ with Γ = Σg_i². Let ε² = c − Γ > 0 and k = (N−2)/c > 1. Then N − 2 − Γ = kε² + (k−1)Γ ≥ 2ε√(k(k−1)Γ).

Let R = Σ|z_j|. For each i, |1−z_i| ≤ R − |z_i|, so if g_i ≥ 0 then 2|z_i| ≤ R. Hence 2Σg_i|z_i| ≤ R(g_(1) + g_(2)) ≤ R√(2Γ), where g_(1), g_(2) are the two largest positive values (or zero). The left side is positive, so Γ > 0. Therefore ε²/R² ≤ 1/(2k(k−1)). ∎

**Lemma 3. PROVED.** Let v_j = l_j(−sin ν_j, ±cos ν_j) be finitely many vectors in the plane, l_j > 0, 0 < ν_j ≤ π/2, with Σsin²ν_j < 1. Let s = Σ l_j sin ν_j. Then

 (4) Σ|v_j| + |Σv_j| ≥ 4 s √(1 − Σsin²ν_j).

*Proof.*
1. *Reduction to two vectors.* Replace all vectors with sign + by their sum. This keeps s and Σv_j, does not raise Σ|v_j|, and the sine of the sum is at most the largest sine, so Σsin² does not rise. Do the same for the sign −. So there are one or two vectors. For one vector (4) is 2l ≥ 4l sin ν cos ν, which holds.
2. *Two vectors, v_0 up and v_1 down.* Put ψ = ν_0+ν_1, χ = ν_0−ν_1. Then 1 − sin²ν_0 − sin²ν_1 = cos ψ cos χ > 0, so ψ < π/2. The vectors v_0, v_1 and −(v_0+v_1) form a triangle with angle ψ between the sides l_0, l_1. Let β_1, β_0 be the angles opposite to l_0, l_1 and D the diameter of the circumcircle. Put b = (β_0+β_1)/2 = (π−ψ)/2 and e = (β_1−β_0)/2, so |e| ≤ b.
 - The perimeter is 4D cos(ψ/2)cos(β_0/2)cos(β_1/2) = 2D cos(ψ/2)(p + cos e), with p = sin(ψ/2) = cos b ≤ cos e.
 - s = D(sin ν_0 sin β_1 + sin ν_1 sin β_0) = D sin ψ cos(χ/2 − e).
 - So (4) is equivalent to p + cos e ≥ 4p √(1−2p²) f(χ), where f(χ) = √(cos χ) cos(χ/2 − e).
 By symmetry let χ ≥ 0. Also χ ≤ ψ.
3. *Case e ≤ 0.* Then f ≤ cos e. For 0 < p, AM-GM gives 4√(1−2p²) ≤ 4 − 4p² and 1 + 1/p − (4−4p²) = (p+1)(2p−1)²/p ≥ 0. So (5): 1 + p ≥ 4p√(1−2p²). Hence p + cos e ≥ (1+p)cos e ≥ 4p√(1−2p²) cos e.
4. *Case e ≥ 3ψ/2.* The logarithmic derivative of f is ½(tan(e − χ/2) − tan χ), which is ≥ 0 for χ ≤ 2e/3. So f(χ) ≤ f(ψ). Put u = (b+e)/2, v = (b−e)/2 ≥ 0. Then p + cos e = 2cos u cos v and cos(ψ/2 − e) = sin(b+e) = 2 sin u cos u. The claim becomes cos v ≥ −4 cos b cos 2b sin u. With sin u = sin(b−v), the right side is −sin(4b) cos v + 4cos²b cos(2b) sin v. The second term is ≤ 0 because cos 2b = −cos ψ < 0. So the right side is ≤ cos v.
5. *Case 0 < e < 3ψ/2.* The maximum of f over χ ≥ 0 is at χ = 2e/3 and equals (cos 2κ)^(3/2), κ = e/3 < ψ/2. Put x = sin²κ, w = cos 2κ = 1−2x, C = cos e = cos 3κ = √(1−x)(1−4x). Then √x ≤ p ≤ C, so κ ≤ π/8 and x < 0.15. By AM-GM 4√(1−2p²) w^(3/2) ≤ 2w(1 − 2p² + w) = 4w(1−x−p²). So it suffices that
 q(p) = C + p(1 − 4w(1−x)) + 4wp³ ≥ 0.
 Let B = 4w(1−x) − 1 = 3 − 12x + 8x² > 0. For p > 0, q is least at p_0² = B/(12w), with q(p_0) = C − 8wp_0³.
 - *x ≤ 0.14.* q(p_0) ≥ 0 is equivalent to 27wC² ≥ B³. The difference is x(27 − 378x + 1728x² − 3168x³ + 2304x⁴ − 512x⁵). Call the bracket β(x). On [0, 0.14], β'' = 3456 − 19008x + 27648x² − 10240x³ ≥ 3456 − 2662 − 29 > 0, so β' ≤ β'(0.14) < −56. Hence β is decreasing there, and β(0.14) = 1107188/9765625 > 0.
 - *x ≥ 0.14, C ≥ p_0.* Here 8wp_0² = 2B/3 ≤ 1, so q(p_0) ≥ C − p_0 ≥ 0.
 - *x ≥ 0.14, C < p_0.* q decreases on [0, C], so q(p) ≥ q(C) = 2C(1 − 2w(1−x−C²)). Here 1−x−C² = 8x(1−x)(1−2x), and 2w(1−x−C²) = 16x(1−x)(1−2x)² = sin²(4κ) ≤ 1, since 4x(1−x) = sin²(2κ). ∎

**Theorem 7 (exact asymptotics for phases only). PROVED.** N² M₁(N,1) → 1/4.

*Proof.* The lower bound is Theorem 5. For the upper bound take a maximiser z in (3), with G = Σg_i², ε² = 1 − G, R = Σ|z_i|. All O() are uniform.
1. By Theorem 5, ε²/R² ≥ 1/(4N²), so R ≤ 2N. As in Theorem 6, 2Σg_i|z_i| = N − 2 − G ≥ N − 3.
2. Let F = {i : g_i ≥ N^(−1/4)}. Then |F| ≤ √N because G < 1. The other sites contribute at most 2N^(−1/4)R = O(N^(3/4)) to the sum in step 1. So s = Σ_F g_i|z_i| ≥ N/2 − O(N^(3/4)).
3. For i in F let r = |z_i|, z_i = x + iy, g = g_i, and v_i = r(−g, ±√(1−g²)) with the sign of y. From 1 − 2x = g² + 2gr we get |x + gr| ≤ 1/2. So |y² − r²(1−g²)| = |x² − g²r²| ≤ r and ||y| − r√(1−g²)| ≤ √r. Summing over F, the total error is at most √N/2 + √(|F|R) = O(N^(3/4)).
4. The sites outside F have total length at least |1 − Σ_F z_i| ≥ |Σ_F v_i| − O(N^(3/4)). So R ≥ Σ_F|v_i| + |Σ_F v_i| − O(N^(3/4)).
5. Lemma 3 gives R ≥ 4sε − O(N^(3/4)) ≥ 2Nε − O(N^(3/4)).
6. The proof of Theorem 6 gives N − 3 ≤ 2Σg_i|z_i| ≤ √2 R, so R is at least of order N. Hence ε/R ≤ (1 + O(N^(−1/4)))/(2N). ∎

**Corollary 7 (cost of phase encoding). PROVED.** For m = 1, c = 1 the optimum with d = 2 or with a reference arm has N²M → 1. So phase encoding with exactly one particle on the N sites (no reference arm, no superposition with the empty state) loses exactly a factor 4 for large N.

**Comparison with [2], and the order in N. PROVED.** The violation in [2] is the left side of p(0|0...0) + Σ_i p(1|only x_i = 1) ≤ N minus N, which is M_+ for c = 1. The normalisation of [1] is smaller by the factor 1/(N+1). In [2] phases with equal weights p_i = 1/N are studied. A family with violation 1/(N(N−2)(N−3)) (N > 3, in the normalisation M) is given and agrees there with a numerical search over all phases for N = 4, 5, 6. For N = 2, 3 the values 1 and 2/3 are reached there. The outlook of [2] says: "It would be good to know whether an O(N^−3) violation is optimal, for not only the generalized fingerprinting inequality but also for all other facets". The class there is one particle on N paths in any state, without internal degree of freedom, with local operations that add no particles (phases and loss). For this inequality the answer is that the order N^(−3) is not optimal. The largest violation V_N in that class satisfies

 (N−1)/(4(N−1)(N−2)(N−3) − 1) ≤ V_N ≤ 1/(N² − 3N + 1), N ≥ 4,

so its order is exactly N^(−2). The lower bound is Theorem 5, whose strategies have unequal weights; the upper bound is Theorem 1. An upper bound of this order also follows from Theorem 2 of [1]. That unequal weights together with unequal phases do better for d = 1 was found numerically in [1]. The limit 1/4 of Theorem 7 is proved for phases only, not for loss. The question for the other facets is not treated here.

**Statement 8. NUMERICAL.** For c = 1 the class of Theorem 5 is optimal among all phase strategies for every N ≥ 4: M₁(N,1) = (N−1)/(4(N−1)(N−2)(N−3) − 1). A free search agrees for N = 4 to 10, 14, 20 and 30 (sim/check.py contains N = 4 to 7). Theorem 7 proves it to leading order.

**Statement 9. NUMERICAL.** For small c the class is not optimal. At c = 1/2 the search gives 0.009655 against 0.009395 (N = 5) and 0.005114 against 0.004915 (N = 6).

## 7. Open
- OPEN: Statement 8 for every finite N, and the exact M₁(N,c) for small c.
- OPEN: several uses in sequence (one particle passing the sites T times with operations in between). Condition (H) fails after the second pass, so Lemma 1 does not apply. Parallel use is Theorem 1.
- OPEN: exactly m particles on the N sites with phases only (no reference arm, no superposition with smaller particle numbers).
- OPEN: hypotheses with two or more changed sites.

## References
- [1] Acquisition of delocalized information via classical and quantum carriers. Phys. Rev. Research 8, 013102 (2026), doi 10.1103/gw7g-s64f.
- [2] Building multiple access channels with a single particle. Quantum 6, 653 (2022), doi 10.22331/q-2022-02-16-653.
