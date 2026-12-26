# Proof: the quadratic bound in the query dimension is tight up to polylog(K)

Numbers refer to the reference list of the root README; [660] is the source of the model and of Theorems 5.12, 6.2 and 6.3 and Section 7 quoted below.

## 1. Model and dimension

Finite label set Y with |Y| = K, instance set X, H ⊂ Y^X, a fixed query family Q ⊂ 2^Y, a realizable target h* ∈ H. In each of m rounds an instance x_t is drawn i.i.d. from an unknown distribution, the learner chooses a query Q_t ∈ Q (adaptively, depending on x_t and the history) and sees b_t = 1{h*(x_t) ∈ Q_t}; the output may be improper. m_Q(H; ε, δ) is the least m such that for every distribution and every h* ∈ H the output has error at most ε with probability at least 1 − δ.

Dimension [660]: for a set C of labels ρ_Q(C) = min over Q-decision trees T with at least 2 cells on C of depth(T)·(|C| − 1)/(|Π_T(C)| − 1), with ρ_Q(C) = 0 for |C| = 1 and ∞ if no such tree exists. For W ⊂ H restricted to x_1, …, x_d, r_i(W) = min over v of ρ_Q of the i-line of W through v, and D_Q(H) = sup_W Σ_i r_i(W). Lemma 5.3 of [660] gives ρ_Q(C) ≥ log₂|C|. A class is non-trivial in the sense of Definition 6.1 of [660] if some W has two instances differing at a single point.

## 2. The construction

Parameters: d ≥ 2, q prime, k = 2⌈log₈(120 d)⌉ + 2, q ≥ 48 ln(100 d) (then q ≥ 2k).

- Y = F_q^(2k), so K = q^(2k). F: Y → F_q^k is the linear map given by a k × 2k Vandermonde matrix with distinct nodes. Any k columns are independent, so for each β ∈ F_q^k on the coset Y_β = F^(−1)(β) (of size q^k) any k coordinates of a uniform y ∈ Y_β are uniform on F_q^k.
- X = {x_0, x_1, …, x_d}. H consists of all h with h(x_0) = 0 such that for some β ∈ F_q^k, h(x_i) ∈ Y_β for all i ≥ 1.
- Q consists of the coordinate tests N_(j,c) = {y : y_j = c} and the sets B_(β,l) = {y : F(y) = β and the l-th bit of the index of y inside Y_β is 1} for l = 1, …, ⌈k log₂q⌉.

## 3. Proof of Theorem 1

**(a) Upper bound on D.** Let W be a witness. The coordinate x_0 has singleton lines and contributes 0. If exactly one x_i with i ≥ 1 occurs, then asking N_(j,c) for q − 1 values c finds y_j for each of the 2k coordinates j, which refines every C completely in depth at most 2k(q − 1); so ρ_Q(C) ≤ 2k(q − 1). If two or more such points occur, a line at x_i fixes the label at another x_(i′), i′ ≥ 1, hence fixes β; the line lies in Y_β, and the ⌈k log₂q⌉ queries B_(β,l) refine it completely, so each coordinate contributes at most ⌈k log₂q⌉ and there are at most d of them. Finally log₂K = 2k log₂q ≥ max{2k, ⌈k log₂q⌉}.
**Lower bound on D.** For W = (Y_β)^d all lines have size q^k and ρ_Q(C) ≥ log₂|C| = k log₂q.

**(b) Non-triviality.** D_Q(H) is a maximum over finitely many W; D_Q(H) is finite, and a maximizer supported on one point x_i extends by x_0 at cost 0, so the maximum is attained by a witness on at least two instances.

**(c) Lower bound on m_Q.** Take D(x_0) = 1 − 8ε and D(x_i) = 8ε/d for i ≥ 1, and m = ⌊dq/(128ε)⌋. Draw β uniformly and, given β, the labels y(x_i) i.i.d. uniform on Y_β. Fix the learner's random seed, so the learner is deterministic and adaptive. Rounds at x_0 carry no information. Let V_i be the number of visits to x_i; E V_i ≤ q/16.

*Reference process P_0.* The same learner, but y(x_i) i.i.d. uniform on all of F_q^(2k) and every B query at x_i (i ≥ 1) answered 0. The transcript law under P_0 does not depend on β. P_β is the true process given β; as long as no B_(β,·) is asked at some x_i, i ≥ 1, the B answers are 0 under P_β as well.

A *hit* is a first positive answer of some N_(j,c) at (x_i, j). A transcript is *good* for β if (G1) V_i ≤ q/8 for all i ≥ 1, (G2) at most k/2 coordinates are hit at each x_i, (G3) no B_(β,·) was asked at any x_i, i ≥ 1.

*Step 1 (P_0(bad) is small, averaged over β).* G1: by Chernoff's bound (mean at most q/16, twice the mean), d·exp(−q/48) ≤ 0.01. G2: under P_0, while V_i ≤ q/8, each query is a new hit with conditional probability at most 1/(q − V_i) ≤ 8/(7q); with r = k/2 + 1, Pr[at least r hits at x_i] ≤ C(q/8, r)(8/(7q))^r ≤ 7^(−r)/r! ≤ 8^(−r) ≤ 1/(7680 d) since r ≥ log₈(120 d) + 2; a union over i gives at most 1/7680. G3: on G1 at most dq/8 different β′ are asked and β is independent of the P_0 transcript, so the probability is at most dq/(8 q^k) < 10^(−5), because q^k ≥ q²(120 d)² for q ≥ 8.

*Step 2 (likelihood).* Claim: P_β(t) ≥ (1 − 1/600) P_0(t) for every transcript t good for β. Given β and the sequence of instances, both probabilities are products over i of the probability that y(x_i) is consistent with the answers at x_i. Fix i; let J be the set of hit coordinates with their values, s = |J| ≤ k/2, and for j ∉ J let E_j be the set of excluded values and p_j = |E_j|/q, so Σ p_j ≤ V_i/q ≤ 1/8. Under P_0 the probability is q^(−s) Π(1 − p_j) ≥ (7/8) q^(−s). Under P_β, y_J takes the hit values with probability q^(−s), and given that any k − s further coordinates are independent and uniform. Let u be the largest odd integer at most k − s; u ≥ k/2 − 1 = ⌈log₈(120 d)⌉. By Bonferroni's inequality (odd truncations are lower bounds) Pr[no y_j ∈ E_j | y_J] ≥ Σ_(a≤u) (−1)^a e_a(p), while Π(1 − p_j) ≤ Σ_(a≤u−1) (−1)^a e_a(p) (even truncation). So the difference is at most e_u(p) ≤ (1/8)^u/u! ≤ 1/(720 d), using u ≥ 3, and the ratio at x_i is at least 1 − (8/7)/(720 d) ≥ 1 − 1/(600 d). Multiplying over i proves the claim. Hence Pr[transcript good] ≥ (1 − 1/600)(1 − 0.01 − 1/7680 − 10^(−5)) > 0.98 in the true process.

*Step 3 (good transcripts leave every label unknown).* Given β and a good transcript t, y(x_i) is uniform on its consistent set in Y_β, which has size at least q^(k−s)(1 − Σ p_j) ≥ (7/8) q^(k/2) by a union bound with s + 1 ≤ k. So the output is correct at x_i with probability at most (8/7) q^(−k/2); since q^(k/2) ≥ q·120 d, with total probability below 0.001 the output is correct at some x_i, i ≥ 1. So with probability above 0.97 the output is wrong at all of x_1, …, x_d, i.e. the error is at least 8ε > ε. Averaging over the prior and the seed, some fixed target fails with probability above 0.97 > δ. ∎

## 4. Corollaries

**Corollary 2.** For d = q ≥ 523 prime, D ≤ max(d, q) log₂K = q log₂K and D ≥ d k log₂q, with k = Θ(log q), so D = Θ(q log²q) and log K = 2k log₂q = Θ(log²q); Theorem 1 gives m_Q ≥ ⌊q²/(128ε)⌋ ≥ D²/(128 ε log₂²K) (up to the rounding of the floor).

**Corollary 3.** Suppose g(D, K, ε, δ) is non-decreasing in D and g/P ≤ m_Q(H′; ε, δ) ≤ g·P for all (H′, Q′), with P = polylog(K, 1/δ). Take H of Corollary 2 and D″ = ⌈D_Q(H)⌉ ≥ D_Q(H), at most K − 1. Let H″ be the class with singleton queries, two points x_0, x_1, one label at x_0 and D″ + 1 labels at x_1 (padded to K labels). It is non-trivial; for singleton queries a line with n labels has ρ = n − 1 (one query, two cells), so D_Q(H″) = D″ (see also Proposition 5.7 of [660]); and H″ is learned from O(D″ log(1/δ)/ε) examples by trying the labels at x_1 one after the other. Now g(D″, K, ε, δ) ≥ g(D_Q(H), K, ε, δ) ≥ m_Q(H)/P ≥ D²/(128 ε log₂²K · P), hence m_Q(H″) ≥ g(D″, …)/P ≥ D²/(128 ε log₂²K · P²), which for large D contradicts m_Q(H″) = O(D″ log(1/δ)/ε), because log K = Θ(log²D) makes P and log₂K polylogarithmic in D. ∎

**Theorem 4 (K polynomial in D).** For every odd r ≥ 3 take the same construction with k = 2r and d = q, with the visit cap V = vq, v = (100 d)^(−1/r), and m = ⌊dqv/(16ε)⌋. Changes in the proof: G1: d·exp(−qv/6) → 0. G2: d(v/(1 − v))^(r+1)/(r + 1)! → 0. Step 2: with s ≤ r the odd integer u = r is allowed, since k − s ≥ r, and the total loss is at most d v^r/((1 − v) r!) ≤ 1/(100(1 − v) r!). G3: q² v/q^(2r) → 0. Step 3: d·2q^(−r) → 0. Moreover q ≤ D ≤ q log₂K = 4r q log₂q and K = q^(4r), so m_Q ≥ c_r D^(2−1/r)/(ε log²D). ∎
