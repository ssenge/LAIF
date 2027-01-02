# The uniform start is never slower than a fixed start, on every bounded-degree graph

## 0. Statement
Setting of PROOFS.md: G on n vertices, degrees in [1,Delta], q >= 2, theta in (0,1); connectedness is not used. P is simple random walk, U the uniform law on colourings, D_{x0}(t) and D_U(t) the total variation distances to mu. C denotes constants depending only on (q, Delta, theta), and may change from line to line.

**Pair quantity.** Let w_0(u,v) = (1-theta)(q-1)(P(u,v)+P(v,u)) for u != v. Let Q_t be the semigroup of two independent walks, each of rate 1-theta, killed when they meet. Put

    w_t = e^{-2 theta t} Q_t w_0,   a(t)^2 = ||w_t||^2 = sum_{u != v} deg(u)deg(v) w_t(u,v)^2 = e^{-4 theta t} <w_0, Q_{2t} w_0>,

where < , > is the inner product with weights deg(u)deg(v), for which Q_t is self-adjoint. So a(t)^2 is, up to constants, e^{-4 theta t} times the sum over edges of the probability that two walks started at the ends of the edge are again adjacent at time 2t and have not met.

**Theorem 1 (formula for the uniform start).** For t >= 1:  1 - C/a(t)^2 <= D_U(t) <= C a(t).
So with T_* = inf{t : a(t) <= 1}, |t_mix^U(eps) - T_*| <= C_eps for every eps in (0,1).

**Theorem 2 (every fixed start).** For every x0, every t and every eta in (0,1): D_{x0}(t) <= 1-eta implies a(t) <= C_eta. Hence for all eps, eta in (0,1)

    t_mix^U(eps) <= min_{x0} t_mix^{x0}(1-eta) + C(q, Delta, theta, eps, eta).

**Answer.** Yes, and with O(1) in place of o(log n): T(U) <= min_{x0} T(x0) + O(1) on every sequence of graphs with degrees at most Delta, expanders included.

**Corollary 3 (random d-regular graphs, d >= 3 fixed).** With high probability T(U) = (1+o(1)) log n / (4(1-(1-theta)rho)), rho = 2 sqrt(d-1)/d. This is smaller than log n/(4 theta) by a constant factor.

**Facts on a(t).** (F1) a(t+s) <= e^{-2 theta s} a(t), as Q_s is a contraction. (F2) a(t+s) >= e^{-2s} a(t), as w_{t+s} >= e^{-2s} w_t entrywise (no jump). (F3) a(0)^2 >= c n. So T_* >= c log n, and Theorem 2 follows from its first sentence and Theorem 1: if D_{x0}(t) <= 1-eta then D_U(t+s) <= C a(t+s) <= C C_eta e^{-2 theta s} for t+s >= 1. The two-sided bound for t_mix^U follows from Theorem 1, (F1) and (F2) in the same way.

## 1. Upper bound D_U(T) <= C a(T)

### 1.1 Reduction to one derivative
L is the generator. mu - U P_T = int_T^infty (UL)P_t dt. It is enough to show, for |f| <= 1 and t >= 1,

(1.1)  |(UL) P_t f| <= C a(t),

since (F1) makes the integral over t >= T at most C a(T).
Under U the noise part of L vanishes, and a copy v <- w ties x_v to x_w:

(1.2)  (UL)h = (1-theta) sum_{v,w} P(v,w) sum_{y_v,y_w} [1{y_v=y_w}/q - 1/q^2] E_U h(X^{v<-y_v, w<-y_w}).

The bracket has zero sum in each of y_v, y_w and equals q^{-2} sum_{c != 0} chi_c(y_v) conj chi_c(y_w), chi_c(y) = exp(2 pi i c y/q).

### 1.2 Insertions, and how they evolve
Let X be the process from X_0 ~ U ("background"), h_r = P_r f, t fixed. An *insertion of level k* at time s is

    I_s = sum_{|S|=k} E[ sum_{y in [q]^S} C_S(y) h_{t-s}(X_s^{S<-y}) ],

where C_S(y) is a function of the background up to time s and sum_{y_v} C_S(y) = 0 for each v in S (*mean zero in each coordinate*).

**Lemma 1 (commutator).** Let C be mean zero in each coordinate, h any function, x any state, h^S(x) = sum_y C(y) h(x^{S<-y}). Then sum_y C(y)(Lh)(x^{S<-y}) - (L h^S)(x) equals
- -k h^S(x);
- plus sum_{v in S, u not in S} (1-theta)P(u,v) times [ h^{S'} with S' = S\v + u and the same C, v's argument now read at u ] (*jump*);
- plus sum_{v in S, u not in S} (1-theta)P(u,v) times the level k+1 term on S+u with
  C'(y_u, y_v, ..) = sum_z C(z at v, ..)(delta_z - delta_beta)(y_u)(delta_z - delta_beta)(y_v), beta = x_v (*birth*).

*Proof.* A noise or copy event at v in S in the first term overwrites y_v, so the sum over y_v gives 0 (also if the source is in S). Only the total rate -k remains. Events at v in S do not change h^S. Events at u not in S that do not read S agree in both terms. If u not in S copies v in S, the first term has u <- y_v and the second has u <- x_v = beta. With z = y_v, the difference is (delta_z-delta_beta)_u (delta_z)_v = (delta_z-delta_beta)_u (delta_beta)_v + (delta_z-delta_beta)_u (delta_z-delta_beta)_v. In the first summand v has its background value, and delta_beta at u drops by mean zero: this is the jump. The second is the birth, and C' is mean zero in y_u and y_v. QED

(sim/check_uniform.py, test 1, verifies this identity exactly for k = 1, 2, 3.)

*Duhamel expansion.* On symmetric functions of ordered k-tuples of distinct vertices, loss and jump together are the generator of k independent walks of rate 1-theta, killed on a jump to an occupied vertex, and at rate k theta. Write Q^{(k)}_r for the semigroup without the factor e^{-k theta r}. Let C^{(2)}_0 be given by (1.2). Let C^{(2)}_s be its evolution by loss and jump, and for k >= 3 let C^{(k)}_s be the solution, from 0, of loss and jump with the births from C^{(k-1)}_s as source. These are finite linear systems driven by X, and C^{(k)}_s is a function of X up to time s. Since d/ds E[C_s psi_s(X_s)] = E[C_s' psi_s + C_s(L psi_s + d_s psi_s)(X_s)], Lemma 1 makes everything cancel except the top births. For K >= 3 and 0 <= s <= t,

(1.3)  (UL)P_t f = sum_{k=2}^{K-1} I^{(k)}_s + int_0^s J^{(K)}_r dr,

with I^{(k)}_s the level k insertion with coefficients C^{(k)}_s, and J^{(K)}_r the level K insertion with coefficients B_r = births from C^{(K-1)}_r.

*Structure and size of the coefficients.* Write C_S(y) = q^{-|S|} sum_alpha c_{S,alpha} chi_alpha(y), with alpha over all charges nonzero at every v in S. Fourier expansion of C' (from charge a at v) gives, for the charges (c,c') at (u,v), the coefficient 1{c+c'=a} - 1{c=a} conj chi_{c'}(beta) - 1{c'=a} conj chi_c(beta). So a birth multiplies the sum of absolute values by at most 3q and brings in at most one character of one background colour beta = X_s(v). Hence c_{S,alpha} at level k is a combination of products of at most k-2 background factors chi_c(X_{s_i}(v_i)), s_i <= s. The total absolute weight of this combination, summed over alpha, is at most w^{(k)}_s(S) where w^{(2)} = w and

    w^{(k+1)}_s = int_0^s e^{-(k+1)theta(s-r)} Q^{(k+1)}_{s-r} b_r dr,  b_r(x_1..x_{k+1}) = 3q sum_{i != j} P(x_i,x_j) w^{(k)}_r(x without x_i).

The functions w^{(k)}_s are deterministic. The coefficients B_r have weight at most b_r, formed from w^{(K-1)}_r.

**Lemma 2 (levels do not cost).** In the norms of l^2 with weights prod deg(x_i) on ordered tuples, for all k >= 2 and r, s >= 0:

    e^{-k theta r} ||Q^{(k)}_r w^{(k)}_s|| <= c_k a(s+r),   ||b_s|| <= c_{k+1} a(s) (formed from w^{(k)}).

*Proof.* k = 2 is the definition of a. First, for w >= 0 and (B_{ij}w)(x) = P(x_i,x_j) w(x without x_i) on (k+1)-tuples,

(1.4)  ||Q^{(k+1)}_r B_{ij}w||^2 <= Delta ||Q^{(k)}_r w||^2.

Indeed the left side is <B_{ij}w, Q^{(k+1)}_{2r} B_{ij}w>. All terms are nonnegative, so ignore all collisions of walker i and bound the final factor P(x_i',x_j') by 1. What remains is the k-walker form <w, Q^{(k)}_{2r} w> with an extra factor sum_{x_i} deg(x_i)P(x_i,x_j) = deg(x_j) <= Delta. Now by (1.4) and induction

    e^{-(k+1)theta r}||Q^{(k+1)}_r w^{(k+1)}_s|| <= 3q k(k+1) sqrt(Delta) int_0^s e^{-theta(r+s-r')} e^{-k theta(r+s-r')} ||Q^{(k)}_{r+s-r'} w^{(k)}_{r'}|| dr' <= 3q k(k+1) sqrt(Delta) c_k a(r+s)/theta.

The extra killing e^{-theta(.)} of the additional walker makes the time integral bounded. The bound for b_s is (1.4) with r = 0. QED

### 1.3 Orthogonality
**Lemma 3.** Let J = [s0, s0+1] with s0 >= 0 and s0+1 <= t, or J a subinterval of such an interval. For each s in J let an insertion of level k <= K be given, with coefficients of the structure above and absolute weight at most omega_s(S), and let |g(s)| <= 1. Then

    | int_J g(s) I_s ds | <= C_K e^{-k theta (t-s0)/2} sup_{s in J} ||omega_s||.

*Proof.* **Graphical representation.** Each vertex has rings at rate 1-theta (copy a uniform neighbour) and noise points at rate theta (fresh uniform colour). Before time 0 put noise points at rate 1 and no rings; then X_0 ~ U is produced by noise points. Let Pos be all positions and arrows. Given Pos, the colours of the noise points are independent and uniform. An event *of v* is a ring at v or a noise point at v; its rate is 1.

**Irrelevant segments.** Fix s and S. Explore backwards from time s, starting with the lines of the vertices not in S as relevant. The line of v in S becomes relevant at the last time e_v < s at which a ring on a relevant line reads v (e_v = -infinity if there is none), and it stays relevant below e_v. The segments (e_v, s), v in S, are *irrelevant*: events on them do not influence X_s outside S. The exploration does not look at events of v in (e_v, s), so given the explored part (call it R_S) these are still fresh Poisson points. While v is irrelevant it is hit at rate at most sum_u P(u,v) <= Delta, and one ring hits only one vertex. So the numbers l_v = s - e_v have, for the hits of any subset A of S and the rest not yet hit, joint density at most Delta^{|A|}.

**Real noise instead of insertion.** Let H_v be the event that the last event of v before s lies in (e_v, s) and is a noise point, and let Y_v be its colour. Given R_S the H_v are independent with probability kappa_v >= theta(1 - e^{-l_v}). Put W_S = prod_{v in S} 1_{H_v}/kappa_v. On the intersection of the H_v we have X_s(v) = Y_v, and no site other than v depends on Y_v at time s: a vertex outside S does not, by irrelevance. A vertex u in S that read v after this noise point is refreshed by its own last event, and if a relevant line had read u in between, then v would have been relevant. So, with C-bar_S the conditional expectation of C_S given R_S and the colours on R_S,

(1.5)  E[ sum_y C_S(y) h_{t-s}(X_s^{S<-y}) ] = E[ f(X_t) V_s(S) ],  V_s(S) = W_S sum_alpha c-bar_{S,alpha} chi_alpha(Y_S).

Here we used that h_{t-s}(X_s^{S<-y}) depends only on R_S and its colours, and E[W_S | R_S] = 1 with Y_S uniform and independent. Each background factor chi_c(X_{s_i}(v_i)) is a character of the colour of one noise point. Averaging over the irrelevant segments turns a product of them into a combination, of total weight at most 1, of characters of noise points in R_S. So c-bar_{S,alpha} = sum_E gamma_{S,alpha,E} chi_E, where E are charges on at most K-2 noise points outside the irrelevant segments, and sum_{alpha,E}|gamma| <= omega_s(S).

**Survival.** Let A_s(S) be the event that for each v in S some lineage started at time t reaches (v,s) without noise. On its complement some Y_v does not influence f(X_t) and averages V_s(S) to 0. So V_s(S) may be replaced by V_s(S)1_{A_s(S)}. The lineages for different v are distinct and have not merged, so they can be replaced by independent walks for an upper bound:

(1.6)  P(A_s(S)) <= sum_{u_1..u_k} prod_i e^{-theta(t-s)} p_{t-s}(u_i,v_i) <= Delta^k e^{-k theta(t-s)},

by (0.1) of PROOFS.md. A_s(S) is independent of everything before time s.

**Second moment.** Given Pos, V_s(S)1_{A_s(S)} is a combination of characters with charge B = alpha + E, which lives on disjoint sets of noise points, at most 2K in total. Order the points of B by time and let the mask p, a subset of {1..|B|}, say which of them form alpha. There are at most C_K pairs (p, |B|); split V_s = sum_S V_s(S)1_{A_s(S)} = sum_p V_{s,p} accordingly. By Cauchy-Schwarz it is enough to bound V_p = int_J g(s) V_{s,p} ds for one p. Different charges B are orthogonal given Pos, and B and p determine the points of alpha and hence S. So in E[V_{s,p} conj V_{s',p}], s < s', only terms with the same S and the same noise points at S contribute, and

    |E[V_{s,p} conj V_{s',p}]| <= sum_S omega_s(S) omega_{s'}(S) E[W_S^{(s)} W_S^{(s')} 1{same points} 1_{A_{s'}(S)}].

If the points are the same, then each v in S has no event in (s,s') and was not hit there in the exploration from s' (its point would otherwise lie below e_v). So both explorations have the same e_v, and l_v(s') > s'-s =: r. Given R_S for s', the event "no event of v in (s,s') and the last one before s is noise in (e_v,s)" has probability e^{-r} kappa_v(s). Dividing by kappa_v(s)kappa_v(s') leaves e^{-r}/kappa_v(s'). Hence the last expectation is at most

    Delta^k e^{-k theta(t-s')} E[ prod_{v in S} 1{l_v > r}/(theta(1-e^{-l_v})) ] <= Delta^k e^{-k theta(t-s')} theta^{-k} (2 + 2 Delta log^+(1/r))^k,

from the density bound and 1/(1-e^{-l}) <= 2/l for l <= 1, <= 2 for l > 1. This is integrable in r on (0,1). So E|V_p|^2 <= C_K e^{-k theta(t-s0-1)} sup_{s in J} ||omega_s||^2 (Cauchy-Schwarz over S, and deg >= 1). Since |f| <= 1, |int_J g I_s ds| = |E[f(X_t) int_J g V_s ds]| is at most the L^2 norm of the integral. QED

(For one fixed s the second moment is infinite, by a logarithm. This is why time is averaged. Given the positions all terms are integrable, and the sum over S and the integral over s may be exchanged by Tonelli.)

### 1.4 Conclusion
Let K = ceil(6/theta). Average (1.3) over s in [t-1,t]. The terms of level 2..K-1 are averages over J = [t-1,t], and by Lemmas 2, 3 and (F2) they are at most C sup_J a <= C a(t). The last term is int_0^t g(r) J^{(K)}_r dr with 0 <= g <= 1. Cut [0,t] into J_j = [t-j-1, t-j] intersected with [0,t], j = 0, 1, ... By Lemmas 2 and 3 the part on J_j is at most C e^{-K theta j/2} sup_{J_j} a <= C e^{-3j} e^{2(j+1)} a(t), by (F2). The sum over j is at most C a(t). This proves (1.1), and D_U(T) <= C a(T) for T >= 1. QED

## 2. Lower bound for every start
Let phi(v) = e_{X(v)} - (1/q)1 in R^q, so |phi(v)|^2 = 1-1/q always. For a start x0 let psi_t(v) = E phi_t(v) = e^{-theta t}(p_t phi_0)(v), m = sum_v deg(v)|psi_t(v)|^2. Let K(u,v) = E_mu phi(u).phi(v), and take the statistic

    Psi(X) = sum_{u != v} deg(u)deg(v) w_t(u,v) phi(u).phi(v).

**2.1 First moments.** As in PROOFS.md, Section 4, applied to the colour c with the largest sum_v psi_{t,c}(v)^2: D_{x0}(t) >= 1 - 4 Delta q/(theta sum_v|psi_t|^2). So D_{x0}(t) <= 1-eta gives m <= M_eta = 4 Delta^2 q/(theta eta).

**2.2 A fixed start cannot cancel the pair deficit.** For u != v, E phi_t(u).phi_t(v) and K solve the same linear equation: killed pair walk plus the constant 1-1/q on meeting. So their difference evolves by e^{-2 theta t}Q_t, and

(2.1)  K(u,v) - E phi_t(u).phi_t(v) = e^{-2 theta t}(Q_t K)(u,v) - e^{-2 theta t} E[phi_0(u_t).phi_0(v_t); not met].

*First term.* K = (1/q) int_0^infty w_s ds, so it is (1/q) int_t^infty w_s ds >= (1-e^{-2})/(2q) w_t.
*Second term.* With free walks, E[phi_0(u_t).phi_0(v_t)] e^{-2 theta t} = psi_t(u).psi_t(v). On meeting at time s at z, the two walks continue independently from z, which contributes |p_{t-s}phi_0(z)|^2 >= 0. So the killed expectation is at most the free one, **entrywise**:

    e^{-2 theta t} E[phi_0(u_t).phi_0(v_t); not met] <= psi_t(u).psi_t(v).

Since w_t >= 0, pair (2.1) with w_t and use that the operator norm is at most the Hilbert-Schmidt norm:

(2.2)  E_mu Psi - E_{x0} Psi(X_t) >= c a(t)^2 - a(t) m,  c = (1-e^{-2})/(2q).

This is the whole mechanism: two-point products of x0 can only offset the deficit through psi_t, and if x0 is close to equilibrium at time t, psi_t is bounded in l^2, which is of lower order than the deficit as soon as a(t) is large.

**2.3 Variance.** Claim: Var Psi(X_t) <= C(1+m) a(t)^2 from x0, and Var_mu Psi <= C a(t)^2.
Let eta_s = phi_s - psi_s. Then Psi = eta w_t eta + 2 psi_t w_t eta + const (quadratic forms with weights deg).
*Linear statistics.* Var(sum_v b_v . phi_s(v)) <= C|b|^2 for every s, since recolouring v changes the mean of sum b.phi_u by at most sqrt 2 |(p_u^T b)(v)| e^{-theta u}, the l^2 norm of p_u is at most sqrt Delta, and one integrates as in Lemma 7 of PROOFS.md. So the linear part has variance at most C||w_t psi_t||^2 <= C a(t)^2 m.
*Quadratic part.* By the same variance formula it is at most C int_0^t sum_v E|d_v(u)|^2 du, where d_v(u) is the derivative in phi(v) at the state x = X_{t-u} of E_x[eta w_t eta] after time u. By duality and since |phi|^2 is constant (so that terms after a meeting are constants), with A_u = w_{t+u} = e^{-2 theta u}Q_u w_t, p~_u = e^{-theta u}p_u, and kernels read as operators with weights deg,

    d(u)/(2 deg) = A_u phi_{t-u} - p~_u w_t p~_u psi_{t-u} = A_u eta_{t-u} + (A_u - p~_u w_t p~_u) psi_{t-u},

using psi_t = p~_u psi_{t-u}. By the bound on linear statistics, applied row by row, the first part has sum_v E|.|^2 <= C||A_u||^2 <= C e^{-4 theta u}a(t)^2. For the second, free minus killed is, by Duhamel, int_0^u p~_{u-s} Diag(delta_s) p~_{u-s} ds with delta_s(z) = 2(1-theta) sum_y P(z,y) A_s(z,y) (times at most Delta from the weights). Apply it to psi_{t-u}: p~_{u-s}psi_{t-u} = psi_{t-s}, which is bounded by 1. So its norm is at most C int_0^u e^{-theta(u-s)} ||delta_s|| ds <= C int_0^u e^{-theta(u-s)} e^{-2 theta s} a(t) ds <= C e^{-theta u} a(t). Integrate the squares over u. For mu use t -> infinity in the law of X with the statistic fixed, where psi = 0.

**2.4 Conclusion.** Let D_{x0}(t) <= 1-eta. Then m <= M_eta. If a(t) >= 2M_eta/c, the means differ by at least c a(t)^2/2, and Chebyshev gives D_{x0}(t) >= 1 - C(1+M_eta)/a(t)^2. So a(t)^2 <= C(1+M_eta)/eta. In all cases a(t) <= C_eta. This is Theorem 2.
For the start U: psi = 0, the pair products vanish at time 0, and (2.2) holds with m = 0. The variance is bounded directly from U, without centring: Var Psi(X_t) = Var_U(P_t Psi) + the integral over u in [0,t] as in 2.3 with E_U, where now d(u) = 2 deg A_u phi_{t-u}. Here E_U phi = 0, and by the bound on linear statistics, with Efron-Stein for the product law U at time 0, sum_v E_U|d_v(u)|^2 <= C||A_u||^2 <= C e^{-4 theta u} a(t)^2. The first term is at most C sum_v E_U|w_{2t} phi(v)|^2 <= C a(t)^2 by Efron-Stein. So the variance is at most C a(t)^2. So D_U(t) >= 1 - C/a(t)^2, which completes Theorem 1. QED

## 3. Random regular graphs (Corollary 3)
Let lambda = 1-(1-theta)rho.
*Upper bound.* Drop the killing, and use p_r(v,u) >= c for neighbours and fixed r > 0 to replace the walk from v by one from u: a(t)^2 <= C e^{-4 theta t} sum_u p_{4t+4}(u,u) = C e^{-4 theta t} tr exp(-(1-theta)(4t+4)(I-P)). With high probability all eigenvalues of P except the top one are at most rho + o(1) ([4] of the README, the only cited result beyond PROOFS.md). So a(t)^2 <= C e^{-4 theta t} + C n e^{-4t(lambda - o(1))}, and T_* <= (1+o(1)) log n/(4 lambda).
*Lower bound.* Fix R. All but o(n) vertices u have a tree as ball of radius 2R+2. For an edge uv there, remove the edge and keep the walks in two disjoint balls of radius R, one in the component of u and one in that of v; each contains a full ball of the d-regular tree of radius about R/2. The walks do not meet. The return probability in a finite connected set is at least c_R times the exponential of its top Dirichlet eigenvalue, which is at least rho_R -> rho as R -> infinity (radial functions; sim/check_uniform.py, test 6). So a(t)^2 >= c_R n e^{-4t(1-(1-theta)rho_R)}, and T_* >= (1-o(1)) log n/(4 lambda). QED

## 4. Checks
- sim/check_uniform.py, exact: Lemma 1 for k = 1, 2, 3; (1.4) on 6 graphs; K = (1/q) int w_s ds; the deficit bound for U; (2.2) for all x0 on 7 graphs with 4 to 8 vertices; (F1), (F2); D_U(t)/a(t) at t = 1 to 6, which stays below 0.24 on these graphs.
- sim/check_gap.py, Monte Carlo: identity (1.5) without background factors and E W_S = 1, for an adjacent pair S.
- sim/check_variance.py, exact on 8 graphs with 2 to 7 vertices, q = 2 and 3, all x0: (2.2), the variance bound 2.3 (largest ratio to (1+m)a(t)^2: 23.1) and D_U/a at most 0.274 for t >= 1.
- sim/check_second_moment.py, Monte Carlo on C5 with q = 2, levels 2 and 3, one background factor: (1.5), the cross term for two times and the second moment in Lemma 3.
- Asymptotics in n are not covered by scripts.

## 5. Limits
- theta is fixed. The constants are finite but very large, and blow up as theta -> 0.
- Theorem 2 gives T(U) <= min T(x0) + O(1). It does not say which x0 attains the minimum, or whether the two sides agree to first order.
