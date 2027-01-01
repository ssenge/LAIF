# Proofs

Reference [1] is that of the [README](../README.md).

## 0. Setting

G is a simple connected graph with n vertices, maximal degree Delta, average degree d = 2|E|/n. Clocks P on oriented edges x R_+, rate 1.
P^eps: each tick is deleted with probability eps, and independent ticks of rate eps are added. Initial opinions
xi(v) = +-1 are i.i.d. with P(+1) = p and are shared by both runs. Except in section 7, p = 1/2. S = sum_x eta_T(x), S' the same with P^eps.

Following the walkers back from time T to time 0: S = sum_v N_v xi_v, where N_v = number of walkers that end at v.
So N_v >= 0, sum_v N_v = n. N' is the same for P^eps; N and N' have the same law. Notation:

- |N|^2 = sum N_v^2, <N,N'> = sum N_v N'_v, r = <N,N'>/(|N||N'|), K = #{v: N_v > 0}.
- G_T = E|N|^2, chi_T = G_T/n (mean size of the class of a uniform walker), O_T = E<N,N'>.
- F = sgn(S) with sgn(0) = 0. For n odd this is the majority. For n even it is the majority with ties broken by
  coins that are independent for the two runs. F' is the noisy version. f = 1{S >= 0} is the rule "a tie counts as 1".

"Sensitive" means: the covariance of F and F' tends to 0 as n -> infinity. All limits are for n -> infinity.

Small overlap of the weights alone does not give decorrelated signs. For N=(M,M,1), N'=(1,1,M) the overlap r -> 0, yet E[sgn S sgn S'] = 1/2 for all large M: a near-tie of the large classes hands the decision to small classes.

## 1. The weights (every graph)

**Lemma 1.** With u_T(x,y) = P_{(x,y)}(X_T = X'_T) for the pair chain Q of [1]: two walkers driven by P and by P^eps,

    O_T = sum_{x,y} u_T(x,y) = n/eps - (1/eps - 1) sum_z u_T(z,z),   hence  n <= O_T <= n/eps.

*Proof.* N_v N'_v counts pairs (x,y) with X_x = X'_y = v, and (X_x, X'_y) is a Q-chain. Q is reversible for nu = 1 on the
diagonal, eps off it. So P_xy(zz) = P_zz(xy)/nu(xy) (as nu(zz)=1). Summing over x,y,z gives
sum_z [u(z,z) + (1-u(z,z))/eps]. QED

**Lemma 2.** P(N_v > 0) <= q(T) := min(1, T^{-1/2}) + 1/n. So E K <= n q(T), and |N|^2 >= n^2/K.

*Proof.* N_v has the law of |A_T|, where A_t is the set of vertices holding the opinion of v (duality).
|A_t| goes up by 1 and down by 1 at rate |dA_t| (edge boundary) each, and |dA_t| >= 1 unless A_t is empty or V. Thus
|A_t| = Y(int_0^t |dA_s|ds), Y a walk on Z from 1 with rates (1,1). If A_T is neither empty nor V, the inner clock has
passed T, so Y avoids 0 up to T, which has probability P(Y_T - 1 in {0,1}) = e^{-2T}(I_0+I_1)(2T) <= 2e^{-2T}I_0(2T).
From 1-cos t >= 2t^2/pi^2, e^{-x}I_0(x) <= (1/2)sqrt(pi/(2x)), so the probability is <= sqrt(pi)/(2 sqrt T) < T^{-1/2}.
P(A_T = V) <= 1/n since |A_t| is a martingale. The last claim is Cauchy-Schwarz. QED

**Theorem 1.** For every connected graph, all T, eps, and delta, lambda > 0,

    P(r >= delta) <= 2/lambda + lambda q(T)/(eps delta).

So r -> 0 in probability if eps_n q(T_n)^{-1} -> infinity, that is if eps_n sqrt(T_n) -> infinity and n eps_n -> infinity.
For fixed eps: whenever T_n -> infinity and n -> infinity, uniformly over all connected graphs.

*Proof.* Outside an event of probability 2/lambda, K, K' <= lambda n q, so |N||N'| >= n/(lambda q). Apply Markov to
<N,N'> with mean <= n/eps. Choose lambda = (eps/q)^{1/2}. QED

More generally r -> 0 as soon as eps_n|N|^2/n -> infinity in probability (same proof).

**Lemma 3 (growth of chi).** G is concave in T, and chi_T <= 1 + 2dT.

*Proof.* G_T = n + sum_{x != y} P_xy(tau <= T), tau the meeting time of independent walks. The pair killed at the diagonal
has a symmetric generator -L, so sum P_xy(tau > T) = <1, e^{-TL}1> is convex in T. G'(0) is the number of ordered
adjacent pairs, 2|E|, times the meeting rate 2, which is 2dn. QED

**Lemma 4 (vertex-transitive graphs).** 1/(1+eps chi_T) <= O_T/G_T <= min(1, 1/(eps chi_T)).

*Proof.* Upper bounds: Lemma 1, and <N,N'> <= (|N|^2+|N'|^2)/2. Lower bound: u_t(z,z) = w_t does not depend on z, and
w_t = <1_D, P_t 1_D>_nu / n is non-increasing. Until tau the pair is a pair of independent walks, so u_T(x,y) =
E[w_{T-tau}; tau <= T] >= w_T P(tau <= T) and O_T >= w_T G_T. Also O_T >= n(1-w_T)/eps by Lemma 1, so
O_T/G_T >= (1-w_T)/(eps chi_T). The larger of w and (1-w)/c is at least 1/(1+c). QED

So on transitive graphs the expected overlap is governed up to a factor 2 by eps*chi_T. As T -> infinity, chi_T -> n.

## 2. Bounded d_n T_n: no sensitivity

**Theorem 2.** p = 1/2. If d_n T_n <= C, there is c(C) > 0 with liminf_n E[F F'] >= c(C), for any eps_n in [0,1].
The same holds for Cov(f, f^eps).

*Proof.* Let I be the set of vertices v such that no tick of P or P^eps up to T is on an oriented edge into or out of v.
There are 2deg(v) such edges, and the union of the clocks has rate 1+eps <= 2, so P(v in I) >= exp(-4 deg(v) T). At least
n/2 vertices have degree <= 2d, so E|I| >= (n/2)e^{-8C}, and |I| >= c_1 n with probability >= c_1. For v in I,
N_v = N'_v = 1. Given the clocks, S = Z + R, S' = Z + R' with Z = sum_I xi_v independent of (R,R').
Given the clocks and (R,R'), the covariance over Z of the two increasing functions sgn(Z+R), sgn(Z+R') is >= 0. The product
phi(R)phi(R') of their means (phi odd, increasing) has expectation >= 0 by Harris, as R, R' are increasing in xi and
E phi(R) = 0. If |I| >= c_1 n and |R|,|R'| <= M sqrt n, then by the CLT for Z the covariance is at least
4(1-Phi(M/sqrt c_1))^2 - o(1). Since E R^2 <= E|N|^2 <= (1+2C)n (Lemma 3), a large M makes this event have probability
>= c_1/2. For f: Cov(f,f^eps) = E Cov(f,f^eps | clocks) + Cov(E[f|P], E[f|P^eps]). The second term is >= 0, as the noise
operator is positive. The first is treated as above, with Cov(phi(R),phi(R')) >= 0 by Harris in place of E phi(R) = 0. QED

## 3. The main estimate: the event {N_v > 0} carries no noise-stable function

Notation: A_t(v) is the set of vertices that hold the opinion of v at time t, A_0 = {v}. By duality N_v = |A_T(v)| for the same clocks. With real weights w, as in (2) below, N_v != 0 still implies that A_T(v) is not empty, and only this is used. For a vertex set A, |dA| is the number of edges
between A and its complement. Put alpha = eps/(2-eps) and h_m = min{|dA| : 1 <= |A| < m}. As G is connected, h_m >= 1 for m <= n.

T_eps denotes the noise operator, <psi, T_eps psi> = E[psi(P) psi(P^eps)]. It is positive (spectrum (1-eps)^k).

**Lemma 5.** Let v be a vertex, 2 <= m <= n, and let psi be a bounded function of the clocks on [0,T] with psi = 0 on
{A_T(v) empty}. Then |E[psi(P) psi(P^eps)]| <= lambda E[psi^2], where

    lambda = lambda(m) = 2 max( m^{-alpha}, exp(-eps h_m T/(8 m^2)) ).

*Proof.* Replace psi by |psi|. Write psi = psi_1 + psi_2, with psi_1 = psi on the event E_1 = {|A_t| = m for some t <= T} and psi_2 = psi
on E_2 = {1 <= |A_t| < m for all t <= T}. By positivity <psi,T_eps psi> <= 2<psi_1,T_eps psi_1> + 2<psi_2,T_eps psi_2>, and
E psi^2 = E psi_1^2 + E psi_2^2. So it suffices to get the constants 1/g(m) for psi_1 and exp(-eps h_m T/(8m^2)) for psi_2.

*Step 1, a supermartingale for the pair.* Let phi be psi_1 or psi_2, and let Gamma_t >= 0 be a function of t and of the path of A up to t, with these
properties: Gamma is bounded and smooth in t between jumps of A; once Gamma = 0 it stays 0; Gamma_T >= 1 where phi != 0. For a fixed eta > 0 put

    M_t = E[phi^2 | P on [0,t]] + eta,   X_t = sqrt(Gamma_t M_t),   and X'_t = the same functional of P^eps.

Claim: X_t X'_t is a supermartingale, if for every state with Gamma > 0

    eps * sum_e f(r_e - 1) + d/dt log Gamma <= 0,     f(rho) = rho/(eps - (1-eps) rho),   r_e = Gamma^e/Gamma.        (1)

Here e runs over the oriented edges, Gamma^e is the value after a tick on e, and we need (1-eps) r_e < 1.
Given the claim, E[phi phi'] <= E[X_T X'_T] <= X_0 X'_0 = Gamma_0 (E phi^2 + eta), and eta -> 0 gives E[phi phi'] <= Gamma_0 E phi^2.

Proof of the claim. Each of P, P^eps has rate 1 per oriented edge. A tick on e is common at rate 1-eps, in P only at rate eps, and
in P^eps only at rate eps. Between ticks dM/dt = -sum_e (M^e - M), as M is a martingale. Put mu_e = M^e/M and p_e = X^e/X = sqrt(r_e mu_e), and
q_e, mu'_e, r'_e for the noisy run. The drift of X X', divided by X X', is

    sum_e [ (1-eps)(p q - 1) + eps(p-1) + eps(q-1) - (mu-1)/2 - (mu'-1)/2 ] + (1/2) d/dt log Gamma + (1/2) d/dt log Gamma'
    <= (1/2) sum_e [ (1-eps) p^2 + 2 eps p - eps - mu ] + (1/2) d/dt log Gamma + (the same for the noisy run),

by pq <= (p^2+q^2)/2. If r > 0, then mu = p^2/r, and the maximum over p of -(1/r - 1 + eps)p^2 + 2 eps p - eps is
eps^2 r/(1-(1-eps)r) - eps = eps f(r-1). If r = 0, then p = 0 and the bracket is at most -eps = eps f(-1). Now (1) gives the claim.
(If X = 0 at some time, the product stays 0. X, X' are bounded, M >= eta, and the total rate is finite, so Dynkin's formula applies.) The two
runs separate in this bound, so it does not matter that A and A' sit in different places.

*Step 2, reduction to one dimension.* Let Gamma depend on A through k = |A| only. A tick that does not change A has r_e = 1 and f(0) = 0. Exactly |dA|
oriented edges raise k by 1, and |dA| lower it by 1. So the sum in (1) is |dA| [f(rho_+) + f(-rho_-)], where
rho_+ = (Gamma(k+1)-Gamma(k))/Gamma(k), rho_- = (Gamma(k)-Gamma(k-1))/Gamma(k). Since f is increasing and

    f(x) + f(-y) <= 0  iff  1/x - 1/y >= 2(1-eps)/eps     (0 < x < eps/(1-eps), y > 0),

take for b > 0 the profile g_b(0) = 0, g_b(k) = prod_{j=1}^{k-1}(1 + b/j). It has rho_+ = b/k and rho_- = b/(b+k-1), so 1/rho_+ - 1/rho_- = 1/b - 1.
For b = alpha this equals 2(1-eps)/eps: equality. Also alpha < eps/(1-eps). And g_b(m) >= m^b for b <= 1, as 1 + b/j >= (1+1/j)^b.

*Step 3, psi_1.* Gamma = g_alpha(|A_t|)/g_alpha(m) until A dies (then Gamma = 0 for good) or reaches size m (then Gamma = 1 for good; all r_e = 1 afterwards). (1) holds
with equality, the speed |dA| plays no role, and Gamma_0 = 1/g_alpha(m) <= m^{-alpha}.

*Step 4, psi_2.* Let b = alpha/2, Gamma_t = e^{-c(T-t)} g_b(|A_t|) while 1 <= |A_t| < m, and Gamma = 0 for good after A dies or reaches size m. At T, Gamma >= 1 on E_2.
For 1 <= k < m, with x = b/k, y = b/(b+k-1), u = eps/x - (1-eps), w = eps/y + (1-eps): u, w are in (0, 2(2-eps)k] and
u - w = eps(1/b - 1) - 2(1-eps) = 2 - eps, so

    f(x) + f(-y) = 1/u - 1/w = -(2-eps)/(u w) <= -1/(4(2-eps)k^2) <= -1/(8 m^2).

The step to size m has r = 0 and is only better. As |dA| >= h_m, (1) holds with c = eps h_m/(8m^2), and Gamma_0 = e^{-cT}. QED

For eps = 1, alpha = 1 and Step 3 gives 1/m, the limit of P(E_1) for T -> infinity.

**Consequence.** Let w be a real weight vector, N_v = sum_x w_x 1{walker from x ends at v}; w = 1 is the original model. Let Psi, Phi be bounded vector functions of the
clocks with Psi_v = Phi_v = 0 whenever N_v = 0. Summing Lemma 5 over v, and Cauchy-Schwarz for the positive form <.,T_eps .>:

    E sum_v |Psi_v(P) Phi_v(P^eps)| <= lambda (E|Psi|^2)^{1/2} (E|Phi|^2)^{1/2}.                                   (2)

## 4. From (2) to the signs

**Theorem 3.** There is an absolute constant C: for every connected graph, all T, eps in (0,1], 2 <= m <= n, and all real weights w,
with lambda = lambda(m) < 1,

    |E[sgn(S) sgn(S')]| <= C lambda^{1/4} log(2/lambda),      S = sum_x w_x eta_T(x) = sum_v N_v xi_v.

*Proof.* Let kappa in (0,1/2], k = ceil(log2(1/kappa)), m_0 = ceil(2 kappa^{-2} ln(3/kappa^2)), L = k m_0 + 1 <= C kappa^{-2} log^2(2/kappa).

*Split.* Order the entries |N_(1)| >= |N_(2)| >= ... (ties by label, zeros appended), s_i^2 = sum_{j>=i} N_(j)^2. If some i <= L has
|N_(i)| <= kappa s_i, take the least one, H = first i-1 positions, sigma = s_i: "regular" if sigma > 0, "exact" if sigma = 0. Otherwise H = first L positions,
sigma = s_{L+1}: "steep". R = N off H, so |R| = sigma, and a = R/sigma (a = 0 if sigma = 0). All positions in H have N_v != 0, |H| <= L. The same for N': H', sigma', R', a'.

*Overlaps.* By (2), with Psi = 1_H and Phi = 1_H': P(H meets H') <= lambda L. Let rho = sum_{v in H'} |a_v| + sum_v |a_v a'_v| and rho' = sum_{v in H} |a'_v| + sum_v |a_v a'_v|.
By (2), E rho, E rho' <= lambda(sqrt L + 1).

*Decoupling.* Fix the clocks, with H, H' disjoint. Let V_1 = H and all v outside H and H' with |a_v| >= |a'_v|, V_2 = the rest. Put
S~ = sum_{V_1} N_v xi_v, S~' = sum_{V_2} N'_v xi_v. They are independent and symmetric, so E[sgn S~ sgn S~' | clocks] = 0. The error S - S~ = sum_{V_2} N_v xi_v uses no
v in H. Its variance is at most sigma^2 rho: for v in H' use a_v^2 <= |a_v|, for the others a_v^2 <= |a_v a'_v|. In the same way Var(S' - S~') <= sigma'^2 rho'.

*Small balls.* Claim: if sigma > 0, then P(|S| <= kappa sigma | clocks) <= 3 kappa.
- Regular: given the spins on H, S = const + sum R_v xi_v with |R_v| <= kappa sigma. Berry-Esseen (constant 0.56) gives at most 0.8 kappa + 1.12 kappa.
- Steep: s_{i+1}^2 <= (1-kappa^2) s_i^2 for i <= L, so s_{i+m_0} <= (kappa^2/3) s_i <= (kappa/3)|N_(i)|. The k entries
  w_r = |N_(1+(r-1)m_0)| fall by factors <= kappa/3 and sigma <= (kappa/3) w_k. Given the other spins, two different sign patterns of these entries give values of
  h = sum_H N_v xi_v that differ by more than w_k. So |h| < w_k/2 has probability <= 2^{-k} <= kappa. The tail exceeds w_k/4 with probability
  <= 16 sigma^2/w_k^2 <= 16 kappa^2/9. Otherwise |S| >= w_k/4 > sigma.

*End.* If sigma = 0 and H, H' are disjoint, then S = S~ identically. If sigma > 0 and sgn S != sgn S~, then |S| <= |S - S~|, so |S| <= kappa sigma or
|S - S~| > kappa sigma; probability <= 3 kappa + rho/kappa^2. A changed sign costs at most 2. Altogether

    |E[F F']| <= lambda L + 12 kappa + 4 lambda(sqrt L + 1)/kappa^2.

Take kappa = lambda^{1/4}/2. QED

Exact ties S = 0 occur only if sigma = 0, up to probability 3 kappa, and sgn 0 = 0 is odd, so they do no harm. For N = (M,M,1) the position of the "1" belongs to H, and (2) says that it
is not the same position in both runs, except with probability lambda L.

## 5. Fixed noise, every graph

**Theorem 4.** p = 1/2, eps in (0,1] fixed, G_n any connected graphs, n -> infinity, T_n -> infinity. Then E[F F'] -> 0, uniformly over the graphs. For n odd
there are no ties and this is the covariance of the majority. The same holds for the sign of every weighted sum sum_x w_x eta_T(x), uniformly in w.
*Rate:* up to logarithms at most min(n, sqrt T)^{-alpha/4}, alpha = eps/(2-eps).

*Proof.* h_m >= 1. Take m = min(n, floor(c sqrt(eps T/log T))) with c <= 1/2, and T so large that m >= 2; then lambda = 2 m^{-alpha}. Theorem 3. QED

**Corollary 5 (vanishing noise).** On every sequence of connected graphs eps_n log min(T_n, n) -> infinity suffices.
*Proof.* m = min(n, floor(T^{1/4})): m^{-alpha} <= exp(-(eps/2) log m) -> 0 and eps T/(8m^2) >= eps sqrt(T)/8 -> infinity. QED
(On the cycle the sharp condition is eps_n min(sqrt T_n, n) -> infinity, so this is far from sharp. It needs no condition on near-ties.)

**Theorem 6 (degree scale).** eps fixed, n -> infinity. (a) If the minimal degree delta_n -> infinity, then delta_n T_n -> infinity suffices for E[F F'] -> 0.
(b) If delta_n >= c d_n with c > 0 fixed (d_n the average degree; for example regular graphs), then F is noise sensitive iff d_n T_n -> infinity.

*Proof.* A vertex of A has at least delta - |A| + 1 neighbours outside A, so |dA| >= k(delta+1-k) >= delta for 1 <= k = |A| <= delta. Hence h_m >= delta for
m <= delta <= n-1. Take m = min(delta, floor((delta T)^{1/4})) -> infinity: eps h_m T/(8m^2) >= eps sqrt(delta T)/8 -> infinity. This proves (a). For (b), pass to subsequences: if
d_n is bounded, then T_n -> infinity and Theorem 4 applies; if d_n -> infinity, use (a). If d_n T_n is bounded along a subsequence, Theorem 2 gives a positive lower bound. QED

In particular: for bounded average degree F is noise sensitive iff T_n -> infinity (Theorems 2 and 4), and on K_n iff n T_n -> infinity. So the threshold depends on the graph only through how
far T_n may fall below order 1.

## 6. Vanishing noise, when near-ties are unlikely

**Lemma 6.** p = 1/2. For every graph and eta > 0: |E[F F']| <= 4 [ P(|S| <= eta|N|) + E min(1, r/eta^2) ].

*Proof.* Fix the clocks, a = N/|N|, b = N'/|N'|, A = {a >= b}. On A, b^2 <= ab; off A, a^2 <= ab. So
S/|N| = U + (error of variance <= r), U = sum_A a_v xi_v, and S'/|N'| = U' + (error of variance <= r), U' = sum_{A^c} b_v xi_v.
U, U' are independent and symmetric, so E sgn U sgn U' = 0. If sgn S != sgn U, the error is at least |S|/|N|, so either
|S| <= eta|N| or the error exceeds eta. Chebyshev; the same for S'; each sign that differs costs at most 2. QED

**Theorem 7.** p = 1/2, any connected graphs. Assume eps_n sqrt(T_n) -> infinity and n eps_n -> infinity (or only
eps_n|N|^2/n -> infinity in probability) and

    (AC)  lim_{eta->0} limsup_n P(|S| <= eta|N|) = 0.

Then E[F F'] -> 0. The same holds for f. In general limsup|E[FF']| <= 4 lim_eta limsup_n P(|S| <= eta|N|).

*Proof.* Theorem 1 and Lemma 6. Under (AC) ties have probability -> 0, and E[f|P] -> 1/2 in L^1. QED

(AC) holds (i) if max_v N_v/|N| -> 0 in probability (Berry-Esseen), and (ii) if consensus is reached by T_n with
probability -> 1, since then |S| = |N| = n. (AC) fails for two equal cliques joined by an edge, 1 << T << n: S = 0 with probability
about 1/2. For fixed eps Theorem 4 shows that (AC) is not needed.

**Theorem 8 (cycle).** p = 1/2, G = C_n, n -> infinity, any T_n and eps_n in (0,1]. Then E[F F'] -> 0 iff eps_n min(sqrt(T_n), n) -> infinity.

*Proof.* On the cycle |A_t| has rates exactly (2,2) until absorption. So P(alive at t) <= (2t)^{-1/2}+1/n, chi_T <= 1+4sqrt(2T), and
chi_T >= n/E K >= c min(sqrt T, n). Pass to subsequences on which T/n^2 tends to 0, to a number in (0,inf), or to infinity.

*Sufficiency.* Theorem 7; (AC) has to be checked.
- T << n^2. E|A|^4 has derivative 2E[(12|A|^2+2);alive], so E|A_T|^4 <= C(1+T^{3/2}) and E sum N_v^4 <= CnT^{3/2}, while
  |N|^2 >= cn sqrt T with high probability. Thus E min(1,(max N_v/|N|)^4) <= C sqrt(T)/n + o(1) -> 0: case (i).
- T >> n^2: consensus, case (ii).
- T of order n^2. Let s = T - delta n^2. Domain walls are independent walks (rate 1 each way) that annihilate when they meet. Their
  number B_t has E B_t = (n/2)P_1(tau > t), tau the exit time from (0,n) of the walk with rates (2,2). So P(an annihilation
  in [s,T]) <= (n/4)P_1(s < tau <= T) <= (n/4) sum_z P_1(X_s=z, alive) P_z(tau <= delta n^2) <= Cn * n^{-2} * sqrt(delta) n = C sqrt(delta),
  by P_1(alive at s/2) <= C/n and the heat kernel bound C/n. If there are walls at time s and no annihilation, then
  S = const + 2 sum (+-Y_i) with independent walks Y_i of variance 2 delta n^2 (continued as free walks after an annihilation), so P(|S| <= eta n, ...) <= C(eta+1/n)/sqrt(delta).
  Without walls at time s, |S| = n. Let n -> infinity, eta -> 0, delta -> 0, and use |N| <= n.

*Necessity.* Let eps_n min(sqrt T, n) <= C along a subsequence.
- T bounded: Theorem 2.
- T -> infinity, T << n^2. First, |N|^2/G -> 1 in probability: |N|^2 = sum_x |cl(x)|. With l = M sqrt T let D_x count the y with |x-y| <= l that
  coalesce with x while both walkers stay within 2l of x. D_x depends on clocks in a box of width O(l), so
  Var(sum D_x) <= C n l^3 = C n M^3 T^{3/2} << (n sqrt T)^2, and E(|cl(x)|-D_x) <= C M e^{-cM} sqrt T. Since the means are equal to 1 after
  normalization, |N|^2/G -> 1 in L^1, so E r >= O_T/G_T - o(1) >= 1/(1+eps chi) - o(1) >= c by Lemma 4. Given the clocks the weights are
  small against |N|, |N'|, so by the CLT E[F F'] = E[(2/pi) arcsin r] + o(1) >= (2/pi)E r + o(1).
- T >= c n^2, eps n <= C'. Given the clocks F and F' are increasing in xi with mean 0, so E[FF'|clocks] >= 0 (Harris), and it is 1 if both
  runs have reached consensus with the same origin. Let Co be the event that all walkers have coalesced after duration T/2.
  P(Co) >= c: after duration T/4 there are at most m classes with probability >= 1/2 (E K is bounded), some gap between
  neighbouring classes is >= n/m; cut the cycle there. The two outermost walkers, lifted to Z, meet on the inner side before the
  outer side with probability >= 1/m and, with probability >= c, within duration T/4; then all walkers in between have merged too. As the
  noise operator is positive, P(Co in both runs) >= P(Co)^2. Then one pair (X,X') remains, started anywhere. It meets within a further T/4
  with probability >= c, and after that is together at the end with probability w_t >= lim w_t = 1/(1+(n-1)eps) >= 1/(1+C'). QED

**Which quantity of the graph?** |N_T|^2/n, with mean chi_T: the size of the coalescing class of a uniform walker after time T. eps_n|N|^2/n -> infinity
suffices for the weights on every graph. On vertex-transitive graphs eps_n chi_T -> infinity is also necessary for small expected overlap
(Lemma 4), and on the cycle it is necessary and sufficient for the signs. Always c*min(sqrt T, n) <= chi_T <= min(n, 1+2dT).

## 7. Ties and biased opinions: T_n -> infinity is not enough on every graph

**Theorem 9.** Let eps in [0,1) and m -> infinity, T -> infinity, T = o(m).
1. (p = 1/2, n even, f = 1{S>=0}.) Cliques A, B with |A| = m, |B| = m+1, and a vertex v joined to one vertex of each. Then
   liminf Cov(f, f^eps) >= (1-eps)/(64(1+eps)) > 0.
2. (0 < p < 1, p != 1/2, n odd, no ties.) Cliques A, B, C with |A| = 2m, |B| = |C| = m, one edge A-B, and v joined to one vertex of A and one of C. Then
   liminf Cov(f, f^eps) >= (1/4) (1-eps)/(1+eps) [p(1-p)(1-2p)]^2 > 0.

*Proof.* Use distinct initial labels. *Claim: with probability -> 1, at time T each clique carries one label, which started in that clique,
and v carries the label of the clique that sent the last tick into v.* Without ticks from outside, a clique of size M >= m coalesces
in expected time <= sum_{k>=2} 1/(k(k-1)) = 1, so it is constant by T/2 with probability >= 1-2/T. At most two outside edges enter a clique. A
tick on one of them at time s changes one vertex. Its descendants at a later time t form at most a voter set started from one vertex of K_M,
which is alive at t with probability at most 1/M + P(not yet absorbed). The mean absorption time is H_{M-1}/M, so the expected number of
outside ticks with descendants alive at t is <= 2(t + H_{M-1})/M -> 0. Use this at t = T and at the time of the last tick into v, which is
independent of the clocks inside the clique and lies in [T/2,T] with probability 1-e^{-T}. This proves the claim.

(1) If the last tick into v came from A, N = (m+1,m+1): a tie has probability 1/2 and E[f|P] = 3/4. If from B, N = (m,m+2) and E[f|P] = 1/2.
(2) If it came from A, N = (2m+1,m,m), f = 1 iff A has opinion +, and E[f|P] = p. If from C, N = (2m,m,m+1), which is the majority of three, and
E[f|P] = 3p^2-2p^3. The difference is p(1-p)(1-2p).

Look back from T at the clocks into v. The first tick of the union of P and P^eps is common with probability (1-eps)/(1+eps); then both runs have
the same last source. Otherwise the two last sources are independent and uniform. So the indicators of "last source is A" have
covariance (1/4)(1-eps)/(1+eps), and Cov(E[f|P],E[f|P^eps]) tends to the stated bounds (for (1): times 1/16). Finally
Cov(f,f^eps) >= Cov(E[f|P],E[f|P^eps]), as E Cov(f,f^eps | clocks) >= 0 by Harris. QED

So a single vertex, whose last tick is noise stable, decides *which voting rule* the large classes play. For p = 1/2 and F = sgn S this effect is
absent, since E[F|P] = 0.

**What is meaningful for p != 1/2.** Say p > 1/2.
- *Trivial regime.* E[S|P] = (2p-1)n and Var(S|P) = 4p(1-p)|N|^2, so P(f=0) <= 4p(1-p)chi_T/((2p-1)^2 n). If chi_T = o(n), in particular if
  d_n T_n = o(n), then Cov(f,f^eps) <= Var f -> 0 for every eps, even eps = 0. This is no sensitivity. One should ask for
  Corr(f,f^eps) -> 0, or restrict to T_n with Var f bounded below, which needs chi_T of order n.
- *Consensus regime.* If kappa_n = P(no consensus by T_n) -> 0, then Cov(f,f^eps) = p(1-p)/(1+(n-1)eps) + O(kappa_n), as for the consensus in [1]. Drive pairs (x,x') and (y,y')
  by the same (P,P^eps). If both runs have coalesced by T, the pairs agree at T, so the laws of the pair at T differ by at most 2 kappa_n in total variation for
  any two starts. Averaging the second start over the stationary law gives |u_T(x,x') - 1/(1+(n-1)eps)| <= 2 kappa_n.
- *In between* T_n -> infinity is not enough in general (Theorem 9.2).
- *Centred majority.* Let f~ = 1{S >= (2p-1)n}. Since sum N_v = n, S-(2p-1)n = sum N_v(xi_v - E xi_v) for every realization of the clocks. If
  max N_v/|N| -> 0 and r -> 0 in probability, then f~ and f~^eps are asymptotically independent fair bits, for every p in (0,1)
  (two-dimensional Lindeberg CLT given the clocks). By section 6 this covers the cycle with T << n^2, eps_n sqrt T -> infinity. So for p != 1/2 the centred majority is a natural object.

## 8. The rule "a tie counts as 1"

Let n be even, f = 1{S >= 0}, D = 1{S = 0}. As f = (1 + F + D)/2 and the flip xi -> -xi changes the sign of F and keeps D,

    Cov(f, f^eps) = (1/4)( E[F F'] + Cov(D, D') ),    |Cov(D, D')| <= P(S_T = 0).

The first term tends to 0 by Theorem 4, on every graph. So P(S_T = 0) -> 0 suffices. One coin shared by both runs is covered in the same way.

**Theorem 10 (every graph).** For every kappa in (0,1/2] there is L(kappa) with P(S_T = 0) <= 3 kappa + P(K_T <= L(kappa)), K_T the number of classes. So if T_n -> infinity and K_T -> infinity in
probability, then Cov(f, f^eps) -> 0. This holds if d_n T_n = o(n); for bounded average degree it holds for all T_n -> infinity with T_n = o(n).

*Proof.* If K_T > L, then N has more than L nonzero entries, so sigma > 0, and the small-ball claim applies. Next n^2/K <= |N|^2 and E|N|^2 <= n(1+2dT) (Lemma 3), so
P(K_T <= L) <= L(1+2dT)/n. QED

If consensus is reached with probability -> 1, then P(S_T = 0) -> 0 trivially. So for bounded degree only times from order n up to the consensus time remain. (On the cycle these are covered too: (AC) holds by the proof of Theorem 8.)
The cliques of Theorem 9.1 have K_T = O(1) and d_n T_n >> n, in line with Theorem 10.

**Theorem 11 (no thin bisection).** Let all degrees be <= Delta, and b_n = min{|dA| : |A| = n/2}. Then for T >= 1, P(S_T = 0) <= C(Delta) b_n^{-1/4}. So if b_n -> infinity and T_n -> infinity, then
Cov(f, f^eps) -> 0. Examples: expanders, and grids and tori of fixed dimension >= 2 with all sides -> infinity. For a grid with sides l_i join each ordered pair (x,y) by the path that
corrects the coordinates 1, 2, ... in turn. An edge in direction i lies on at most n l_i/2 of these paths, and a set with n/2 vertices separates n^2/2 ordered pairs. So
b_n >= n/max l_i, the product of the other sides. A torus contains the grid.

*Proof.* Let A_t be the set of +1 vertices and B_t = |dA_t|.
(a) *E[B_T | A_{T-1}] <= (1+2Delta) B_{T-1}.* With 1_A the indicator and -L the generator of the walk, the expected number of x outside A_0 that are in A_t is
<1_{A_0^c}, e^{-tL} 1_{A_0}>. Its derivative |L^{1/2} e^{-tL/2} 1_{A_0}|^2 is at most |L^{1/2}1_{A_0}|^2 = B_0. The same holds for losses. So E|A_t sym.diff. A_0| <= 2tB_0, and one changed vertex changes B by at most Delta.
(b) *P(S_T = 0 | A_{T-1}) <= C(Delta)/sqrt(B_{T-1}).* Among the B_{T-1} oriented edges x -> y with x in A_{T-1}, y outside, choose at least B_{T-1}/(2Delta^2+1) that are pairwise disjoint
and not joined by an edge. Call a chosen edge free if in [T-1,T] no oriented edge at x or y ticks, apart from x -> y itself, whose ticks are not looked at. These events are independent with probability
>= e^{-4Delta}. So at least c(Delta) B_{T-1} are free, except with probability C(Delta)/B_{T-1}. Reveal all clocks except x -> y for the free edges. Then x keeps +1, y is +1 at time T iff x -> y has ticked,
and y influences nobody. So S_T = const + 2 Bin(J, 1-1/e), J the number of free edges, and each value has probability <= C/sqrt J.
(c) S_T = 0 forces B_T >= b_n. If B_{T-1} <= sqrt(b_n), Markov and (a) give probability <= (1+2Delta)/sqrt(b_n). If B_{T-1} > sqrt(b_n), (b) gives C b_n^{-1/4}. QED
