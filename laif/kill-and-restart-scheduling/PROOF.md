# Kill-and-restart scheduling on one machine: exact stop-all bounds for every n (lower bounds up to 4.35)

Status: Theorem 1, Corollary 2, Proposition 3 = proved below.
Main results in the other files: PROOF5.md (Theorem A, lower bound 5; for large n stronger than Corollary 2) and UPPER.md (Theorem B, upper bound 5.31).
This file has the best bounds for each fixed small n.

## 0. Model
One machine, n jobs, unit weights, processing times p_j > 0 unknown. The algorithm runs *probes* (j, x): job j is run from zero for x time
units; if p_j <= x the job completes after p_j units of this probe and p_j becomes known, otherwise all progress is lost and only p_j > x is
learned. An infinite probe (x = infinity) runs j to completion. Cost ALG = sum of completion times; OPT = cost of the shortest-processing-time
order for the known lengths. The algorithm is deterministic, so the adversary may fix p after watching the probes that fail. c-competitive:
ALG <= c OPT for all n and all p (for a fixed n: for all p with n jobs). The lower bound below holds even if p_j > 1 is known in advance, so it
does not depend on infinitesimally short probes.

For levels l = (l_1..l_n) >= 0 let N(u) = #{j : l_j > u} and
   f(l) = int_0^inf N(u)(N(u)+1)/2 du = sum_r r * (r-th largest l_j).
f(p) is exactly the SPT cost OPT(p).

Define for beta > 1
   R_n(beta) = n beta^n / ( (beta-1) * sum_{i=0}^{n-1} (n-i) beta^i ) = n beta^n (beta-1) / (beta^{n+1} - (n+1) beta + n),
   R_n = inf_{beta>1} R_n(beta).
For n >= 3: R_n(2) = n 2^n/(2^{n+1}-n-2) < n because 2^n > n+2; R_n(beta) -> infinity for beta -> 1 and -> n for beta -> infinity. So the
infimum is attained and R_n < n.

## 1. Theorem 1 (lower bound)
For every n >= 4 no deterministic kill-and-restart algorithm has a competitive ratio below 1 + R_n on instances with n jobs, even if p_j > 1 is
known in advance. Values of 1 + R_n: n=4: 3.4111, 5: 3.5684, 6: 3.6805, 8: 3.8299, 12: 3.9904, 100: 4.3045, 1000: 4.3462.

### Corollary 2
Let L > 0 be the positive solution of e^L = 1 + L + L^2 (L = 1.79328...). No deterministic kill-and-restart algorithm for 1 || sum C_j is
c-competitive with c < 2 + L + 1/L = 1 + e^L/L = 4.35091...  (Best earlier bound: 3.)

### Proposition 3 (small n)
The best ratio is exactly 2 for n = 2 and exactly 3 for n = 3.

## 2. Proof of Theorem 1
**2.1 The adversary.** Run the algorithm as long as nothing completes. Discard probes of length <= 1 (they only add time). In any bounded time
there are finitely many probes longer than 1, so the remaining ones form a sequence (j_k, x_k), k = 1, 2, ..., with x_k > 1.
 (a) The sequence is finite and its last probe is infinite, on job j0. Give every other job a fixed finite length larger than all its earlier
 probes, and let p_{j0} = M -> infinity. No job completes before j0, so ALG >= n M, and OPT <= M + const. The ratio tends to n >= 4. Since
 1 + R_n <= n for n >= 4 (see 2.6),
 the claim holds in this case.
 (b) The sequence is finite and all probes are finite: long jobs never complete, ratio infinite.
 (c) The sequence is infinite with finite probes. Let l_j(k) = max(1, longest of the first k probes of j), T_k = x_1+...+x_k. If the adversary
 stops after probe k, it sets p_j = l_j(k) + delta for all j. No job has completed by then, T_k time units have passed, and each job still needs a
 full run of length p_j. Hence ALG >= n T_k + OPT(p), and with delta -> 0 the ratio is at least 1 + n T_k / f(l(k)).
 It remains to show: limsup_k n T_k / f(l(k)) >= R_n.                                                                                  (1)
 A probe with x_k <= l_{j_k}(k-1) does not change l; deleting it only lowers later T. If only finitely many probes remain after deletion, then
 f(l(k)) is bounded while the original T_k -> infinity, and (1) holds. So assume: every probe k raises its job from the old level
 y_k = l_{j_k}(k-1) >= 1 to z_k = x_k > y_k.

**2.2 Assumption for contradiction.** Suppose (1) fails: n T_k <= R' f(l(k)) for all large k, with R' < R_n. Let T^_k = T_k + n. As T_k -> infinity,
f(l(k)) -> infinity, so with R := (R'+R_n)/2 < R_n there is k_1 with
   S_k := R f(l(k)) - n T^_k >= 0 for all k >= k_1.                                                                                     (2)
Let Omega_k := T^_k - sum_j l_j(k). At k = 0 it is n - n = 0, and probe k adds z_k - (z_k - y_k) = y_k. So Omega_k = y_1 + ... + y_k (time wasted).

**2.3 A family of potentials.** For beta >= 1 let phi_beta(0) = 0, phi_beta(m+1) = beta phi_beta(m) + n - R(m+1) for 0 <= m < n, and
   Z_beta(k) = S_k + int_0^inf phi_beta(N_k(u)) du,   N_k(u) = #{j : l_j(k) > u}.
Put a(m) = (beta-1) phi_beta(m) + n. Then a(0) = n and a(m+1) = beta a(m) - (beta-1) R (m+1), so
   a(n) = n beta^n - (beta-1) R sum_{i=1}^{n} i beta^{n-i} = (beta-1) * (sum_{i=0}^{n-1}(n-i)beta^i) * (R_n(beta) - R) > 0  for beta > 1,
and a(n) = n for beta = 1.
 (i) min_{0<=m<=n} a(m) = min(a(0), a(n)). Indeed a(m+1) - a(m) = (beta-1)(a(m) - R(m+1)). If a(m+1) < a(m), then a(m) < R(m+1), so
     a(m+1) < R(m+2), so a(m+2) < a(m+1): once the sequence falls it keeps falling.
 (ii) If phi(m) < 0 for some m >= 1 then phi(m') < 0 for all m' with m <= m' <= n. Take the first such m; phi(m-1) >= 0 gives n - R m < 0, hence
     n - R m' < 0 for m' > m and the recursion keeps phi negative.

**2.4 Step lemma.** Fix B > 1 and let eta = min over beta in [1,B] of min(n, a_beta(n)); eta > 0 by continuity. Let k >= k_1, beta in [1,B], and
Z_beta(k) <= 0. Then Z_beta(k+1) <= Z_beta(k) - eta y_{k+1}.
 Proof. Write y, z for the old and new level and N = N_k. For u in [y,z) the count changes from N(u) <= n-1 to N(u)+1, elsewhere it is unchanged.
 So S_{k+1} - S_k = R int_y^z (N+1) du - n z.
 Case A: phi(N(u)) >= 0 for all u >= z. Then, writing n z = int_0^z n du,
   beta Z(k) - Z(k+1) = (beta-1) S_k + int_0^y a(N) du + int_y^z [beta phi(N) - phi(N+1) - R(N+1) + n] du + (beta-1) int_z^inf phi(N) du.
 The third term is 0 by the recursion, the first and the last are >= 0, the second is >= eta y by (i). So Z(k+1) <= beta Z(k) - eta y <= Z(k) - eta y,
 because Z(k) <= 0 and beta >= 1.
 Case B: phi(N(u')) < 0 for some u' >= z. For u < z we have N(u) >= N(u'), so phi(N(u)) < 0 by (ii). Then
   Z(k) - Z(k+1) = n z - int_y^z [R(N+1) + phi(N+1) - phi(N)] du = n z - int_y^z [(beta-1) phi(N) + n] du >= n y >= eta y.   QED

**2.5 End of the proof.**
 *beta = 1:* phi_1(m) = n m - R m(m+1)/2, so Z_1(k) = R f - n T^_k + n sum_j l_j(k) - R f = - n Omega_k <= 0.
 *beta = B large:* phi_beta(m) = sum_{i=1}^m beta^{m-i}(n - R i) and n - R > 0, so B can be chosen with phi_B(m) > 0 for m = 1..n. Then
 Z_B(k) > 0 for k >= k_1.
 For k >= k_1 let beta_k = max{ beta in [1,B] : Z_beta(k) <= 0 }. It exists, beta_k < B, and Z_{beta_k}(k) = 0 by continuity.
 Take k' > k >= k_1. By 2.4 (applied repeatedly; the value stays <= 0) Z_{beta_k}(k') <= - eta (Omega_{k'} - Omega_k). Let C be the maximum of
 |d phi_beta(m)/d beta| over beta in [1,B], m <= n. The integrand of d Z/d beta vanishes for u >= max_j l_j, and max_j l_j <= sum_j l_j <= T^, so
 |dZ_beta(k')/dbeta| <= C T^_{k'}. Hence Z_beta(k') <= 0 for beta_k <= beta <= min(B, beta_k + eta (Omega_{k'}-Omega_k)/(C T^_{k'})), and since
 beta_{k'} < B,
   beta_{k'} >= beta_k + eta (Omega_{k'} - Omega_k)/(C T^_{k'}).                                                                        (3)
 *Waste claim:* there are c_0 > 0 and k_2 with Omega_k >= c_0 T^_k for all k >= k_2. Given this, choose k_2 <= m_1 < m_2 < ... with
 T^_{m_{i+1}} >= (2/c_0) T^_{m_i}. As Omega_{m_i} <= T^_{m_i}, we get Omega_{m_{i+1}} - Omega_{m_i} >= (c_0/2) T^_{m_{i+1}}, and by (3) beta grows by
 at least eta c_0/(2C) for every i, contradicting beta < B. This proves (1).
 *Proof of the waste claim.* Let M_k >= M'_k be the two largest levels after probe k >= k_1. From (2), f <= M + n^2 M' and T^ >= sum l >= M:
 n M_k <= R M_k + R n^2 M'_k, so M'_k >= c_1 M_k with c_1 = (n-R)/(R n^2) in (0,1). If M_{k+1} > M_k, only the probed job is above M_k, so
 M'_{k+1} <= M_k and M_{k+1} <= M_k/c_1. M_k is non-decreasing and unbounded (f -> infinity). Let theta = c_1^2 and take k so large that
 theta^n M_k > M_{k_1}. For i = 0..n let s_i <= k be the first index >= k_1 with M_{s_i} >= theta^i M_k; then
 theta^i M_k <= M_{s_i} < theta^i M_k / c_1. Let j_i be a job with level M_{s_i} after probe s_i. Among n+1 indices two give the same job:
 j_i = j_{i'} = j with i < i', and s_{i'} <= s_i. The level of j after s_{i'} is < theta^{i'} M_k/c_1 <= theta^i c_1 M_k < theta^i M_k <= level of j after s_i.
 So j was probed in between, and the first such probe wasted its level after s_{i'}, which is >= theta^n M_k. So Omega_k >= theta^n M_k, while
 T^_k <= R f/n <= R (n+1) M_k/2.   QED

**2.6 The remaining inequality of case (a).** For n >= 4: 1 + R_n <= 1 + n 2^n/(2^{n+1}-n-2) <= n. Equivalent: n 2^n <= (n-1)(2^{n+1}-n-2), i.e.
(n-2) 2^n >= (n-1)(n+2). n = 4: 32 >= 18; from n to n+1 the left side more than doubles and the right side grows by a factor below 2.   QED

## 3. Proof of Corollary 2
Put beta = e^{lam/n}. Then R_n(beta) = n(beta-1) e^lam/(beta e^lam - 1 - (n+1)(beta-1)) -> h(lam) := lam e^lam/(e^lam - 1 - lam) as n -> infinity, uniformly
for lam in compact subsets of (0, infinity). Outside compacts: R_n(beta) >= n beta^n (beta-1)/beta^{n+1} = n(1-e^{-lam/n}) (the denominator is
beta^{n+1} - 1 - (n+1)(beta-1) <= beta^{n+1}), which for lam >= 8 and n >= 8 is at least n(1-e^{-8/n}) >= 8(1-1/e) > 5; and
sum (n-i) beta^i <= beta^{n-1} n(n+1)/2 gives R_n(beta) >= 2 beta/((beta-1)(n+1)) >= 2/((n+1)(e^{lam/n}-1)), which exceeds 5 for lam <= 1/4 and n >= 8.
So R_n -> min_lam h(lam) (h at the minimum is 3.3509 < 5). h'(lam) = 0 iff (1 + 1/lam)(e^lam-1-lam) = e^lam - 1 iff e^lam = 1 + lam + lam^2; this has exactly one
positive solution L (e^lam - 1 - lam - lam^2 = -lam^2/2 + lam^3/6 + ... starts negative and its third derivative is positive, so it changes sign once).
There e^L - 1 - L = L^2 and h(L) = e^L/L = 1/L + 1 + L. So 1 + R_n -> 2 + L + 1/L. A c-competitive algorithm with c below the limit would contradict
Theorem 1 for large n.   QED

## 4. Proof of Proposition 3
Upper bounds. n = 2: run job 1 to completion, then job 2: ALG = 2 p_1 + p_2 <= 2 (p_1 + p_2 + min(p_1,p_2)) = 2 OPT. n = 3: run job 1 to completion, then treat the
other two in the same way: ALG = 3 p_1 + (2 p_2 + p_3) <= 3 p_1 + 2 OPT(p_2,p_3) <= 3 (p_1 + OPT(p_2,p_3)) <= 3 OPT.
Lower bounds: in case (a) of 2.1 the ratio tends to n; in case (b) it is infinite; in case (c), (1) holds for n = 2 and n = 3 (the proof of (1) uses only
n >= 2 and R_n < n; R_2 = R_2(4) = 16/9 < 2), and 1 + R_2 = 25/9 > 2, 1 + R_3 = 3.17 > 3.   QED
