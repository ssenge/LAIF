# Fixed against exponential holding times: effective sample size of a point process sampler

The source of the samplers and of the conjecture (Section 6.5, p. 15) is arXiv:2603.09089v3. Everything below uses exactly fixed service times.

## 1. Definitions
- Target (eq. 1): pi(y) = f(y) / (Z prod y_i!), downward-closed support. Section 6 uses eta = 1, m = 1.
- Point process sampler (PP): arrivals at rate f(S+e_i)/f(S), S the current vector of counts, each event kept for exactly time 1.
- Birth-death sampler (BD, Prop. 3): same birth rates, death rate y_i, so exponential holding with mean 1.
- ess = k (det Xi / det Sigma)^{1/d} (Section 6.1, Appendix B). Xi is the covariance of pi. Sigma = lim k Var((1/T_k) int_0^{T_k} X dt), with k the number of jumps. Appendix B calls X "some function evaluation"; Section 6.1 takes the d-dimensional target with covariance Xi, so X = S (identity).
- Both samplers have the same stationary law and the same birth rates, so the same mean jump rate J = 2 E_pi[total birth rate]. Hence Sigma = J V, with V the asymptotic covariance per unit time, and
  **ess_PP / ess_BD = (det V_BD / det V_PP)^{1/d}.** The conjecture says that this is always above 1; the counterexamples below have a value strictly below 1. Three versions are distinguished below: (A) every observable, (B) every linear observable, (C) the determinant ess of the identity, which is the version of the source.

**Finiteness, and the change from jumps to time.** Let all total birth rates be at most Lambda, X = S (first d = 1), mu = E_pi[X], and M_k = int_0^{T_k}(X-mu)dt, started in stationarity. A cycle runs from one entrance into the empty state to the next. Realize births by thinning a Poisson process of rate Lambda. The events present are then a subset of the customers in an M/G/infinity queue with the same service times, so S(0) is dominated by a Poisson(Lambda) variable in stationarity. Starting the queue afresh with the customer that opens a busy period shows that this busy period is contained in one of the queue, which has an exponential tail. So cycle length C, cycle integral and jumps per cycle have moments of all orders, and so does the piece before the first entrance into the empty state. Each cycle has at least one jump, so at most k+1 cycles start before T_k; Doob's inequality for the centred cycle sums and the bound (k+1) E[z^4], z = int over a cycle of |X-mu|, for the last, incomplete cycle, together with the finite fourth moment of the first piece, give E|M_k|^4 = O(k^2). The number of jumps is at most S(0) plus twice the number of births, so A_k = {T_k < k/(8 Lambda)} has probability at most c_1 e^{-c_2 k}. On A_k the time average of S is at most S(0)+k, so |M_k/T_k| <= S(0)+k+mu, and by Cauchy-Schwarz its contribution to k E[(M_k/T_k)^2] tends to 0. Off A_k, |sqrt(k) M_k/T_k| <= 8 Lambda |M_k|/sqrt(k) has bounded fourth moments, hence uniformly integrable squares. By the renewal CLT at the random time T_k, M_k/sqrt(k) -> N(0, V/J), and k/T_k -> J. So k Var(M_k/T_k) -> J V, with V = E[Z^2]/E[C], Z = int over a cycle of (X-mu).
The vector case follows by applying this to linear combinations.

## 2. The count chain on {0,1,2}, solved exactly
Birth rates a (from 0) and B (from 1): f = (1, a, aB), pi proportional to (1, a, aB/2).

**Theorem 1.** With D = aB + 2a + 2, for X = S:

    V_PP = 8a (B^3 - aB^2 + 3B^2 + a^2 B + 3aB + 9B + 3) / (3 D^3)
    V_BD = 4a (4B^2 + a^2 B + 4aB + 12B + 4) / D^3
    R(a,B) := V_PP/V_BD = 2(B^3 - aB^2 + 3B^2 + a^2 B + 3aB + 9B + 3) / (3(4B^2 + a^2 B + 4aB + 12B + 4))

*Proof, PP.* A cycle is an idle time I ~ Exp(a), then a busy period. Look at the process whenever exactly one event is present and its residual time is r (start: r = 1). Let U ~ Exp(B). If U >= r the busy period ends. If U < r there are two events with residuals r-U and 1; after time r-U one is left, with residual 1-r+U. So residuals form a killed chain with kernel (Pv)(r) = int_0^r B e^{-B(r-s)} v(1-s) ds. Its norm is at most 1-e^{-B} < 1, so v = phi + Pv has a unique bounded solution. Let K be the number of steps. The busy period has K arrivals and length L = sum R_k, so int S over the cycle is K. The cycle sum of S-mu is Z = G - mu I with G = sum(1 - mu R_k), I independent of G. From E Z = 0, E G = mu/a, and E Z^2 = E G^2 - 2(mu/a)^2 + 2(mu/a)^2 = E G^2. So V_PP = E_1[G^2]/E[C], C = I + L.
With w = Pv the equation is w'(r) = B(phi(1-r) + w(1-r) - w(r)), w(0) = 0. The difference d(r) = w(r)-w(1-r) satisfies d' = B(phi(r)+phi(1-r)), d(1/2) = 0. Conversely, define d by this and w by w' = B(phi(1-r) - d(r)), w(0) = 0. Since d is odd about 1/2, w(r)-w(1-r) has derivative d' and vanishes at 1/2, so it equals d, and w solves the equation. The equation with w(0) = 0 is equivalent to w = Pv, whose bounded solution is unique. E_r G^2 is bounded because P(K > n) <= (1-e^{-B})^n. So polynomial phi gives polynomial v by two integrations. phi = 1: E_1 K = 1+B. phi = r: E_1 L = 1+B/2. For G: g = phi + Pg, and e(r) = E_r G^2 solves e = 2 phi g - phi^2 + Pe. Evaluate at r = 1. The symbolic computation is in sim/check.py.
*BD.* For a birth-death chain, V = 2 sum_y [sum_{x<=y} pi(x)(x-mu)]^2 / (pi(y) lambda_y). In both samplers cycles start at rate a pi(0), so E C = 1/(a pi(0)) and the mean busy period is 1/(a pi(0)) - 1/a = 1 + B/2. QED

**Corollary 2 (d = 1; here the determinant ess (C) and linear observables (B) are the same comparison, and a failure for the identity also refutes the version for all observables (A)).** For a = 2/B, pi is proportional to (1, 2/B, 1), and

    V_PP = B(B^2+B+4) / (12(B+1)),   V_BD = B/2,   R = (B^2+B+4) / (6(B+1)).

Explicitly, with mu = 1, phi = 1-r, E C = B+1:
g(r) = 1 + (B^2/2 - 1) r + (B/2 - B^2/2) r^2,
e(r) = 1 + (B^4/12 + B^3/12 + 4B^2/3 - 2) r + (1 + B - 2B^2) r^2 + (-B^4/6 + B^3/6 + 2B^2/3 - 2B/3) r^3 + (B^4/12 - B^3/6 + B^2/12) r^4,
e(1) = B(B^2+B+4)/12. At B = 6: V_PP = 23/7, V_BD = 3.

R > 1 iff B > (5+sqrt 33)/2 = 5.372..., and R/B -> 1/6. **Example (B = 6): pi = (3,1,3)/7 on {0,1,2}: R = 23/21, ess_PP/ess_BD = 21/23.**
More generally for every fixed c, a = c/B gives R/B -> 1/6.

**Corollary 3 (exact region).** For every positive target on {0,1,2}: the PP sampler has the larger or equal ess iff
2B^3 - 2aB^2 - 6B^2 - a^2 B - 6aB - 18B - 6 <= 0. Also always
R - 1/2 = B(2B-a)^2 / (6(4B^2 + a^2 B + 4aB + 12B + 4)) >= 0, so for the mean, on {0,1,2}, PP never gains more than a factor 2, with equality exactly at a = 2B (the count of two independent bits).

## 3. The two-spin ferromagnet on {0,1}^2, determinant ess
f(0,0) = f(1,1) = 1, f(1,0) = f(0,1) = 1/B. This is a Boltzmann machine, and exactly the family of Section 6.3 of the source for d = 2 with B = e^{beta W}.

**Theorem 4.** In both samplers S1+S2 and S1-S2 are asymptotically uncorrelated, and
V_PP(S1+S2)/V_BD(S1+S2) = (B^2+B+4)/(6(B+1)),  V_PP(S1-S2)/V_BD(S1-S2) = 1/2. Therefore

    ess_PP/ess_BD = ( 12(B+1) / (B^2+B+4) )^{1/2}.

It is < 1 iff B^2 - 11B - 8 > 0, i.e. B > (11+3 sqrt 17)/2 = 11.684..., beta W > 2.458..., and tends to 0 as B -> infinity.
**Example: pi = (12,1,1,12)/26: ess_PP/ess_BD = sqrt(39/40) = 0.9874.** B = 50: 0.4895. B = 100: 0.346.

*Proof.* Swapping the coordinates preserves both processes, so the sum and the difference are uncorrelated. S1+S2 is the chain of Section 2 with a = 2/B and rate B from 1. Difference, PP: when one unit is alone, only the other can switch on, so units alternate during a busy period and N1-N2 over a cycle is 0 for even K and +-1 for odd K, with symmetric sign. So V = P(K odd)/E C. x(r) = E_r(-1)^K solves x = -e^{-Br} - Px, hence x' = -B(x(r)+x(1-r)), x(0) = -1; x(r)+x(1-r) is constant, and x(1) = (B-1)/(B+1), P(K odd) = 1/(1+B). And 1/E C = a pi(0,0) = P(S1+S2 = 1) =: q. So V_PP = q/(1+B). Difference, BD: the Poisson equation has solution h = +-1/(1+B) at the two single states and 0 elsewhere, so V_BD = 2q/(1+B). QED

The difference ratio 1/2 holds for every symmetric f(0,0)=1, f(1,0)=f(0,1)=a/2, f(1,1)=aB/2; the ess ratio is then (2/R(a,B))^{1/2}.

**Corollary 5 (all d >= 2, Boltzmann targets, strictly positive on {0,1}^d).** Pair of Theorem 4 times d-2 independent bits: independent bits have ratio 1/2 (Theorem 7), so ess_PP/ess_BD = (2^{d-1}/R)^{1/d} -> 0 as B -> infinity. For even d, a product of d/2 pairs gives exactly the value of Theorem 4, so B = 12 already suffices for every even d. For odd d >= 3, (d-1)/2 pairs and one independent bit give (2 x^{(d-1)/2})^{1/d} with x = 12(B+1)/(B^2+B+4). At B = 24, x = 300/604 < 1/2, so B = 24 suffices for every d >= 2.

**Corollary 6 (full support on Z_{>=0}).** Extend f of Corollary 2 by f(2+j) = f(2) delta^j. For B > (5+sqrt 33)/2 and small delta > 0 still ess_PP < ess_BD.
*Proof.* Let 0 < delta <= 1 and Lambda = max(a, B, 1). The birth rates are a, B, delta, delta, ... Start both the delta-system and the delta = 0 system at the arrival that opens a busy period, and use the same Poisson(Lambda) process, thinning marks and service times. Both are contained in the same M/G/infinity queue, whose busy period L^ and integral have fourth moments that do not depend on delta. With C the cycle length and I the integral of S over the cycle, E[C_delta^4 + I_delta^4] <= c. The two systems agree until the first birth from a state >= 2. This birth has rate at most delta, so it occurs in the cycle with probability at most delta E[L^]. By Cauchy-Schwarz the expectations of C, I, C^2, C I, I^2 differ between the two systems by O(sqrt(delta)). Hence mu_delta = E I_delta/E C_delta -> mu_0 and V_delta = E[(I_delta - mu_delta C_delta)^2]/E C_delta -> V_0, for deterministic and for exponential service. Both samplers have the same finite jump rate, so ess_PP/ess_BD = V_BD,delta/V_PP,delta -> 1/R(a,B), which is < 1 for a = 2/B, B > (5+sqrt 33)/2. QED
V_PP/V_BD is unbounded on such targets too, so ess_PP/ess_BD can be arbitrarily small: choose B, then delta(B).

## 4. (B) Linear observables
Corollary 2 is already d = 1. For the pair of Section 3, the single coordinate S1 has variance ratio

    (B^4 + 2B^3 + 5B^2 + 4B + 12) / (6(B^3 + 2B^2 + B + 4)),

which is 1944/1788 = 1.087 at B = 6 and grows like B/6.

## 5. (A) All observables, and positive results
**Theorem 7 (positive).** PP has exactly half the variance of BD for (i) a target on {0,1}, any odds; (ii) a Poisson target; (iii) every linear observable of a product of such factors, and then ess_PP = 2 ess_BD.
*Proof.* (i) Cycle on-time W, off-time X ~ Exp(rho), p = rho/(1+rho). Cycle sum (1-p)W - pX. Variance p^2/rho^2 = (1-p)^2 for W = 1, plus (1-p)^2 Var W = (1-p)^2 for exponential W. (ii) PP: int S = N + O(1), V = Lambda; BD: covariance Lambda e^{-t}, V = 2 Lambda. (iii) independence.

**Theorem 8 ((A) can fail under independence).** Two independent bits with odds rho, p = rho/(1+rho), observable F = (y1-p)(y2-p):

    V_PP(F)/V_BD(F) = (rho+4)/6,

above 1 iff rho > 2, unbounded. *Proof.* F depends on the count only, with a = 2 rho, B = rho. Time at count 2 in a cycle is K-L, time at count 1 is 2L-K, so a function (h0,h1,h2) of the count has per-step reward h1(2r-1)+h2(1-r), and the method of Theorem 1 applies (computation in sim/check.py). V_PP = rho^2(rho+4)/(6(1+rho)^5), V_BD = rho^2/(1+rho)^5. For F = y1 y2 the ratio is (13 rho+4)/(6(4 rho+1)) < 1.

## 6. Not covered

- Which targets satisfy the inequality in general: it is decided here for {0,1,2}, for the symmetric pair, for products of binary and Poisson factors, and for the examples of Corollaries 5 and 6.
- The ess per CPU second, base intensities eta that are not constant, and other choices of the intensities.
