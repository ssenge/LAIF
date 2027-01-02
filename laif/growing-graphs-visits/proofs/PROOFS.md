# Visits to v0 on growing graphs, simple random walk in discrete time

## 1. Statement

**Setting.** G_0, G_1, ... are locally finite graphs without isolated vertices, non-decreasing in t (new vertices may appear together with their first edge), v0 in G_0.
More generally: symmetric weights c_t(xy) >= 0, loops c_t(xx) allowed, each non-decreasing in t, finitely many at each vertex.
m_t(x) = sum_y c_t(xy), which is the degree for graphs. At time t the walk Y moves from x to y with probability c_t(xy)/m_t(x).
Loops with c_t(xx) = deg_t(x) give the lazy walk. Y' is the same for G'_t, with c_t <= c'_t. Both start at v0.
N_T, N'_T = expected number of visits to v0 at times 0,...,T. So 1 <= N_T <= T+1.
D(s,b), D'(s,b) = expected number of visits at times s,...,b if the walk is at v0 at time s. So N_T = D(0,T).

**Theorem 1 (log bound).** Let kappa = m'_T(v0)/m_0(v0). Then for every T >= 0
N'_T <= 2 N_T + 12 kappa N_T ceil(log2((T+1)/N_T)).
If G' takes only K values at times 0..T, also N'_T <= 12 K kappa N_T.
For graphs with deg'_T(v0) <= D: kappa <= D, so C(D) = O(D). No other degree enters.

**Theorem 2 (restart).** D(s,b) <= 4 (m_b(v0)/m_0(v0)) N_b for 0 <= s <= b.

**Theorem 3 (dichotomy; for simple graphs shown earlier in [4] of the README).** Let sup_t m_t(v0) < oo. If N_oo = oo, Y visits v0 infinitely often almost surely.
If N_oo < oo, the number of visits is finite almost surely.

**Corollary 4.** Let sup_t m'_t(v0) < oo. If Y visits v0 infinitely often with probability less than 1, then N_oo < oo and N'_T = O(log T).
If in addition G' changes only finitely often, then N'_oo < oo.

**Theorem 6 (blocks).** Call [a,e] with 0 <= a <= e <= T admissible if (i) a >= 1 and e <= 2a-1, or (ii) G_e is contained in G'_a. If the times 0..T are
covered by K admissible blocks, then N'_T <= 12 K kappa N_T.

**Corollary 7.** Let sup_t m'_t(v0) < oo and let kappa be the supremum of m'_t(v0)/m_0(v0). If at some finite time s every edge that G ever gets is present in G'_s, with at least its final weight,
then N'_oo <= s + 12 kappa N_oo, however G' grows after s. So Y' is transient if Y is.

**Corollary 8.** Let eta > 0, s_0 >= 2, and let G at time floor(s^{1+eta}) be contained in G'_s for all s >= s_0. Then for T >= s_0
N'_T <= s_0 + 12 kappa N_T (1 + log_{1+eta}(log T/log s_0)).

**Proposition 5 (what is needed).** (i) The linear factor D in the second bound of Theorem 1, and in any bound of the form N'_T <= C(D) N_T, cannot be improved: there are constant graphs with N_oo < oo, N'_oo = D N_oo.
(ii) Theorem 3 fails without the bound on m_t(v0), even if all other degrees are bounded.

## 2. Proof

**Notation.** p_t = law of Y_t, u_t = p_t/m_t, (L_t f)(x) = sum_y c_t(xy)(f(x)-f(y)), E_t(f) = <f,L_t f> = sum over edges of c_t(xy)(f(x)-f(y))^2,
<f,g> = sum_x f(x)g(x), delta = indicator of v0. L_t and E_t do not see loops. E_t and m_t are non-decreasing in t.
One step is p_{t+1} = p_t - L_t u_t. Put W_t = sum_{r<t} u_r(v0). As m_r(v0) >= m_0(v0), W_t <= N_{t-1}/m_0(v0).
p_t has finite support. All functions psi below have finite support too: from x with psi(x) > 0 the vertex v0 is reached in finitely many steps.
So all sums are finite. At time t sums run over the vertices of G_t; vertices not yet present carry no mass and no edge.

**Lemma 1.** Let t >= 1 and let phi be a function on the vertices.
(a) phi(v0) - <p_t,phi> <= sqrt(2 W_t E_{t-1}(phi)).  (b) t sum_x p_t(x)^2/m_{t-1}(x) <= sum_{r<t} <p_r,u_r> <= 2 W_t.

Proof. Let V_s = sum_{r=s}^{t-1} u_r, so V_t = 0. With the forms Delta_0 = L_0, Delta_k = L_k - L_{k-1} >= 0,
delta - p_t = sum_{s<t} L_s u_s = sum_{k<t} Delta_k V_k.
Pair with phi and use Cauchy-Schwarz for the sum of the forms Delta_k, whose value at a fixed phi is E_{t-1}(phi).
This gives (a) with Q = sum_{k<t} <V_k,Delta_k V_k> in place of 2 W_t. Summation by parts and V_s - V_{s+1} = u_s give
Q = sum_{s<t} (E_s(V_s) - E_s(V_{s+1})) = sum_{s<t} <L_s u_s, V_s+V_{s+1}> = sum_{s<t} <p_s - p_{s+1}, V_s+V_{s+1}>.
Sum by parts again. With p_0 = delta, V_0+V_1 = 2V_0 - u_0, V_{s+1}-V_{s-1} = -(u_s+u_{s-1}) and V_{t-1}+V_t = u_{t-1}:
(3)  Q = 2 V_0(v0) - sum_{s=0}^{t-1} <p_s,u_s> - sum_{s=1}^{t} <p_s,u_{s-1}>.
Here V_0(v0) = W_t and both sums are non-negative, so Q <= 2 W_t. This is (a). Q >= 0 gives the second inequality in (b).
For the first: p_{s+1}/m_s is the transition operator P_s, a contraction of l^2(m_s), applied to u_s. Hence
sum p_{s+1}^2/m_{s+1} <= sum p_{s+1}^2/m_s <= sum m_s u_s^2 = <p_s,u_s>. So sum p_t^2/m_{t-1} is at most each of the t terms <p_r,u_r>, r < t. []

Fix a horizon b. Let psi_s(x) = expected number of visits at times s..b from x at time s, psi_{b+1} = 0. So psi_s(v0) = D(s,b) and
psi_s = delta + P_s psi_{s+1}. Put S_s = max_{s<=q<=b} psi_q(v0). By the first visit to v0, psi_s(x) <= S_s P_{s,x}(visit in [s,b]) <= S_s.

**Lemma 2.** E_s(psi_s) <= 2 m_b(v0) S_s.

Proof. Write f = psi_{s+1}, K = I - P_s, g = K f, so psi_s = f + delta - g. In l^2(m_s), K is self-adjoint with 0 <= K <= 2, and E_s(f) = <f,Kf>_{m_s}. So
E_s(psi_s) - E_s(f) = 2<g,delta-g>_{m_s} + <K(delta-g),delta-g>_{m_s} <= 2<g,delta-g>_{m_s} + 2||delta-g||^2_{m_s} = 2<delta,delta-g>_{m_s}
= 2 m_s(v0)(1-g(v0)) = 2 m_s(v0)(psi_s(v0)-psi_{s+1}(v0)).
As E_s(f) <= E_{s+1}(f), induction from psi_{b+1} = 0 and summation by parts give, with mu_r = m_r(v0),
E_s(psi_s) <= 2 sum_{r=s}^{b} mu_r (psi_r(v0)-psi_{r+1}(v0)) = 2 mu_s psi_s(v0) + 2 sum_{r=s+1}^{b} (mu_r-mu_{r-1}) psi_r(v0) <= 2 mu_b S_s,
because all weights mu_s, mu_r-mu_{r-1} are non-negative with sum mu_b. []

**Lemma 2' (mass).** sum_x m_s(x) psi_s(x) <= m_b(v0)(b-s+1), hence sum_x m_s(x) psi_s(x)^2 <= S_s m_b(v0)(b-s+1).

Proof. sum_x m_s(x)P_s(x,y) = m_s(y) <= m_{s+1}(y). Iterating, sum_x m_s(x) P_{s,x}(Y_r = v0) <= m_r(v0) <= m_b(v0). Sum over r = s..b. []

**Proof of Theorem 2.** Let kappa = m_b(v0)/m_0(v0), let s be a time in [0,b] where h = psi_s(v0) is largest, so S_s = h. If s = 0, done.
Otherwise use Lemma 1(a) at time s with phi = psi_s, E_{s-1} <= E_s, Lemma 2, W_s <= N_{s-1}/m_0(v0) and <p_s,psi_s> = N_b - N_{s-1}.
With N_{s-1} = a N_b, 0 <= a <= 1: h <= (1-a) N_b + 2 sqrt(kappa a N_b h). Solve the quadratic, using kappa a + 1 - a <= kappa:
sqrt h <= sqrt(kappa a N_b) + sqrt((kappa a + 1-a) N_b) <= 2 sqrt(kappa N_b). []
Applied from time s on: (4)  S_s <= 4 (m_b(v0)/m_s(v0)) D(s,b).

**Lemma 3.** Let 0 <= q <= b, 1 <= r, G_{r-1} inside G'_q, and let H = D'(q,b) = max_{q<=j<=b} D'(j,b). Then
H <= W_r m'_b(v0) (2 + sqrt(2(b-q+1)/r))^2.

Proof. Let phi = psi'_q, M = m'_b(v0). Then E_{r-1}(phi) <= E'_q(phi) <= 2 M H by Lemma 2. By Lemma 1(b), Lemma 2' and m_{r-1} <= m'_q,
<p_r,phi> <= (sum p_r^2/m_{r-1})^{1/2} (sum m'_q phi^2)^{1/2} <= sqrt(2W_r/r) sqrt(H M (b-q+1)).
With Lemma 1(a), H <= 2 sqrt(W_r M H) + sqrt(2 W_r H M (b-q+1)/r). Divide by sqrt H. []

**Proof of Theorem 1.** Put s_0 = ceil(N_T) <= T+1. At times 0..s_0-1 there are at most s_0 <= N_T+1 <= 2N_T visits.
Cut the remaining times into blocks [a,e], a = 2^i s_0 <= T, e = min(2a-1,T). There are at most ceil(log2((T+1)/N_T)) of them.
The expected number of visits of Y' in [a,e] is at most H = max_{a<=j<=e} D'(j,e). Let q be a time where it is attained.
Lemma 3 with b = e and r = q applies, and e-q+1 <= a <= q. So H <= W_q m'_T(v0)(2+sqrt 2)^2 <= 12 kappa N_T, as (2+sqrt 2)^2 < 11.66. Sum up.
Second claim: let G' be constant on the times [a,e]. Take q as above. G_e is inside G'_e = G'_q, so Lemma 3 applies with r = e+1, and
e-q+1 <= e+1 = r. Again H <= 12 kappa N_T. Sum over the K intervals. []

**Proof of Theorem 3.** N_oo < oo is clear. Let N_oo = oo, kappa = sup_t m_t(v0)/m_0(v0), and fix t >= 1.
For s >= t let w_s be the law of Y_s on the event that v0 is not visited in [t,s], and q_s = P(visit in [t,s]). Put w_r = p_r for r < t.
Then w_{r+1} = w_r - L_r(w_r/m_r) - k_{r+1} delta with k_j >= 0, k_j = 0 for j < t, and sum_{j<=s} k_j = q_s. So
(1-q_s) delta - w_s = sum_{r<s} L_r u_r, now with u_r = w_r/m_r. Repeat the proof of Lemma 1(a) with s in place of t. In Q,
L_r u_r = w_r - w_{r+1} - k_{r+1} delta, and the new terms -k_{r+1}(V_r+V_{r+1})(v0) are <= 0. The rest is (3) with w for p. Hence Q <= 2V_0(v0).
As w_r(v0) = 0 for r >= t, V_0(v0) = W_t. So for every phi
(5)  (1-q_s) phi(v0) - <w_s,phi> <= sqrt(2 W_t E_{s-1}(phi)).
Take phi = psi_s with horizon T, h = D(s,T). By (4), S_s <= 4 kappa h. By Lemma 2, E_s(psi_s) <= 8 kappa^2 m_0(v0) h. By the first visit,
<w_s,psi_s> <= 4 kappa h P(no visit in [t,s], visit after s). Also N_T - N_{s-1} = <p_s,psi_s> <= S_s <= 4 kappa h, so h -> oo as T -> oo.
Divide (5) by h and let T -> oo: 1 - q_s <= 4 kappa P(no visit in [t,s], visit after s).
As s -> oo the events on the right have probability tending to 0 (on each path the first visit at or after t is either infinite or at most s from some s on).
So P(no visit at or after t) = lim (1-q_s) = 0 for every t. []

**Corollary 4.** By Theorem 3, N_oo < oo. Use both parts of Theorem 1, with N_T in [1,N_oo]. []

**Proof of Theorem 6.** The expected number of visits of Y' in [a,e] is at most H = max_{a<=j<=e} D'(j,e). Let q be a time where it is attained.
In case (i) use Lemma 3 with b = e, r = q: e-q+1 <= a <= q. In case (ii) use it with r = e+1: G_e is inside G'_a, so inside G'_q, and e-q+1 <= r.
In both cases W_r <= N_T/m_0(v0) and H <= (2+sqrt 2)^2 kappa N_T <= 12 kappa N_T. Sum over the blocks. []

**Proof of Corollaries 7 and 8.** Before s there are at most s visits, and [s,T] is a block of type (ii) for every T >= s. If Y is transient then N_oo < oo by Theorem 3, so N'_oo < oo.
For Corollary 8 take blocks [s_i,e_i] with e_i = floor(s_i^{1+eta}) and s_{i+1} = e_i+1 >= s_i^{1+eta}. They are of type (ii), and s_i >= s_0^{(1+eta)^i}, so at most
1 + log_{1+eta}(log T/log s_0) of them meet [s_0,T]. []

**Proof of Proposition 5.** Let B be a transient graph of bounded degree with a pendant vertex v0 (for example Z^3 with one edge added), and let e > 0 be the
probability that the walk on B from v0 never returns. Attach j leaves to v0. From v0 the walk goes to a leaf with probability j/(j+1) and is back two
steps later, otherwise it moves as in B. So the escape probability per visit is e/(j+1), and the expected number of visits is (j+1)/e.
(i) Take G = B and G' = B with D-1 leaves.
(ii) Let v0 have j_k leaves at times T_k <= t < T_{k+1}, with T_0 = 0, the T_k even, j_k non-decreasing. Choose in turn for k = 0,1,2,...:
given everything before T_k, p_k = P(Y_{T_k} = v0) > 0 (go back and forth along an edge at v0). Choose j_k >= 1/p_k. From v0 at time T_k the walk on the constant
graph makes (j_k+1)/e >= 1/p_k expected visits. Choose T_{k+1} so large that at least half of them fall before T_{k+1}, and that the walk that keeps j_k leaves
for ever visits v0 at or after T_{k+1} with probability at most 2^{-k}. This is possible as that walk is transient.
Then N_oo >= sum_k p_k/(2p_k) = oo. Up to the first visit to v0 at or after T_{k+1} the real walk and the walk with j_k leaves for ever have the same law, since new leaves
change only the steps from v0. So P(visit at or after T_{k+1}) <= 2^{-k}, and the number of visits is finite almost surely. []

## 3. Why the three difficulties disappear

* Changing measure: the walk satisfies p_{t+1} = p_t - L_t(p_t/m_t) exactly, so Lemma 1 has no extra term. The change of degree enters only
  in Lemma 2, through the non-negative weights m_r(v0)-m_{r-1}(v0), and in Lemma 2', where it has the right sign.
* Periodicity and discrete steps: the remainder in (3) contains <p_s,u_{s-1}> >= 0 instead of a norm, and in Lemma 2 the bound K <= 2 is exactly enough.
  No laziness and no two-step kernel are needed.

## 4. Limits

* Whether N'_T <= C(D) N_T holds is open here. Each block of times is bounded by 12 kappa N_T, and the blocks are added.
* The factor 12 kappa is not optimized.

## 5. Checks

sim/check.py (exact fractions, fixed seeds): 600 random pairs of growing graphs or integer weights, 2 to 6 vertices, T from 3 to 11, a quarter of them lazy.
Asserts: Lemma 1(a),(b), Lemma 2 with its intermediate sum, Lemma 2', Theorem 2, inequality (5), Lemma 3 for all admissible q and all r <= q+1, Theorem 1, and the bound
of Theorem 6 for every single block. Largest N'_T/N_T: about 1.52. These small cases are far from the constants. Statements on infinite graphs are not tested.
