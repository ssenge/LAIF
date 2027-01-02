# Sequences fixed in advance: meeting and consensus without the logarithm (window length 1)

Notation. Vol(V) = 2m, pi(x) = d(x)/2m, P = (I+A/d)/2, phi = lower bound on the conductance,
T* = n/phi, L = phi m. All c, C are absolute positive constants that may change from line to line.
Every cut of a connected graph has >= 1 edge and the smaller side has volume <= m, so the conductance is
>= 1/m and **we may assume phi >= 1/m, i.e. L >= 1** (replacing phi by max(phi,1/m) only improves bounds).
"Dynamic" means a sequence G_1, G_2, ... of connected simple graphs fixed in advance, same degrees,
conductance >= phi each; P_t are the lazy walks, all reversible w.r.t. the same pi.
T_cons is the consensus time from n distinct opinions (any other start is faster).

## Results

* **Theorem 1 (meeting).** From any two starting vertices, static or dynamic, E T_meet <= C n/phi. No logarithm.
* **Theorem 2 (consensus).** Static or dynamic, E T_cons <= C n/phi, for every phi.
* **Theorem 3 (lower bound).** For every n >= n0 and every phi in [C/n^2, c] there is a static graph with n vertices, conductance
  >= phi and E T_cons >= E T_meet >= c n/phi (the bound holds for two opinions too).

So the worst case of the consensus time is Theta(n/phi) for C/n^2 <= phi <= c, both static and dynamic, and so is that of the meeting time.

Duality: reversing time, T_cons <= t has the probability that lazy walks from all vertices, coalescing on meeting,
are one walk after t steps (in the dynamic case with the steps in the order t, t-1, ..., 1).
All bounds below hold for any sequence order, so they apply to the reversed sequence. If P(one walk left after T) >= c
for every sequence, then E T_cons <= T/c (cut time in blocks of length T; consensus is absorbing, and the blocks are
independent).

## 1. Band inequality (here simplicity of the graph is used)

**Lemma 1.** Let f: V -> R, a < b, h = b-a. Suppose {f >= l} has at least c >= 1 cut edges for each l in (a,b].
Let N = max(1, #{y: a <= f(y) <= b}), and let g be f clamped to [a,b]. Then
E_ab := sum_edges (grad g)^2 >= (h^2 c/1000) min(1, sqrt(c)/N).

Proof. For a level l let J(l) be the sum of |grad g| over the c_l >= c edges crossing l. Then int_a^b J = E_ab. At least c_l/2 of
these edges have drop <= r(l) := 2J(l)/c. Let M0 be the middle half of [a,b] (length h/2).
(A) If r(l) >= h/4 on a part of M0 of length >= h/4, then J >= hc/8 there and E_ab >= h^2c/32.
(B) Otherwise r < h/4 on M in M0 with |M| >= h/4. For l in M the >= c/2 short edges have both endpoints with f-values in
[l-r(l), l+r(l)], inside (a,b). If p endpoints are below l and q are above, simplicity gives pq >= c/2, so p+q >= sqrt(2c).
Put r0 = h sqrt(2c)/(80N) and M' = {l in M: r(l) <= r0}. By Vitali there are disjoint intervals [l_i-r(l_i), l_i+r(l_i)], l_i in M',
whose 5-fold enlargements cover M'. Each holds >= sqrt(2c) of the N vertices, so there are <= N/sqrt(2c), and |M'| <= 10 r0 N/sqrt(2c) = h/8.
On M \ M', of length >= h/8, J > c r0/2. So E_ab >= (h/8)(c/2) r0 >= h^2 c^{3/2}/(1000N). []

For consecutive disjoint bands the energies add up to at most sum_edges (grad f)^2.

**Use for densities.** Let f >= 0, sum pi f = 1, lambda_k = 2^k with k >= 1, band [lambda_k, 2lambda_k], N_k its number of vertices
(max with 1), and v_k = 2m pi(f >= 2 lambda_k). A level set at l in the band has pi-mass <= 1/l <= 1/2 and contains {f >= 2lambda_k}.
So when v_k > 0 Lemma 1 applies with **c_k = max(1, phi v_k)**. Also sum_k N_k <= 2n over the non-empty bands and sum_k lambda_k N_k <= 2 sum_y f(y)
(over non-empty bands; an empty band counts as min = 1 below, as sqrt(c_k)/1 >= 1).

**Lemma 2 (gap).** With D(f) = <(I-P)f,f>_pi = (1/4m) sum_edges (grad f)^2: D(f) >= gamma Var f, gamma = c max(phi^2, phi/n).
Proof. phi^2 is Cheeger. For phi/n: shift the median to 0 and treat f+ (and f-). Order f+ decreasingly, delta_i = f+(y_i)-f+(y_{i+1}), let v_i, c_i be the volume
and cut of {y_1..y_i}, for delta_i > 0, so c_i >= phi v_i. Then sum_edges (grad f+)^2 >= sum_i c_i delta_i^2 (the square of a sum of non-negative terms is at least the sum of squares),
and f+(y_j)^2 <= n sum_{i>=j} delta_i^2, so sum_j d_j f+(y_j)^2 <= n sum_i v_i delta_i^2 <= (n/phi) sum_i c_i delta_i^2. []

As 0 <= P <= I, ||f||^2 - ||Pf||^2 >= D(f). (1.1)

## 2. Return densities of typical vertices

Fix a start time s and let f_t = f_{x,t} = P_{s+t}...P_{s+1}(delta_x/pi(x)), the density of the walk from x after t steps.
F_x(t) = ||f_t||^2 (norm in L2(pi)) is non-increasing. Put A_x(t) = (1/n) sum_y f_{x,t}(y). By symmetry of the kernel **sum_x pi(x) A_x(t) = 1**.

**Lemma 3.** Let f be a density, F = ||f||^2 >= 32, A = (1/n) sum_y f(y). Then
(i) D(f) >= c min( phi F, phi L^{1/2} F^{3/2}/(nA) );  (ii) D(f) >= c min( F^2/m, F^3/(m n A) ).

Proof. By Lemma 1, D(f) >= (c/m) sum_k lambda_k^2 c_k min(1, sqrt(c_k)/N_k), over k with v_k > 0.
(i) Put a_k = lambda_k^2 pi(f >= 2lambda_k). Then sum a_k >= (F-4)/16 >= F/20, and phi v_k = 2L a_k/lambda_k^2.
If the k with min = 1 carry half of sum a_k, they give (c/m) sum phi m a_k >= c phi F. Otherwise the other k give terms
>= (c/m) lambda_k^2 (L a_k/lambda_k^2)^{3/2}/N_k = c phi L^{1/2} a_k^{3/2}/(lambda_k N_k), and by Hoelder
sum a^{3/2}/b >= (sum a)^{3/2}/(sum b^2)^{1/2} >= (sum a)^{3/2}/sum b with sum b = sum lambda_k N_k <= 2nA.
(ii) max f >= F, so some k with v_k > 0 has lambda_k > F/4. With c_k >= 1 its term is >= (c/m) lambda_k^2 min(1, 1/N_k), and N_k <= 2nA/lambda_k. []

**Lemma 4.** Let 0 < eta < 1, t >= 1. Except for x in a set of pi-mass <= eta (depending on s,t):
(a) F_x(t) <= 32 + e^{-c phi t}/pi(x) + C min( (L T*/(eta t))^{1/2}, T*^2/(L eta^2 t^2) );
(b) F_x(t) <= 32 + L + C m/t + C (mn/(eta t))^{1/2}.

Proof. S = sum_{r<t} A_x(r) has pi-mean t, so S <= t/eta off a set of mass eta. Suppose F_x(t) is > 32 (and > L for (b)).
(a) Put psi(F) = phi max(L^{1/2}F^{3/2}, F^3/L), and Theta(F) = int_F^infty du/psi(u). The two terms are equal at F = L. For F >= L, (ii) gives
c min(phi F, F^3/(mnA)) and mn = nL/phi; so always D >= c min(phi F, psi(F)/(nA)). By (1.1) each step r < t either multiplies F by <= 1-c phi, or increases
Theta(F) by >= c/(nA_x(r)) (1/psi is decreasing). If half of the steps are of the first kind, we get the exponential term. Otherwise, by Cauchy-Schwarz,
Theta(F_x(t)) >= (c/n)(t/2)^2/S >= c eta t/n =: theta. Since Theta(F) <= (3/phi)(LF)^{-1/2} for F <= L and = L/(2 phi F^2) for F >= L, with tau = phi theta
= c eta t/T*: if F <= L then F <= 9/(L tau^2); if F > L then tau <= 1/(2L) and F <= (L/2tau)^{1/2}. For tau <= 1/L both cases give F <= (L/tau)^{1/2} <= 1/(L tau^2);
for tau > 1/L only the first case is possible and 9/(L tau^2) <= 9 (L/tau)^{1/2}. So F <= 9 min of the two.
(b) The same with (ii) alone: either 1/F increased by >= c/m in half of the steps, or 1/F^2 increased by >= c t^2/(mnS) >= c eta t/(mn). []

**Prop. 5 (clumps).** (a) For K >= 1 and eta0 < 1 there is, for each s, a set G_s with pi(G_s) >= 7/8 - eta0 and sum_{t <= K T*} F_x(t) <= C(K,eta0) T* for x in G_s.
(b) If k >= max(L,32), eta >= eta1/k and W = K nm/k >= 1, k <= n, there is G_s with pi(G_s) >= 1-eta and sum_{t<=W} F_x(t) <= C(K,eta1) k W for x in G_s.

Proof. F is monotone, so dyadic t suffice. (a) Drop the x with pi(x) < 1/(8n) (mass <= 1/8). The term t = 0 and the exponential term contribute <= C n/phi.
Use Lemma 4(a) at t = 2^i with eta_i = c eta0 2^{-|i-i*|/8}, 2^{i*} ~ t* = T*/L (if t* < 1 only the second sum occurs). Then sum_{t<=t*} t (L T*/(eta_i t))^{1/2} is geometric, dominated by t ~ t*: (L T* t*)^{1/2} = T*;
and sum_{t>=t*} T*^2/(L eta_i^2 t) is geometric, dominated by t ~ t*: T*^2/(L t*) = T*. **This is where the logarithm disappears: the bound is geometric on both sides of t*.**
(b) Lemma 4(b) with eta_i = c eta 2^{-(log2 W - i)/8}: the last term sums to C(mnW/eta)^{1/2} <= C(mnWk)^{1/2} = C kW; (32+L)W <= 2kW; the term m/t gives
Cm(1+log W) <= Cmn = C kW since W <= Knm; t = 0 gives 1/pi(x) <= 2m. []

## 3. Spreading from an arbitrary vertex in time C n/phi

**Prop. 6.** Let Lam >= 2 be a power of 2, w(Lam) = min(1, L/Lam). For every x, s (static or dynamic) and t >= 1:
R_t := sum_y pi(y)(f_t(y) - 2Lam)_+ <= C ( T* w(Lam)/t )^{2/3}.

Proof. Let w_k = min((lambda_k/L)^{1/2}, L/lambda_k) for lambda_k >= Lam, w_k = 0 otherwise; sum_k w_k <= C w(Lam). Let psi be convex, zero up to Lam, with
psi'' = w_k/lambda_k on band k. Then psi(u) <= C w(Lam) u, so Psi(f) = sum pi psi(f) <= C w(Lam) for any density.
*Drop of Psi.* Pf(y) is the mean over neighbours z of (f(y)+f(z))/2, so by convexity Psi(Pf) <= (1/2m) sum_{edges yz} 2 psi((f(y)+f(z))/2), while
Psi(f) = (1/2m) sum_{edges}(psi(f(y))+psi(f(z))). For u < v, psi(u)+psi(v)-2psi((u+v)/2) = int_u^v psi''(l) min(l-u, v-l) dl, and the integral of min(l-u,v-l) over a subinterval of length h
is >= h^2/4. Hence Psi(f)-Psi(Pf) >= (1/8m) sum_k (w_k/lambda_k) E_k >= (c/m) sum_k w_k lambda_k c_k min(1, sqrt(c_k)/N_k).
*Each term.* Let q_k = lambda_k pi(f >= 2lambda_k), so c_k = max(1, 2L q_k/lambda_k).
If min = 1: for lambda_k >= L use c_k >= 1, term >= c L/m = c phi >= c phi q_k; for lambda_k < L use phi v_k, term >= c phi w_k q_k >= c (phi/n) q_k, as w_k >= (2/L)^{1/2} >= 1/n.
Otherwise: for lambda_k < L, w_k lambda_k (L q_k/lambda_k)^{3/2}/(mN_k) = phi q_k^{3/2}/N_k; for lambda_k >= L, w_k lambda_k/(mN_k) = phi/N_k >= phi q_k^{3/2}/N_k.
Let Q = sum_{lambda_k >= Lam} q_k (<= 2). Splitting Q between the two kinds, and by Hoelder with sum N_k <= 2n, the drop is >= c (phi/n) Q^{3/2}.
Finally Q >= (1/4) sum_{f>=2Lam} pi f >= R_t/4, and R_t is non-increasing (convexity). So t c (phi/n) (R_t/4)^{3/2} <= C w(Lam). []

**Cor. 7.** For eps > 0 there is C_eps such that after C_eps T* steps from any x the density is >= a function g with g <= 4, ||g - a||_2 <= eps for a constant a >= 1-eps.
(Prop. 6 with Lam = 2: f >= min(f,4), of mass >= 1-eps. Evolve this part for C T* log(1/eps) further steps; Lemma 2 with gamma >= c phi/n contracts the deviation from its mean.)

## 4. Meeting: Theorem 1, and a constant fraction of k walks in time C n/phi

**Lemma 8.** k >= 2 independent walks start anywhere. Within C T* steps the expected number of walks lost, when walks are removed on meeting, can be made >= c(k-1).
Proof. By Cor. 7 (eps small) after C_eps T* steps walk i has a sub-density g_i, close to a constant a_i >= 1-eps in L2, and this persists. Take G_t from Prop. 5(a) with K = 1, mass >= 3/4, and for a pair
Z = sum_{t<=T*} sum_{y in G_t} 1[X_t=Y_t=y]/pi(y). Then E Z >= sum_t sum_{G_t} pi g_i g_j >= T*/2. At the first counted meeting, at y in G_t, the expected number still to be counted is
<= sum_{t'} sum_z p(y,z)^2/pi(z) = sum_{t'} F_y(t') <= C T*. So P(meet) >= c. Pair up the walks: floor(k/2) pairs, each meets with probability >= c. []
k = 2 is Theorem 1 (repeat blocks).

**Domination.** Let walks be removed by any rule that removes a walk only when it sits on a vertex with another walk that stays. Then the number of walks left stochastically dominates the number of coalescing walks:
couple so that the occupied set of the coalescing system stays inside that of the other one (each coalescing walk uses the steps of one of the walks on its vertex). Also, positions at the end of a stage are arbitrary,
and Lemma 8 and Lemma 9 hold for all positions, so stages can be concatenated, conditioning on the present.

## 5. Many walks, k >= phi m

**Lemma 9.** There is k0 such that for max(L,k0) <= k <= n, k walks at arbitrary positions lose in expectation >= ck walks within C nm/k steps.
Proof. Let delta be small and 2Lam <= delta k < 4Lam. Prop. 6 with w = L/Lam and T* L = nm: after C_delta nm/k steps each walk has a sub-density g_i <= delta k of mass >= 7/8 (mark the walk with probability g_i/f_i; marks are independent).
These bounds persist. Let W = nm/k and G_t from Prop. 5(b) with eta = 1/(8 delta k) (for k0 large this is < 1); the g_i-mass outside G_t is <= 1/8.
Put U_t = sum_i g_{i,t}, rho = 1/(1+U_t/k) and, for walks i != j, Z_ij = sum_{t<=W} sum_{y in G_t} 1[marked, X_i=X_j=y] rho_t(y)/pi(y).
Since u^2/(1+u/k) is convex, sum_{i,j} sum_{G_t} pi g_i g_j rho >= c k^2 by Jensen, while the diagonal is <= sum_i ||g_i||^2 <= delta k^2. So for delta small sum_{i != j} E Z_ij >= c k^2 W. Split the walks at random into halves I, J so that
sum_{i in I, j in J} E Z_ij >= c k^2 W. Fix i in I, Z_i = sum_{j in J} Z_ij. Then E Z_i <= CkW, because U rho <= k and g_i has mass <= 1. So >= ck of the i in I have E Z_i >= ckW.
E Z_i^2 <= (same j) 2 E Z_i * C kW [Prop. 5(b)] + (j != j') sum_{t,t'} E[ (U rho)_t(X_t) (U rho)_{t'}(X_{t'}) ] <= C(kW)^2, since given the path of i the walks j, j' are independent and hit its position y with probability pi(y) g_j(y).
So P(Z_i > 0) >= c for these i. Remove a walk of I when it meets a walk of J. []

## 6. Fewer walks, and the proof of Theorem 2

All statements on sub-densities evolve by P_t; upper bounds on the maximum persist, and mass persists. "Thinning" a walk at y by a factor theta(y) means marking it with
probability theta(y); theta is a deterministic function of (i, y, time), so walks stay independent. Recall T* L = nm.

**Lemma 10 (Prop. 6 with a bounded start).** Let f_0 <= Lam0 be a sub-density. Then for t >= 1
sum_y pi(y)(f_t(y)-2Lam)_+ <= C (T* w/t)^{2/3}, w = min(1, Lam0/L)^{1/2}, for every power Lam >= 2 of 2.
Proof. f_t <= Lam0 for all t, so only bands lambda_k < Lam0 occur. Repeat Prop. 6 with w_k := 0 for lambda_k >= Lam0. Then
psi' <= sum w_k <= C w, so Psi(f_0) <= C w. The lower bound c(phi/n)Q^{3/2} on the drop is unchanged, as each w_k in use is unchanged. []

**Lemma 11 (clumps).** (a) For eta in (0,1) constant and every s there is G_s, pi(G_s) >= 1-eta, with sum_{t<=T*} F_x(t) <= C(eta) T* on G_s
(Prop. 5(a), dropping pi(x) < eta/(2n)).
(b) Let 1 <= k <= L, eta = 1/(100 Lam2), Lam2 = L k^{1/4}, W = T* k^{-1/4}. There is G_s, pi(G_s) >= 1-eta, with sum_{t<=W} F_x(t) <= C Lam2 T* on G_s.
Proof of (b). Drop pi(x) < eta/(2n): the term t = 0 and the exponential term of Lemma 4(a) give <= C n/(eta phi) = C T* Lam2. The term 32 gives C T*.
With eta_i = c eta 2^{-(log2 W - i)/8} the first member of the min gives a geometric sum <= C (L T* W/eta)^{1/2} = C L T* <= C Lam2 T*. []

**Prop. 12.** There is C0 >= k0 such that for C0 <= k <= min(L,n), k walks at arbitrary positions lose in expectation >= ck walks within
C T* tau_k steps, tau_k = k^{-1/8} + (k/L)^{1/2}.
Proof. Let delta be a small constant, W1 = T* k^{-1/4} (>= 1 as k <= n).
*Step 0.* Prop. 6 with 2Lam <= Lam2 < 4Lam, w <= L/Lam: after A W1 steps the excess of each f_i over Lam2 is <= C(4/A)^{2/3} <= 1/16.
So walk i has a sub-density g_i <= Lam2 of mass >= 15/16. Put u = (1/k) sum_i g_i, Lam1 = L k^{-1/4}, e(t) = sum pi (u_t - Lam1)_+; e is non-increasing.
Look at the next W1 steps. Which case holds is determined by the starting positions.

*Case A: e >= 1/16 at the end of the window,* hence throughout. Let B_t = {u_t > Lam1}, U = ku, M = k Lam1, G_t from Lemma 11(b). As u <= Lam2,
sum_{B_t and G_t} pi u >= 1/16 - Lam2 eta >= 1/20. Count meetings of marked walks i != j at y in B_t and G_t with weight rho/pi, rho = M/U <= 1; Z_ij.
  - sum over all (i,j) of the mean per step: sum pi U^2 rho = M sum_{B_t and G_t} pi U >= Mk/20. Diagonal: sum_i sum pi g_i^2 rho <= Lam2 k = k^{-1/2} M k. So the
    off-diagonal sum is >= Mk/40 for k >= C0.
  - Split into I, J as in Lemma 9: sum_{i in I, j in J} E Z_ij >= c M k W1, and E Z_i <= M W1 since U rho = M. So >= ck of the i in I have E Z_i >= c M W1.
  - E Z_i^2 <= 2 E Z_i * C Lam2 T* + (M W1)^2, and M W1 = k^{3/4} L * T* k^{-1/4} = L T* k^{1/2} >= Lam2 T* = L T* k^{1/4}. So P(Z_i > 0) >= c, and ck walks are lost in expectation.

*Case B: e < 1/16 at the end of the window.* Thin all walks by min(1, Lam1/u): the average is now u' <= Lam1, mass lost <= 1/16.
  - Lemma 10 for u' with Lam0 = Lam1, Lam = 2: w = k^{-1/8}; after C T* k^{-1/8} steps the excess of u' over 4 is <= 1/16. Thin by min(1, 4/u').
    Now U = sum_i g_i <= 4k, hence also g_i <= 4k for each i, and both persist.
  - Lemma 10 for each g_i with Lam0 = 4k and 2Lam <= delta k < 4Lam: w <= 2(k/L)^{1/2}; after C_delta T* (k/L)^{1/2} steps the excess over delta k is <= 1/16. Thin again:
    g_i <= delta k, U <= 4k, total mass of U >= 3k/4.
  - Let W = T* max(1/k, (k/L)^{1/2}) <= T*, and G_t from Lemma 11(a) with eta = 1/32. **The mass of U outside G_t is <= 4k eta = k/8: a constant eta suffices, as U (not only g_i) is bounded.**
    Count meetings in G_t with weight 1/pi. By Cauchy-Schwarz sum_{G_t} pi U^2 >= (5k/8)^2; diagonal <= delta k^2. So with a split I, J:
    sum E Z_ij >= c k^2 W, E Z_i <= 4kW, and >= ck of the i in I have E Z_i >= ckW.
  - E Z_i^2 <= 2 E Z_i * C T* + (4kW)^2 and kW >= T*. So P(Z_i > 0) >= c. []

**Proof of Theorem 2.** For walks numbering k in [2^j, 2^{j+1}), one round loses >= c'k walks with probability >= c', so the expected number of rounds in this range is O(1).
 - k >= max(L,C0): Lemma 9, rounds of length C nm/k, total <= C nm/L = C T*.
 - C0 <= k <= min(L,n): Prop. 12, total <= C T* sum_j (2^{-j/8} + (2^j/L)^{1/2}) over 2^j <= L, which is <= C T*. **Both sums are geometric.**
 - k < C0: Lemma 8, O(1) rounds of length C T*.
Domination (Section 4) joins the stages, since each holds from arbitrary positions. []

Why it works: one walk may sit for time T* in a pocket of volume 1/phi, but k walks either share pockets (density of the sum >= L k^{-1/4}, Case A, they meet
fast) or fill volume >= k^{1/4}/phi together, and sets of that volume are left faster (Lemma 10).

## 7. Lower bound: Theorem 3

**phi <= c/n.** Two cliques K_k joined by a path, n vertices in total, k = ceil(C0 phi^{-1/2}) <= n/8 with a small constant C0. Here m <= k^2+n <= 1/phi for C0 <= 1/2 and c small, so the conductance is >= 1/m >= phi. (First C0 is chosen, then c and C.)
One walk starts in each clique. To meet, one of them must reach the middle of the path, at distance l >= n/4 from its clique. After each departure from the portal into the path it gets there before returning with probability 1/l, so with probability >= 7/8 it needs >= l/8 departures.
The times between departures are independent, and each is >= ck^2 with probability >= c (the portal is hit from the clique with probability ~1/k per step, and leaves into the path with probability 1/(2k)). So both walks need >= c k^2 n >= c n/phi with probability >= 1/2.

**c/n <= phi <= c.** Take a cubic expander on N0 vertices and replace each edge by a path of length in [l, 2l], l = ceil(c0/phi) with c0 small, chosen after the constants of the first family; lengths are chosen so that there are n vertices (N0 even, N0 ~ n/l).
*Conductance >= c/l:* let S have q cut edges. Paths without a cut edge are entirely inside or outside S. If C is the set of core vertices in S, edge expansion gives q >= alpha min(|C|, N0-|C|). Paths with a cut edge have <= Clq vertices, so one of S, S^c has
<= C l (q + min(|C|,N0-|C|)) <= C l q vertices, hence volume <= C l q, and so has the side of smaller volume.
*Meeting:* start both walks from pi, pi <= C/n. The expected number of meetings up to time T + l^2 is <= C(T+l^2)/n. Two walks from one vertex x meet >= cl times on average in l^2/64 steps. To see this, let z be the core vertex nearest to x and a its distance.
If a <= l/2, compare with the lazy walk on the star with centre z and three infinite legs, which agrees with ours until the distance Y from z reaches l. There Y is a submartingale and Y^2 - r/2 a martingale, so E(Y_r-a)^2 <= E Y_r^2 - a^2 = r/2.
By the maximal inequality for (Y-a)_+ level l is reached by time r <= l^2/64 with probability <= (r/2)/(l/2)^2 <= 1/32. By Chebyshev |Y_r-a| <= 2 sqrt(r) with probability >= 7/8. If a > l/2, the same holds with a walk on a path.
So at time r the walk is with probability >= 1/2 in a fixed set of <= C sqrt(r)+1 vertices, and Cauchy-Schwarz gives sum_y p_r(x,y)^2 >= c r^{-1/2} for 1 <= r <= l^2/64. Sum over r.
So P(meet by T) <= C(T+l^2)/(nl) <= 1/2 for T = c n l, l <= c n. []
For phi near c/n the two families overlap by constants; for l > cn use the first family.
Two opinions: colour the n distinct opinions by fair coins; while at least two survive, two colours are present with probability >= 1/2, so some fixed colouring has expected time >= half of the bound.

## 8. Cited facts and checks

* Cited: Cheeger inequality, Vitali covering, existence of cubic expanders, duality of the voter model with coalescing walks.
* sim/check_meeting.py: smallest ratio in Lemma 1 over 20000 random cases 0.5 (the lemma has 0.001); gap * n/phi and the exact meeting time of Theorem 1 on about 165 graphs with at most 14 vertices. Small graphs say nothing about logarithms. Consensus and changing graphs are not simulated.
