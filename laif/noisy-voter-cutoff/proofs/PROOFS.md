# Cutoff for the noisy voter model from every initial state

## 0. Model and notation
G is a graph on n vertices, maximum degree Delta >= 1, no isolated vertex. Connectedness is not used. q >= 2, theta in (0,1].
Each vertex recolours uniformly at rate theta and copies a uniform neighbour at rate 1-theta. Logs are natural.
P_t is the semigroup, mu the stationary law, D(t) = D_{x0}(t) = TV(delta_{x0} P_t, mu) (nonincreasing), t_mix(eps) = inf{t : D(t) <= eps}.
For a state x, x^{v,a} is x with vertex v recoloured to a.
P is simple random walk on G, and p_t = exp(-(1-theta) t (I-P)). Reversibility gives

(0.1)  sum_u p_t(u,w) = sum_u (deg w/deg u) p_t(w,u) <= Delta.

Constants (explicit, not optimized; they depend on q, Delta, theta only):
- C0 = 1435 q^2 Delta^2 / theta^2,  C1 = C0/theta

## 1. Statements
**Theorem 1 (sharp transition).** For every G, every x0, all t >= 0 and s >= 1 with D(t+s) > 0:

    D(t) >= 1 - 8 C1 e^{-theta s} / D(t+s)^2.

Hence for 0 < eps < 1/2

    0 <= t_mix(eps) - t_mix(1-eps) <= max{1, (1/theta) log(8 C1/eps^3)}.

The bound does not depend on n, on x0, or on the geometry of G.

**Theorem 2 (logarithmic lower bound).** For every G, x0 and T >= 0:  D(T) >= 1 - 4 q^2 Delta^2 e^{2(2-theta)T}/(theta n). Hence t_mix(1-eps) >= (log n - 2 log Delta - log(4q^2/(theta eps)))/(2(2-theta)) for 0 < eps < 1.

**Corollary 3 (cutoff).** Fix q, theta, Delta. On every sequence of graphs as above with n -> infinity (expanders and random regular graphs included), and from every sequence x0, there is cutoff, with window O(1) and t_mix >= log n/(2(2-theta)) - O(1).
More generally Delta = Delta_n may grow with log Delta_n = o(log n); the window is then O(1 + log Delta_n).

**Corollary 4 (giant component).** For fixed d > 1, with high probability over G(n,d/n), the model on the giant component has cutoff from every initial state, with window O(log log n).

**Theorem 5 (random starts).** Theorem 1 holds, with C1 replaced by 2 C1, when x0 is random with any product law. For theta < 1 and x0 uniform, D(log n/8) >= 1 - 512 Delta^4 /(theta (1-theta)^2 sqrt n). So the uniform start also has cutoff with window O(1) for fixed Delta. (For theta = 1 the uniform law is mu.)

## 2. Key proposition
**Proposition 6.** Let f : colourings -> [0,1], s >= 1, x a state, and a_v any colours. Then

    sum_v |P_s f(x^{v,a_v}) - P_s f(x)|^2 <= C0 e^{-theta s}.

### 2.1 Representation
Split the noise into two halves. Each vertex line carries
- *line noise*: a Poisson process of rate theta/2; at each point the vertex takes a fresh uniform colour;
- *rings* at rate 1 - theta/2, each with a uniform neighbour w (the arrow u -> w) and an independent type: "noise" with probability theta' = (theta/2)/(1-theta/2) >= theta/2 (fresh uniform colour), otherwise "copy" (take the colour of w).

Total noise rate theta/2 + theta/2 = theta, copy rate 1-theta: this is the model.
Let omega be the times and arrows of all rings in [0,s]. **Types, line noise and colours are not part of omega**; given omega they are independent.

Given omega, draw the forest: the line of u between consecutive rings is a segment, and a ring at u with arrow w, *whatever its type*, attaches the new segment of u to the line of w at that time. Every (u,s) has exactly one ancestor (v,0). Let T_v be the tree of (v,0). The trees are disjoint in space-time and use disjoint sets of hidden variables (a ring belongs to the tree of the segment it starts). So under the conditional law P_x^omega of X_s, the blocks (X_s(u) : (u,s) in T_v), v in V, are **independent**, and block v depends on x only through x(v).

### 2.2 Orthogonality
Put P_v^omega = law of X_s from x^{v,a_v} given omega, and h_v = dP_v^omega/dP_x^omega - 1 (absolute continuity: 2.3). h_v is a function of block v only, with mean 0 under P_x^omega. So the h_v are orthogonal in L^2(P_x^omega). Let chi_v = ||h_v||^2 and

    g_v(omega) = E[f(X_s)|omega, x^{v,a_v}] - E[f(X_s)|omega, x] = <f, h_v>.

Bessel: sum_{v: chi_v>0} g_v^2/chi_v <= ||f||^2 <= 1, and g_v = 0 when chi_v = 0. By Cauchy-Schwarz over omega,

(2.1)  sum_v (E g_v)^2 <= sum_v E[g_v^2/chi_v] E[chi_v] <= max_v E[chi_v].

Only one vertex remains. Overlapping or large genealogies play no role.

### 2.3 Bound on chi_v given omega
Fix v, let i = a_v, j = x(v) (i != j, else nothing to do). Let P_i, P_j be the laws of block v with root colour i, j.
Let Lambda = 1 + Delta and h = 1/(2 Lambda) <= 1/4. Call *v-event* a ring at v or a ring with arrow to v; t1 < t2 < ... are their times.

(a) *Connected event.* Let A be the event that some (u,s) in T_v is joined to (v,0) by a path with no line noise and no ring of type noise, and p_v = P(A | omega). A does not depend on the root colour, and off A the block is the same function of the hidden variables for both root colours. So P_i - P_j = Q_i - Q_j with Q_i, Q_j the restrictions to A, each of mass p_v.

(b) *If the first v-event is a ring at v*, the line of v ends with nothing attached, so p_v = 0 and chi_v = 0.

(c) *Option A.* Let l1 = min(t1, h). No v-event lies in (0,l1), so the block is a function of the colour alpha of v at time l1- and of hidden variables independent of the line noise of v on (0,l1). Let H(y|alpha) be the law. Under P_j, for every alpha, the last line noise of v in (0,l1) exists and has colour alpha with probability kappa_A = (1-e^{-theta l1/2})/q. So P_j(y) >= kappa_A sum_alpha H(y|alpha) >= kappa_A P_i(y).

(d) *Option B.* Suppose t1 <= h is a ring at a neighbour u with arrow to v. Let l2 = min(t2 - t1, h). No v-event lies in (t1, t1+l2), so the block is a function of (alpha, beta) = (colour of v at (t1+l2)-, colour of u just after t1) and of hidden variables independent of the type and colour of the ring at t1 and of the line noise of v on (t1,t1+l2). Under P_j every pair (alpha,beta) has probability at least kappa_B = (theta'/q)(1-e^{-theta l2/2})/q: the ring is of type noise with colour beta, and the last line noise of v in the window has colour alpha. So P_j >= kappa_B P_i as in (c).

Let kappa = kappa_A if t1 > h, and kappa = max(kappa_A, kappa_B) in case (d). Then kappa > 0 almost surely, kappa <= 1, P_i <= P_j/kappa, and

(2.2)  chi_v = sum_y (P_i-P_j)^2/P_j <= (1/kappa) sum_y |Q_i - Q_j| <= 2 p_v/kappa.

(E[1/l1] diverges logarithmically, so option A alone does not suffice. The minimum of two independent gaps has a finite mean.)

### 2.4 Expectation over omega
Note s >= 1 > 2h, and kappa depends only on v-events in [0,2h].

*After time 2h.* Let S be the set of vertices in T_v at time 2h. If A holds, some a in S has a descendant (u,s) joined to (a,2h) by a noise-free path. Given the rings in [0,2h], the expected number of such u for one a is e^{-theta(s-2h)} sum_u p_{s-2h}(u,a) <= Delta e^{-theta(s-2h)} by (0.1). So E[p_v | rings in [0,2h]] <= Delta |S| e^{-theta(s-2h)}.

*Size of S.* v-events form a Poisson process of rate at most 1 + sum_{u~v} 1/deg u <= Lambda, independent of all other rings. Let N be their number in [0,2h]. Each adds at most one vertex to the tree. Other rings add vertices at rate at most sum_{w in tree} sum_{u~w} 1/deg u <= Delta |tree|. So E[|S| | v-events] <= (1+N) e^{2h Delta} <= e (1+N). Given t1, t2, E N <= 2 + 2h Lambda = 3.

*The factor 1/kappa.* For l <= h <= 1/4, 1 - e^{-theta l/2} >= theta l/4. With theta' >= theta/2: 1/kappa_A <= 4q/(theta l1) and 1/kappa_B <= 8q^2/(theta^2 l2). So on {chi_v != 0}

    1/kappa <= (8 q^2/theta^2) m,   m = min(1/l1, 1/l2)

(if t1 > h then l1 = h and m = 1/h; set l2 = h if it is undefined). The gaps t1, t2-t1 are independent and exponential of rate at most Lambda, so P(m > z) <= (Lambda/z)^2 for z >= 1/h, and E m <= 1/h + Lambda^2 h = (5/2) Lambda.

*Together*, with e^{2h theta} <= e^{1/2},

    E chi_v <= 2 * Delta e^{1/2} e^{-theta s} * e * 4 * (8q^2/theta^2) * (5/2) Lambda = 160 e^{3/2} q^2 Delta (1+Delta) e^{-theta s}/theta^2 <= C0 e^{-theta s},

since 1+Delta <= 2 Delta and 320 e^{3/2} < 1435. With (2.1) this proves Proposition 6. QED

## 3. Proof of Theorem 1
**Lemma 7 (local variance).** For f with values in [0,1], g = P_s f with s >= 1, every x and every t >= 0: P_t(g^2)(x) - (P_t g(x))^2 <= C1 e^{-theta s}. The same bound holds for Var_mu(g).

*Proof.* Let L be the generator, and for a function h put Gam(h) = L(h^2) - 2hLh, that is Gam(h)(x) = sum over transitions x -> y of rate(x,y)(h(y)-h(x))^2. With phi(u) = P_{t-u}((P_u g)^2) we get -phi'(u) = P_{t-u} Gam(P_u g), so P_t(g^2) - (P_t g)^2 = int_0^t P_{t-u} Gam(P_u g) du. No reversibility is used. Transitions at v have total rate at most 1 and recolour v, so Gam(h)(x) <= sum_v max_a |h(x^{v,a})-h(x)|^2. For h = P_u g = P_{u+s} f, Proposition 6 gives Gam <= C0 e^{-theta(u+s)}. Integrate over u. For mu let t -> infinity. QED

*Theorem 1.* Let d = D(t+s) and choose B with |P_{t+s}1_B(x0) - mu(B)| = d. Let g = P_s 1_B. The mean of g is P_{t+s}1_B(x0) under the law of X_t and mu(B) under mu; these differ by d. By Lemma 7 both variances are at most V = C1 e^{-theta s}. By Chebyshev, g lies on the wrong side of the midpoint with probability at most 4V/d^2 under each law. So D(t) >= 1 - 8V/d^2.
Window: let w = max{1, (1/theta) log(8C1/eps^3)}. If t+w < t_mix(eps) then D(t+w) > eps and D(t) > 1 - 8C1 e^{-theta w}/eps^2 >= 1-eps, so t <= t_mix(1-eps). QED

## 4. Proof of Theorem 2
Let phi(w) = 1{x0(w)=1} - 1/q, so |phi| >= 1/q everywhere. Following the lineage of v back in time, psi(v) := P(X_T(v)=1) - 1/q = e^{-theta T} (p_T phi)(v).

*Size of psi.* P is self-adjoint in l^2(deg) with spectrum in [-1,1], so p_T = exp(-(1-theta)T(I-P)) has spectrum in [e^{-2(1-theta)T}, 1]. Hence

    Delta sum_v psi(v)^2 >= sum_v deg(v) psi(v)^2 >= e^{-2 theta T - 4(1-theta)T} sum_v deg(v) phi(v)^2 >= e^{-2(2-theta)T} n/q^2.

*Statistic.* Let S(X) = sum_v psi(v) 1{X(v)=1}. Under mu each vertex has colour 1 with probability 1/q, so the mean of S is larger by d = sum_v psi(v)^2 under the law of X_T than under mu.

*Variance.* Recolouring w changes P_u S by at most e^{-theta u} |sum_v psi(v) p_u(v,w)|. The matrix p_u has row sums 1 and column sums at most Delta by (0.1), so by the Schur test the sum over w of the squares is at most Delta d e^{-2 theta u}. As in Lemma 7 both variances are at most Delta d/(2 theta). Chebyshev gives

    D(T) >= 1 - 8 (Delta d/(2 theta))/d^2 = 1 - 4 Delta/(theta d) >= 1 - 4 q^2 Delta^2 e^{2(2-theta)T}/(theta n). QED

## 5. Corollaries
**Corollary 3.** Fix eps. By Theorem 2 t_mix(1-eps) is at least of order log n if log Delta_n = o(log n). By Theorem 1 the window is O(1 + log Delta_n), which is of smaller order. QED

**Corollary 4.** With high probability the giant component has at least c(d) n vertices, is connected (so has no isolated vertex), and G(n,d/n) has maximum degree at most log n. Apply Corollary 3 with log Delta = O(log log n). QED

*Remark.* If isolated vertices are allowed and take a uniform colour at rate theta (no copying), all proofs hold with P(v,v) = 1 there and with no rings on that line. In Theorem 2 and in the lower bound of Theorem 5 the sums then run over the vertices that are not isolated, and n is replaced by their number. So G(n,d/n) as a whole also has cutoff from every start.

**Theorem 5.** Let nu be a product law. For g = P_s f, Var_{nu P_t}(g) = E_nu[P_t(g^2) - (P_t g)^2] + Var_nu(P_t g). The first term is at most C1 e^{-theta s}. By Efron-Stein the second is at most (1/2) E sum_v |P_{t+s}f(x^{v,a_v}) - P_{t+s}f(x)|^2 with a_v resampled, which is at most (1/2) C0 e^{-theta s} by Proposition 6. The sum is at most 2 C1 e^{-theta s}, and the proof of Theorem 1 applies.

*Lower bound, uniform start, theta < 1.* Choose a neighbour w_v for each v and let S = sum_v 1{X(v)=X(w_v)}. Two lineages give equal colours if they merge before either is killed, and otherwise independent uniform colours (at time T from the uniform start too). So the mean of 1{X(v)=X(w_v)} under mu exceeds that under X_T by (1-1/q) P(merger, and after time T). This is at least e^{-2T} (1-theta)(1-1/q)/(2 Delta) >= e^{-2T}(1-theta)/(4 Delta) =: gamma: no event on either lineage up to T, then the next event is a copy of w_v by v.
Recolouring w changes P_u S by at most e^{-theta u} M_w, M_w = sum_v (p_u(v,w) + p_u(w_v,w)) <= Delta + Delta^2 <= 2 Delta^2 (each vertex is w_v for at most Delta vertices v), and sum_w M_w = 2n. So sum_w M_w^2 <= 4 Delta^2 n. The variance is at most 2 Delta^2 n/theta from Lemma 7's integral, plus 2 Delta^2 n from Efron-Stein, in total at most 4 Delta^2 n/theta. Chebyshev: D(T) >= 1 - 32 Delta^2/(theta n gamma^2) = 1 - 512 Delta^4 e^{4T}/(theta(1-theta)^2 n). Put T = log n/8. Cutoff follows as in Corollary 3. QED

## 6. What is cited
Nothing beyond textbook facts: Chebyshev, Bessel, Efron-Stein, Poisson thinning, coalescing duality of the voter model, the variance formula for Markov semigroups, and for Corollary 4 the size of the giant component and the maximum degree of G(n,d/n). The known location for the worst start is not used.

## 7. Numerical checks (check.py, output in check.out)
Exact, on graphs with 4 to 7 vertices (star, path, cycle, K4, a tree), q = 2, 3:
- Proposition 6 for random f and f found by alternate maximization; the variance identity; the Chebyshev step; the variance split for the uniform start; the pair gap of Theorem 5.
- For sampled rings: orthogonality of the h_v, Bessel, P_j >= kappa P_i for options A and B, (2.2), and chi_v = 0 in case (b).
On a 3-regular tree, a random cubic graph and a cycle: (0.1) and the two inequalities of Section 4. sim/check_lower_bound.py tests Theorem 2 and Theorem 1 on graphs with 2 to 6 vertices, from all states.
These test the inequalities, not the asymptotics. Constant C0 is far from sharp, so the tests of Proposition 6 against it are weak; the more useful figure is the largest e^{theta s} sum_v |grad_v P_s f|^2 found, printed in check.out.

## 8. Limits
- No formula for t_mix(x0) is given, only the bounded window and t_mix >= c log n.
- theta is fixed. Window and constants blow up as theta -> 0.
