# Noisy SIS: bounded window and cutoff from every start under bounded load

## 0. Notation
G is a finite graph, degrees <= Delta. X_t is the set of infected vertices. c = a + kappa + lambda Delta, c1 = min(a,kappa)/(1+a+kappa).
*Marks:* recovery marks at v (rate kappa), external marks at v (rate a), arrows w -> v for every ordered adjacent pair (rate lambda; v becomes infected
if w is). P_t, L, mu: semigroup, generator, stationary law. nu_t = law of X_t from x_0. X^x is the process from x. Gamma(f)(x) = sum_y rate(x,y)(f(y)-f(x))^2.

*Dual.* A^w_s (backward from (w,s)) starts at {w}; a particle dies at recovery marks (rate kappa each), and an arrow u -> y with y in A adds u.
It is **clean** if it has met no external mark (rate a|A|). Then X_s(w) = 1 iff A^w is not clean, or is clean and A^w_s meets X_0.

*Forward.* F(v)_s = set reached from (v,0) by arrows avoiding recoveries. By additivity X^{x+W}_s = X^x_s u F(W)_s. Hence for W disjoint from x

(0.1) D^{W;x}_s := X^{x+W}_s \ X^x_s = F(W)_s \ X^x_s = union over v in W of D^{v;x}_s, and D^{v;x}_s is contained in D^{v;0}_s, because X^x >= X^0.

Write D^v = D^{v;0}. Then w in D^v_s iff v in A^w_s and A^w is clean. Put
- K_s(w,v) = P(v in A^w_s, clean up to s);  col_s(v) = sum_w K_s(w,v) = E|D^v_s|;
- p_s(v) = P(D^v_s nonempty) <= col_s(v). It is nonincreasing in s (once empty, always empty);
- **load** J(v) = a * int_0^infty col_s(v) ds, and J = max_v J(v).

Since v meets its external marks at rate a while v is in A, compensation gives

(0.2) J(v) = sum_w P(the first external mark met by the dual of w sits at v).

So the average of J(v) over v is at most 1, for every graph and all parameters.

## 1. Statements
**Theorem 1.** Every graph, every lambda, every start: t_mix(eps) <= (log n + log 1/eps)/a.

**Theorem 2 (window under bounded load).** There is an explicit l = l(a,kappa,lambda,Delta,J) such that for every graph, start x_0 and eps in (0,1/2)

    t_mix(eps) - t_mix(1-eps) <= l * ceil(3 log(1/eps)/log 2).

With C2 = 12(Delta^2+1) e^{lambda Delta} (4/c1^2 + 8 lambda^2 Delta^2/c1) max(kappa, a+lambda Delta) and B = J/a one may take l = 2 + B max(0, log(2 C2 B^2)).

**Theorem 3 (the load is bounded, uniformly in n, in these cases).**
- (T) G vertex-transitive, **every a, kappa, lambda > 0**: J <= 1. More generally J <= M if every orbit of Aut(G) has at least n/M vertices.
- (G) every a, kappa, lambda > 0, on families with |B(v,r)| <= A e^{hr} and h e^2 lambda Delta < a. In particular every family of uniformly
  subexponential growth (boxes of Z^d, any finite pieces of polynomial-growth graphs, without symmetry), for **all** parameters.
- (S) every graph, lambda Delta < a + kappa: J <= a/(a+kappa-lambda Delta).
- (E1) every graph with (Delta-1) lambda kappa < (lambda+a)(kappa+a). If (Delta-2) kappa <= a this is **every lambda > 0**.
- (E2) every graph, **lambda large**: (Delta-1)^2 kappa < kappa + a + lambda a/(kappa+a).

**Theorem 4 (lower bounds).** Constants depend on a, kappa, lambda, Delta only.
- (i) Every graph, every start, all parameters: t_mix(1-eps) >= c' log log n for n >= n_0(eps).
- (ii) t_mix(1-eps) >= c' log n from x_0 = all healthy and from x_0 = all infected, all parameters.
- (iii) t_mix(1-eps) >= c' log n from **every** start if lambda Delta <= min(a,kappa)/50.

**Corollary 5 (cutoff).** Fix a, kappa, lambda, Delta. On every sequence of graphs with n -> infinity and bounded load, in particular in all cases of Theorem 3,
there is cutoff with window O(1) from **every** sequence of starts.

**Limits.** (1) Graphs without symmetry, with exponential growth and intermediate lambda, outside (S), (E1), (E2), are not covered: there no bound on the load
(or on the tail of sup_v p_s(v), which is all the proof uses) is shown. (2) For arbitrary starts and lambda not small the lower bound is c log log n.

## 2. Theorem 1
Couple the process from x_0 and a stationary one by the same marks. They can differ at w at time t only if A^w_t is nonempty and clean. While nonempty, |A| >= 1,
so clean survival has probability at most e^{-at}. Sum over w: D(t) <= n e^{-at}. QED

## 3. Decay of influence from bounded load
**Lemma 6.** With B = J/a: H_r(v) := int_r^infty col_s(v) ds <= B e^{-r/B}, and p_s(v) <= B e^{-(s-1)/B} for s >= 1.
*Proof.* By (0.1), applied at time r with base X^0_r >= 0, and as the marks after r are independent of D^v_r, col_{r+q}(v) <= E sum_{w in D^v_r} col_q(w).
Integrate over q: H_r(v) <= B col_r(v) = -B H_r'(v). So H_r <= H_0 e^{-r/B}. As p is nonincreasing, p_s <= int_{s-1}^s p <= H_{s-1}. QED

## 4. Key proposition
**Proposition 7.** Let s >= 1, p* = max_z p_{s-1}(z). For every state x and every f,

    sum_v |P_s f(x^v) - P_s f(x)|^2 <= C3 p* Var(f(X_s) | X_0 = x),   C3 = 12(Delta^2+1) e^{lambda Delta} (4/c1^2 + 8 lambda^2 Delta^2/c1),

where x^v is x flipped at v. Nothing is assumed on the graph. Genealogies may branch and overlap: orthogonality is produced at the *root* end, just after
time 0, and the later branching enters only through "v is irrelevant".

**4.1 Windows.** Two arrows or an arrow and a vertex *touch* if they share a vertex. For v let t1 be the time of the first arrow touching v, l1 = min(t1,1/2). If t1 <= 1/2 let w be the
other endpoint, t2 the time of the next arrow touching v or w, and l2 = min(t2-t1,1/2). Option A for v: window (0,l1) on the line of v. Option B (only if t1 <= 1/2): window
(t1,t1+l2) on the lines of v and w. Put m_v = 1/(c1 l1) for A and 1/(c1 l2)^2 for B, and use the option with the smaller m_v (A if t1 > 1/2).
Options and windows are functions of the arrows, and lie in [0,1]. No arrow touches the lines of a window during the window.

**4.2 Classes.** Colour the vertices with Delta^2+1 colours so that equal colours have distance >= 3. A class j is a pair (colour, option). For two vertices of one class
the windows use disjoint sets of lines, since N[v] and N[v'] are disjoint. Let GG_j contain all arrows, and all recovery and external marks *outside* the windows of class j.
Hidden are the marks inside these windows. Given GG_j they are independent Poisson processes.

**4.3 Likelihood ratios are martingale differences.** Fix j and start from x. Order the vertices of class j by the start of their window (ties arbitrarily). Let E_v be the state of the
line(s) of v's window at its end. X_s is a function of (E_v)_{v in j} and GG_j. Given the earlier E's, the states at the start of v's window (the *carry*) are determined: a window still
open at that time has influenced nothing, as no arrow touches it. Given the past, each coordinate of E_v is independently the type of the last mark in the window, or the carry if there
is none. Each value has probability at least

    (1-e^{-(a+kappa)l}) min(a,kappa)/(a+kappa) >= c1 l       (l <= 1/2).

Start instead from x^v, v in class j. Up to the end of v's window the change is confined to v (A), or to {v,w} (B), because the only arrow touching v before is the one at t1. So only the
carry of v's window changes, and the law of (E_u)_u changes by the single factor 1 + h_v = Q'(E_v|past)/Q(E_v|past). Thus E[h_v | GG_j, past] = 0, and

    E[h_v^2 | GG_j, past] = sum Q'^2/Q - 1 <= 1/min Q <= m_v.

For v' later than v, h_v is a function of the past of v'. So the h_v, v in class j, are **orthogonal** in L^2(P_x(.|GG_j)), and orthogonal to constants.

**4.4 Irrelevant vertices.** Let S = set of z such that, for the marks on [1,s], some w has z in its dual at time 1 with that dual clean. X_s is a function of X_1 restricted to S
and of the marks on [1,s]. S is independent of the marks on [0,1], and P(z in S) = p_{s-1}(z) <= p*. Let R_v be the set reached from (v,0) by time 1 along arrows, ignoring recoveries.
If R_v and S are disjoint, then flipping x(v) does not change X_s, and g_v := E[f(X_s^{x^v}) - f(X_s^x) | GG_j] = 0. (R_v and S are measurable for GG_j.) In general
g_v = E[f(X_s) h_v | GG_j]. With chi_v = m_v 1{R_v meets S}, Bessel's inequality gives

    sum_{v in class j} g_v^2/chi_v <= Var(f(X_s) | GG_j)     (terms with g_v = 0 dropped).

**4.5 Averaging.** For fixed v only two classes are possible. So by Cauchy-Schwarz
|P_s f(x^v) - P_s f(x)|^2 <= 2 sum_j E[g_v^2/chi_v ; v in class j] E[chi_v]. Sum over v and over the 2(Delta^2+1) classes, and use E Var(.|GG_j) <= Var:

    sum_v |P_s f(x^v)-P_s f(x)|^2 <= 4(Delta^2+1) max_v E chi_v * Var(f(X_s)|X_0=x).

**4.6 E chi_v <= 3 e^{lambda Delta} (4/c1^2 + 8 lambda^2 Delta^2/c1) p*.** Given the arrows up to the end of the second gap, at most 3 vertices are reached by then, and afterwards the expected number
grows at rate at most lambda Delta. So E[|R_v| | t1,w,t2] <= 3e^{lambda Delta}, and P(R_v meets S | arrows on [0,1]) <= |R_v| p*. It remains to bound E m_v. Arrows touch v at rate at most
2 lambda Delta and {v,w} at rate at most 4 lambda Delta, and the second gap is independent of the first. For z >= 4/c1^2, {m_v > z} forces t1 < 1/(c1 z) and t2-t1 < 1/(c1 sqrt z), so
P(m_v > z) <= 8 lambda^2 Delta^2 /(c1^2 z^{3/2}). Integrating, E m_v <= 4/c1^2 + 8 lambda^2 Delta^2/c1. QED

(One window is not enough: E[1/l1] diverges logarithmically. Two gaps repair it.)

## 5. Proof of Theorem 2
Let T = u + l, l >= 2. As x_0 is deterministic, Var_{nu_u}(P_l g) = int_0^u E Gamma(P_{T-r}g)(X_r) dr. Flip rates are at most max(kappa, a+lambda Delta). By Proposition 7 and Lemma 6, with E Var(g(X_T)|X_r) <= Var_{nu_T}(g),

    Var_{nu_u}(P_l g) <= C2 int_l^infty B e^{-(s-2)/B} ds * Var_{nu_T}(g) = C2 B^2 e^{-(l-2)/B} Var_{nu_T}(g) <= (1/2) Var_{nu_T}(g).

Let u -> infinity for the same bound with mu. Lemma 9 in Section 8 (any Markov kernel) with eta = 1/2 gives tau/(1-tau) -> half of it per step of length l, where D^2 <= tau <= D.
From D(t) <= 1-eps we have tau/(1-tau) <= 1/eps, and after ceil(3 log(1/eps)/log 2) steps tau <= eps^2, so D <= eps. QED

## 6. Proof of Theorem 3
**(T)** P(first external mark of the dual of w is at v) is invariant under automorphisms. Averaging over the orbit O of v, J(v) = |O|^{-1} sum_w P(the first mark of w's dual is in O) <= n/|O|.

**(S)** |D^v| grows at rate at most lambda Delta |D| and loses each vertex at rate at least a + kappa. So col_s <= e^{-(a+kappa-lambda Delta)s}.

**(G)** K_s(w,v) <= e^{-as}. The expected number of chains of k arrows from v in time s is at most (lambda Delta s)^k/k!, which is at most e^{-k} for k >= e^2 lambda Delta s. With r = ceil(e^2 lambda Delta s),
col_s(v) <= |B(v,r)| e^{-as} + 2e^{-r}, which is integrable, uniformly in v and n. For subexponential growth take h as small as needed.

**(E1), (E2): paths.** Suppose the dual of w meets its first external mark at v, d = dist(w,v) or more steps away. Following first infections backwards from v gives a self-avoiding path
w = y_0, ..., y_d = v such that y_0,...,y_d are first occupied in this order, y_{i+1} by an arrow event from y_i. Let R(pi) be the probability that this happens along pi while the dual is clean. At most
Delta(Delta-1)^{d-1} paths of length d end at v, so J(v) <= 1 + sum_{d>=1} Delta(Delta-1)^{d-1} max R(pi). We need R(pi) <= C rho^d with rho(Delta-1) < 1.

Let O be the set of occupied vertices among those of pi already visited, so |A| >= |O|. Infections from elsewhere have uncontrolled rates; all weights below are nonincreasing in O, so these only help. If the order of first
infections is violated, set V = 0. Split a = a1 + a2 with a2 > 0 small, beta = kappa/(kappa+a1) < 1.

*(E1).* The *front* is the last visited vertex y_i; the others are *crossed*. Let Y = Psi beta^{#occupied crossed} and V = rho^{d-i}(1+Y). For the killed process the drift of V, divided by rho^{d-i}, is at most the sum of
- each occupied crossed vertex: [kappa(1/beta - 1) - a1] Y = 0;
- if the front is occupied (otherwise it cannot be crossed): lambda[1/rho - 1] + lambda[beta/rho - 1]Y - a1 Y;
- -a2 |O| (1+Y).
(E1) says lambda kappa/((lambda+a)(kappa+a)) < 1/(Delta-1). So for small a2 we can choose rho < 1/(Delta-1) with lambda beta/rho < lambda + a1. Let K0 = lambda/(rho a2).
If |O| >= K0, the drift is <= 0 by the last item. If |O| < K0, then Y >= Psi beta^{K0}, and it is <= 0 when Psi = (lambda/rho) beta^{-K0}/(lambda + a1 - lambda beta/rho). So V is a supermartingale, V >= 1 when y_d is reached,
and R(pi) <= V(0) = (1+Psi) rho^d.

*(E2).* Group the path into pairs {y_{2j}, y_{2j+1}}, j < b = floor((d+1)/2). A pair is visited when y_{2j} is. Give a visited pair with 0, 1, 2 occupied vertices weight 1, p1, p2 with
p2 = beta p1, p1 = kappa/(kappa + a1 + lambda(1-beta)). Then, with an arrow of rate lambda inside the pair in state 1,

    state 1: kappa(1-p1) + lambda(p2-p1) - a1 p1 = 0,     state 2: 2 kappa(p1-p2) - 2 a1 p2 = 0.

Let Y = Psi * (product of the weights) and V = r^{#unvisited pairs}(1+Y). Entering a new pair has rate at most lambda and changes V/r^# by 1/r - 1 + (p1/r - 1)Y. At a1 = a, p1 = kappa/(kappa+a+lambda a/(kappa+a)), so by (E2)
we can choose a2 > 0 and p1 < r < (Delta-1)^{-2}. As before, |O| >= lambda/(r a2) makes the drift <= 0, and for smaller |O| we have Y >= Psi p2^{lambda/(r a2)}, so Psi = (1/r)/(1-p1/r) * p2^{-lambda/(r a2)} works.
Hence R(pi) <= (1+Psi) r^{b-1} <= (1+Psi) r^{(d-2)/2}, and sum_d (Delta-1)^d r^{d/2} < infinity. QED

## 7. Lower bounds
**Lemma 8 (from local bias to TV).** There are c*, C* > 0 (depending on a,kappa,lambda,Delta) such that: if for every vertex o there is a function f_o of the states in B(o,R), |f_o| <= 1, with |E f_o(X_T) - mu(f_o)| >= eps, and
R + T + log(1/eps) <= c* log n, then D(T) >= 1 - C*(n^{-1/4} + eps).

*Proof.* Let T' >= T and q >= e^2 lambda Delta T'. Compute f_o from the marks in B(o,R+q) only, over time T (from x_0) or over time T' (for mu, started in the stationary law at -T', undetermined vertices set to 0). Except with probability
b = (Delta+1)^R (e^{-aT'} + 2e^{-q}) the result is right. Choose T', q = O(R + T + log(1/eps)) with b <= eps^3. Take a maximal set I with pairwise distances > 2(R+q). Then |I| >= n(Delta+1)^{-2(R+q)} >= n^{1/2}, if c* is small, and the local
versions are independent. Let S = sum_{o in I} +-f_o with the signs of the biases. The means differ by at least eps|I|, and both variances are at most |I| + 8b|I|^2. By Chebyshev, D(T) >= 1 - 8/(eps^2|I|) - 64 b/eps^2 >= 1 - 8 n^{-1/4} - 64 eps, as
eps^{-2} <= n^{1/4}. (A smaller eps may always be used, for example n^{-c*/3}.) QED

**(ii).** From x_0 = 0: mu(X(o)=1) - P(X_T(o)=1) = P(the dual is alive and clean at T, and meets an external mark later) >= e^{-cT} a/c (no event on the line of o for time T, then an external mark). From x_0 = 1: P(X_T(o)=1) - mu(X(o)=1) =
P(alive and clean at T, later extinct and clean) >= e^{-cT} kappa/c. Use Lemma 8 with R = 0, T = c' log n.

**(i).** Let chi_A = 1{X meets A nowhere}. Then L chi_A = sum_{v in A}[kappa(chi_{A-v} - chi_A) - a chi_A + lambda sum_{w~v}(chi_{A+w} - chi_A)] has absolute coefficient sum <= 2c|A|, and sizes and radii grow by at most 1. So L^k chi_o is a combination of
chi_A, A in B(o,k), with coefficient sum <= (2c)^k k!. Let u(t) = E chi_o(X_t) - mu(chi_o). Its Taylor series at every t >= 0 has radius >= 1/(2c), and |u| <= 2 on the disc of radius 2 rho about t, rho = 1/(8c).
Suppose |E chi_A(X_T) - mu(chi_A)| <= eps for all A in B(o,R), with 4^{-R} <= eps. Then |u| <= 3 eps on the disc of radius rho about T. If |u| <= eta on the disc of radius rho about t, the three-circle theorem with radii rho/2, rho, 2 rho about t - rho/2
gives |u| <= (2 eta)^{1/2} on the disc of radius rho about t - rho/2. After N = ceil(16 c T) steps we reach 0 (the last shift is taken shorter, so that the centre stays >= 0; the inclusion of discs is unaffected): |u(0)|/2 <= (3eps/2)^{2^{-N}}. But |u(0)| >= m0 := min(a,kappa)/c, as x_0(o) is 0 or 1. So 3eps/2 >= (m0/2)^{2^N}.
Hence for every o some chi_A, A in B(o,R), has bias at least eps_T with R + log(1/eps_T) <= C e^{CT}. Lemma 8 applies for T = c' log log n. QED

**(iii).** Let rho = a + kappa, m = a/rho, m* = min(m,1-m), sigma_v = X(v) - m, phi_A = prod_{v in A} sigma_v. Using X(w)sigma_w = (1-m)X(w),

    L phi_A = -rho|A| phi_A + sum_{v in A} lambda sum_{w~v} X(w)(1-m-sigma_v) phi_{A-v}:

the second part, call it B, has coefficient sum <= 2.25 lambda Delta |A|, and leads to sets of size between |A|-2 and |A|+1, within distance 1 of A.
Row norm for centre v: ||c||_v = sum_A |c_A| 2^{max d(v,A)}; for families of rows ||.|| is the supremum over v. It is submultiplicative for matrices on V. Put b' = 4.5 lambda Delta. By assumption b' <= 0.09 m* rho, so b' <= rho/20.

*Invariant one-particle space.* Write L_{1,2}, L_{2,2}, L_{2,1} for the blocks between singletons and sets of size >= 2. We look for a family C of rows on sets of size >= 2 with

    C L_{2,2} + L_{1,2} = G C,   G = L_{1,1} + C L_{2,1},   that is   C = Phi(C) := int_0^infty e^{-tG} L_{1,2} e^{tL_{2,2}} dt.

For ||C|| <= 1: G = -rho + N with ||N|| <= 4b' (only sizes 2 and 3 reach singletons), ||e^{-tG}|| <= e^{(rho+4b')t}, ||e^{tL_{2,2}}|| <= e^{-2(rho-b')t}. So ||Phi(C)|| <= b'/(rho-6b') <= 1/14, and Phi has Lipschitz constant at most
3b'^2/(rho-6b')^2 < 1. Take the fixed point. Then psi^_v = sigma_v + sum_{|A|>=2} C_{v,A} phi_A satisfies L psi^ = G psi^ + k with constants |k| <= (8/7) b', and psi = psi^ + G^{-1}k satisfies **L psi = G psi**, hence P_T psi = e^{TG} psi and mu(psi) = 0
(G is invertible). Moreover for every state |psi_v| >= m* - ||C|| - |G^{-1}k| >= m* - 3b'/rho >= m*/2, and |psi_v| <= 2.

*Inversion.* psi(x_0) = e^{-TG}(P_T psi)(x_0), and sum_v |(e^{-TG})_{ov}| 2^{d(o,v)} <= e^{2 rho T}. The vertices v with d(o,v) > R contribute at most 2 * 2^{-R} e^{2 rho T} <= m*/4 for some R = O(1+T). So some v with d(o,v) <= R has
|E psi_v(X_T)| >= (m*/4) e^{-2 rho T}. Dropping the sets A outside B(v,R') costs at most 2^{-R'}, which is negligible for R' = O(1+T). Apply Lemma 8 (after division by 3) with T = c' log n. QED

**Corollary 5.** Theorem 2 bounds the window, and Theorem 4(i) gives t_mix(1-eps) -> infinity uniformly over starts. So t_mix(eps)/t_mix(1-eps) -> 1. QED

## 8. From variance to distance
**Lemma 9 (variance contraction gives contraction of the distance, any finite Markov kernel).** Let nu, mu be laws, P a kernel, nu' = nu P, mu' = mu P, and suppose
Var_nu(Pg) <= eta Var_{nu'}(g) and Var_mu(Pg) <= eta Var_{mu'}(g) for all g. Put
tau(nu,mu) = (1/2) sum_x (nu-mu)^2/(nu+mu), tau = tau(nu,mu), tau' = tau(nu',mu'). If tau < 1, then

    tau'/(1-tau') <= eta * tau/(1-tau).

*Proof.*

Let p = (nu+mu)/2 and U = mu/(nu+mu) (points with p = 0 are dropped). Then p(U) = 1/2 and U - 1/2 = (mu-nu)/(4p), so
(i) Var_p(U) = tau/4;
(ii) mu(U) - nu(U) = tau, since sum (mu-nu)(mu+nu)/(mu+nu) = 0;
(iii) Var_p(h) = (1/2)(Var_nu h + Var_mu h) + (1/4)(mu h - nu h)^2 for every h.
From these, Var_nu U + Var_mu U = tau/2 - tau^2/2 = tau(1-tau)/2.
Also mu(h) - nu(h) = 4 Cov_p(U,h), so by Cauchy-Schwarz, with V = Var_nu h + Var_mu h,

    (mu h - nu h)^2 <= 4 tau Var_p(h) = tau ( 2V + (mu h - nu h)^2 ).                       (8.1)

Let U' be the function U for (nu',mu') and h = P U'. By (ii), mu h - nu h = mu'U' - nu'U' = tau'. By hypothesis,
V <= eta tau'(1-tau')/2. So (8.1) gives tau'^2 (1-tau) <= tau eta tau'(1-tau'). If tau' = 0 the claim is trivial.
Otherwise divide by tau'; then tau' = 1 is impossible since tau < 1, and the claim follows. QED

Comparison with TV: with D = TV(nu,mu), |nu-mu| <= nu+mu gives tau <= D, and Cauchy-Schwarz gives
(2D)^2 <= 2 * 2 tau. So **D^2 <= tau <= D**.

