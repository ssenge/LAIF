# Limits of graphs whose ratio stays above 1

G is a finite connected vertex-transitive graph with n vertices, degree D and unit conductances. R(x,y) is the effective resistance, R = Rmax its maximum, Rbar = (1/n) sum_x R(o,x). E(f) = sum over edges of (Df_e)^2, L is the Laplacian.
C_j are the edge orbits of Aut(G), m_j = |C_j| and m_min = min m_j. Each vertex meets d_j = 2m_j/n edges of C_j.
For the simple random walk E_v T_w + E_w T_v = 2|E| R(v,w) = nD R(v,w). So tau* = nD Rmax, and the mean tau_0 of E_v T_w over independent uniform v, w is nD Rbar/2.

## 1. Two lemmas and the statement

In this section <f,g> = sum f(x)g(x).

Fix o, v with R(o,v) = Rmax =: R. Let p be the potential with p(o) = 1, p(v) = 0, harmonic elsewhere. The current is 1/R, and
p(x) = (R + R(x,v) - R(x,o))/(2R). By transitivity sum_x R(x,v) = sum_x R(x,o), so the mean of p over V is 1/2.
Put F(t) = #{x : p(x) <= t}/n for 0 <= t < 1. Then int_0^1 F = 1 - mean(p) = 1/2. Write Var F = int_0^1 (F-1/2)^2 dt.
*Level flow:* for every t in [0,1), the sum of |p(x)-p(y)| over edges with one end in {p > t} and the other in {p <= t} is 1/R.
Consequently, for g with derivative g' on [0,1], E(g(p)) <= sum_e |Dp_e| int_e g'^2 = (1/R) int_0^1 g'^2.   (0)

**Lemma 1.** Rbar >= R (1/2 + 2 Var F).
Proof. Let r(x) = (R(o,x)+R(x,v)-R)/2, with mean rb = Rbar - R/2. Then r(o) = r(v) = 0. With G_z = L^+ 1_z we have
R(z,x) = const - 2 G_z(x), so L r = -(1_o + 1_v) + 2/n. Hence E(r) = <r,Lr> = 2 rb, and <f,Lr> = 2 fb for every f with f(o) = f(v) = 0 and mean fb.
Cauchy-Schwarz gives 4 fb^2 <= E(f) * 2 rb. Take f = g(p), g(s) = int_0^s (1/2 - F). Then g(0) = g(1) = 0. By (0) E(f) <= Var F / R. If Var F = 0, then rb >= 0 gives the claim, as rb is half of an energy. Otherwise fb = int g'(t) P(p > t) dt = int (1/2-F)(1-F) dt = Var F. So rb >= 2 R Var F. QED

**Lemma 2.** R(x,y) >= 2/(D+1) for x != y. Proof. f = 1 at x, 0 at y, 1/2 elsewhere has E(f) <= 1 + 2(D-1)/4 = (D+1)/2, and R >= 1/E(f). QED

**Proposition 3.** Let G run through finite connected vertex-transitive graphs with R m_min -> infinity. Every subsequence has a further subsequence for which one of the following holds.
Lam_i = n R lambda_i, where 0 < lambda_1 <= lambda_2 <= ... are the nonzero eigenvalues of L, and F is the distribution function of Lemma 1.
- **Case A.** Lam_1 -> infinity and Var F -> 1/4.
- **Case B.** There is c > 0 with Lam_{2l-1} -> c l^2 and Lam_{2l} -> c l^2 for every l >= 1, and Var F -> 1/4 - w/6 with 0 <= w <= pi^2/c.
If G is edge-transitive and n -> infinity, then m_min = nD/2, and R m_min >= nD/(D+1) -> infinity by Lemma 2.

*Idea.* Rescale eigenvalues by nR. Their reciprocals have a bounded sum, so low eigenspaces have bounded dimension. The orbit of a vertex under the low eigenfunctions converges to an
orbit X of a compact group. Every edge is short in this embedding, so X is connected. The bounded sum rules out dim X >= 2. So X is a circle or there are no low eigenfunctions at all.
On a circle the limit of p is linear on both arcs.

## 2. Setup

From here on <f,g> = (1/n) sum_x f(x)g(x). Let phi_i (1 <= i < n) be real orthonormal eigenfunctions, L phi_i = lambda_i phi_i, and Lam_i = n R lambda_i, increasing in i.
Then E(f) = n<f,Lf>, so E(phi_i) = Lam_i/R, and for every f: R E(f) = sum_i Lam_i <f,phi_i>^2.
The kernel of L^+ is k(x,y) = (1/n) sum_i phi_i(x)phi_i(y)/lambda_i = R sum_i phi_i(x)phi_i(y)/Lam_i, and R(x,y) = k(x,x)+k(y,y)-2k(x,y). The diagonal of k is constant, equal to Rbar/2. So

    sum_i 1/Lam_i = Rbar/(2R) <= 1/2,   hence  #{i : Lam_i <= T} <= T/2 for all T > 0.        (1)

Take a sequence of graphs with R m_min -> infinity. (Here n -> infinity: for bounded n there are finitely many graphs.)
It suffices to treat subsequences, which we pass to freely. So assume Lam_i -> Lam_i^* in [0,infinity] for every fixed i. By (1), Lam_i^* -> infinity as i -> infinity.

**Case A: Lam_1^* = infinity.** **Case B: Lam_1^* < infinity.** Sections 3 to 5 treat Case B. There fix M > Lam_1^* with M not among the Lam_i^*, and let
d = #{i : Lam_i^* < M}, so 1 <= d < infinity. For all large graphs, Lam_i < M holds exactly for i <= d. So W = span(phi_1..phi_d) is a sum of full eigenspaces and is invariant under Aut(G).
Put Phi = (phi_1,...,phi_d): V -> R^d.

## 3. The limit space

**Equivariance.** f -> f o h is an isometry of W for h in Aut(G), so Phi(hx) = rho(h)Phi(x) with rho(h) in O(d). As Phi(V) spans R^d (the phi_i are independent), rho is a homomorphism.
By transitivity |Phi|^2 is constant, and its mean is d, so |Phi|^2 = d.

**All edges are short.** |D Phi_{he}| = |rho(h) D Phi_e| = |D Phi_e|, so |D Phi| is constant on each C_j, and m_j |D Phi_e|^2 <= E(Phi) := sum_{i<=d} E(phi_i) <= dM/R for e in C_j. Hence

    max_e |D Phi_e|^2 <= dM/(R m_min) -> 0.        (2)

**Limit.** Fix o. Pass to a subsequence with Phi(o) -> xi and rho(Aut(G)) -> Gamma in the Hausdorff metric on compact subsets of O(d). Gamma is a closed subgroup, and
Phi(V) = rho(Aut(G))Phi(o) -> X := Gamma xi in the Hausdorff metric. Let mu_n be the law of Phi(x) for uniform x, and pass to a weak limit mu. Since rho(h)_* mu_n = mu_n, mu is Gamma-invariant,
so it is the unique invariant probability measure of the homogeneous space X. Since |Phi|^2 = d is bounded, moments converge:

    int y_i dmu = 0,   int y_i y_j dmu = delta_ij.        (3)

G is connected, so by (2) Phi(V) is eta-chain connected with eta -> 0. A Hausdorff limit of such compact sets is connected. So X is connected.
As an orbit of a compact Lie group, X is a compact embedded submanifold of R^d, of some dimension r, and mu(B(y,eps)) lies between two positive constants times eps^r for y in X, 0 < eps <= 1. By (3) X is not a point, so r >= 1.

**Lemma A.** r = 1, so X is a circle.
*Proof.* Suppose r >= 2. Constants c, C > 0 below may depend on M, d and X, but not on eps or the graph. Let 0 < eps <= 1 and let y_1..y_N be a maximal 4eps-separated subset of X. The balls B(y_i,4eps) cover X, so N >= c eps^{-r}.
Let g_i(z) = max(0, 1-|z-y_i|/eps), u_i = g_i o Phi, S_i = {x : |Phi(x)-y_i| <= eps}. The S_i are disjoint. For all large graphs (depending on eps)
||u_i||^2 >= (1/2) int g_i^2 dmu >= (1/8) mu(B(y_i,eps/2)) >= c eps^r and |S_i|/n <= C eps^r.
At most d_j|S_i| = 2m_j|S_i|/n edges of C_j touch S_i, and |D Phi| is constant on C_j. So

    E(u_i) <= eps^{-2} sum_j (2m_j|S_i|/n) |D Phi|_{C_j}^2 = 2 eps^{-2} (|S_i|/n) E(Phi) <= C eps^{r-2}/R.

For u = sum c_i u_i, an edge meets at most two of the supports, so |Du_e|^2 <= 2 sum c_i^2 |D(u_i)_e|^2, and R E(u) <= C eps^{-2} ||u||^2. By the minimax principle nRL has at least N eigenvalues <= C eps^{-2},
counted with the eigenvalue 0. So there are T_0 >= 1 and c_0 in (0,1/2] with #{i : Lam_i <= T} >= c_0 T^{r/2} >= c_0 T for each T >= T_0 and all graphs large enough in terms of T.
Put T_s = c_0^{-s} T_0. By (1), at least c_0 T_s - T_{s-1}/2 = c_0 T_s/2 of the Lam_i lie in (T_{s-1},T_s], and they contribute at least c_0/2 to sum 1/Lam_i.
Take s = 1,...,J with J c_0/2 > 1/2, and then a large graph. This contradicts (1). So r = 1, and a compact connected 1-manifold is a circle. QED

**Coordinates.** Gamma is a subgroup of O(d), so it preserves arc length on X. Its identity component Gamma^0 is transitive on the connected space X (its orbits are open) and acts by orientation-preserving isometries of a circle, that is by rotations.
This action is not trivial, so some J in the Lie algebra of Gamma generates, after scaling, the rotation by angle s at time s. So X = {y(theta) = exp(theta J) y(0) : theta in R/2piZ}, with y(0) = xi, and mu is dtheta/2pi.
By (3), z -> z.y(theta) is an isometry of R^d onto a rotation-invariant space W* of mean-zero functions in L^2(dtheta/2pi). A finite-dimensional rotation-invariant space of real functions is a sum of isotypic parts, so

    W* = sum over k in K of span(cos k theta, sin k theta),  K a finite nonempty set of positive integers, |K| = d/2.        (4)

Let D* = diag(Lam_1^*,...,Lam_d^*). On R^d, diag(Lam_1,...,Lam_d) commutes with rho(Aut(G)), so D* commutes with Gamma. Transported to W*, D* is symmetric and commutes with rotations. So on the part k it is a scalar, called Lam(k).

**Angles of vertices.** For x in V let theta_x be the parameter of a point of X nearest to Phi(x). Then |Phi(x)-y(theta_x)| -> 0 uniformly in x. By (2) and uniform continuity of y^{-1} on X, theta_x-theta_y -> 0 mod 2pi uniformly over edges xy.

## 4. The limiting spectrum

**Lemma B.** There is c > 0 with K = {l >= 1 : c l^2 < M} and Lam(l) = c l^2 for l in K. In particular c = Lam_1^*, which does not depend on M.
*Proof.* For k in K choose orthonormal z, z' in R^d with z.y(theta) = sqrt2 cos k theta, z'.y(theta) = sqrt2 sin k theta, and put zeta = (z.Phi + i z'.Phi)/sqrt2. Then zeta(x) - e^{ik theta_x} -> 0 uniformly,
||zeta|| = 1, and R E(zeta) = (1/2) sum_{i<=d} Lam_i (z_i^2+z_i'^2) -> Lam(k). (For complex f, E(f) = E(Re f)+E(Im f), and the identity R E(f) = sum Lam_i |<f,phi_i>|^2 holds too.)
For large graphs |zeta| >= 1-o(1) and zeta/|zeta| = e^{i eta_x}. Radial projection onto the unit circle from outside the disc of radius 1-o(1) is (1+o(1))-Lipschitz, so the E of e^{i eta} is at most (1+o(1))E(zeta).
Since eta_x - k theta_x -> 0 mod 2pi uniformly, there is a unique angle t_x close to theta_x with k t_x = eta_x mod 2pi, and t_x - theta_x -> 0 uniformly.
On an edge, let delta_e be the small representative of the difference of t. Then k delta_e is small and equals the difference of eta mod 2pi. So sum_e delta_e^2 = (1+o(1)) E(e^{i eta})/k^2, and for every fixed l >= 1 the function v_l = e^{ilt} has

    R E(v_l) <= (1+o(1)) l^2 R sum_e delta_e^2 <= (1+o(1)) l^2 Lam(k)/k^2,   v_l(x) - e^{il theta_x} -> 0 uniformly.        (5)

Take k in K minimizing Lam(k)/k^2 and let c be the minimum; c > 0 as Lam_i >= 2 by (1). Fix l >= 1. The vector (<v_l,phi_i>)_{i<=d} tends to (int e^{il theta} y_i dmu)_i, the coordinates of the projection of e^{il theta} to W*.
If l is in K, this projection has norm 1 and lies in part l, so R E(v_l) >= sum_{i<=d} Lam_i |<v_l,phi_i>|^2 -> Lam(l). With (5), Lam(l) <= c l^2, and by minimality Lam(l) = c l^2. Also Lam(l) < M, since all Lam_i^* with i <= d are.
If l is not in K, the projection is 0, so v_l has norm 1, its mean tends to int e^{il theta} dmu = 0, and it is asymptotically orthogonal to W, and R E(v_l) >= Lam_{d+1}(1-o(1)) >= M(1-o(1)). With (5), c l^2 >= M. So K = {l : c l^2 < M}.
K is nonempty, so 1 is in K and c = Lam(1) = min Lam_i^* = Lam_1^*. QED

Letting M grow: in Case B the sequence (Lam_i^*) is c, c, 4c, 4c, 9c, 9c, ...

## 5. The limit law of the potential

From p(x) = (R + R(x,v) - R(x,o))/(2R) = 1/2 + (k(o,x)-k(v,x))/R we get

    p(x) = 1/2 + sum_i (phi_i(o)-phi_i(v)) phi_i(x)/Lam_i.        (6)

Let p_M be the part of the sum with i <= d and q_M the rest. Since Lam_i > M for i > d,

    ||q_M||^2 = sum_{i>d} (phi_i(o)-phi_i(v))^2/Lam_i^2 <= (1/M) sum_i (phi_i(o)-phi_i(v))^2/Lam_i = R(o,v)/(M R) = 1/M.        (7)

Pass to a subsequence with Phi(v) -> y(alpha), alpha = alpha_M in [0,2pi). Then p_M(x) = (Phi(o)-Phi(v)) . diag(1/Lam_i) Phi(x), so its law tends to the law, for uniform theta, of (y(0)-y(alpha)) . (D*)^{-1} y(theta).
In an orthonormal basis of R^d adapted to (4), part l of y(theta') . y(theta) is 2cos l(theta-theta'). So by Lemma B this limit is

    P_{M,alpha}(theta) = (2/c) sum_{l >= 1, c l^2 < M} [cos l theta - cos l(theta-alpha)]/l^2.

Let pi be a weak limit of the law of p (a further subsequence). By (7), pi is within distance M^{-1/2} (in the L^2 transport metric) of the law of 1/2 + P_{M,alpha_M}. This holds for every admissible M (diagonal subsequence).
Let M -> infinity along values with alpha_M -> alpha. Then P_{M,alpha_M} -> P_alpha := (2/c) sum_{l>=1} [cos l theta - cos l(theta-alpha)]/l^2 uniformly, so pi is the law of 1/2 + P_alpha.
Here alpha may be taken in [0,2pi], where the two ends give P = 0.

Since sum_{l>=1} cos(l theta)/l^2 = (pi-theta)^2/4 - pi^2/12 on [0,2pi], P_alpha has slope -(2pi-alpha)/c on [0,alpha] and slope alpha/c on [alpha,2pi]. So P_alpha is linear on both arcs between its values at 0 and alpha,
and these are opposite, as P_alpha(alpha-theta) = -P_alpha(theta). Hence pi is uniform on an interval with centre 1/2 and length

    w = alpha(2pi-alpha)/c <= pi^2/c   (a point mass if w = 0).

As 0 <= p <= 1, w <= 1. The distribution function F* of pi is 0 before this interval and 1 after it, so

    int_0^1 (F*-1/2)^2 dt = (1-w)/4 + w/12 = 1/4 - w/6.        (8)

## 6. End of the proof

In Case B, F -> F* at all continuity points, so Var F -> 1/4 - w/6 by bounded convergence, and the eigenvalues are given by Lemma B. In Case A, (7) with d = 0 reads ||p-1/2||^2 <= 1/Lam_1 -> 0, so F -> 0 on [0,1/2), F -> 1 on (1/2,1), and Var F -> 1/4. QED

The proof is by compactness and gives no rate.
