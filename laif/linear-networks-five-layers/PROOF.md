# Gradient flow of a five-layer linear network of width three: the starts with a rank-one limit and a strict gap are null

## 1. Results and background

### 1.1 Setting and theorem

Each W_i (1 <= i <= 5) is a real 3 x 3 matrix. The weight space is Euclidean of dimension 45 with the Frobenius inner product <A,B> = tr(A^T B) on each layer and the summed inner product on tuples; |.| is the Euclidean norm, ||.|| the operator norm. Put F = W_5 W_4 W_3 W_2 W_1, E = F - M, L = (1/2)|E|^2, with M real invertible, singular values sigma_1 >= sigma_2 >= sigma_3 > 0. A start is a point W(0) of the equation W' = -grad L(W). Null means Lebesgue null. A strict saddle is a critical point whose Hessian has a negative eigenvalue. The minimum of L is 0 (take W_5 = M and all other layers equal to I), attained exactly where F = M.

**Theorem.** The set of starts whose solution converges to a point q with rank F(q) = 1 such that the retained singular value of F(q) is strictly larger than the two discarded singular values of M (see 1.3) is null.

**Corollary.** If sigma_1 > sigma_2, then for almost every start the solution converges to a global minimizer, that is to a point with F = M.

*Proof of the Corollary from the Theorem and B1, B2, B5 below.* The solution converges to a critical point q (B1). Outside null sets q is not a strict saddle (B2) and rank F(q) is not 2 and not 0 (B1). If rank F(q) = 3, then P = Q_o = I in B5 and F(q) = M. If rank F(q) = 1, then by B5 either q is a strict saddle or the retained value s satisfies s >= t_1, t_2 for the two discarded values; since the retained and discarded values are the three singular values sigma_1, sigma_2, sigma_3 in some order, s = sigma_1 and, as sigma_1 > sigma_2 >= sigma_3, the gap is strict. By the Theorem such starts are null. QED

### 1.2 Background results

The references [1], [2], [3] are the proofs for three layers, four layers and any depth listed at the end. Only the following statements are used from them.

**B1 ([3], Lemma 2.1, Theorem 1).** For n = 3 and N = 5 every solution exists for all t >= 0, is bounded, has finite length and converges to a critical point. The sets of starts whose limit has product of rank 2, or product zero, are null. The set of stationary starts is null ([3] 2.2).

**B2 (argument of [2], Lemma 3.3).** The starts converging to strict saddles are null. Indeed by B1 and B3 the time-one map here is a smooth diffeomorphism onto its image. At a strict saddle its derivative exp(-Hess L) has an eigenvalue greater than one. [2] [T3] puts the starts of all forward integer orbits trapped near each such fixed point on a C^1 manifold of positive codimension. Cover the saddles by countably many smaller balls as in [2] and take all integer time pullbacks by B3.

**B3 ([3], 2.1).** For t >= 0 the flow map G_t is a diffeomorphism onto an open set; preimages of null sets under G_t are null; det DG_t(x) = exp(-int_0^t Delta L(G_s x) ds).

**B4 ([3], Lemma 2.1 and Lemma 5.1).** The matrices D_j = W_{j+1}^T W_{j+1} - W_j W_j^T, 1 <= j <= 4, are constant along the flow. Almost every start has all D_j invertible.

**B5 ([3], 6.1, Propositions 6.1 and 6.2).** Let W* be a critical point, F* = F(W*). Let P and Q_o be the orthogonal projectors onto the column space of W_5 W_4 W_3 W_2 and the row space of W_4 W_3 W_2 W_1. Then F* = PM = M Q_o, and after orthogonal changes of the input, hidden and output bases at the outer vertices, M = diag(Lambda, T) and F* = diag(Lambda, 0) with Lambda = diag(s_1,...,s_r) and T = diag(t_1,...,t_m) positive diagonal, r + m = 3. For 0 < r < 3: if some t_k > s_i, W* is a strict saddle. If t_k < s_i for all i,k, there are analytic coordinates (u, z, X) near W* with X = (X_1,...,X_5), X_i of size m x m, u = (F_11 - Lambda, F_12, F_21), Psi = X_5 ... X_1, w(u) = u_21 (Lambda + u_11)^{-1} u_12, and
 L = |u|^2/2 + |Psi + w(u) - T|^2/2.
In this chart rank W_i = r + rank X_i, u = 0 and Psi = 0 at W*, the Hessian in u is positive definite near W*, and every critical point near W* has u = 0, Psi = 0.

**B6 ([1], 3.1 and Theorem 3.6; [3] 7.1; [1] [T2]).** Let L be real analytic on an open set U and S an analytic embedded submanifold of U consisting of critical points at which Hess L is positive semidefinite of the same rank, with dim ker Hess L(q) > dim S. Let Omega(S) consist of starts in U giving nonconstant forward solutions defined in U for all t >= 0 and converging to a point q in S. For each such solution write s = |W - q| and v = (W - q)/s. Then v converges to a unit vector V and (remaining length)/s -> 1 ([1] [T2]). Outside a null set Z_S of starts, V lies in K_q = ker Hess L(q) and the quadratic form C_V(a) = D^3 L(q)[V,a,a] is positive semidefinite on K_q.

**B7 ([1], Lemma 3.2).** Let phi be a C^3 diffeomorphism, q = phi(c_0) a critical point of L, K~ = Dphi(c_0)^{-1} ker Hess L(q). Then D^3 (L o phi)(c_0)[a,b,e] = D^3 L(q)[Dphi a, Dphi b, Dphi e] for a,b,e in K~.

**B8 ([2], Lemma 5.2).** Let X be a second countable real analytic manifold and f_1,...,f_k real analytic. Then {f_1 = ... = f_k = 0} is a union of countably many embedded analytic submanifolds of X.

**B9 (Lojasiewicz; [3] 2.1 [T1]).** For analytic phi near a critical point p there are a in [1/2,1), c, delta > 0 with |grad phi(x)| >= c |phi(x) - phi(p)|^a for |x - p| < delta.

**T6 (finite length of the radial projection; Kurdyka, Mostowski, Parusinski).** Let phi be real analytic near q and x(t) a nonconstant solution of x' = -grad phi(x) converging to q, s = |x - q|. Then int^infty |((x - q)/s)'| dt < infinity.

T6 is Theorem 8.1 of [4]. It is used in 6.3.

### 1.3 Conventions

Flow: W' = -grad L(W); G_t is the flow map. Null sets: countable unions of null sets are null; C^1 submanifolds of positive codimension are null; zero sets of nonzero polynomials are null; preimages of null sets under G_t are null (B3). "For almost every start" means outside a null set that is a countable union of sets each defined without reference to the constants of the particular trajectory. Constants C,c > 0 may change between estimates. In estimates along one trajectory they may depend on that trajectory, independently of the running time or summation indices. In the residence and volume bounds they are uniform over the indicated sets once the ball, frames, chart and stated parameters are fixed. We choose the exceptional sets before choosing any trajectory-dependent bounds. "For large t" means for t >= t_0 with t_0 depending on the trajectory.

The Theorem concerns a limit q of rank one with strict gap. In B5 we then have r = 1, m = 2, T = diag(t_1,t_2), Lambda = (s_1), t_1, t_2 < s_1; (t_1 = t_2 is allowed). The hidden spaces at the intermediate vertices have dimension 3 and their residual subspaces have dimension 2.

## 2. The exact chart

Fix q as above (non-strict, rank F(q) = 1, strict gap) and the chart (u,z,X) of B5. Here dim u = 1 + 2 + 2 = 5, X_i are 2 x 2, dim z = 45 - 5 - 20 = 20. Note Psi = X_5 X_4 X_3 X_2 X_1 and l(X) := |Psi - T|^2/2.

Put a_1 = X_1 (T - Psi/2)^T and a_i = X_i for i = 2,...,5, all 2 x 2. Put Phi(a) = tr(a_5 a_4 a_3 a_2 a_1).

**Lemma 2.1.** Near q there are analytic coordinates (b, a, z), b in R^5, a = (a_1,...,a_5) in R^20, z in R^20, with a = a(X), such that
 L - L(q) = |b|^2/2 - Phi(a), L(q) = |T|^2/2.
At q, b = 0 and Psi = 0. Write Q = a(q).

*Proof.* From (B5), L - |T|^2/2 = |u|^2/2 - <T,Psi + w> + |Psi + w|^2/2. Expand and regroup:
 -<T,Psi> + |Psi|^2/2 = -<T - Psi/2, Psi>, and -<T,w> + <Psi,w> + |w|^2/2 = -<T - Psi - w/2, w>.
Hence L - L(q) = g(u,X) - <T - Psi/2, Psi> with g(u,X) = |u|^2/2 - <T - Psi - w(u)/2, w(u)>. The function g is analytic, g(0,X) = 0, D_u g(0,X) = 0 (since Dw(0) = 0), and D_u^2 g(0,0) = H_u, where H_u(u) = |u|^2 - 2<T, u_21 Lambda^{-1} u_12>, which is positive definite since t_k < s_1 (its restriction to each pair (x,y) = ((u_21)_k, (u_12)_k) has eigenvalues 1 +- t_k/s_1). Taylor expansion in u with integral remainder gives g = (1/2) u^T P(u,X) u with P symmetric and analytic and P(0,X(q)) = D_u^2 g(0,X(q)) = H_u > 0 since Psi(X(q)) = 0. Put b = P(u,X)^{1/2} u, which is an analytic change of u for fixed (X,z).
Next <T - Psi/2, Psi> = tr(Psi (T - Psi/2)^T) = tr(X_5 X_4 X_3 X_2 X_1 (T - Psi/2)^T) = tr(a_5 a_4 a_3 a_2 a_1) by cyclicity.
It remains to show that (X_1,...,X_5) -> (a_1,X_2,...,X_5) is a local diffeomorphism at q. It is triangular with respect to X_1, with derivative xi -> xi (T - Psi/2)^T - (1/2) X_1 (A_1 xi)^T at q, where A_1 = X_5 ... X_2. The gradient of l in X_1 is A_1^T (Psi - T). At q, Psi = 0 and q is critical, so A_1^T T = 0, hence A_1 = 0 at q (T invertible). So the derivative is xi -> xi T^T, invertible. QED

**Consequences.** (a) The gradient and Hessian of L~ = L o phi^{-1} in the coordinates y = (b,a,z) are
 grad L~ = (b, -grad Phi(a), 0), Hess L~ = I_5 (+) (-B(a)) (+) 0_z, B(a) = D^2 Phi(a),
where B(a) is a symmetric bilinear form on R^20. Since Phi is affine in each arrow, B has zero diagonal blocks for the decomposition of R^20 into the five arrow spaces, in particular tr B = 0.
(b) Put g = |grad L~|. The chart differential is invertible near q, so c g <= |grad L(W)| <= C g.
(c) Critical points near q are the points with b = 0 and grad Phi(a) = 0. At such a point Hess L is positive semidefinite iff B(a) <= 0, iff B(a) = 0 (a symmetric traceless form which is <= 0 vanishes). So the non-strict points near q are exactly {b = 0, grad Phi(a) = 0, B(a) = 0}. At a non-strict point q' the kernel is ker Hess L(q') = Dphi^{-1}{db = 0}, of dimension 40; Hess L has rank 5 there.
(d) Write arrows as maps a_i: V_{i-1} -> V_i between copies V_0,...,V_4 of R^2, with V_5 = V_0 (the outer vertex). Then a_5 a_4 a_3 a_2 a_1 is the cyclic product. The group of vertex changes xi = (xi_0,...,xi_4), xi_i in gl_2, acts infinitesimally by (xi.a)_i = xi_i a_i - a_i xi_{i-1}, xi_5 = xi_0; Phi is invariant: D Phi(a)[xi.a] = 0 for all a. This is an exact symmetry of L~ (b untouched); this is the point of the choice of a_1.
(e) The nonzero values of a at q define the support of q: the set of i with Q_i = a_i(q) != 0. Q_1 = X_1(q) T^T = 0 iff X_1(q) = 0.
(f) Arc tests. Let q be non-strict. From grad Phi(Q) = 0 and B(Q) = 0: for every pair of distinct slots (i,j) the bilinear form B_ij(x_i,x_j) = D^2 Phi(Q)[x_i,x_j] (the cross term of B) vanishes. Writing it out, with all indices mod 5:
 (T1) Q_{j+2} Q_{j+1} Q_j = 0 for all j (from adjacent slots; the remaining three arrows are consecutive);
 (T2) (Q_{j+1} Q_j) tensor Q_{j+3} = 0 for all j, that is Q_{j+1} Q_j = 0 or Q_{j+3} = 0 (from slots at distance two: the remaining arrows are the single arrow Q_{j+3} and the consecutive pair Q_{j+1} Q_j).
The test follows by evaluating on matrix units: tr(P x_{j+1} x_j) = 0 for all x_j, x_{j+1} gives P = 0, and tr(P x_{j+2} R x_j) = 0 for all x gives P tensor R = 0. Every product of four consecutive arrows is a product of three consecutive ones times a fifth, so grad Phi(Q) = 0 follows from (T1).

## 3. The rate

**Lemma 3.1.** Near q, |Phi(a)| <= C g^{5/4} and L - L(q) <= C g^{5/4}.

*Proof.* On V = V_0 (+) ... (+) V_4 = R^10 let A be the operator with blocks a_i: V_{i-1} -> V_i. Then A^5 is block diagonal with blocks the five cyclic products, so tr A^5 = 5 Phi(a). The blocks of A^4 are the five products of four consecutive arrows; each is, up to transposition, the gradient component D_i Phi(a) in the omitted slot i. Hence ||A^4|| <= |grad Phi(a)| <= g. The spectral radius satisfies r(A)^4 = r(A^4) <= g, so every eigenvalue has modulus <= g^{1/4}, and |tr A^5| <= 10 g^{5/4}. Also |b|^2/2 <= g^2/2 since D_b L~ = b. QED

**Proposition 3.2.** Let a nonconstant solution converge to a non-strict point q of the above type. Put e = L(W) - L(q), s = |W - q|, and let ell(t) = int_t^infty |W'| be the remaining length. Then for large t
 e <= C t^{-5/3}, ell <= C e^{1/5} <= C t^{-1/3}, s <= ell, e >= c ell^5 >= c s^5,
and e is a strictly increasing function of ell with de/dell = |grad L|.

*Proof.* e' = -|grad L|^2 <= -c g^2. By Lemma 3.1, g >= c e^{4/5}, so e' <= -c e^{8/5}, which integrates to e^{-3/5} >= c t, that is e <= C t^{-5/3}. Next -(e^{1/5})' = (1/5) e^{-4/5} |grad L|^2 >= c |grad L| since |grad L| >= c g >= c e^{4/5}. Integrating from t to infinity, ell(t) <= C e(t)^{1/5}. Inverting gives e >= c ell^5, and s <= ell is trivial. A nonconstant solution has grad L != 0 at every time, so ell and e decrease strictly and e is a C^1 function of ell with de/dell = |grad L|. QED
## 4. The secant at a non-strict point

### 4.1 Null sets removed

Remove from the starts: the stationary starts and those converging to a limit of rank 2 or 0 (B1); those converging to strict saddles (B2); those with some D_j singular (B4). Let the solution converge to a non-strict point q of rank one with strict gap, in the chart of 2. Near q the non-strict points form Sigma = {b = 0, grad Phi(a) = 0, B(a) = 0} (2(c)). By B8 Sigma is a countable union of embedded analytic submanifolds S of the chart domain. On each S the Hessian of L has rank 5 and kernel of dimension 40 (2(c)). Moreover dim S <= 39: S lies in {b = 0} x A_0 x R^20_z with A_0 = {a : grad Phi(a) = 0} a proper algebraic subset of R^20 (grad Phi(1,...,1) != 0), so dim A_0 <= 19. Thus dim ker Hess L > dim S. Cover the set of non-strict limit points of this type by countably many such charts and patches (Lindelof). For the patch S through q the solution lies in Omega(S) of B6 (it is nonconstant, converges to q, stays in the domain for large t after an integer shift). Remove the null sets Z_S of B6 for all patches and shifts. The null set removed is a countable union, independent of the trajectory.

For a remaining start put s = |W - q|, v = (W - q)/s, V = lim v (B6), K_q = ker Hess L(q), and Vhat = Dphi(q)V = (0, Y, Y_z): the b-component of Vhat vanishes because V lies in K_q = Dphi^{-1}{db = 0}. Put
 a(t) = a(phi(W(t))) = Q + s(Y + o(1)), b(t) = b(phi(W(t))), g(t) = |grad L~|.
Then Y = Da(q) V, and b = O(g) because D_b L~ = b.

### 4.2 The cubic radical

**Lemma 4.1.** D^3 Phi(Q)[Y, x, x'] = 0 for all x, x' in R^20. Equivalently, for all j (indices mod 5):
 (R1) Y_{j+2} Q_{j+1} Q_j + Q_{j+2} Y_{j+1} Q_j + Q_{j+2} Q_{j+1} Y_j = 0,
 (R2) (Y_{j+1} Q_j + Q_{j+1} Y_j) tensor Q_{j+3} + (Q_{j+1} Q_j) tensor Y_{j+3} = 0.

*Proof.* By B6 C_V is positive semidefinite on K_q. Apply B7 to the inverse chart phi^{-1} at phi(q). For x = Dphi(q)X with X in K_q this gives C_V(X) = D^3 L~(phi(q))[Vhat,x,x] = -D^3 Phi(Q)[Y,x_a,x_a]. The a-component x_a ranges over all of R^20. Since Phi is affine in each arrow, D^3 Phi(Q)[Y,x,x] = sum over ordered pairs of distinct slots (i,j) of terms bilinear in (x_i, x_j); the quadratic form has zero diagonal blocks with respect to the decomposition of R^20 into arrow spaces. A positive semidefinite form vanishing on a vector annihilates it, so every x_i alone is a kernel vector, hence the whole form is zero, and then each bilinear piece vanishes. The piece for slots (i,j) is the derivative along Y of the form B_ij(a) of 2(f), which is (R1) for adjacent slots and (R2) for slots at distance two. QED

**Lemma 4.2 (expansions).** (a) b = o(s). The component n of W - q orthogonal to K_q satisfies n = O(s^2); g = O(s^2); |s'| = o(s); for large u <= t, s(u) <= s(t) e^{epsilon (t-u)} for every epsilon > 0 (for u >= u_0(epsilon)); s >= c/t.
(b) Fix a smooth orthonormal frame F_s(W) of the spectral subspace E_s(W) of Hess L(W) for the 40 eigenvalues near 0 (the other five are bounded below by a positive constant), F_s(q) spanning K_q, and put K(W) = F_s^T Hess L(W) F_s (40 x 40), h = ||K(W)||. Then K(q) = 0 and DK(q)V = 0; hence h = o(s).
(c) D^3 L(q)[V, a, b'] = 0 for all a,b' in K_q. Consequently <V, W'> = O(s^3) and g <= C(s^3 + s|v'|).

*Proof.* (a) b(W) = Db(q)(W - q) + O(s^2) = s(Db(q)V + o(1)) = o(s). Write W - q = w + n with w in K_q. n/s -> 0 because V is in K_q. Then grad L = Hess L(q) n + R with |R| <= C s^2, so g <= C|grad L| = o(s), and |s'| <= |W'| = |grad L| = o(s), which gives the two-sided exponential comparison of s. The component n obeys n' = -H_+ n - P_+ R, where H_+ >= 3 kappa on K_q^perp and P_+ is the orthogonal projection onto K_q^perp, so n(t) = e^{-H_+ (t - u_0)} n(u_0) - int e^{-H_+(t-u)} P_+ R(u) du; since s(u)^2 <= s(t)^2 e^{2 epsilon (t-u)} with 2 epsilon < 3 kappa, and the first term is smaller than any s(t)^2 (s(t) >= s(u_0) e^{-epsilon(t - u_0)}), n = O(s^2). Hence grad L = Hess(q) n + R = O(s^2). Finally s' >= -|grad L| >= -C s^2 gives (1/s)' <= C and s >= c/t.
(b) K(q) = 0 since F_s(q) spans K_q. Differentiating K = F_s^T H F_s at q in direction V and using H(q) F_s(q) = 0 gives DK(q)V = F_s^T D^3 L(q)[V] F_s, which is zero by (c). Taylor: K(W) = DK(q)(W - q) + O(s^2) = s DK(q)(v - V) + O(s^2) = o(s).
(c) For X, X' in K_q, by B7 D^3 L(q)[V, X, X'] = -D^3 Phi(Q)[Y, x_a, x_a'] = 0 by Lemma 4.1 (polarization). Then <V, grad L(W)> = <V, H(W - q)> + (1/2) D^3 L(q)[V, W - q, W - q] + O(s^3). The first term is <HV, W - q> = 0. In the second, W - q = w + n with n = O(s^2) and the form vanishes on K_q x K_q, so it is O(s * s^2) = O(s^3). Hence <V, W'> = O(s^3). Now W' = s' v + s v', <v, v'> = 0, so <V, W'> = s'<V, v> + s<V, v'> with <V, v> -> 1 and |<V, v'>| = |<V - v, v'>| = o(|v'|). Also |s'| = |<v, W'>| <= |<V, W'>| + C|V - v| g by 2(b). Hence |s'| <= C(s^3 + s|v'|) by solving the preceding identity for s'. Thus g <= C |W'| <= C (s^3 + s|v'|). QED

### 4.3 Negligible vectors

Write the vertex action as in 2(d). For xi = (xi_0,...,xi_4) and Z in R^20 put (xi.Z)_i = xi_i Z_i - Z_i xi_{i-1}. The orbit tangents at Q are the vectors xi.Q. Call Z in R^20 *negligible* if <grad Phi(a(t)), Z> = o(g(t)) as t -> infinity. Negligible vectors form a linear subspace N.

**Lemma 4.3.** (i) xi.Q is negligible for every xi. (ii) If xi.Q = 0 then xi.Y is negligible. (iii) If Y = Y' + tau with tau an orbit tangent, xi.Q = 0 and xi.Y' = Y', then Y is negligible. (iv) Y is not negligible.

*Proof.* The identity <grad Phi(a), xi.a> = 0 holds for all a. (i) <grad Phi(a), xi.Q> = -<grad Phi(a), xi.(a - Q)> = O(g s) = o(g). (ii) If xi.Q = 0 then xi.a = s xi.(Y + o(1)), so <grad Phi(a), xi.Y> = o(g). (iii) tau = eta.Q; Y' = xi.Y' = xi.Y - xi.tau, and xi.(eta.Q) = [xi,eta].Q + eta.(xi.Q) = [xi,eta].Q, an orbit tangent. By (i), (ii) Y' is negligible, and so is tau and Y. (iv) If Y were negligible then <grad L(W),V> = <grad L~,Vhat> + O(s g) = o(g) = o(|grad L|). Integration on the tail gives <W(t)-q,V> = o(ell) = o(s) by B6, contrary to v -> V. QED

**Lemma 4.4.** If Q_i = 0 then Y_i != 0.

*Proof.* Suppose Q_i = 0 = Y_i. Then a_i = o(s). Phi is linear in a_i, so |Phi| = |<a_i, D_i Phi>| <= |a_i| g = o(s g), and |b|^2 = o(s) O(g). By 2, e = |b|^2/2 - Phi = o(s g). Since s <= ell and g <= C |grad L| = C de/dell, e = o(ell de/dell). So for every M > 0, d log e / d log ell >= M for small ell, which gives e(ell) <= C_M ell^M, contradicting e >= c ell^5 (Proposition 3.2) for M = 6. QED

## 5. Reduction to the supports {2,4} and {2,3,4}

Throughout, q, Q, Y are as in 4 and Q_i = 0 means a_i(q) = 0.

**Lemma 5.1.** Q_{j+1} Q_j = 0 for all j.

*Proof.* Suppose Q_{j+1} Q_j != 0. By (T2) Q_{j+3} = 0. In (R2) the first term has factor Q_{j+3} = 0, so (Q_{j+1} Q_j) tensor Y_{j+3} = 0, hence Y_{j+3} = 0, contradicting Lemma 4.4. QED

**Lemma 5.2.** The set Z = {i : Q_i = 0} contains no pair {j, j+1} with 1 <= j <= 4.

*Proof.* In the chart rank W_i(q) = 1 + rank X_i(q) (B5), and X_i(q) = 0 iff Q_i = 0 (a_1 = X_1 T^T with T invertible). If Q_j = Q_{j+1} = 0 then W_j(q), W_{j+1}(q) have rank one, so D_j(q) = W_{j+1}^T W_{j+1} - W_j W_j^T has rank at most two. But D_j(q) = D_j(W(0)) by constancy (B4) and continuity, and det D_j(W(0)) != 0. QED

By Lemma 5.2 no four arrows vanish (any four of the five indices contain two consecutive ones among 1,...,5) and Z has at most three elements; Z = {1,3,5} is the only three-element possibility (a three-element subset of {1,...,5} without a pair {j,j+1}, 1 <= j <= 4, is {1,3,5}). So the support S = {i : Q_i != 0} is either {2,4}, or has at least three elements. The rotations (indices mod 5, including the outer vertex) preserve Phi, the exact symmetry group of 2(d), (T1), (T2), (R1), (R2) and Lemmas 4.3, 4.4, 5.1. The only ingredient not invariant under rotation is Lemma 5.2. A support {j, j+1, j+2} has Z = {j+3, j+4}; by Lemma 5.2 it is possible only if {j+3, j+4} = {5,1}, that is j = 2. So up to rotation the supports with at least three elements are:
 (A) {1,2,3,4,5}, (B) {1,2,3,4}, (C) {1,2,4}, (D) {2,3,4}, where in (D) the numbering is the original one.

**Normal form.** By Lemma 5.1, Q_{i+1} Q_i = 0 for all i. Put R_i = im Q_i in V_i and K_i = ker Q_{i+1}, so R_i is contained in K_i. Choose complements K_i = R_i (+) F_i and V_i = K_i (+) C_i; Q_{i+1} maps C_i isomorphically onto R_{i+1}. Write Y_i[X -> X'] for the block of Y_i: V_{i-1} -> V_i from a summand X of V_{i-1} to a summand X' of V_i. If Q_i and Q_{i+1} are both nonzero and Q_{i+1} Q_i = 0 then both have rank one (2 x 2 matrices); a nonzero arrow with a nonzero cyclic neighbour has rank one.

**Rule 1 (removable blocks).** Let xi_i be zero on F_i (+) C_i and map R_i into K_i = R_i (+) F_i. Then xi_i Q_i is any chosen map C_{i-1} -> R_i (+) F_i in the slot i and Q_{i+1} xi_i = 0, so the other slots are unchanged: the blocks Y_i[C_{i-1} -> R_i] and Y_i[C_{i-1} -> F_i] can be removed by an orbit tangent without side effects. Similarly, let xi_{i-1} map F_{i-1} into C_{i-1} and vanish on R_{i-1} (+) C_{i-1}: then Q_i xi_{i-1} is any map F_{i-1} -> R_i, and xi_{i-1} Q_{i-1} = 0 (Q_{i-1} has image in R_{i-1}). So Y_i[F_{i-1} -> R_i] can be removed.

**Rule 2 (the pair at a vertex).** For xi_i mapping R_i into C_i and zero elsewhere, the orbit tangent has the components xi_i Q_i (C_{i-1} -> C_i, in slot i) and -Q_{i+1} xi_i (R_i -> R_{i+1}, in slot i+1). Define Sigma_i(Y) by restricting Y_{i+1} Q_i + Q_{i+1} Y_i to C_{i-1} and projecting to R_{i+1} along F_{i+1} (+) C_{i+1}. Rules 1 and 2 leave it unchanged. Using Rule 2 to set Y_i[C_{i-1} -> C_i] to zero leaves the other block uniquely determined by Sigma_i via the isomorphism Q_i on C_{i-1}.

**Rule 3 (relations).** Call the vertex i *constrained* if Q_{i+3} != 0. By (R2) at j = i with Q_{i+1} Q_i = 0, at a constrained vertex Y_{i+1} Q_i + Q_{i+1} Y_i = 0 as a map V_{i-1} -> V_{i+1}. Evaluating on C_{i-1}, F_{i-1}, R_{i-1} (where Q_i vanishes on the last two) gives, at a constrained vertex i: Sigma_i = 0; Y_{i+1}[R_i -> F_{i+1}] = Y_{i+1}[R_i -> C_{i+1}] = 0 (Q_{i+1} is injective on C_i, and Y_{i+1}[R_i -> .] enters only through Y_{i+1} Q_i); Y_i[F_{i-1} -> C_i] = Y_i[R_{i-1} -> C_i] = 0. From (R1) with Q_{j+2} Q_{j+1} = 0 = Q_{j+1} Q_j: (R1) reads Q_{j+2} Y_{j+1} Q_j = 0, which gives Y_{j+1}[R_j -> C_{j+1}] = 0 whenever Q_j != 0 and Q_{j+2} != 0.

In all cases below work modulo orbit tangents, using the representative of Rule 2 with first block zero. In each elimination below retain the explicitly listed surviving pairs. We use indices 0 and 5 for the same vertex. Equal weights on C_{i-1} and R_i refer to the identification by Q_i.

With Rules 1 to 3, in each of the cases we find the blocks that survive after subtracting an orbit tangent, and a grading. A *grading* is a choice of integer lambda on each summand R_i, F_i, C_i (equal on C_{i-1} and R_i whenever Q_i != 0), defining xi_i = multiplication by lambda on V_i; the block X -> X' of a slot then has weight lambda(X') - lambda(X), and xi.Q = 0 because the blocks of Q have weight 0.

**Case (A), all five arrows nonzero.** All arrows have rank one, K_i = R_i, F_i = 0, every vertex is constrained. After Rule 1 the blocks of Y_i are C_{i-1} -> C_i, R_{i-1} -> R_i (the pair Sigma) and R_{i-1} -> C_i; Rule 3 kills Sigma and R_{i-1} -> C_i. So Y is an orbit tangent, and negligible by Lemma 4.3(i), contradicting 4.3(iv).

**Case (B), Q_1,...,Q_4 != 0, Q_5 = 0.** Ranks: Q_1,...,Q_4 rank one, K_i = R_i for i = 1,2,3, F_0 = ker Q_1 (dimension one), F_4 = V_4 / R_4 (dimension one). Vertex 2 is unconstrained (Q_5 = 0); vertices 0, 1, 3, 4 are constrained (Q_3, Q_4, Q_1, Q_2 nonzero). After Rules 1 to 3 the surviving blocks are the pair at vertex 2 (Sigma_2: C_1 -> R_3) and Y_5[F_4 -> F_0]: the blocks Y_5[R_4 -> .] vanish by Rule 3 at vertex 4, the block Y_5[F_4 -> C_0] vanishes by Rule 3 at vertex 0 (it says Y_i[F_{i-1} -> C_i] = 0 for i = 5), and every block of Y_1, Y_2, Y_3, Y_4 is removed by Rule 1 or killed by Rule 3 at the vertices 1, 3, 4 (F_1 = F_2 = F_3 = 0, so no F-blocks remain there; Y_3[R_2 -> C_3] = 0 by (R1)). Grading: lambda(C_1) = lambda(R_2) = 0, lambda(C_2) = lambda(R_3) = 1, lambda(F_4) = 0, lambda(F_0) = 1; remaining summands lambda = 0 subject to the pairing conditions. Both surviving blocks have weight 1. By Lemma 4.3(iii) Y is negligible: contradiction.

**Case (C), Q_1, Q_2, Q_4 != 0, Q_3 = Q_5 = 0.** Q_1, Q_2 have rank one, Q_4 has rank one or two.
 Rank two. Then Q_4 is invertible, Q_4 Y_3 = 0 (Rule 3 at vertex 3) forces Y_3 = 0, and Y_5 Q_4 = 0 (vertex 4) forces Y_5 = 0; Y_4 is removed by the orbit tangent xi_4 Q_4 - Q_4 xi_3 (arbitrary). Vertex 1 is constrained (Q_4 != 0): Sigma_1 = 0 and Y_2[R_1 -> .] = 0 (R_1 = K_1 here), Y_1[F_0 -> C_1] = 0. Remaining blocks: none. Y is an orbit tangent: contradiction.
 Rank one. Here V_0 = F_0 (+) C_0, V_1 = R_1 (+) C_1, V_2 = R_2 (+) F_2 (K_2 = V_2 since Q_3 = 0), V_3 = F_3 (+) C_3 (R_3 = 0, F_3 = ker Q_4), V_4 = R_4 (+) F_4 (K_4 = V_4). Vertices 1, 3, 4 are constrained (Q_4, Q_1, Q_2 nonzero); vertices 2, 5 are not. Surviving blocks after Rules 1, 3: Y_3[R_2 -> F_3] and Y_3[F_2 -> F_3] (Y_3 maps into ker Q_4 = F_3 by Q_4 Y_3 = 0 from vertex 3, and kills nothing else), Y_4[F_3 -> F_4] (Y_4[F_3 -> R_4] is removed by Rule 1 as F -> R, and Y_4[C_3 -> .] is removed), Y_5[F_4 -> F_0] and Y_5[F_4 -> C_0] (Y_5 R_4 = 0 from vertex 4). The blocks of Y_1, Y_2 are eliminated by constrained vertex 1 as in the rank-two case. Grading: lambda(R_2) = lambda(C_1) = lambda(F_2) = 0, lambda(F_3) = 1, lambda(F_4) = 2, lambda(F_0) = lambda(C_0) = lambda(R_1) = 3, lambda(C_3) = lambda(R_4) = 0. The five surviving blocks have weight 1. Y negligible, contradiction.

**Case (D), support {2,3,4}.** Q_2, Q_3, Q_4 have rank one, Q_3 Q_2 = 0 = Q_4 Q_3 (Lemma 5.1). V_0 = F_0 (dimension two, K_0 = V_0 since Q_1 = 0, R_0 = 0), V_1 = F_1 (+) C_1 (F_1 = ker Q_2), V_2 = R_2 (+) C_2, V_3 = R_3 (+) C_3, V_4 = R_4 (+) F_4. The constrained vertices are 1 (Q_4 != 0), 4 (Q_2 != 0) and 0 (Q_3 != 0; its relation is vacuous because Q_5 = Q_1 = 0); the vertices 2 (Q_5 = 0) and 3 (Q_1 = 0) are unconstrained. Surviving blocks after Rules 1 to 3:
 u_1 = Y_1: V_0 -> F_1 (since Q_2 Y_1 = 0),
 u_2 = Y_2[F_1 -> C_2],
 u_4 = Y_4[R_3 -> F_4],
 u_5 = Y_5[F_4 -> V_0] (since Y_5 Q_4 = 0),
 Sigma_2: C_1 -> R_3 and Sigma_3: C_2 -> R_4 (the pairs at the two unconstrained vertices 2, 3).
Here every other block is removed by Rule 1 or killed by Rule 3 and (R1) with j = 2 (which gives Q_4 Y_3 Q_2 = 0, killing Y_3[R_2 -> C_3]). The grading, if one of the four blocks u_1, u_2, u_4, u_5 vanishes: the four blocks form a cycle V_0 -> F_1 -> C_2 (= R_3) -> F_4 -> V_0, each of weight 1; if one is zero take lambda on the other summands along the path starting after the missing block, so that consecutive summands differ by 1 (the summand C_2 = R_3 is the same), and put lambda(C_1) = lambda(R_2) = lambda(C_2) - 1 and lambda(C_3) = lambda(R_4) = lambda(C_2) + 1 so that Sigma_2, Sigma_3 have weight 1. Then Y is negligible, a contradiction. **Hence in case (D) all four blocks u_1, u_2, u_4, u_5 are nonzero.** (They cannot be graded, the weights around the cycle sum to 4, not 0.)

This proves:

**Proposition 5.3.** The support of q is {2,4} or {2,3,4}. In the second case the four blocks u_1, u_2, u_4, u_5 of Y are nonzero. In both cases Q_1 = Q_5 = 0, Q_2 != 0, Q_4 != 0, and either Q_3 = 0 or Q_3 != 0 with Q_3 Q_2 = 0 = Q_4 Q_3.

The quotient dimensions in A, B, C with rank Q_4 = 2, C with rank Q_4 = 1, and D are respectively 0, 2, 0, 5 and 8. In D the six blocks have dimensions 2,1,1,2,1,1.
## 6. A slow volume lemma

From now on g denotes |grad L(W)| = |W'|, comparable to |grad L~| by 2(b); all estimates of 2 to 5 hold for it with changed constants.

### 6.1 Setting

Let p be a non-strict point of the type of 2 (limit of rank one, strict gap) and Omega = B(p, rho) a ball in the chart domain. For W in Omega the Hessian H(W) = Hess L(W) has 40 eigenvalues in (-kappa, kappa) and 5 eigenvalues >= 3 kappa (2(c) and continuity; rho small). Let E_s(W) be the spectral subspace of the 40 small eigenvalues, F_s(W) an analytic orthonormal frame of it, F_f(W) an analytic orthonormal frame of the orthogonal complement, F = [F_s, F_f]. Then
 H = F diag(K, H_f) F^T, K = F_s^T H F_s, H_f >= 2 c_0 I, c_0 = kappa,
and K(p) = 0. Put h(W) = ||K(W)||. Let C_* bound all derivatives of F, H, K up to order 2 on Omega, and rho so small that ||K|| <= delta_0 on Omega with delta_0 <= c_0/100. For a start y put J_y(t) = int_0^t ((tr K)_+ + g)(G_u y) du.

### 6.2 The residence lemma

**Lemma 6.1.** Let alpha > 0. There are eta, D, C > 0 and a null set Z in Omega (a countable union of sets defined only in terms of Omega, alpha, eta, D) such that the following holds for every y in B(p, rho/4) outside Z whose orbit stays in Omega for all t >= 0 and has total length at most rho/4: there is m_0 such that for all integers m >= m_0 and all T > 0 with
 (i) h_0 := h(G_m y) lies in [m^{-3}, 1] and lambda_min K(G_m y) <= -alpha h_0,
 (ii) |G_{m+t} y - G_m y| <= eta sqrt(h_0) and ||K(G_{m+t} y) - K(G_m y)|| <= eta h_0 for 0 <= t <= T,
we have h_0 T <= C (1 + log m + J_y(m)).

*Proof.* Constants C, c below depend on Omega, alpha only, unless stated. Write d = 45, d_s = 40, d_f = 5.

*Step 1: the splitting at p.* Let E_0 = E_s(p), F_0 = E_0^perp, and write vectors as (x_s, x_f). In this splitting the blocks of H(W), W in Omega, satisfy ||H_ss||, ||H_sf|| <= delta_1 and H_ff >= c_0, with delta_1 -> 0 as rho -> 0 (they equal the blocks of H(p) = diag(0, H_f(p)) up to C_* rho). For two orbits y^1(t), y^2(t) in Omega put z = y^1 - y^2 = (z_s, z_f), a = |z_s|, b = |z_f|. Then z' = -Hbar z with Hbar = int_0^1 H(y^2 + tau z) dtau, whose blocks satisfy the same bounds; hence at positive lengths
 |a'| <= delta_1 (a + b), b' <= -c_0 b + delta_1 (a + b).
At b = a/10 we get (b/a)' <= -c_0/10 + 1.21 delta_1 < 0 if delta_1 < c_0/13. So if b(0) <= a(0)/10, then b(t) <= a(t)/10 for all t >= 0 (a stays positive since a' >= -1.1 delta_1 a). The same holds for the variational equation xi' = -H(y(t)) xi: if xi_f(0) = 0, then |xi_f(t)| <= |xi_s(t)|/10 for all t.

*Step 2: slices and the Jacobian.* For y_f fixed let Sigma(y_f) = {(y_s, y_f)} in B(p, rho/4), a d_s-dimensional slice. Restrict each slice to starts of total future length <= rho/4. These orbits stay in B(p,rho/2). Step 1 makes the slow projection of G_t injective there and the full image a graph of Lipschitz constant <= 1/10 over the projected subset. The variational estimates concern derivatives of the ambient flow at those starts. All sets used for slicing are Borel since the length constraint can be tested at integer times and closed interval constraints at a countable dense set including the endpoints. On the restricted slice the projected map has nonsingular differential by Step 1, so a countable cover by local diffeomorphism domains and a disjoint Borel refinement justify change of variables and measurability of the projected sets. Let xi_1,...,xi_{d_s} be an orthonormal basis of E_0 and xi_i(t) = DG_t xi_i the transported vectors, so xi' = -H xi. Put nu(t) = sqrt(det(xi^T xi)). Then
 (log nu)' = -tr(H restricted to span xi(t)).
Write xi = F zeta, zeta = (zeta_s, zeta_f), with the moving frame F(W(t)). Then zeta' = -(diag(K, H_f) + S) zeta, S = F^T F' skew with |S| <= C_* g. Put Bm = zeta_f zeta_s^{-1} (a d_f x d_s matrix; zeta_s is invertible by the slope bound of Step 1 and the closeness of E_s(W) to E_0). Then
 Bm' = -H_f Bm - S_fs - S_ff Bm + Bm (K + S_ss) + Bm S_sf Bm.
Take the inner product with Bm: <Bm, S_ff Bm> = 0 and <Bm, Bm S_ss> = 0 (symmetric against skew), <Bm, H_f Bm> >= 2 c_0 |Bm|^2, <Bm, Bm K> <= delta_0 |Bm|^2. Hence while |Bm| <= 1,
 |Bm|' <= -c_0 |Bm| + C g.
Initially |Bm(0)| <= C_* |y - p| <= C rho, and int g <= rho/4, so |Bm(t)| <= C rho <= 1/4 for all t, and
 int_0^t |Bm|^2 <= (1/4) int |Bm| <= C (1 + int_0^t g).
The span of xi(t) is the graph {F_s x + F_f Bm x}; the compression of H to it has trace tr[(I + Bm^T Bm)^{-1}(K + Bm^T H_f Bm)] = tr K + O(|Bm|^2). Hence
 log nu(t) >= -int_0^t (tr K)_+ - C int_0^t |Bm|^2 >= -J_y(t) - C.
Finally let xi^s = the E_0-components of the xi_i(t); xi^f = F_0-components; |xi^f x| <= |xi^s x|/10 for all x by Step 1, so with Sigma = xi^f (xi^s)^{-1}, ||Sigma|| <= 1/10 and nu = |det xi^s| det(I + Sigma^T Sigma)^{1/2} <= (1.01)^{d_s/2} |det xi^s|. Therefore the Jacobian of the map from the slice to the slow projection of the time-t image satisfies
 |det xi^s(t)| >= c_1 exp(-J_y(t)), c_1 = c > 0. (6.1)

*Step 3: the boxes and the cone.* Let l = 2^{-i}, i >= 0. Let D_l be the set of pairs (W, K(W)) with W in Omega, l <= ||K(W)|| < 2l, lambda_min K(W) <= -alpha ||K(W)||. Use a rectangular grid with sides 2 eta sqrt(l)/sqrt(d) in W and 2 eta l/d_s in the d_s^2 entries of K. The respective diameters are at most 2 eta sqrt(l) and 2 eta l. Boundedness gives at most C_2 l^{-M} occupied boxes for M = d/2 + d_s^2. For each box meeting D_l fix a centre (W_c, K_c) in D_l inside it. Then for (W, K(W)) in D_l in this box, |W - W_c| <= 2 eta sqrt(l), |K(W) - K_c| <= 2 eta l.

Suppose y, m, T satisfy (i), (ii), l <= h_0 < 2l, and (W(m), K(m)) lies in the box beta. Then for 0 <= t <= T, with W(m + t) = G_{m+t} y,
 |W(m+t) - W_c| <= eta sqrt(2l) + 2 eta sqrt(l) <= 4 eta sqrt(l), ||K(W(m+t)) - K_c|| <= 4 eta l.
For two such orbits y^1, y^2 (both satisfying these bounds) and a point W_tau = tau W^1 + (1 - tau) W^2 on the chord, Taylor interpolation gives ||K(W_tau) - K_c|| <= 4 eta l + C_* |W^1 - W^2|^2 <= 5 eta l (eta small). Express H(W_tau) in the frame F_c = F(W_c). Since F(W_tau) = F_c + O(C_* eta sqrt(l)), the blocks are:
 slow-slow: K_c + O(eta l), since the rotation within the slow space costs O(eta sqrt(l)) ||K|| and the two fast components cost O(eta^2 l),
 slow-fast: O(eta sqrt(l)),
 fast-fast: >= 2 c_0 - C eta sqrt(l) >= c_3.
Averaging along the chord keeps these bounds. We apply them to z = W^1 - W^2: z' = -Hbar z.

Subdivide [alpha l/2, alpha l] at its distinct interior eigenvalues of -K_c. There are at most d_s intervals, so some (a_0,b_0) contains no eigenvalue and has width at least alpha l/(2 d_s). Take U_up for eigenvalues >= b_0 (nonempty), Z_mid for the rest (<= a_0). Denote the component lengths by p, zz, f in these spaces and the fast space E_s(W_c)^perp respectively. The slow block of the generator -Hbar is -K_c + O(eta l), giving
 on the boundary {zz^2 + f^2 = p^2}, p > 0: (1/2)(p^2 - zz^2 - f^2)' >= (b_0 - a_0) p^2 + c_3 f^2 - C eta l p^2 - C eta sqrt(l) p f > 0
for eta small (complete the square: C eta sqrt(l) p f <= (c_3/2) f^2 + C^2 eta^2 l p^2/(2 c_3)). So the cone {zz^2 + f^2 <= p^2, p > 0} is forward invariant. Inside the cone, with Qd = p^2 - f^2/2 >= p^2/2,
 (1/2) Qd' >= b_0 p^2 + (c_3/2) f^2 - C eta l p^2 - C eta sqrt(l) p f >= c_4 l p^2 >= c_4 l Qd,
using 2 C eta sqrt(l) p f <= (c_3/2) f^2 + 2 C^2 eta^2 l p^2/c_3 and b_0 >= alpha l/2. So Qd(t) >= e^{2 c_4 l t} Qd(0).

*Step 4: lines.* Fix a unit vector u_up in U_up and let e_0 be the unit vector in E_0 parallel to the E_0-component of u_up (the angle between E_s(W_c) and E_0 is at most C_* rho, so the component is nonzero). Take two distinct orbits from the same restricted slice at time zero with slow projections at integer time m on a common line parallel to e_0. Then z(m) = (lambda e_0,z_f) with lambda != 0 and |z_f| <= |lambda|/10 by Step 2. In the frame of the centre, p >= |lambda|(1 - C rho), zz <= C rho |lambda|, f <= (1/10 + C rho)|lambda|: z(m) lies in the cone and Qd(m) >= |lambda|^2/3. By Step 3, if both orbits satisfy the box bounds up to time m + T, then Qd(m + T) <= |z(m+T)|^2 <= (8 eta sqrt(l))^2, so
 |lambda| <= C eta sqrt(l) e^{-c_4 l T}. (6.2)

*Step 5: summation.* For integers k >= 2, v >= 0, scales l = 2^{-i} with l >= k^{-3}/2, and boxes beta, let T = D (1 + log k + v)/l and A(k,v,l,beta) the set of y in B(p, rho/4), whose orbit stays in Omega (with length <= rho/4), with (W(k), K(k)) in beta, h(k) in [l, 2l), lambda_min K(k) <= -alpha h(k), J_y(k) in [v, v+1), and with the box bounds |W(k+t) - W_c| <= 4 eta sqrt(l), ||K(k+t) - K_c|| <= 4 eta l for 0 <= t <= T. For fixed y_f let A_{y_f} = A intersected with the slice Sigma(y_f). The map y_s -> slow part of G_k(y_s, y_f) is injective on A_{y_f} with Jacobian >= c_1 e^{-(v+1)} (6.1), so
 vol_{d_s}(A_{y_f}) <= c_1^{-1} e^{v+1} vol_{d_s}(P),
where P is the image set in E_0. P is bounded in E_0, and (6.2) bounds the diameter of each section parallel to e_0 by C eta sqrt(l) exp(-c_4 l T) <= C exp(-c_4 D (1 + log k + v)). By Fubini, vol_{d_s}(P) <= C e^{-c_4 D(1 + log k + v)}, and integrating over y_f (a set of volume at most C) gives
 vol(A(k,v,l,beta)) <= C e^{v + 1 - c_4 D (1 + log k + v)}.
The number of triples (l, beta) for fixed k is at most C (log k) k^{3M}. Hence sum over k, v, l, beta of vol(A) is finite for c_4 D > 3M + 2 + 1, say. Fix grids, centres and constants once for this ball and alpha. The limsup Z of the countable family indexed by k,v,i,beta is null by summability. No rationality of the centres or auxiliary constants is required. Let y not in Z, so y lies in finitely many; let m_0 be larger than all their k.

*Conclusion.* Let m >= m_0 and T satisfy (i), (ii), and suppose h_0 T > 4 D (2 + log m + J_y(m)). Choose l with l <= h_0 < 2l (dyadic; l >= m^{-3}/2), v = floor(J_y(m)), and the box beta containing (W(m), K(m)). Then T > 2 D (2 + log m + J_y(m))/l >= D (1 + log m + v)/l, and the box bounds hold by Step 3 on [m, m + T], so y lies in A(m, v, l, beta), contradicting m >= m_0. Hence h_0 T <= 4 D (2 + log m + J_y(m)). QED

### 6.3 Integration

**Lemma 6.2 (slow volume lemma).** Let a nonconstant solution converge to q as in Section 4. At a nonnegative integer time t_0 assume y = W(t_0) lies in B(p,rho/4), has remaining length <= rho/4 and avoids the Z of Lemma 6.1 for some rational 0 < alpha < c in (c). Use the ball's frame and measure elapsed time from y, resetting t_0 to zero after the shift. Suppose that for t >= t_0, with constants c, C, and with h, K as in 4.2(b):
 (a) s <= C t^{-1/3}; g <= C s^2; g <= C (s^3 + s|v'|);
 (b) c s^2 <= h and h = o(s);
 (c) lambda_min K(W(t)) <= -c h(W(t));
 (d) (tr K)_+ <= C (s h + g) + tau(t), where tau >= 0 and int_{t_0}^T tau <= C (1 + log T).
Use D(t) = 1 + log(1+t) + J_y(t) in elapsed time, with J = J_y. Read (a) to (d) as tail bounds, taking the integral of tau from the start of that tail. In the conclusion integrate from elapsed time zero and take T >= 2. Finite initial intervals are harmless since s > 0. In subsequent estimates for large integers m we may equivalently use 1 + log m + J_y(m). Then
 D(T) <= C (1 + log T) and int_{t_0}^infty h^2/(s D) dt < infinity.

The hypotheses (a) to (c) with (d) for tau = 0 are verified in 7 (support {2,4}) and for tau = C s^2 in 8 (support {2,3,4}). The exceptional set is the countable union of the null sets Z of Lemma 6.1 over countably many balls and rational alpha, and their time shifts G_{t_0}^{-1} (null by B3).

*Proof.* Use T6: int^infty |v'| dt < infinity, with v = (W - q)/s; it is applied only in (2) and (3) below. Write ell for the remaining length; ell/s -> 1 (B6) and s >= c/t by (a). By (b) and (a), h >= c s^2 >= c' t^{-2}, so h(m) in [m^{-3}, 1] for large integers m, and (c) gives (i) of Lemma 6.1 with alpha < c.

*(1) Partition.* Fix eta as in Lemma 6.1, taken smaller if necessary. From an integer m_1 define m_1 <= t_1, then m_2 = ceil(t_1), etc.: from the integer m = m_i, let t_i be the first time t >= m such that
 int_m^t |K'| = eta h(m)  [type (ii)]  or  int_m^t g = eta min(s(m), sqrt(h(m)))  [type (i)].
On [m, t_i] we have |W - W(m)| <= int g <= eta sqrt(h(m)) and |K - K(m)| <= int |K'| <= eta h(m): the hypotheses (ii) of Lemma 6.1 hold for every T < t_i - m. Therefore t_i exists (if not, the stay would be arbitrarily long, contradicting h(m)T <= C D(m)), and
 t_i - m <= C D(m)/h(m), D(m) = 1 + log m + J(m).
Also s and h stay within factors (1 +- eta) of s(m), h(m) on [m, t_i]. Let a_i = int_{m_i}^{m_{i+1}} h^2/(s D). Up to t_i, the residence bound and monotonicity of D give a contribution <= C h(m_i)/s(m_i). On the remaining interval of length < 1, |(1/s)'| <= C by (a), so s stays comparable to s(m_i) for large i. Also ||K'|| <= C g <= C s(m_i)^2 <= C' h(m_i), hence h <= C h(m_i). The extra contribution is <= C h(m_i)^2/s(m_i), so
 a_i <= C_0 h(m_i)/s(m_i). (6.3)

*(2) Charges.* For type (i), comparability on [m,t_i] bounds h(m)/s(m) by (C/eta) int (h/s^2) g when the threshold is eta s(m), and by (C/eta) int (sqrt(h)/s) g otherwise. The latter integrand is <= C (h/s^2) g by (b). For type (ii) use (C/eta) int |K'|/s. Use the Frobenius norm for |K'| and allow the dimension constant |K| <= sqrt(40) h in (2). From K(q) = 0, Taylor expansion gives DK(W)v = K(W)/s + O(s). Substitution into K' = DK(W)(s' v + s v') gives |K'| <= C g(h/s+s) + C s |v'|,
 so |K'|/s <= C (|v'| + g + h g/s^2).
Thus in both cases, with C_1 depending only on the previous constants,
 h(m_i)/s(m_i) <= C_1 int_{m_i}^{t_i} (|v'| + g + h g/s^2) dt. (6.4)

*(3) The term h g/s^2.* Put psi = |v'| + g + g/sqrt(s), integrable on [t_0, infinity) by T6, the finiteness of the length, and int g/sqrt(s) <= C int ell^{-1/2} d ell. Pointwise, if h <= s^{3/2} then h g/s^2 <= g/sqrt(s) <= psi. If h > s^{3/2}, then by (a) h g/s^2 <= C h s + C h |v'|/s <= C h s + C |v'|, and h s <= s^{-1/2} h^2 = (s^{1/2} D) (h^2/(s D)) because s^{3/2} < h. Hence
 h g/s^2 <= C psi + C eps(t) h^2/(s D), eps(t) := s^{1/2} D(t). (6.5)
Also, trivially from h = O(s): h g/s^2 <= C g/s.

*(4) Crude bounds.* Using (6.3), (6.4), h g/s^2 <= C g/s and int^T g/s <= C int^T |W'|/ell = C log(ell(t_0)/ell(T)) <= C (1 + log T) (ell >= s >= c/T), we get int_{t_0}^T h^2/(s D) <= C (1 + log T). (The last partial interval costs a constant by Lemma 6.1.)
By (d) and Cauchy-Schwarz,
 J(T) <= C int^T s h + C int^T g + int^T tau + C <= C (1 + log T) + C (int^T s^3 D)^{1/2} (int^T h^2/(s D))^{1/2}
 <= C (1 + log T) + C (D(T) (1 + log T))^{1/2} (1 + log T)^{1/2},
since int^T s^3 <= C int^T t^{-1} dt <= C (1 + log T) by (a). Hence D <= C (1 + log T) + C (1 + log T) D^{1/2} and D(T) <= C (1 + log T)^2. So eps(t) <= C t^{-1/6} (1 + log t)^2 -> 0.

*(5) Absorption.* Choose t_2 such that C_0 C_1 C eps(t) <= 1/2 for t >= t_2. For the intervals I_i = [m_i, m_{i+1}] with m_i >= t_2, (6.3), (6.4), (6.5) give
 a_i <= C_0 C_1 int_{I_i} (C psi + C eps h^2/(s D)) <= C int_{I_i} psi + (1/2) a_i,
so a_i <= C int_{I_i} psi. Summing over i, int_{t_2}^infty h^2/(s D) <= C int psi < infinity.
Then, repeating the Cauchy-Schwarz estimate of (4) with int^T h^2/(s D) bounded: D <= C (1 + log T) + C (D (1 + log T))^{1/2}, hence D(T) <= C (1 + log T). QED
## 7. Estimates for Q_1 = Q_5 = 0, and the support {2,4}

In 7.1 and 7.3 only Q_1 = Q_5 = 0, Q_2 != 0, Q_4 != 0 are used (supports {2,4} and {2,3,4}); from 7.2 on Q_3 = 0.

### 7.1 Estimates

**Proposition 7.1.** Let Q_1 = Q_5 = 0, Q_2 != 0, Q_4 != 0, and write B = B(a(t)). Then
(a) |B| <= C (h + g) and h <= C (|B| + g);
(b) g <= C (h^2 + s^3) and |b| <= C (|B|^2 + s^3).

*Proof.* (a) Differentiating L = L~ o phi twice, Hess L = Db^T Db - Da^T B Da + R_1 with |R_1| <= C g (the second derivatives of phi multiply grad L~, of size g). Here Db = Db(W), Da = Da(W) are the chart differentials, and Db has least singular value sigma > 0 (Db(q) maps K_q^perp onto R^5). Let x be a unit vector of the slow space E_s(W). Then |Hess L x| <= h and x = x_0 + x_1 with x_0 in ker Db, x_1 orthogonal, so sigma^2 |x_1| <= |Db^T Db x_1| <= h + C|B| + C g. Hence |Db F_s| <= C (h + |B| + g). With U = Da F_s,
 |K + U^T B U| <= C (h + |B| + g)^2 + C g.
At q, U(q) = Da(q) F_s(q) maps K_q onto R^20 (K_q = Dphi^{-1}{db = 0} and the a-component is onto), so U has a bounded right inverse U^+ near q. From B = (U^+)^T (U^T B U) U^+ we get |B| <= C (h + g) + C (h + |B| + g)^2, and as all quantities are small, |B| <= C (h + g). Likewise h <= C |B| + C (h + |B| + g)^2 + C g gives h <= C (|B| + g).
(b) Let R = {y in R^20 : D^3 Phi(Q)[y, ., .] = 0} (the radical) and y = a - Q = y_R + y_perp with y_perp orthogonal to R; |y| = O(s). Since D^2 Phi(Q) = 0 (2(c)), B(a) = D^3 Phi(Q)[y, ., .] + O(s^2), and D^3 Phi(Q)[., ., .] is injective on R^perp, so |y_perp| <= C (|B| + s^2). Since grad Phi(Q) = 0 = D^2 Phi(Q),
 grad Phi(a) = (1/2) D^3 Phi(Q)[y, y, .] + (1/6) D^4 Phi(Q)[y, y, y, .] + (1/24) D^5 Phi(Q)[y, y, y, y, .].
By symmetry D^3 Phi(Q)[y, y, .] = D^3 Phi(Q)[y_perp, y_perp, .] (every term with y_R vanishes), which is O(|y_perp|^2) = O(|B|^2 + s^4); the quartic term is O(s^3), the quintic O(s^4); and |B| = O(h + g) = O(s). Hence |grad Phi(a)| <= C (|B|^2 + s^3).
For b: b' = Db W' = -Db (Db^T b - Da^T grad Phi), so b' = -M b + f with M = Db Db^T >= sigma^2 and |f| <= C |grad Phi(a)|. The evolution operator of b' = -M b has norm <= e^{-sigma^2 (t-u)}. Since |B'| <= C g <= C s^2 and s(v) <= ell(v) <= ell(u) <= 2 s(u) for t >= v >= u on a tail by B6, |B(u)| <= |B(t)| + C(t-u)s(u)^2. Apply 4.2(a) to compare s(u) with s(t). With 4 epsilon < sigma^2,
 |b(t)| <= e^{-sigma^2 (t - u_0)} |b(u_0)| + C int_{u_0}^t e^{-sigma^2 (t-u)} (|B(u)|^2 + s(u)^3) du <= C (|B(t)|^2 + s(t)^3),
the first term being smaller than any power of s(t) (s(t) >= s(u_0) e^{-epsilon (t - u_0)}). Thus g <= C (|b| + |grad Phi|) <= C (|B|^2 + s^3) <= C (h^2 + g^2 + s^3). Absorb the quadratic term since g -> 0. QED

### 7.2 The support {2,4}: h >= c s^2

Now Q_3 = 0, so Q_1 = Q_3 = Q_5 = 0 and Y_1, Y_3, Y_5 are nonzero (Lemma 4.4).

**Lemma 7.2.** Let the support be {2,4}. Then h >= c s^2 for large t.

*Proof.* Suppose h(t_k) = o(s(t_k)^2) along a sequence t_k -> infinity. By 7.1, |B| <= C (h + g) and g <= C (h^2 + s^3), hence |B| = o(s^2) at t_k. The entries of B (evaluate on matrix units): omitting the slots (3,5) the remaining form is tr(x_5 a_4 x_3 (a_2 a_1)), so |a_4| |a_2 a_1| <= C |B|; omitting (1,3): |a_5 a_4| |a_2| <= C |B|; omitting (5,2): |a_4 a_3| |a_1| <= C |B|; omitting (4,1): |a_3 a_2| |a_5| <= C |B|. We use a_i = Q_i + s (Y_i + o(1)). Since a_4 -> Q_4 != 0, |a_2 a_1| = o(s^2); since a_2 -> Q_2 != 0, |a_5 a_4| = o(s^2); since a_1 = s (Y_1 + o(1)) with Y_1 != 0, |a_4 a_3| = o(s); since a_5 = s(Y_5 + o(1)), |a_3 a_2| = o(s). With a_3 = s (Y_3 + o(1)) these give, as s -> 0 along the sequence,
 Q_4 Y_3 = 0, Y_3 Q_2 = 0 (from the last two),
and Q_2 Y_1 = 0, Y_5 Q_4 = 0 hold by (R2) (with j = 1, 4 and Q_4, Q_2 != 0, Q_1 = Q_5 = 0). Let pi be the projection of V_2 onto V_2 / im Q_2; then pi a_2 a_1 = pi (a_2 - Q_2) a_1 = s^2 pi (Y_2 + o(1)) (Y_1 + o(1)), and this is o(s^2), so pi Y_2 Y_1 = 0. These are identities between the fixed matrices Y_i and Q_i (limits along the sequence), so they hold for the secant limit.
Decompose V_1 = K_2 (+) C_1 with K_2 = ker Q_2 (the complement C_1 mapped isomorphically onto R_2 = im Q_2), V_2 = R_2 (+) C_2', V_3 = K_4 (+) C_3 with K_4 = ker Q_4, V_4 = R_4 (+) C_4', R_4 = im Q_4. In the slot 2, the orbit tangent xi_2 Q_2 - Q_2 xi_1 = (xi_2 Q_2) - (Q_2 xi_1): with xi_2 arbitrary on R_2, xi_2 Q_2 is any map V_1 -> V_2 vanishing on K_2; with xi_1: V_1 -> C_1 arbitrary, Q_2 xi_1 is any map V_1 -> R_2. The other slots are not affected (Q_1 = Q_3 = 0, so xi_1 Q_1 = 0 and Q_3 xi_2 = 0). Hence after subtracting an orbit tangent Y_2 is replaced by its block D_2 = Y_2[K_2 -> C_2']; in the same way Y_4 is replaced by D_4 = Y_4[K_4 -> C_4'] (slots 3 and 5 are not affected, Q_3 = Q_5 = 0). Further Y_1: V_0 -> K_2 (Q_2 Y_1 = 0), D_2 Y_1 = 0, Y_3: C_2' -> K_4 (Y_3 Q_2 = 0 = Q_4 Y_3), Y_5: C_4' -> V_0 (Y_5 Q_4 = 0). Choose a complement K_2 = im Y_1 (+) K_2' and the grading
 lambda = 0 on V_0, lambda = 1 on im Y_1, lambda = -4 on K_2', lambda = 0 on C_1 and R_2, lambda = -3 on C_2', lambda = -2 on K_4, lambda = 0 on C_3 and R_4, lambda = -1 on C_4'.
Then Q_2 (C_1 -> R_2) and Q_4 (C_3 -> R_4) have weight 0, so xi.Q = 0 for xi_i = multiplication by lambda; and the weights of the blocks are: Y_1 (V_0 -> im Y_1): 1; D_2 (vanishing on im Y_1, so only K_2' -> C_2'): -3 + 4 = 1; Y_3 (C_2' -> K_4): -2 + 3 = 1; D_4 (K_4 -> C_4'): -1 + 2 = 1; Y_5 (C_4' -> V_0): 0 + 1 = 1. So Y' = Y - tau satisfies xi.Y' = Y' with xi.Q = 0, and by Lemma 4.3(iii) Y is negligible, contradicting 4.3(iv). Hence liminf h/s^2 > 0. QED

### 7.3 Orthogonality of the endpoint variations

Let Q_1 = Q_5 = 0. Put U(W) = Da(W) F_s(W): R^40 -> R^20 and Gamma(W) = U U^T (a symmetric 20 x 20 matrix with blocks Gamma_ij = U_i U_j^T for the arrow slots i, j).

**Lemma 7.3.** |Gamma_ij(W)| <= C s for i != j with i or j in {1, 5}.

*Proof.* We work in the orthonormal adapted bases of B5 (hidden spaces chosen with orthonormal bases whose first vector spans the image of the first input coordinate; weights changed by an orthogonal map). In these coordinates each W_i(q) = [[A_i, x_i], [0, delta_i]] with A_i a nonzero scalar and delta_i = X_i(q) of size 2 x 2, and rank-one splitting (1 + 2) on every space. Put e_1 for the retained coordinate and e_2, e_3 for the omitted ones. Here delta_1 = delta_5 = 0 as Q_1 = Q_5 = 0.
(1) (F(q))_{1,(2,3)} = sum_{k=1}^5 A_5 ... A_{k+1} x_k delta_{k-1} ... delta_1 = A_5 ... A_2 x_1 (terms with k >= 2 contain delta_1 = 0). Since F(q) = diag(Lambda, 0), x_1 = 0: W_1(q) kills e_2, e_3. Also the rows 2, 3 of W_5(q) vanish (they are (0, delta_5) = 0). 
(2) Let G_1 be the 6 weight coordinates (W_1)_{ij}, j = 2, 3 (all i); G_2 the 6 coordinates (W_5)_{ij}, i = 2, 3 (all j); G_3 all the others. From (1), the differentials of F = W_5 ... W_1 at q are: dF_{1,(2,3)} = (W_5 ... W_2)_{1,.} (dW_1)_{.,(2,3)}, depending on G_1 only (for the layers i >= 2 the product ends in W_1 e_j = 0); dF_{(2,3),1} = (dW_5)_{(2,3),.} (W_4 ... W_1)_{.,1} depending on G_2 only (the rows 2, 3 of W_5 vanish, so no other layer contributes); dF_{11} depends only on G_3 (column 1 of dW_1, row 1 of dW_5, all other entries of the interior layers).
(3) By B5 (strict gap) u = (F_11 - Lambda, F_12, F_21) is the full u-space and b = P^{1/2} u with u(q) = 0, so ker Db(q) = ker du, that is K_q = {dF_11 = dF_12 = dF_21 = 0}. By (2) the defining conditions live on G_3, G_1, G_2 respectively: K_q = K_1 (+) K_2 (+) K_3 with K_a contained in R^{G_a}, an orthogonal decomposition.
(4) The differentials of the arrows at q. a_1 = X_1 (T - Psi/2)^T and X_1(q) = 0, so da_1 = dX_1 T^T, and X_1 = W_1^{22} - W_1^{21} (W_1^{11})^{-1} W_1^{12}; since W_1^{12}(q) = 0 = W_1^{21}(q), dX_1 = dW_1^{22}: the entries (dW_1)_{ij}, i, j in {2,3}: G_1 only. X_5 = S_5 (I + gamma beta)^{-1} with S_5(q) = 0, so dX_5 = dS_5 = dW_5^{22} - dW_5^{21} A_5^{-1} W_5^{12}: rows 2,3 of dW_5: G_2 only. For i = 2, 3, 4: dX_i = dS_i - S_i(q) d(gamma_{P_{i-1}} beta_i), where S_i is the Schur complement of W_i and gamma_{P_{i-1}} the slope of the first column of the prefix W_{i-1} ... W_1 (it uses only the first column of W_1 and the layers 2..i-1): G_3 only.
(5) Each coordinate function of da_i is therefore a linear functional supported on one group; its Riesz vector in K_q is the orthogonal projection of that functional onto K_q, lying in K_1 for i = 1, in K_2 for i = 5, in K_3 for i = 2,3,4. Hence the Riesz vectors of the coordinate functions of different groups are orthogonal: Gamma_ij(q) = 0 for i = 1 or 5 and j different from i. Finally F_s(W) = F_s(q) + O(s) and Da(W) = Da(q) + O(s), so Gamma(W) = Gamma(q) + O(s). QED

(The strict gap is used in (3): with a tie the kernel is cut out on the slice by an extra condition coupling F_12 and F_21, hence G_1 and G_2.)

### 7.4 Energy and trace for the support {2,4}

**Proposition 7.4.** For the support {2,4}, for large t:
 (i) g <= C s h, g = o(h); (ii) lambda_min K <= -c h; (iii) e <= C s h^2; (iv) (tr K)_+ <= C (s h + g).

*Proof.* By 7.2 and 7.1, h >= c s^2, h = o(s), g <= C (h^2 + s^3) <= C s h, and g = o(h) since h = o(s). (i) holds, and then |B| <= C (h + g) <= C h, h <= C (|B| + g) gives |B| >= c h.
(ii) For a traceless symmetric 20-dimensional matrix the sum of absolute eigenvalues is twice the sum of the positive ones, hence |B| <= 40 lambda_max(B). Take a unit eigenvector x with B(x,x) >= |B|/40 >= c h. Put xi = U^+ x (|xi| <= C). Then K(xi,xi) <= -B(x,x) + C h^2 + C g <= -c h, so lambda_min K <= -c' h.
(iii) The entries of B give |a_2 a_1| |a_4| <= C|B| and |a_5 a_4| |a_2| <= C |B|, hence |a_2 a_1| + |a_5 a_4| <= C h. With |a_3| = O(s): |Phi| = |tr(a_5 a_4 a_3 a_2 a_1)| <= |a_5 a_4| |a_3| |a_2 a_1| <= C s h^2. By 7.1(b), |b| <= C (h^2 + s^3) <= C s h, so |b|^2 <= C s^2 h^2. Thus e = |b|^2/2 - Phi <= C s h^2.
(iv) tr K = -tr(U^T B U) + O((h + |B| + g)^2 + g) and tr(U^T B U) = sum_{i != j} <B_ij, Gamma_ij> (the diagonal slot blocks of B vanish). For pairs with i or j in {1,5}: |B_ij| <= C h and |Gamma_ij| <= C s (Lemma 7.3). For (2,3): the remaining arrows are a_1 and a_5 a_4: |B_23| <= C s h, and |Gamma_23| <= C. For (3,4): the remaining arrows a_5 and a_2 a_1: |B_34| <= C s h. For (2,4): the remaining arrows a_1 a_5 = O(s^2) and a_3 = O(s): |B_24| <= C s^3 <= C s h. So tr K <= C (s h + g). QED

### 7.5 Exclusion of the support {2,4}

Fix balls as in 6.1 small enough for all steps of 6.2 and take a countable subcover by their concentric balls of radius rho/8. In Sections 7.5 and 8.4 discard, in addition to 4.1, the union of the pullbacks of Z over these balls, all positive rational alpha and all nonnegative integer shifts. This union is null by B3. For each remaining trajectory choose a ball with q in its inner eighth, then an integer shift large enough for the inner-quarter and length bounds and all required tail estimates. Choose a positive rational alpha below the trajectory's negative eigenvalue fraction. The slow spectral space and its compressed trace, norm and eigenvalues are intrinsic on the tail, even when the analytical calculations use a new chart adapted to q. We use this choice whenever applying Lemma 6.2.

**Theorem 7.5.** The set of starts converging to a point q of rank one, strict gap and support {2,4} is null.

*Proof.* Take a start outside the null sets of 4.1 and outside G_{t_0}^{-1}(Z) for the null sets Z of Lemma 6.1 (all rational alpha, countably many balls p_j of 6.1 covering the non-strict limit points, all integers t_0; null by B3). Let p, Omega, t_0, alpha be chosen so that the solution stays in Omega after t_0 with remaining length at most rho/4, y = W(t_0) lies in B(p, rho/4) and alpha < c of 7.4(ii). The hypotheses of Lemma 6.2 hold: (a) by 3.2 and 4.2(a),(c); (b) by 7.2 and 4.2(b); (c) by 7.4(ii); (d) by 7.4(iv) with tau = 0. Hence D(T) <= C (1 + log T) and int^infty h^2/(sD) < infinity. Given epsilon > 0 choose t_1 with int_{t_1}^infty h^2/(sD) < epsilon; then int_{t_1}^T h^2/s <= D(T) epsilon <= C epsilon (1 + log T). Hence int^T h^2/s = o(log T), and by 7.4(iii), int^T e/s^2 <= C int^T h^2/s = o(log T).
On the other hand, by Cauchy-Schwarz (int g/s)^2 <= (int g^2/e)(int e/s^2). Here int^T g/s >= int^T |s'|/s >= log(s(t_0)/s(T)) >= (1/3) log T - C (s <= C t^{-1/3}), and int^T g^2/e = log(e(t_0)/e(T)) <= 5 log T + C because e(T) >= c s(T)^5 >= c T^{-5} (3.2, 4.2(a): s >= c/T). Hence int^T e/s^2 >= ((1/3) log T - C)^2 / (5 log T + C) >= c log T. This contradicts o(log T). QED

## 8. The support {2,3,4}

Now Q_1 = Q_5 = 0, Q_2, Q_3, Q_4 of rank one, Q_3 Q_2 = 0 = Q_4 Q_3, and (5, case D) the four blocks u_1, u_2, u_4, u_5 of Y are nonzero.

### 8.1 Bases and the radical

Choose bases of V_1,...,V_4 as follows (not orthonormal in general: only the linear structure of the arrow spaces is used, and the metric enters only through K_q): V_1: f_1 spanning ker Q_2 = F_1 and e_1^{(1)} with Q_2 e_1^{(1)} = e_1^{(2)}; V_2: e_1^{(2)} spanning R_2 = ker Q_3 and e_2^{(2)} with Q_3 e_2^{(2)} = e_2^{(3)}; V_3: e_2^{(3)} spanning R_3 = ker Q_4 and e_1^{(3)} with Q_4 e_1^{(3)} = e_1^{(4)}; V_4: e_1^{(4)} spanning R_4 and e_2^{(4)} spanning F_4. So Q_2 = Q_4 = E_11, Q_3 = E_22 (E_ij matrix units). The outer space V_0 keeps its orthonormal basis. In these bases the radical of 7.1 is {y : Q_2 y_1 = 0, y_5 Q_4 = 0, Q_4 y_3 Q_2 = 0}: the first row of y_1 vanishes, the first column of y_5 vanishes, (y_3)_11 = 0. By 5 (case D),
 Y_1 = e_2 A (A a nonzero row functional on V_0, e_2 = f_1), Y_5 = J_0 e_2^T (J_0 in V_0 nonzero), d := (Y_2)_{22} != 0, f := (Y_4)_{22} != 0.
We use d, f also for the linear functionals x -> (x_2)_{22}, x -> (x_4)_{22} on R^20, and A, J_0 as constants (those of V). Note that Phi has no cubic term in x_2 or x_4, D^2 Phi(Q) = 0 (Q_4 Q_3 Q_2 = 0), and 7.1 holds (it only used Q_1 = Q_5 = 0, Q_2, Q_4 != 0).

### 8.2 The reduced equation

Let W - q = w + n, w in K_q, n in K_q^perp. Let n = N(w) be the analytic solution of P_+ grad L(q + w + n) = 0 near 0 (implicit function theorem, P_+ Hess L >= 3 kappa on K_q^perp), N(w) = O(|w|^2), and f(w) = L(q + w + N(w)) - L(q). Then grad f(w) = P_K grad L(q + w + N(w)) exactly (differentiate; the term DN^T P_+ grad L vanishes).

**Lemma 8.1.** (a) n - N(w) = O(s^3), and w' = -grad f(w) + O(s^4). (b) f = p + P_4 + O(|w|^5) with p(w) = -Phi_3(alpha_1(w)), Phi_3(y) = (1/6) D^3 Phi(Q)[y,y,y], alpha_1 = Da(q)|_{K_q}, and P_4 the quartic part.
(c) Let X = {w in K_q : alpha_1(w) in R} be the radical of p. Then for w in X: beta_2(w) = 0 (the quadratic part of b along w + N(w)), and P_4(w) = -Phi_4(alpha_1(w)). For w in X with y = alpha_1(w), y_1 = e_2 A', y_5 = J' e_2^T,
 put k(w) = -A'(w) J'(w) and write d(w), f_4(w) for the two linear entries of alpha_1(w) in slots 2 and 4. Then P_4(w) = k(w) d(w) f_4(w). Write k,d,f for their values at V, distinguishing the last scalar from the reduced function by its argument.
(d) For u in K_q with Da_1(q) u = Da_5(q) u = 0 (zero endpoint arrow variations): dP_4(V)[u] = k (f d(u) + d f(u)).
(e) For w in K_q and w_perp = w - Pi_X w we have |grad p(w)| <= C |w_perp|^2 and Pi_X grad p(w) = 0. Along the trajectory |w_perp| <= C (|B| + s^2).

*Proof.* (a) With nu = n - N(w): nu' = -(P_+ grad L(q + w + n) - P_+ grad L(q + w + N)) - DN(w) w' = -M~ nu - DN(w) w', M~ >= 2 kappa, |DN(w) w'| <= C s * g <= C s^3 (since w' = -P_K grad L = O(g) = O(s^2)); exponential convolution as in 4.2(a) gives nu = O(s^3). Then P_K grad L(q + w + n) - P_K grad L(q + w + N) = O(|w| |nu|) = O(s^4) (the mixed block of the Hessian is O(|w|)), so w' = -grad f(w) + O(s^4).
(b) f(w) = L~(phi(q + w + N(w))) - L(q) = |beta(w)|^2/2 - Phi(Q + alpha(w)), with alpha = alpha_1 + alpha_2 + ..., beta = beta_2 + ... (beta_1 = 0 since w in ker Db). Since Phi(Q) = 0, D Phi(Q) = 0, D^2 Phi(Q) = 0, the cubic part is -Phi_3(alpha_1(w)) and the quartic part is
 P_4(w) = -Phi_4(alpha_1(w)) - D Phi_3(alpha_1(w))[alpha_2(w)] + |beta_2(w)|^2/2.
(c) The condition P_+ grad L(q + w + N) = 0 at second order reads P_+ (Db^T beta_2(w) - Da^T (1/2) D^3 Phi(Q)[alpha_1(w), alpha_1(w), .]) = 0. For w in X, the second term vanishes (the radical kills every argument), and Db(q)^T is injective with range K_q^perp, so beta_2(w) = 0. Also D Phi_3(alpha_1(w)) = 0 for w in X, so P_4(w) = -Phi_4(alpha_1(w)). Now Phi_4(y) = sum over the slot i carrying Q_i of the multilinear terms: i = 3: tr(y_5 y_4 Q_3 y_2 y_1) = (A'J')(y_4)_{22}(y_2)_{22}; i = 2: tr(y_5 y_4 y_3 Q_2 y_1) = 0 since Q_2 y_1 = 0; i = 4: tr(y_5 Q_4 y_3 y_2 y_1) = 0 since y_5 Q_4 = 0; i = 1, 5: Q_1 = Q_5 = 0.
(d) The derivative of P_4 at V in direction u: the second term contributes -D^2 Phi_3(Y)[alpha_1(u), alpha_2(V)] - D Phi_3(Y)[D alpha_2(V) u] = 0 (Y in R: D Phi_3(Y) = 0 and D^2 Phi_3(Y) = 0). The third has derivative <beta_2(V), D beta_2(V) u> = 0 since beta_2(V) = 0 (V in X). The first gives -D Phi_4(Y)[alpha_1(u)]; by the evaluation above, with alpha_1(u)_1 = alpha_1(u)_5 = 0, the terms i = 2, 4 vanish (Q_2 Y_1 = 0, Y_5 Q_4 = 0), and i = 3 gives -(A J_0)(d(u) f + d f(u)).
(e) p is cubic with radical X, so grad p(w) = (1/2) T_3[w, w, .] = (1/2) T_3[w_perp, w_perp, .], and Pi_X grad p = 0 because the radical annihilates everything. Let P project orthogonally to R^perp in arrow coordinates. The kernel of P alpha_1 on K_q is exactly X, so |w_perp| <= C |P alpha_1(w)| by compactness of the unit sphere in X^perp. Since n = O(s^2), a(W)-Q = alpha_1(w) + O(s^2). Apply 7.1(b) to obtain |w_perp| <= C (|B| + s^2). QED

### 8.3 The rate

**Proposition 8.2.** Put x = Pi_X w, r_x = |x|, lambda = 4 P_4(V). Then lambda > 0, A J_0 != 0 (k != 0), s = (2 lambda t)^{-1/2} (1 + o(1)), and:
 (i) h >= c s^2, g <= C s h, g = o(h), lambda_min K <= -c h;
 (ii) tr K = 2 k c_* s^2 + o(s^2) + O(s h + g), where c_* = <D, F_0>, with D, F_0 in K_q the Riesz vectors of the functionals d, f composed with U (that is d(u) = <D,u>, f(u) = <F_0,u> on K_q);
where the kernel K_q carries the physical inner product (a = |D|^2, b_0 = |F_0|^2 are used in 8.4).

*Proof.* Radial equation. By 8.1(a), (e) and the form of f, x' = Pi_X w' = -Pi_X grad P_4(w) + O(s^4) (Pi_X grad p = 0), w = x + O(|w_perp|) = x + o(s) (|w_perp| <= C (|B| + s^2) = O(h + g + s^2) = o(s)), s = |w| + O(s^2), r_x/s -> 1, and w = s (V + o(1)). Since grad P_4 is homogeneous of degree 3,
 x' = -s^3 (Pi_X grad P_4(V) + o(1)), r_x' = <x/r_x, x'> = -s^3 (<V, grad P_4(V)> + o(1)) = -s^3 (lambda + o(1)),
by Euler's identity <V, grad P_4(V)> = 4 P_4(V). Since r_x -> 0 and r_x > 0, lambda >= 0.
*Vector coefficient.* If c_v := Pi_X grad P_4(V) - lambda V != 0, then x' - V r_x' = -s^3 (c_v + o(1)) has a component along a fixed vector of one sign and size >= c s^3, so |x - V r_x|(t) >= c int_t^infty s^3. But x - V r_x = o(s), and r_x(t) <= int_t^infty |r_x'| <= C int_t^infty s^3. As r_x ~ s this gives int_t^infty s^3 >= c s(t), a contradiction with o(s(t)). So Pi_X grad P_4(V) = lambda V.
*lambda > 0.* If lambda = 0 the derivative on X vanishes. By surjectivity of alpha_1 we may vary only A' in the radical, in direction J_0^T. The derivative of -(A' J') d(w) f_4(w) at V is then -|J_0|^2 d f != 0 by case D. This rules out lambda = 0 even when A and J_0 are orthogonal. So lambda > 0, k != 0 (lambda = 4 k d f), and (r_x^{-2})' = -2 r_x'/r_x^3 -> 2 lambda, hence r_x = (2 lambda t)^{-1/2}(1 + o(1)) and the same for s.
(i) h >= c s^2: a_1 a_5 = s^2 Y_1 Y_5 + o(s^2) = s^2 (A J_0) e_2 e_2^T + o(s^2), a_3 -> Q_3 = E_22 != 0, so the entry (omitted slots 2,4) of B gives |B| >= |a_1 a_5| |a_3|/C >= c s^2; by 7.1(a) h >= |B|/C - g, g <= C (h^2 + s^3) = o(s^2) (7.1(b) with h = o(s)); so h >= c s^2. Since h = o(s) and s^2 <= C h, both h^2 and s^3 are O(s h), giving g <= C s h = o(h). Thus |B| >= c h as in 7.4(i). The negative eigenvalue fraction follows as in 7.4(ii).
(ii) As in 7.4(iv), the pairs with slot 1 or 5, (2,3) and (3,4) contribute O(s h) (Lemma 7.3 and the bounds |a_5 a_4|, |a_2 a_1| <= C h, which follow from the entries of B with a_2, a_4 -> Q_2, Q_4 != 0), and the error terms O(h^2 + g). The pair (2,4): the remaining arrows are a_1 a_5 and a_3: B_24(x_2, x_4) = tr(x_4 a_3 x_2 a_1 a_5) = s^2 (A J_0)(1 + o(1)) d(x_2) f(x_4) + o(s^2) |x_2||x_4| (using a_3 -> E_22 and a_1 a_5 = s^2 (A J_0) e_2 e_2^T + o(s^2)). tr(U^T B U) = 2 <B_24, Gamma_24> + O(s h) + ..., with <B_24, Gamma_24> = s^2 (A J_0) sum_p d(U e_p) f(U e_p) + o(s^2) = s^2 (A J_0) <D, F_0> + o(s^2). With K = -U^T B U + ..., tr K = -2 s^2 (A J_0) c_* + o(s^2) + O(s h + g) = 2 k c_* s^2 + ....
QED

The relation between lambda and the trace coefficient k c_* is proved in 8.4 (2'), after the identity grad P_4(V) = lambda V on the whole kernel K_q (not only after projection to X) has been established in 8.4 (2).

### 8.4 The full kernel identity and the volume comparison

**(1) The integral estimate.** Hypotheses of Lemma 6.2: (a) s <= C t^{-1/2} (8.2), g <= C s^2, g <= C(s^3 + s|v'|) (4.2); (b) h >= c s^2, h = o(s); (c) lambda_min K <= -c h; (d) (tr K)_+ <= C (s h + g) + C s^2 =: C (s h + g) + tau, with int^T tau <= C (1 + log T). All are in 8.2. Hence D(T) <= C (1 + log T) and int^infty h^2/(s D) < infinity; as s D <= C t^{-1/2} log t is bounded, int^infty h^2 < infinity.

**(2) The kernel identity.** On dyadic intervals [T, 2T] we claim: liminf over T = 2^j of int_T^{2T} h^2 / s(T) is 0. Otherwise int_T^{2T} h^2 >= delta s(T) for all large dyadic T, and then int_T^{2T} h^2/(s D) >= delta s(T)/(C s(T) log T) >= delta'/j for T = 2^j, a divergent harmonic sum, contradicting (1). Take T_j -> infinity with int_{T_j}^{2T_j} h^2 = o(s(T_j)). Integrate w' = -grad p(w) - grad P_4(w) + O(s^4) over [T,2T], T = T_j: by 8.1(e), int |grad p(w)| <= C int (h^2 + g^2 + s^4) = o(s(T)) (g^2 <= C s^4, int_T^{2T} s^4 <= C T^{-1}), int O(s^4) = O(T^{-1}); grad P_4(w) = s^3 (grad P_4(V) + o(1)). Hence
 w(2T) - w(T) = - grad P_4(V) int_T^{2T} s^3 + o(s(T)),
and int_T^{2T} s^3 >= c T^{-1/2} >= c' s(T). Since w = V r_x + o(s) and r_x(2T) - r_x(T) = -lambda int_T^{2T} s^3 + o(s(T)) (8.2), we get lambda V int s^3 = grad P_4(V) int s^3 + o(s(T)), hence grad P_4(V) = lambda V on all of K_q.

**(2') The coefficient.** By 8.1(c),(d), for u in K_q with Da_1(q) u = Da_5(q) u = 0, <grad P_4(V), u> = k (f d(u) + d f(u)). The Riesz vectors D, F_0 of d, f lie in K_3 (7.3 (4),(5): d, f are functionals supported on slots 2 and 4, hence on G_3), so da_1 and da_5 vanish on them and u = D, F_0 are admissible, with d(D) = a, f(D) = d(F_0) = c_*, f(F_0) = b_0, where a = |D|^2, b_0 = |F_0|^2, c_* = <D, F_0>. Pair grad P_4(V) = lambda V with D and F_0, using <V, D> = d(V) = d and <V, F_0> = f (values at V):
 lambda d = k (a f + c_* d), lambda f = k (c_* f + b_0 d).
So (lambda - k c_*) d = k a f and (lambda - k c_*) f = k b_0 d, hence (lambda - k c_*)^2 = k^2 a b_0 (d f != 0), that is lambda = k c_* +- |k| sqrt(a b_0). The functionals d, f are linearly independent on K_q (they live on different slots and Da(q)|_{K_q} is onto R^20), so |c_*| < sqrt(a b_0) strictly; the minus sign would give lambda <= |k| |c_*| - |k| sqrt(a b_0) < 0, contradicting lambda > 0. So
 lambda = k c_* + |k| sqrt(a b_0), lambda - 2 k c_* = |k| sqrt(a b_0) - k c_* > 0.
(Check: for unit functionals with c_* = 1/2, a = b_0 = 1, k = 1: lambda = 3/2 and the trace coefficient 2 k c_* = 1.)

**(3) The trace integral.** By 8.2 (ii) and s^2 = (1 + o(1))/(2 lambda t),
 (tr K)_+ <= ((k c_*)_+/lambda + o(1))/t + C (s h + g),
and int^T s h <= (int^T s^3 D)^{1/2} (int^T h^2/(sD))^{1/2} <= C, int g < infinity. Hence
 J(T) <= ((k c_*)_+/lambda + epsilon) log T + C_traj <= (1/2 + epsilon) log T + C_traj,
because 2 k c_* < lambda (8.4 (2')).

**(4) The volume comparison.** At each eligible non-strict centre p of support {2,3,4} fix the chart of Section 2, put E_0 = K_p and choose an orthogonal splitting E_0 = E' (+) E'' with Da_1(p)|_{E'} invertible (surjectivity on K_p). Write mu > 0 for its least singular value. Shrink the ball so that Step 1 of 6.2 holds with slope theta <= 1/10 as small as needed. Indeed at b/a = theta the derivative is at most -c_0 theta + delta_1(1+theta)^2. Require

    theta ||Da_1(p)|| + (1+theta) sup_Omega ||Da_1 - Da_1(p)|| < mu/2.

Select countably many such balls whose concentric balls of radius rho/8 cover the eligible limits. Fix one selected ball. Every such limit q in its inner ball has rank W_1(q) = 1, hence X_1(q) = 0 and a_1(q) = 0 in this fixed chart. Thus |a_1(W(t))| <= C s(t). The slow trace is intrinsic by spectral separation. For positive integers L,T_0 take G(L,T_0) to consist of y in B(p,rho/4) of total future length at most rho/4 with J_y(T) <= (3/4) log T + L and |a_1(G_T y)| <= L T^{-1/2} for every integer T >= T_0. Such orbits stay in Omega. By (3), the rate and convergence, each trajectory still under consideration belongs after an integer shift to some such set.

Fix T >= T_0 and an initial fast coordinate. Project the time-T image of this slice of G to E_0. For two image points with the same E'' coordinate let z be their difference and x' its slow projection. Then |z-x'| <= theta |x'|. Integrating Da_1 on the ambient chord in Omega gives an a_1 difference of norm at least mu |x'|/2. Hence every E' section of the projection has diameter <= 4 L T^{-1/2}/mu and four-volume <= C L^4 T^{-2}. The other 36 coordinates are bounded. By Fubini, injectivity and (6.1), the original slice has volume <= C exp(L) T^{3/4} L^4 T^{-2}. Integrating over the bounded fast coordinates and sending T to infinity gives zero. Taking the countable union over the selected balls, L,T_0 and integer time pullbacks (B3) proves the following.

**Theorem 8.3.** The set of starts converging to a point q of rank one, strict gap and support {2,3,4} is null.

## 9. End of the proof

Let N be the union of the following null sets: the stationary starts, the starts converging to strict saddles, to rank-two limits or to a zero product, the starts with a singular D_j (B1, B2, B4); the countably many null sets Z_S of B6 on the patches of 4.1, with their integer time pullbacks (B3); the sets G_{t_0}^{-1}(Z) of Theorem 7.5 and the sets of Theorem 8.3. Take a start outside N whose solution converges to a point q of rank one with strict gap. It is non-strict; by Proposition 5.3 its support is {2,4} or {2,3,4}, which are null by Theorems 7.5 and 8.3. Contradiction. Hence the set of starts converging to a rank-one point with strict gap is contained in N, a null set. This proves the Theorem of 1.1, and the Corollary follows. QED

## References

1. Three-layer linear networks, proof: [PROOF.md](../linear-networks-three-layers/PROOF.md).
2. Four-layer linear networks, proof: [PROOF.md](../linear-networks-four-layers/PROOF.md).
3. Square linear networks of any depth, proof: [PROOF.md](../linear-networks-any-depth/PROOF.md).
4. K. Kurdyka, T. Mostowski, A. Parusinski. Proof of the gradient conjecture of R. Thom. Annals of Mathematics 152 (2000), 763-792.
