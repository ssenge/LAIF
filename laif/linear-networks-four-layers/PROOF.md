# Gradient flow of a four-layer linear network with arbitrary widths: almost every start converges to a global minimizer outside the regime (E)

## 1. Introduction

### 1.1 Setting

Let d_0, ..., d_4 >= 1 be integers. The weights W = (W_4, W_3, W_2, W_1) are real matrices, W_i of size d_i x d_{i-1}. They form a Euclidean space R^N with N = sum d_i d_{i-1}. We use the Frobenius inner product <A,B> = tr(A^T B), its sum on tuples, and |.| for the norm. Put

 F = W_4 W_3 W_2 W_1,    L(W) = (1/2)|F - M|^2,

where M is a real d_4 x d_0 matrix of rank rho with singular values sigma_1 >= ... >= sigma_rho > 0. Then rho <= min(d_0, d_4). Put R_* = min(rho, d_1, d_2, d_3). A start is a point W(0). A set of starts is null if it has Lebesgue measure zero. A critical point is a strict saddle if its Hessian has a negative eigenvalue. A global minimizer is a point at which L takes its minimum value.

### 1.2 The results

Call the widths exceptional if

 (E) We have rho >= 2, min(d_0,d_4) >= rho + 1, and at least one of the two componentwise inequalities (d_1,d_2,d_3) >= (2,3,3) and (d_1,d_2,d_3) >= (3,3,2) holds.

**Theorem 1.** (a) Every solution of W' = -grad L(W) exists for all t >= 0, is bounded, has finite length and converges to a critical point.
(b) The minimum of L is (1/2) sum_{j > R_*} sigma_j^2 and it is attained.
(c) If the widths are not exceptional, the set of starts whose solution does not converge to a global minimizer is null.

**Corollary 1.1.** Conclusion (c) holds in each of the following cases.
(i) M is invertible, with arbitrary hidden widths d_1, d_2, d_3, including widths below rho.
(ii) d_0 = rho or d_4 = rho, with arbitrary hidden widths.
(iii) rho <= 1.
(iv) Neither (3,2,3,3,3) nor (3,3,3,2,3) is componentwise at most (d_0, ..., d_4).

*Proof.* In case (i) d_0 = d_4 = rho, so (E) fails. Cases (ii) and (iii) are immediate. In case (iv), if (E) held then d_0, d_4 >= 3 since rho >= 2, and (d_1,d_2,d_3) >= (2,3,3) or (3,3,2), so one of the two vectors would be at most (d_0, ..., d_4). QED

For equal widths d_i = n and invertible M this is the statement of the square case. For equal widths n >= 3 and rank rho with 2 <= rho <= n - 1 the widths are exceptional.

**Proposition 1.2.** For every choice of widths there is a null set outside which the following holds. If a solution converges to a limit that is not a global minimizer, then the product rank r of the limit satisfies 1 <= r < rho, and d_0, d_4 >= rho + 1, and there are integers beta, gamma >= 0 with beta + gamma >= 1 (the ranks of the residual middle layers B and C of Section 5 at the limit) such that d_1 >= r + beta + 1, d_2 >= r + beta + gamma + 1, d_3 >= r + gamma + 1.

This is proved in Section 10. For exceptional widths it states what is left to exclude.

### 1.3 Method

At a critical point of product rank r < R_* the residual layers X_1, ..., X_4 are matrices of sizes b_i x b_{i-1} with b_i = d_i - r. The loss is exactly (1/2)|u|^2 + (1/2)|X_4 X_3 X_2 X_1 + w(u) - T|^2 in analytic coordinates (u, z, X). A violation of the gap condition gives a strict saddle. In a sufficiently small chart about a non-strict point, the non-strict points are precisely those with u = 0 satisfying the six relations (R). A test of the cubic form on the kernel restricts the limiting secant. The remaining directions are excluded either by a quartic test, in the form of a theorem on flows near a degenerate manifold, or by pairing the gradient with infinitesimal symmetries and an energy identity.

## 2. Tools for gradient trajectories

### 2.1 Cited results

All gradients and Hessians are Euclidean.

**[T1] (Lojasiewicz [1]).** Let phi be real analytic on an open set of R^n and p a critical point of phi. Then there are a in [1/2, 1) and c, delta > 0 with |grad phi(x)| >= c |phi(x) - phi(p)|^a for |x - p| < delta. Every solution of x' = -grad phi(x) that exists for all t >= 0 and stays in a compact subset of the domain converges to a critical point and has finite length.

**[T2] (Kurdyka, Mostowski, Parusinski [2]).** Let phi be real analytic on an open set U and let x(t), t >= 0, be a nonconstant solution of x' = -grad phi(x) in U converging to q in U. Then the secants (x(t) - q)/|x(t) - q| converge to a unit vector V, and the length sigma(t) = int_t^infinity |x'| of the tail satisfies sigma(t)/|x(t) - q| -> 1.

**[T3] (centre-stable manifold, Shub [3, Theorem III.7]).** Let f be a C^2 diffeomorphism of R^m onto its image with f(q) = q. Suppose Df(q) has p_u >= 1 eigenvalues (with multiplicity) of modulus greater than 1, and all others of modulus at most 1. Then there are delta > 0 and a C^1 embedded submanifold W^cs of B(q,delta) of codimension p_u such that every p whose forward orbit f^j(p), j >= 0, stays in B(q,delta) lies in W^cs.

**[T4] (criterion for analytic gradient flows [5, Theorem 3.6]).** Let U be open in R^n, L on U real analytic, and S an analytic embedded submanifold of U consisting of critical points of L, such that H_q = Hess L(q) is positive semidefinite for q in S and has the same rank for all q in S. Put K_q = ker H_q. For v in K_q put C_v(a,b) = D^3 L(q)[v,a,b] on K_q and C_v(a) = C_v(a,a). Let Omega(S) be the set of starts whose solution exists on [0,infinity), stays in U, is non-constant and converges to a point q of S. If dim K_q > dim S for q in S, there is a null set Z such that every start in Omega(S) outside Z has its secant limit V in K_q and C_V positive semidefinite on K_q. If V is tangent to S then C_V = 0.

**[T5] (Eckart, Young, Mirsky [4]).** For 0 <= k, the minimum of |M - X|^2 over matrices X of rank at most k is sum_{j > k} sigma_j^2, and it is attained (for k >= rho by X = M).

Flows: for a smooth vector field on an open set and T >= 0, the set of points whose solution exists on [0,T] is open and the time-T map is a diffeomorphism onto an open set. Hence preimages of null sets under time maps are null. A countable union of null sets is null. A C^1 submanifold of positive codimension is null. A Lipschitz image of a subset of R^k in R^l, k < l, is null. Every open cover of a subset of Euclidean space has a countable subcover. Zero sets of nonzero polynomials are null.

### 2.2 A test for a homogeneous term

**Theorem 2.1.** Let L be smooth on an open Euclidean set and consider W' = -grad L(W). Let phi(W) = (v,b), b = (z,xi), be smooth coordinates near p, with phi(p) = (0,z_0,0). Let the dimensions of v, z, xi be a, d, k, with k >= 1; a or d may vanish. Put U = L o phi^{-1} - L(p). Suppose locally

 U_v(0,b) = 0,    U_vv(phi(p)) > 0,
 f(z,xi) := U(0,z,xi) = P_z(xi) + O(|xi|^{l+1}),

where l >= 3 and P_z(xi) is a homogeneous polynomial of degree l in xi whose coefficients are smooth functions of z, and the remainder is uniform in z. Let |e| = 1 and suppose Hess_xi P_{z_0}(e) has a negative eigenvalue, with z_0 held fixed. There are eps_1, eps_2 > 0 such that the following set of starts is null. The solutions stay in B(p,eps_1) for all forward time, converge to a point of S = {v = 0, xi = 0}, and have xi eventually non-zero with xi/|xi| -> nu and |nu - e| < eps_2.

*Proof.* The points of S are equilibria since both partial gradients vanish there. The derivatives of f - P_z of order at most l in xi vanish at xi = 0 for all z, by Taylor's formula, and so do their z derivatives. Hence, with r = |xi|, the gradient of f is O(r^{l-1}), and the Hessian of f equals diag(0_d, Hess_xi P_z(xi)) + O(r^{l-1}), since the mixed z xi derivatives of P_z are O(r^{l-1}) and the z z derivatives are O(r^l).

*Step 1. The equations.* In the given coordinates the vector field is -G grad U, with G = Dphi Dphi^T at phi^{-1}(v,b). Change the last coordinates to

 s = b - B(b)v,    B(b) = G_bv(0,b) G_vv(0,b)^{-1}.

The derivative at v = 0 is block triangular with identity diagonal, so this gives local coordinates. The new lower left block of the matrix multiplying the negative gradient is G_bv - B G_vv = 0 at v = 0. Denote the new lower right block at v = 0 by H(s), positive definite. Put s = (z_s, x), r = |x|.

At the centre the first equation has v derivative -G_vv U_vv, since U_vb(0,b) = 0 and Df, D^2 f vanish at (z_0,0). Make the constant change v -> G_vv(phi(p))^{-1/2} v, so that the derivative is -A with A symmetric positive definite. Write

 v' = F(v,s),    s' = Q(v,s),    F_v(0,z_0,0) = -A,    A >= 2c I,    c > 0.

Use a convex product box about the centre on which the symmetric part of F_v is at most -c I. If a = 0 omit the first equation and take any c > 0. With D_z(x) = diag(0_d, Hess_xi P_z(x)),

 Q(0,s) = -H(s) grad f(s),    Q_s(0,s) = -H(s) D_z(x) + O(r^{l-1}),
 F(0,s) = O(r^{l-1}),    F_s(0,s), Q_v(0,s) = O(r^{l-2}).                 (2.1)

Indeed at v = 0 the transformed potential has v derivative equal to a smooth matrix times grad f, by U_v(0,b) = 0 and the chain rule, so its mixed Hessian is O(r^{l-2}). The off-diagonal blocks of the transformed matrix vanish at v = 0, and derivatives of the matrix multiply gradients of order O(r^{l-1}). Each of the derivatives in (2.1) changes by O(|v|) off v = 0.

*Step 2. One solution.* Put u = |v|. Integration of F_v along the segment from 0 to v and (2.1) give

 u' <= -cu + C r^{l-1}  (u > 0),    |s'| <= C(r^{l-1} + u).

Fix K > 2C/c. The region u <= K r^{l-1} is forward invariant while the solution stays in a sufficiently small box. At equality with u > 0 we have u' <= -cu/2 and |(K r^{l-1})'| <= K(l-1) r^{l-2} C(1+K) r^{l-1} < cu/2 after shrinking the box. Equality with u = 0 gives an equilibrium, unreachable in finite time by a non-constant solution. Thus either the tail satisfies u <= K r^{l-1}, in which case r > 0 and xi = x + O(r^{l-1}), so the directions have the same limit, or u > K r^{l-1} on the tail. In the latter case u = O(exp(-ct/2)), and integration of the bound for |s'| gives the same rate for the distance to the limit.

*Step 3. The exponential case is null.* Write y = (v, z_s - z_0, x) and the field as D y + R(y), D = diag(-A,0). By (2.1), DR(0) = 0. For a limit point q put h(t) = y(t) - q and N_q(h) = R(q+h) - R(q). In a small box

 |N_q(h) - N_{q'}(m)| <= eta |h - m| + C |q - q'| |m|,

with eta arbitrarily small (use the bound for DR between q + h and q + m, and the bound for D^2 R on a slightly larger box). Put w = c/4 and ||h||_w = sup_{t>=0} exp(wt)|h(t)|. Choose eta with D_0 eta < 1/2, where D_0 = 1/(2c - w) + 1/w. Fix 0 < theta <= 1 so that the closed ball of radius 3 theta about y = 0 lies in the box for the derivative estimates. Throughout the proof choose eps_1 last, so the closed original ball maps inside |y| < theta and inside the boxes of Steps 1 and 2 and |y| < delta of Steps 4 and 5. Thus |q| <= theta. By Step 2 an integer shift gives ||h||_w <= theta, since c/2 > w. All segments used for two shifted tails, including those between q + m and q' + m, are then in the derivative box. Below we may bound ||m||_w by 1. By variation of constants in v and integration from infinity in s,

 h_v(t) = exp(-At)v(0) + int_0^t exp(-A(t-tau)) (N_q(h(tau)))_v d tau,
 h_s(t) = -int_t^infinity (N_q(h(tau)))_s d tau.

For two such tails the two integral operators together have norm at most D_0 = 1/(2c - w) + 1/w. Hence ||h - m||_w <= |Delta v(0)| + D_0(eta ||h - m||_w + C|q - q'|). Choose D_0 eta < 1/2. Then q + h(0) is a Lipschitz function of the parameters (q, v(0)), of dimension d + a < d + a + k. The shifted starts are null, and so are the original starts by countably many integer time pullbacks.

*Step 4. Two solutions in the first case.* Put H_0 = H(z_0,0). Consider shifted tails with, for all subsequent times, |v_i| <= K r_i^{l-1}, r_i = |x_i| > 0, |x_i/r_i - e| <= eps, i = 1, 2, within coordinate distance delta of the centre. Put

 h = H_0^{-1/2}(s_1 - s_2),    m = v_1 - v_2,    R_0 = max(r_1,r_2),
 x_tau = (1-tau)x_2 + tau x_1,    rho = int_0^1 |x_tau|^{l-2} d tau,    J = H_0^{1/2} D_{z_0}(e) H_0^{1/2}.

Writing b_tau = (1-tau)r_2 + tau r_1 gives |x_tau - b_tau e| <= eps b_tau, so |x_tau/|x_tau| - e| <= 3 eps for eps < 1/4. Retaining only the larger endpoint, (1-eps)^{l-2} R_0^{l-2}/(l-1) <= rho <= R_0^{l-2}. On the chord |v| <= K R_0^{l-1}. Integrate the Jacobian of the field along the chord. By homogeneity D_z(x_tau) = |x_tau|^{l-2}(D_{z_0}(e) + O(eps + |z - z_0|)) and H(s) = H_0 + O(delta). Hence the average of Q_s is -rho H_0 D_{z_0}(e) + O((eps + delta)rho), using R_0^{l-1} = O(delta rho). Both Q_v and F_s are O(rho). With the symmetric part bound for F_v,

 h' = -rho J h + E,    |E| <= rho(gamma|h| + C_0|m|),
 (|m|)' <= -c|m| + C_0 rho |h|  (m != 0),    gamma <= C_0(eps + delta).       (2.2)

*Step 5. A cone.* By congruence J has least eigenvalue -mu < 0. Let a_1 be the length of the orthogonal projection of h onto the least eigenspace and a_2 the length of the orthogonal remainder. Write -mu' for the least complementary eigenvalue, with mu' = 0 for an empty complement, so mu' < mu. Consider the cone

 a_2 <= a_1,    |m| <= b a_1,    a_1 > 0.

Choose b > 0 small, then eps and delta small so that D_1 = 2 gamma + C_0 b < min(mu/2, (mu - mu')/3) and 2 C_0 delta^{l-2} < cb. In the cone |h| <= 2a_1, and (2.2) gives a_1' >= rho(mu - D_1)a_1 > 0; on a_2 = a_1, a_2' <= rho(mu' + D_1)a_1 < a_1'; on |m| = b a_1, (|m|)' <= (-cb + 2C_0 delta^{l-2})a_1 < 0. These strict inequalities prevent a first exit, also at a corner, and a_1 stays positive and increasing. But h tends to H_0^{-1/2}(Delta z_s, 0), which lies in the kernel of J since D_{z_0}(e) vanishes on the z block; so a_1 -> 0. Hence no difference of two distinct shifted starts lies in the cone. In the coordinates (v, H_0^{-1/2}s) the projection onto the v space and the complement of the least eigenspace has a Lipschitz inverse on the image of the shifted starts, since a_1 <= max(a_2, |m|/b) for every difference. Set eps_2 = eps/2 and take eps_1 as in Step 3, using the final delta. For every solution of the first case, Step 2 gives x/|x| -> nu with |nu - e| < eps/2. Hence after some nonnegative integer shift the entire remaining tail satisfies Step 4. Its shifted start lies in the Lipschitz image just described of a subset of a space of dimension at most a + d + k - 1. Returning to the original coordinates preserves nullity by local smoothness. Taking all integer time pullbacks and adjoining the null set of Step 3 proves the assertion. QED

**Corollary 2.2.** Let S be an embedded submanifold and suppose that at every q in S there is a chart phi_q = (v,z,xi) near q, centred at q (that is, phi_q(q) = (0,z_q,0)), satisfying the assumptions of Theorem 2.1 with base S locally equal to {v = 0, xi = 0}. Consider non-constant solutions converging to q in S with unit secant limit V in the original coordinates. The starts for which Y = D xi_q(q) V is not 0 and Hess P_{z_q}(Y) has a negative eigenvalue form a null set.

*Proof.* For each pair (q,V) with this property apply Theorem 2.1 at p = q with e = Y/|Y|, using homogeneity of P_z. Let eps_1, eps_2 be its constants. In a relatively open neighbourhood of (q,V) in S x (unit sphere) the following hold for pairs (q',V'): the limit q' lies in the half-radius ball, q' is in the base of the chart phi_q (so xi_q(q') = 0), D xi_q(q')V' is not 0, and its normalization is within eps_2 of e. At each such q', Taylor expansion gives xi_q(W(t))/|W(t) - q'| -> Y' = D xi_q(q')V' != 0, hence xi_q(W(t)) is eventually nonzero and its normalization tends to Y'/|Y'|. An integer time shift puts the whole tail in the ball. These neighbourhoods have a countable subcover. By the set of Theorem 2.1 and a countable union the claim follows. QED

## 3. The flow

### 3.1 Conserved matrices and boundedness

Write E = F - M, A_i = W_4 ... W_{i+1}, B_i = W_{i-1} ... W_1, with empty products equal to the identity. Inserting a variation in slot i gives

 G_i := grad_{W_i} L = A_i^T E B_i^T,    W_i' = -G_i.

**Lemma 3.1.** The symmetric matrices D_i = W_{i+1}^T W_{i+1} - W_i W_i^T (d_i x d_i, 1 <= i <= 3) are constant along the flow. A bound for |F| along the flow bounds all weights.

*Proof.* Since A_i = A_{i+1} W_{i+1} and B_{i+1} = W_i B_i, we have W_i G_i^T = W_i B_i E^T A_i = G_{i+1}^T W_{i+1}. Adding the transpose and changing sign, the derivatives of W_i W_i^T and of W_{i+1}^T W_{i+1} are equal. Traces show that |W_{i+1}|^2 - |W_i|^2 is constant.

Put P_k = W_k ... W_1 and H_k = W_k W_k^T (d_k x d_k). We claim P_k P_k^T = H_k^k + R_k for k = 1, ..., 4, where |R_k| is bounded by a polynomial in |W_k| of degree at most 2k - 2 with coefficients depending only on the dimensions and the D_i. For k = 1 take R_1 = 0. For the step from k to k+1, substitute H_k = W_{k+1}^T W_{k+1} - D_k in P_{k+1}P_{k+1}^T = W_{k+1}(H_k^k + R_k)W_{k+1}^T. In the expansion of H_k^k into ordered products every term except the pure power of W_{k+1}^T W_{k+1} contains at most k - 1 such factors. The sandwich by W_{k+1} and its transpose turns the pure power into H_{k+1}^{k+1} and raises the degree of every remaining bound by at most two. Also |W_k|^2 = |W_{k+1}|^2 - tr D_k.

For k = 4, P_4 P_4^T = F F^T, and by convexity of the fourth power on the d_4 eigenvalues of H_4, |W_4|^8/d_4^3 <= tr H_4^4 = |F|^2 - tr R_4, where tr R_4 has a polynomial bound of degree at most six. So bounded |F| bounds |W_4|, and then all weights by the trace identities. QED

**Lemma 3.2.** Every solution exists for all t >= 0, is bounded, has finite length and converges to a critical point. The set of stationary starts is null.

*Proof.* L' = -|grad L|^2, so |F| <= |M| + (2L(W(0)))^{1/2}. Lemma 3.1 and continuation give boundedness and global existence, and [T1] gives convergence and finite length. Since every width is positive, routing just the first coordinate through the four layers realizes F = t e_1 e_1^T for every real t, with the unit vectors taken in output and input space respectively. Along this family L = |M|^2/2 - t M_11 + t^2/2, so L is a nonconstant polynomial. Some component of grad L is therefore a nonzero polynomial, and its zero set is null. QED

### 3.2 Strict saddles

**Lemma 3.3.** The set of starts converging to strict saddles is null.

*Proof.* At a strict saddle p the derivative of the time-one map is exp(-Hess L(p)). It has positive eigenvalues, at least one exceeding one. By [T3] there is a ball about p such that every point whose integer iterates stay in the ball lies on a C^1 submanifold of positive codimension. Cover the strict saddles by countably many such balls of half the radii. A solution converging to a point of a smaller ball has an integer tail in the larger ball. Take preimages of the submanifolds under all non-negative integer time maps. The countable union is null. QED

## 4. Critical points and the chart

### 4.1 Critical products and adapted frames

**Lemma 4.1.** Let W* be a critical point, F* = F(W*). Let P and Q be the orthogonal projectors onto the image of W_4 W_3 W_2 and the row space of W_3 W_2 W_1. Then F* = PM = MQ, and P commutes with M M^T and Q with M^T M. There are orthonormal bases (u_i) of the output space and (v_i) of the input space such that M v_i = sigma_i u_i and M^T u_i = sigma_i v_i for 1 <= i <= min(d_0,d_4), with sigma_i = 0 for paired indices above rho. Any unpaired vectors belong to ker M^T on the output side or ker M on the input side. In these bases

 F* = sum over i in S of sigma_i u_i v_i^T,    S = {i <= rho : P u_i = u_i}.

Put r = |S| = rank F*.

*Proof.* The partial gradients with respect to W_1 and W_4 give (W_4 W_3 W_2)^T (F* - M) = 0 and (F* - M)(W_3 W_2 W_1)^T = 0, hence P(F* - M) = 0 and (F* - M)Q = 0. Since PF* = F* = F*Q, we get F* = PM = MQ. Then P M M^T = M Q M^T is symmetric, so P commutes with M M^T, and similarly Q with M^T M. Choose an orthonormal eigenbasis (u_i) of M M^T adapted to P (inside each eigenspace take bases of the range and the kernel of P restricted to it), and put v_i = M^T u_i/sigma_i for i <= rho. If P u_i = u_i then M(Q v_i - v_i) = P M v_i - M v_i = 0 and Q v_i - v_i lies in the sigma_i^2 eigenspace of M^T M, which meets ker M only in 0; so Q v_i = v_i. If P u_i = 0 then M Q v_i = 0, so again Q v_i = 0. Hence F* v_i = M Q v_i = sigma_i u_i for i in S and F* v_i = 0 for the other i <= rho, while F* kills the v_i that complete a basis of ker M. QED

Orthogonal changes of frames O_i at the vertices 0, ..., 4 replace W_i by O_i W_i O_{i-1}^T and M by O_4 M O_0^T. The inner factors cancel in F and the Frobenius norm is unchanged, so this is an orthogonal change of the weight coordinates preserving criticality, the Hessian inertia and the ranks of the layers. Henceforth use the frames of Lemma 4.1: M = diag(Lambda, T) with the retained values Lambda = diag(s_1, ..., s_r) first, then T = diag(t_1, ..., t_m, 0, ...) (the omitted positive values followed by zeros), m = rho - r, and F* = diag(Lambda, 0). The retained values are s_i, the omitted ones t_k.

**Lemma 4.2 (global minimizers).** (a) The minimum of L is (1/2) sum_{j>R_*} sigma_j^2 and is attained. (b) A critical point with r = R_* and t_k <= s_i for all i,k is a global minimizer. (c) A critical point with r < R_* is not a global minimizer.

*Proof.* Put k = min(d_1,d_2,d_3), so R_* = min(rho,k). Every product has rank at most k, so by [T5] L(W) >= (1/2) min over rank X <= k of |X - M|^2 = (1/2) sum_{j>k} sigma_j^2, which equals (1/2) sum_{j>R_*} sigma_j^2 (both are zero if k >= rho). Conversely let X be the best approximation of M of rank at most R_*, and factor it as a d_4 x R_* matrix times an R_* x d_0 matrix. Routing the factors through coordinate subspaces of the hidden spaces (all d_i >= R_*) writes X as a product W_4 W_3 W_2 W_1. This proves (a). At a critical point with the frames above, L = (1/2)|F* - M|^2 = (1/2)|T|^2 = (1/2) times the sum of squares of the m = rho - r omitted positive values. In case (b) the retained values are the r largest, so the omitted ones are sigma_j, j > R_*, and L is the minimum. In case (c) the sum of squares of any rho - r of the sigma_j is at least sum_{j>r} sigma_j^2, which exceeds sum_{j>R_*} sigma_j^2 because sigma_{r+1} > 0 and r < R_*. QED

### 4.2 Products and Schur complements

For a matrix B with a splitting into blocks B_11, B_12, B_21, B_22 and B_11 (r x r) invertible put A_B = B_11, beta_B = A_B^{-1} B_12, gamma_B = B_21 A_B^{-1}, Delta_B = B_22 - B_21 A_B^{-1} B_12. Direct multiplication gives B = L_B D_B U_B, with L_B = [[I,0],[gamma_B,I]], D_B = diag(A_B, Delta_B), U_B = [[I,beta_B],[0,I]]. The four blocks are analytic coordinates.

**Lemma 4.3.** If the leading blocks of B, C and BC are invertible, then

 A_{BC} = A_B (I + beta_B gamma_C) A_C,    Delta_{BC} = Delta_B (I + gamma_C beta_B)^{-1} Delta_C.

*Proof.* Remove L_B and U_C. The blocks of D_B U_B L_C D_C are A_B(I + beta_B gamma_C)A_C, A_B beta_B Delta_C, Delta_B gamma_C A_C, Delta_B Delta_C. The Schur complement of the leading block is Delta_B (I - gamma_C (I + beta_B gamma_C)^{-1} beta_B) Delta_C, and I - gamma_C(I + beta_B gamma_C)^{-1}beta_B = (I + gamma_C beta_B)^{-1}. QED

### 4.3 The exact chart

Let W* be critical with r = rank F* >= 1 in the frames of Lemma 4.1 (for r = 0 see the end of this subsection). Put b_i = d_i - r. Let S_0 be the span of the first r basis vectors of R^{d_0}, on which F* is injective. In each hidden space choose the first r orthonormal basis vectors to span the image of S_0 under the corresponding prefix W_i* ... W_1*; each prefix is injective on S_0 because F* is. At W* all layers and all prefixes have zero lower left block and invertible leading r x r block. By continuity the leading blocks stay invertible in a neighbourhood. Within Section 4.3, A_i and D_i denote the leading block and the block diagonal factor of W_i in Section 4.2, independently of the notation of Section 3. Write the blocks of W_i as A_i, beta_i, gamma_i, Delta_i of sizes r x r, r x b_{i-1}, b_i x r, b_i x b_{i-1}, and put Lambda = diag(s_1, ..., s_r). Let T be the b_4 x b_0 matrix with the positive diagonal D = diag(t_1, ..., t_m) in its first m rows and columns and zeros elsewhere.

**Proposition 4.4.** There are analytic coordinates (u, z, X) near W*, X = (X_1, X_2, X_3, X_4) with X_i of size b_i x b_{i-1},

 u = (u_11, u_12, u_21) = (F_11 - Lambda, F_12, F_21),    dim z = 3r^2 + 2r(b_1 + b_2 + b_3),

such that with Psi = X_4 X_3 X_2 X_1 and w(u) = u_21 (Lambda + u_11)^{-1} u_12,

 F_22 = Psi + w(u),    L = (1/2)|u|^2 + (1/2)|Psi + w(u) - T|^2.            (4.1)

At W* we have u = 0 and Psi = 0, and in the chart rank W_i = r + rank X_i. For r = 0 take X_i = W_i, with u, z and w absent.

*Proof.* Put P_i = W_i ... W_1 and X_1 = Delta_1, X_i = Delta_i (I + gamma_{P_{i-1}} beta_i)^{-1} for i = 2,3,4. By Lemma 4.3, Delta_F = Psi = X_4 X_3 X_2 X_1. The slope gamma_{P_j} vanishes at W*. For j <= 3 the first r columns of P_j are W_j ... W_2 [I; gamma_1] A_1, so the slope does not depend on A_1 or on beta_1. Hence the Delta_i are recovered in order from the X_i by right multiplication by I + gamma_{P_{i-1}} beta_i, using none of A_4, beta_1, gamma_4. Retain as z the blocks A_1, A_2, A_3, beta_2, beta_3, beta_4, gamma_1, gamma_2, gamma_3; there are 3r^2 + 2r(b_1 + b_2 + b_3) of them.

To recover A_4, beta_1, gamma_4 put H = (U_4 L_3) D_3 (U_3 L_2) D_2 (U_2 L_1), so F = L_4 D_4 H D_1 U_1. H is known and H_11 is invertible. With F_11 = Lambda + u_11 = A_4 H_11 A_1 we obtain A_4 = F_11 A_1^{-1} H_11^{-1}. Then F_12 = F_11 beta_1 + (D_4 H D_1)_12 and F_21 = gamma_4 F_11 + (D_4 H D_1)_21 give beta_1 and gamma_4, the right sides being known. These formulas give an analytic inverse near W*. The definition of Delta_F gives F_22 = Psi + F_21 F_11^{-1} F_12 = Psi + w(u), and since |F - M|^2 = |u|^2 + |F_22 - T|^2, (4.1) follows. The values at W* come from Lemma 4.1, and rank W_i = r + rank Delta_i = r + rank X_i since the factors I + gamma beta are invertible. For r = 0 everything is immediate. QED

### 4.4 The gap, ties and rigidity

Say the gap condition holds if t_k <= s_i for all i <= r, k <= m (vacuous if r = 0 or m = 0). If s_i = t_k we call (k,i) a tied pair; under the gap condition all tied pairs have the common value s_* = min_i s_i = max_k t_k. Under the gap condition, if a tie exists set I_S = {i : s_i = s_*} and I_+ = {k : t_k = s_*}. Otherwise use two empty sets and the unique zero-dimensional kappa. Put t_S = |I_S|, t_+ = |I_+| and tau_0 = t_S t_+. For a weight W put kappa(W) = ((F_{r+k,i} + F_{i,r+k})/2) for k in I_+, i in I_S, with indices of F in the frames above (the entries of F_21 and F_12 corresponding to tied pairs).

**Lemma 4.5 (rigidity).** Assume the gap condition. There is a neighbourhood O of W* such that every critical point W in O with kappa(W) = 0 has F(W) = F*.

*Proof.* Let W be critical. By Lemma 4.1, F = PM with P an orthogonal projector commuting with M M^T. Put Pi_M = M M^+ (the projector onto the column space of M, a spectral projector of M M^T, so it commutes with P) and G = P Pi_M = F M^T (M M^T)^+. Then G is an orthogonal projector commuting with M M^T, F = G M, and G depends continuously on F; at W*, G* = diag(I_r, 0). For W near W*, G preserves every eigenspace E_lambda of M M^T and restricts to an orthogonal projector close to G*|E_lambda. An orthogonal projector at distance less than 1 from I (or from 0) equals I (or 0). Without a tie, by the gap condition and since 0 and the omitted values are not among the retained ones, every eigenspace lies inside span(e_1, ..., e_r), where G* = I, or inside its complement, where G* = 0. So G = G* and F = G* M = F*. With a tie the same holds on all eigenspaces except E_I = span(e_j : j in I_S union (r + I_+)), where F e_j = s_* G e_j. There F[I,I] = s_* Pi' with Pi' symmetric, close to Pi = diag(I_{t_S}, 0), and kappa(W) = s_*(Pi'_{ki}). If kappa = 0, Pi' is block diagonal with respect to I_S, I_+; its blocks are projectors close to I and to 0, hence equal to them. So Pi' = Pi, G = G*, F = F*. QED

**The slice.** Assume a tie. For theta in R^{tau_0} let B_theta be the skew matrix with entries theta_{ki} at (r + k, i) and -theta_{ki} at (i, r + k) for tied pairs, zero elsewhere, with R_theta^{out} = exp(B_theta) acting on R^{d_4} and R_theta^{in} = exp(B'_theta) on R^{d_0}, B' built in the same way from the same theta. Define g_theta(W) = (R_theta^{out} W_4, W_3, W_2, W_1 (R_theta^{in})^T). Since M[I,I] = s_* Id and M has no entries between the tied indices and the rest, R^{out} M (R^{in})^T = M, and F(g_theta W) = R^{out} F (R^{in})^T, so L(g_theta W) = L(W). Thus g_theta is an orthogonal map preserving L; it commutes with the flow and preserves critical points, Hessian inertia, null sets and the ranks of the layers. In the chart of Proposition 4.4 replace the pairs of coordinates (u_21)_{ki}, (u_12)_{ik} of tied pairs by their half sum kappa and half difference; this is an invertible change, so Sl = {kappa = 0} is an analytic submanifold of codimension tau_0.

**Proposition 4.6.** (a) If the gap condition fails, W* is a strict saddle.
(b) Assume the gap condition. Without a tie put u~ = u. With a tie, the map (theta, W~) -> g_theta(W~) from R^{tau_0} x Sl is an analytic diffeomorphism near (0, W*) onto a neighbourhood of W*. In both cases there are analytic coordinates (u, z, X) near W*, with u ranging over a linear subspace of the u space of Proposition 4.4 (the whole space without a tie, the slice with a tie) with its induced Euclidean norm, with z enlarged by theta, in which L = (1/2)|u|^2 + (1/2)|Psi + w(u) - T|^2 and

 dim u = r^2 + r(b_0 + b_4) - tau_0,    dim z = 3r^2 + 2r(b_1 + b_2 + b_3) + tau_0.

Moreover L~ = L o (chart)^{-1} satisfies L~_u(0,z,X) = 0 for all (z,X), the matrix L~_uu is positive definite near the centre, every critical point in a small neighbourhood of W* has u = 0, Psi = 0 and product rank r, and at every point with u = 0 and Psi = 0

 Hess L~ = H_u (+) 0_z (+) Hess l(X),    l(X) = (1/2)|Psi - T|^2,
 H_u(b) = |b|^2 - 2<T, b_21 Lambda^{-1} b_12>.                         (4.2)

*Proof.* Since w(0) = 0 and Dw(0) = 0, L~_u(0,z,X) = u + Dw(u)^T(Psi + w - T) = 0 at u = 0 for all (z,X); hence also the mixed u derivatives vanish there. Expanding w(tb) to second order gives (4.2) at Psi = 0; the form H_u is the sum of |b_11|^2, squares of the remaining entries, and for each pair (k,i) the form x^2 + y^2 - 2(t_k/s_i)xy with x = (b_21)_{ki}, y = (b_12)_{ik}, whose eigenvalues are 1 +- t_k/s_i. If t_k > s_i for some pair this form is indefinite, so (a) follows from the congruence Hess L(W*) = Dphi^T Hess L~ Dphi at a critical point. If all t_k < s_i it is positive definite. On the slice y = -x for a tied pair, giving 4x^2. Differentiating F(g_{t theta}W*) at t = 0 gives B_theta F* - F* B'_theta. Both cross entries are s_* theta_{ki}, so the theta derivative of kappa is s_* Id. The derivative in the slice variable is the inclusion of ker Dkappa into the weight space. These complementary images give the local diffeomorphism by the inverse function theorem. The loss is independent of theta by the invariance of L. Positivity of L~_uu persists near the centre. Let W be critical near W*, on the slice if there is a tie after undoing the rotation (g_theta preserves critical points). By Lemma 4.5 F(W) = F*, so u = 0, rank F = r and Psi = F_22 - w(0) = 0. QED

For r = 0 there are no u, z and w, and no tie; X = W in the singular frames, T = M, L = l(X). Lemma 4.5 applies with G* = 0 and shows that every critical point near W* has F = 0 = Psi. The statement (4.2) reads Hess L = Hess l(X).

## 5. The non-strict points

A non-strict point is a critical point that is neither a global minimizer nor a strict saddle. Let W* be one. By Proposition 4.6(a) the gap condition holds, and by Lemma 4.2(b) r < R_*. Hence m = rho - r >= 1 and b_i = d_i - r >= 1 for i = 0, ..., 4. Use the chart of Proposition 4.6. Split the residual layers

 X_1 = [A  P],   X_2 = B,   X_3 = C,   X_4 = [J; H],

with A of size b_1 x m, P of size b_1 x (b_0 - m), J of size m x b_3, H of size (b_4 - m) x b_3. The blocks P or H are absent when d_0 = rho or d_4 = rho respectively; all statements below are to be read with absent blocks as empty. We have T = [D 0; 0 0] with D = diag(t_1, ..., t_m) invertible, and

 Psi = [[J C B A, J C B P],[H C B A, H C B P]].

### 5.1 The classification

Call (R) the following six relations on (A,B,C,J):

 J C = 0,   C B = 0,   B A = 0,   A D J = 0,   B = 0 or J = 0,   A = 0 or C = 0.      (R)

Equivalently, with the four arrows a_1 = A D (from the vertex of dimension m to b_1), a_2 = B, a_3 = C, a_4 = J forming a cycle of vertex spaces of dimensions m, b_1, b_2, b_3, the consecutive products a_{j+1} a_j vanish and no two opposite arrows are both non-zero. Hence at most two arrows are non-zero.

**Proposition 5.1.** In a neighbourhood O of W* the non-strict points are exactly the points with u = 0 and (R), with z, P, H arbitrary. At each of them Psi = 0, L = (1/2)|T|^2 and

 Hess L~ = H_u (+) 0_z (+) h,    h(j,a,p,b,c,h') = |H(Cb + cB)P|^2,

where lower case letters denote variations of the blocks of the same name. In particular the kernel of Hess L~ is {du = 0, H(Cb + cB)P = 0}, with j, a, p, h', z free.

*Proof.* Let a point of O be non-strict. By Proposition 4.6, u = 0 and Psi = 0, so E = Psi + w - T = -T. The gradients with respect to the four layers are

 g_{X_1} = (X_4 X_3 X_2)^T E,  g_{X_2} = (X_4 X_3)^T E X_1^T,  g_{X_3} = X_4^T E (X_2 X_1)^T,  g_{X_4} = E (X_3 X_2 X_1)^T.

With E = -T and T = [D 0; 0 0] they give J C B = 0 and C B A = 0 (from X_1 and X_4), A D J C = 0 (from X_2) and B A D J = 0 (from X_3). The Hessian of l(X) = (1/2)|Psi - T|^2 in the direction x is |Psi_1|^2 - 2<T, Psi_2>, where Psi(X + tx) = Psi + t Psi_1 + t^2 Psi_2 + ... . Only the top left block of Psi_2 enters, and it is the t^2 coefficient of (J + tj)(C + tc)(B + tb)(A + ta), a sum of six terms jcBA + jCbA + jCBa + JcbA + JcBa + JCba. Vary in turn only two of the four blocks and use that a positive semidefinite form which vanishes on a vector annihilates it (Cauchy-Schwarz).

*Pair (j,a).* Here Psi_1 has the blocks jCBP (top right) and HCBa (bottom left), the top left block vanishes, and Hess = |jCBP|^2 + |HCBa|^2 - 2<D, jCBa>. If jCBP = 0, scaling j by real numbers gives <D, jCBa> = 0 for all a, hence jCB = 0. So im CB = im CBP. If HCBa = 0 then in the same way CBa = 0. Since HCBP = 0 (the bottom right block of Psi), H annihilates im CBP = im CB, so HCB = 0 and then CB = 0. If P or H is absent the corresponding condition is empty and the same conclusion holds directly.

*Pair (j,c).* Since CB = 0 the variation j does not enter Psi_1, so the pure j part of the Hessian is zero and the cross term must vanish: <D, jcBA> = 0 for all j, c. Hence BA = 0.
*Pair (a,b).* The variation a enters Psi_1 only through JCBa = 0 and HCBa = 0. The cross term gives <D, JCba> = 0 for all a, b, so JC = 0.
*Pair (j,b).* The cross term is <D, jCbA> = 0 for all j, b, so CbA = 0 for all b; thus C = 0 or A = 0.
*Pair (c,a).* The cross term is <D, JcBa> = 0 for all c, a, so J = 0 or B = 0.
*Pair (c,b).* Now Psi_1 has the blocks JcBP, HCbA and H(cB + Cb)P, and JcBP = 0 = HCbA by the two previous items. The remaining form is |H(cB + Cb)P|^2 - 2<D, JcbA>. If J and A are both non-zero then B = C = 0, the first term vanishes, and <D, JcbA> = tr(A D J c b) = 0 for all c, b gives ADJ = 0. Otherwise ADJ = 0 holds trivially.
This proves (R).

Conversely let u = 0 and (R) hold. Then Psi = 0 since CB = 0, and the gradients above vanish (they are the transposes of JCB, CBA, ADJC, BADJ up to the factor D), as do the u and z gradients. The first variation Psi_1 has the blocks: top left jCBA + JcBA + JCbA + JCBa = 0, top right jCBP + JcBP + JCbP + JCBp = 0 (J = 0 or B = 0), bottom left hCBA + HcBA + HCbA + HCBa = 0 (A = 0 or C = 0), and bottom right H(cB + Cb)P. The products jcBA, jCbA, jCBa, JcBa and JCba vanish by (R). The remaining product satisfies <D,JcbA> = tr(ADJcb) = 0. Thus <T,Psi_2> = 0. So Hess l = |H(Cb + cB)P|^2. With (4.2) and H_u positive definite the point is critical with positive semidefinite Hessian, and L = (1/2)|T|^2 exceeds the minimum by Lemma 4.2(c). QED

### 5.2 Countable patches

**Lemma 5.2.** Let X be a second countable real analytic manifold and f_1, ..., f_k real analytic functions on X. Then Sigma = {f_1 = ... = f_k = 0} is a union of countably many embedded analytic submanifolds of X, each contained in Sigma.

*Proof.* Induction on n = dim X; for n = 0 the points are the submanifolds. Cover X by countably many connected coordinate balls B. If all f_i vanish identically on B, then B is contained in Sigma. Otherwise some f = f_i is not identically zero on the connected set B, hence not identically zero near any point. Let p be in B with f(p) = 0. The Taylor series of f at p is non-zero, so there is a multi-index alpha of minimal order |alpha| >= 1 with D^alpha f(p) != 0. Write alpha = alpha' + e_j and g = D^{alpha'} f. Then g(p) = 0 by minimality and D_j g(p) != 0. Thus p lies in Z_{alpha',j} = {g = 0, D_j g != 0}, an embedded analytic hypersurface of B. There are countably many pairs (alpha',j). The set Sigma intersected with Z_{alpha',j} is the common zero set of f_1, ..., f_k restricted to the manifold Z_{alpha',j}, which has countably many components of dimension n - 1; apply the induction hypothesis. QED

**Lemma 5.3.** Let W* and O be as in Proposition 5.1. The set of non-strict points in O is a union of countably many connected embedded analytic submanifolds S of O, such that on each S the Hessian of L has constant rank and dim ker Hess L(q) > dim S for q in S.

*Proof.* In the chart, the non-strict points form the set N = {u = 0, (R)}, which is the common zero set of polynomial equations. For each k, the points of N at which all (k+1) minors of Hess L (in weight space, analytic in the chart) vanish form the common zero set Sigma_k of analytic equations on O. Apply Lemma 5.2 to Sigma_k and keep, in each submanifold, the open subset where some k minor is non-zero (finitely many choices of minor), then pass to connected components. The Hessian then has rank k exactly on each piece S.

At every point of N at most two of the four arrows a_1 = AD, a_2 = B, a_3 = C, a_4 = J are non-zero, so at least two vanish. For each of the six pairs {p,q} the set Z_pq = {a_p = a_q = 0} in S is a closed analytic subset, and S is the union of these six sets. If none were all of S, each would be nowhere dense in the connected analytic manifold S, by the identity theorem, and so would be their finite union, a contradiction. Hence two of the arrows vanish identically on S.

The tangent space of S at q lies in ker Hess L(q), by differentiating grad L = 0 along S. If A or J is one of the two vanishing arrows, the variation a (respectively j) alone, with all other variations zero, lies in the kernel by Proposition 5.1, and is not tangent to S since every tangent vector has a = 0 (respectively j = 0); such a variation exists because m, b_1, b_3 >= 1. Otherwise B = C = 0 identically on S; then Cb + cB = 0 for every variation, so the variation b alone (b_1, b_2 >= 1) lies in the kernel and is not tangent. In all cases dim ker > dim S, using that ker Hess L(q) = Dphi(q)^{-1} ker Hess L~ at a critical point. QED

**Corollary 5.4.** The set of all non-strict points of the weight space is covered by countably many patches S as in Lemma 5.3 (each non-strict point has a neighbourhood O as above; apply Lindelof's theorem).

## 6. The cubic test

From now on q is a non-strict point and W(t) a non-constant solution converging to q, with secant limit V (it exists by [T2]) and V-hat = Dphi(q)V. Write (j, a, b, c, h', p, v_z) for the components of V-hat in the blocks J, A, B, C, H, P, z; the u component is written v_u. Put

 U(b,c) = Cb + cB,    U_V = U(b_V, c_V),    sigma(t) = |W(t) - q|,

where b_V, c_V are the B and C components of V-hat. A start is *admissible* if it avoids the null sets of Lemma 3.2, Lemma 3.3, [T4] on all patches of Corollary 5.4, and those of Sections 8 and 9. For an admissible start the limit is a non-strict point or a global minimizer. Suppose the limit is a non-strict point. By [T4], V lies in K = ker Hess L(q) and C_V is positive semidefinite on K. So v_u = 0, and H(Cb_V + c_V B)P = 0.

**Lemma 6.1.** For x in K-tilde = Dphi(q)K, put x = (j_x, a_x, b_x, c_x, ...). Then

 C_V(Dphi(q)^{-1}x,Dphi(q)^{-1}x) = T(V-hat,x,x),

where T is the symmetrization of the cubic form

 p_3(x) = -<D, j U(b,c) a + J c b a + j c b A>

(the cubic terms of -<D, (J+j)(C+c)(B+b)(A+a)>) with T(V-hat,x,x) = Hess p_3(V-hat)[x,x]. Moreover K-tilde is a direct sum of subspaces on each of which the diagonal blocks of this Hessian vanish, so C_V positive semidefinite implies Hess p_3(V-hat) = 0 on K-tilde, that is T(V-hat, x, y) = 0 for all x, y in K-tilde.

*Proof.* Write X = Dphi(q)^{-1}x. Then D^3L(q)[V,X,X] = D^3L~(phi(q))[V-hat,x,x], since the gradient term vanishes and each term involving D^2phi pairs with a kernel vector in the Hessian. For x in K-tilde we have u = 0 and L~ = const + (1/2)|Psi|^2 - <D, Psi_11> + ..., with Psi_11 = JCBA. By Proposition 5.1 the first variation Psi_1 vanishes on K-tilde, so (1/2)|Psi|^2 has no cubic term. The cubic term of -<D, JCBA> is p_3. A cubic form p_3 = T(x,x,x)/6 has Hess p_3(V-hat)[x,x] = T(V-hat, x, x).

The polynomial p_3 is affine in each of j, c, b, a separately, so its Hessian vanishes on each individual slot. The kernel is K-tilde = K_j + K_a + K_bc + (free blocks), with K_bc = {(b,c) : H(Cb + cB)P = 0}. If J = A = 0, then p_3 = -<D, jUa>, and in the Hessian the only terms involve one of j, one of a and one of (b,c); so the diagonal blocks for the three subspaces vanish. If J != 0 then B = 0 and K_bc = {HCbP = 0} x {c free} is a product of a subspace of the b slot and the full c slot; if A != 0 then C = 0 and K_bc is the product of the full b slot and a subspace of the c slot. In these cases we use the four slots j, c, b, a separately. In each case the diagonal blocks vanish. A positive semidefinite form which vanishes on a vector annihilates it, so a positive semidefinite form with vanishing diagonal blocks vanishes. QED

Explicitly, write mu(j,c,b,a) = <D, j c b a>, a multilinear form. Then for x, y in K-tilde (and V for V-hat)

 T(V,x,y) = - sum of mu(.,.,.,.) over the 24 ways of placing V, x, y, in this order of choice, into three of the four slots (j,c,b,a) and the base value (J, C, B, A) into the remaining slot.      (6.1)

Thus a term survives only if the three slots that receive V, x, y receive non-zero variations. For x, y with few non-zero components, only a few of the 24 terms remain; this is used in the proof below.

**Proposition 6.2.** Suppose V lies in K and C_V is positive semidefinite. Then:
(a) If J != 0, then b_V = 0 and B = 0. If A != 0, then c_V = 0 and C = 0.
(b) If J = A = 0, then U_V = 0, and moreover
  (b1) if C != 0 and the middle variations are unconstrained (that is H(Cb + cB)P = 0 holds for all b, c, for instance if P or H is absent), then a = 0 for the A component of V-hat;
  (b2) if B != 0 and the middle variations are unconstrained, then j = 0.

*Proof.* (a) Let J != 0. Then B = 0, and the blocks j, c, b, a are free apart from HCbP = 0 on b. Take x with only c_x = gamma and y with only a_y = alpha non-zero. The only possible contributions are -<D,J gamma b_V alpha + j_V gamma B alpha>. The second vanishes since B = 0. Thus tr(alpha D J gamma b_V) = 0 for all alpha, gamma, forcing b_V = 0 by testing individual entries since DJ != 0. Independently, whenever A != 0 we have C = 0, so b is free even if J != 0. Take x supported on j and y on b. Then 0 = -<D,j_x c_V b_y A + j_x C b_y a_V> = -tr(AD j_x c_V b_y). Since AD != 0, individual entry tests give c_V = 0.
(b) Let J = A = 0. Take x with only j_x and y with only a_y. By (6.1), T(V,x,y) = -<D, j_x U_V a_y> = 0 for all j_x, a_y, so U_V = 0 (D invertible).
(b1) Let C != 0 and let (b,c) be free. Take x with only j_x and y with only (b_y,0). Then T(V,x,y) = -<D, j_x C b_y a_V> = 0 for all j_x, b_y. Thus C b_y a_V = 0 for every b_y. If a_V x != 0, choose y with Cy != 0 and a linear map b_y carrying a_V x to y. This contradicts C b_y a_V x = 0. Hence a_V = 0.
(b2) Let B != 0. Take x with only (0,c_x) and y with only a_y. Then T(V,x,y) = -<D, j_V c_x B a_y> = 0 for all c_x, a_y, so j_V = 0. QED

## 7. An energy identity and the middle symmetry

Keep the notation of Section 6. Let zeta(t) = phi(W(t)) be the solution in the chart, g(t) = grad L~(zeta(t)) the chart gradient and G(t) = |g(t)|. Since grad L(W) = Dphi(W)^T g, there are constants with c_1 G <= |grad L(W(t))| <= c_2 G for large t. Put E = Psi + w(u) - T,

 I = <E, Psi>,    e = L(W(t)) - L(q) > 0,

and let ell(t) = int_t^infinity |W'| be the remaining length; ell/sigma -> 1 by [T2].

**Lemma 7.1.** (a) <g_{X_i}, X_i> = I for i = 1, 2, 3, 4.
(b) e = I - (1/2)|Psi|^2 + (1/2)|u|^2 - <T,w> + (1/2)|w|^2.
(c) If V is in K, then |u| <= C G, |u| = o(sigma) and G = o(sigma).
(d) If V is in K, the estimate I(t) = o(sigma(t)) G(t) is impossible.

*Proof.* (a) Psi is linear in each X_i, so d/dlambda L~ at X_i -> lambda X_i is <E, Psi>.
(b) Expand (4.1) and subtract L(q) = (1/2)|T|^2.
(c) Put h(u) = |u|^2/2 - <T,w(u)> + |w(u)|^2/2. If r = 0 then u and w are absent and both bounds for u are automatic. Otherwise (4.1) gives grad_u L~ = grad h(u) + Dw(u)^T Psi on the u space with its induced metric. We have grad h(u) = Q_u u + O(|u|^2), where Q_u represents H_u and has smallest eigenvalue lambda > 0. Since Psi -> 0 and |Dw(u)| <= C|u|, we get |g_u| >= (lambda/2)|u| for large t, hence |u| <= C G. Next, u(t) = D_u phi(q)(W(t) - q) + O(sigma^2) = sigma(v_u + o(1)) + O(sigma^2) = o(sigma), since v_u = 0. Finally |grad L(W)| = |Hess L(q)(W - q) + O(sigma^2)| = sigma|Hess L(q) V + o(1)| + O(sigma^2) = o(sigma), because V is in ker Hess L(q).
(d) Suppose I <= eps(t) sigma G with eps -> 0. By (b),(c), e <= I + C|u|^2 <= eps(t) sigma G + C G o(sigma) = o(sigma) G. Now ell is strictly decreasing, since grad L does not vanish on a non-constant solution, and e is a function of ell with de/dell = |grad L|. Hence e(ell) <= eps'(ell) ell e'(ell) with eps' -> 0 as ell -> 0 (using sigma <= 2 ell and G <= C|grad L|). So d ln e/d ln ell >= 1/eps' -> infinity. Fix k. For ell <= ell_k, integrating gives e(ell) <= e(ell_k)(ell/ell_k)^k. On the other hand [T1] at q gives |grad L| >= c e^a with a in [1/2,1), so e' >= c e^a, (e^{1-a})' >= (1-a)c and e(ell)^{1-a} >= (1-a) c ell, that is e >= ((1-a)c ell)^{1/(1-a)}. Choosing k > 1/(1-a) contradicts the upper bound as ell -> 0. QED

**Lemma 7.2 (middle symmetry).** Let V be in K, A = J = 0 at q, and U_V = 0. Put S = im B, F_0 = ker C intersected with S^perp, E_3 = (im C)^perp, and let Pi_{F_0}, Pi_{E_3} be orthogonal projectors. Since U_V = 0, b_V maps ker B into ker C = S + F_0. Define

 b_f : ker B -> F_0,   x -> Pi_{F_0} b_V x;      c_f : F_0 -> E_3,   y -> Pi_{E_3} c_V y.

If c_f b_f = 0, then I(t) = o(sigma(t)) G(t), which is impossible by Lemma 7.1.

*Proof.* Let E_1 = (ker B)^perp, T_0 = (ker C)^perp. Define a linear map eta on the middle space by
 eta|_S: B x -> -b_V x for x in E_1 (B is an isomorphism of E_1 onto S);
 eta|_{F_0}: y -> (C|_{T_0})^{-1} Pi_{im C} c_V y (C is an isomorphism of T_0 onto im C);
 eta|_{T_0} = 0.
For large t put Theta_t = I + sigma(t) eta. The action (X_2, X_3) -> (Theta X_2, X_3 Theta^{-1}) leaves Psi, u and z unchanged, hence leaves L~ invariant. Let zeta'(t) be the point obtained from zeta(t) by it, with gradient g'. Differentiating L~(zeta') = L~(zeta) gives g'_{X_2} = Theta^{-T} g_{X_2}, g'_{X_3} = g_{X_3} Theta^T and equality of all other components. So |g'| <= C G and, writing B' = Theta X_2, C' = X_3 Theta^{-1},

 <g'_{X_2}, B'> = <g_{X_2}, X_2> = I.

Moreover, for each fixed matrix R on the middle space the curve ((I + tau R)B', C'(I + tau R)^{-1}) keeps L~ constant, so

 <g'_{X_2}, R B'> = <g'_{X_3}, C' R>.                                           (7.1)

Expand: X_2(t) = B + sigma b_V + o(sigma) and X_3(t) = C + sigma c_V + o(sigma), since phi is analytic and (W - q)/sigma -> V. Hence B' = B + sigma b' + o(sigma), C' = C + sigma c' + o(sigma) with b' = b_V + eta B and c' = c_V - C eta. We have:
 * On E_1, b' x = b_V x + eta B x = 0. On ker B, b' = b_V, with values in S + F_0.
 * On S: for s = B x with x in E_1, C eta s = -C b_V x = c_V B x = c_V s, using U_V = 0. So c' s = 0.
 * On F_0: C eta y = Pi_{im C} c_V y, so c' y = Pi_{E_3} c_V y = c_f y.
Let R be the orthogonal projector onto S + im b_f (a subspace of S + F_0, with S orthogonal to F_0). The image of b' lies in S + im b_f, because for x in ker B, b_V x = Pi_S b_V x + b_f x. Thus (I - R) b' = 0 and (I - R) B = 0, so (I - R)B' = o(sigma). Also C R = 0, since S + F_0 lies in ker C, and c' R = 0: c' vanishes on S, and on im b_f it equals c_f, and c_f b_f = 0. So C' R = o(sigma). By (7.1),

 I = <g'_{X_2}, B'> = <g'_{X_2}, R B'> + <g'_{X_2}, (I - R)B'> = <g'_{X_3}, C' R> + <g'_{X_2}, (I - R) B'> = o(sigma) G.

QED

## 8. Exclusion of the remaining directions

Throughout this section q is a non-strict point, W(t) a non-constant solution converging to q with secant limit V in K, and C_V positive semidefinite on K (this holds for admissible starts, by [T4] and Corollary 5.4). We exclude active ends in Proposition 8.1 and certain absent-block cases in Proposition 8.3. When A = J = 0 and (6.2) holds, Proposition 8.7 gives exclusion outside a null set. The remaining possibilities are treated in Sections 9 and 10. The notation is that of Section 6.

**Proposition 8.1 (an active end is non-zero).** If J != 0 or A != 0 at q, the situation is impossible.

*Proof.* If J != 0, Proposition 6.2(a) gives B = 0 and b_V = 0, so X_2(t) = B + sigma b_V + o(sigma) = o(sigma). By Lemma 7.1(a), I = <g_{X_2}, X_2>, so |I| <= G |X_2| = o(sigma) G, impossible by Lemma 7.1(d). If A != 0 and J = 0, Proposition 6.2(a) gives C = 0 and c_V = 0, so X_3 = o(sigma) and I = <g_{X_3}, X_3> = o(sigma) G, impossible. QED

From now on A = J = 0 at q, and then U_V = 0 by Proposition 6.2(b).

**Lemma 8.2 (bounds when an end is absent).** Let K_t = X_3(t) X_2(t) and suppose A = J = 0. Then |J K_t| + |K_t A| = O(G), where J, A denote the current values X_4's first block row and the first block column of X_1. If P is absent then |Psi| = O(G); if H is absent then |Psi| = O(G).

*Proof.* Write X_1 = [A P], X_4 = [J; H] with the current values. By (4.1) and the gradient formulas, g_A = (X_4 K_t)^T E_{:,+} where E_{:,+} = X_4 K_t A + w_{:,+} - [D; 0], and g_J = E_{+,:}(K_t X_1)^T with E_{+,:} = J K_t X_1 + w_{+,:} - [D 0]. Hence

 g_A = -K_t^T J^T D + K_t^T X_4^T X_4 K_t A + (X_4 K_t)^T w_{:,+},
 g_J = -D (K_t A)^T + J K_t X_1 X_1^T K_t^T + w_{+,:}(K_t X_1)^T.

By Lemma 7.1(c), |w| <= C|u|^2 <= C G^2. Put t_min = min_{1 <= i <= m} t_i > 0, the least singular value of D. The singular value bound gives |DZ| >= t_min |Z| and |ZD| >= t_min |Z| whenever defined. Hence

 t_min |J K_t| <= G + C|K_t||K_t A| + C G^2,    t_min |K_t A| <= G + C|K_t||J K_t| + C G^2.

K_t -> CB = 0, so adding the two and absorbing gives |J K_t| + |K_t A| = O(G). If P is absent, Psi = X_4 K_t A, and if H is absent, Psi = J K_t X_1. QED

**Proposition 8.3 (an unused end is absent).** Suppose A = J = 0, one of P, H is absent, and B != 0 or C != 0. Then the situation is impossible.

*Proof.* Since P or H is absent, H(Cb + cB)P = 0 for all b, c, so the middle variations are unconstrained. By Lemma 8.2, |Psi| = O(G), and G = o(sigma) by Lemma 7.1(c). Suppose C != 0. By Proposition 6.2(b1), a_V = 0, so A(t) = o(sigma). Now I = <g_{X_1}, X_1> = <g_A, A> + <g_P, P>, and g_P = (X_4 K_t)^T E_{:,-} with E_{:,-} = Psi_{:,-} + w_{:,-} (the columns of T vanish there) and Psi_{:,-} = X_4 K_t P. So <g_P,P> = |Psi_{:,-}|^2 + <w_{:,-}, Psi_{:,-}> = O(G^2) = o(sigma) G. Also |<g_A,A>| <= G o(sigma). Hence I = o(sigma) G, impossible. If C = 0 then B != 0, and by Proposition 6.2(b2) j_V = 0, so J(t) = o(sigma). Then I = <g_{X_4}, X_4> = <g_J, J> + <g_H, H> with <g_H,H> = |Psi_{-,:}|^2 + <w_{-,:}, Psi_{-,:}> = O(G^2), and again I = o(sigma) G. QED

### 8.4 The middle pairs

Let beta = rank B and gamma = rank C. Put

 Uc = Uc(B,C) = {C beta' + gamma' B : beta', gamma' arbitrary of the sizes of b, c},

a space of b_3 x b_1 matrices; the map (b,c) -> U(b,c) = Cb + cB of Section 6 takes values in Uc and is onto Uc.

**Lemma 8.4.** Let CB = 0.
(a) Uc = {Y : Y(ker B) in im C}, and dim Uc = b_3 beta + (b_1 - beta) gamma.
(b) The set R_{beta,gamma} of pairs (B,C) of the given sizes with CB = 0, rank B = beta, rank C = gamma is an embedded analytic submanifold. It is a single orbit of G = GL(b_1) x GL(b_2) x GL(b_3) acting by (B,C) -> (g_2 B g_1^{-1}, g_3 C g_2^{-1}), and its tangent space at (B,C) is {(eta_2 B - B eta_1, eta_3 C - C eta_2)}.
(c) For every tangent vector (b,c) of R_{beta,gamma}: Cb + cB = 0, and b maps ker B into S = im B. Hence in the notation of Lemma 7.2, b_f = 0 for such (b,c) and c_f b_f = 0.

*Proof.* (a) A matrix Cbeta' + gamma'B maps ker B into im C. Conversely, if Y maps ker B into im C, define gamma' on S = B(E_1), E_1 = (ker B)^perp, by gamma'(Bx) = Yx for x in E_1 (and 0 on S^perp), so Y - gamma'B vanishes on E_1 and maps ker B into im C. Choose beta' with C beta' = Y - gamma'B on ker B (C maps onto im C) and beta' = 0 on E_1. The dimension counts the free values of Y on E_1 (b_3 beta) and of Y on ker B in im C ((b_1 - beta) gamma).
(b) Let (B_0,C_0) be in the set. Choose a beta x beta invertible minor of B_0, rows I, columns I'. Near B_0 the matrices B of rank beta are those whose Schur complement with respect to this minor vanishes, an analytic graph over the entries in the rows I or columns I'. For such B the columns I' span im B, so CB = 0 iff C B_{.,I'} = 0. Choose E, a b_2 x (b_2 - beta) matrix of columns of the identity, with S(B) = [B_{.,I'} | E] invertible near B_0. Then CB = 0 iff C S(B) = [0 | C'] with C' = CE, that is C = [0 | C'] S(B)^{-1}. The rank of C is that of C', and again the matrices C' of rank gamma form an analytic graph over free entries near C_0'. Thus near (B_0,C_0) the set is the image of an analytic injective immersion of the free entries with analytic inverse: it is an embedded analytic submanifold. For transitivity, choose for a second pair (B',C') of the same ranks: an isomorphism g_1 of E_1 onto E_1' and of ker B onto ker B'; then g_2 on S by B' g_1 (B|E_1)^{-1}; any isomorphism g_2 of T_0 = (ker C)^perp onto T_0' and of the remaining parts of the middle space; then g_3 on im C by C' g_2 (C|T_0)^{-1}, and any extension. The orbit map G -> R is smooth, onto, and of constant rank by equivariance; a map of constant rank onto a manifold is a submersion (otherwise the image would be null by Sard's theorem). So the tangent space is the image of the Lie algebra, as stated.
(c) For (b,c) = (eta_2 B - B eta_1, eta_3 C - C eta_2) we get Cb + cB = C eta_2 B - CB eta_1 + eta_3 CB - C eta_2 B = 0. For x in ker B, b x = -B eta_1 x lies in S. QED

### 8.5 The case in which the cubic vanishes

Assume now A = J = 0 at q, so that U_V = 0, and assume

 Y in Uc and H Y P = 0  imply  Y = 0.                                           (6.2)

(Condition (6.2) holds when B = C = 0, since then Uc = {0}.) Then ker Hess L~(q) = {du = 0, U(b,c) = 0} =: K-tilde, because HUP = 0 forces U = 0, and by Lemma 6.1 the cubic form p_3 vanishes identically on K-tilde: p_3 = -<D, jUa> since J = A = 0, and U = 0 there.

Let N_q be the set of points of the chart near q with u = 0, A = J = 0, (B,C) in R_{beta,gamma}, and P, H, z arbitrary. By Lemma 8.4 it is an embedded analytic submanifold; by Proposition 5.1 it consists of non-strict points; near q the condition (6.2) holds on it (it is open: Uc has constant dimension on R_{beta,gamma} and the map Y -> HYP on Uc is injective on an open set). On N_q the Hessian has rank dim u + dim Uc, since (b,c) -> H U(b,c) P maps onto H Uc P, injectively on Uc.

**Proposition 8.5.** There are analytic coordinates (v, z~, xi) near q, centred at q, in which N_q = {v = 0, xi = 0}, with Theorem 2.1 applicable at every point of N_q near q, with l = 4, in the following sense. Write 𝒢 = K-tilde. There is a surjective linear map Lambda: 𝒢 -> R^k (k = dimension of xi) whose kernel is the tangent space of N_q projected to 𝒢, and a quartic polynomial 𝒫 on 𝒢 depending only on the (j,a,b,c) components, such that P_{z~_0}(Lambda w) = 𝒫(w) for w in 𝒢, where

 𝒫(w) = min over Y in Uc of { (1/2)|H(N + Y)P|^2 - <D, j (N + Y) a> },    N = c b.        (7)

The solution's secant satisfies Dphi'(q)V = (0, *, Lambda V-hat).

*Proof.* Write the chart coordinates as x = (s, y) with y in the stiff space 𝒮 = (u space) + Y_c, where Y_c is a fixed linear complement to K^0 = {U(b,c) = 0} in the space of pairs (b,c), and s in the slow space 𝒢 = (z, j, a, p, h') + K^0. The map U restricted to Y_c is an isomorphism onto Uc. By Proposition 5.1, Hess L~(q) vanishes on 𝒢 and on mixed pairs of 𝒮 and 𝒢, and on 𝒮 it equals H_u (+) |H U(y) P|^2, positive definite by (6.2). By the implicit function theorem there is an analytic y*(s) near 0 with grad_y L~(s,y*(s)) = 0 and y* = O(|s|^2) (the gradient L~_y(s,0) is O(|s|^2) because the mixed Hessian vanishes). Put v = y - y*(s) and f(s) = L~(s,y*(s)) - L~(q); then U_v(0,s) = 0, U_vv > 0, and U(0,s) = f(s) in the notation of Theorem 2.1.

Every point q' of N_q near q is critical, so its stiff coordinate is y*(s(q')), that is v = 0. Its Hessian has rank dim 𝒮, equal to the rank of L~_yy, so the Schur complement f_ss(s') = L~_ss - L~_sy L~_yy^{-1} L~_ys vanishes; hence for e in 𝒢 the vector E~ = (e, Dy*(s') e) satisfies Hess L~(q') E~ = (f_ss e, 0) = 0, so E~ is in ker Hess L~(q'). The tangent space of N_q at q' lies in this kernel, and its projection to 𝒢 is injective on it since the kernel meets 𝒮 only in 0 (L~_yy > 0). So N_q is the graph of y* over a submanifold N' = projection of N_q, embedded in 𝒢; by an analytic change of slow coordinates psi: 𝒢 -> 𝒢 (psi(0) = 0) the set N' becomes {xi = 0}, z~ being the remaining coordinates. Lambda is the xi component of Dpsi(0); its kernel is T N'.

On N', f = 0 and grad f = 0. We claim D^3 f(s')[e,e,e] = 0 for all e in 𝒢. Put c(t) = (s' + te, y*(s' + te)). Then d^3/dt^3 L~(c(t)) at 0 equals D^3 L~(q')[E~,E~,E~] + 3 D^2 L~(q')[c'', E~] + DL~(q')[c'''], and the last two terms vanish since q' is critical and E~ is in the kernel. The cubic term on the kernel at q' is -<D, jUa> with U = 0 on ker Hess L~(q') by (6.2) at q' and Lemma 6.1, as A = J = 0 at q'. Together with f = f_s = f_ss = 0 on N', this shows that in the coordinates (z~, xi) all xi derivatives of f of order at most 3 vanish at (z~,0) (the chain rule terms contain Df, D^2 f or D^3 f of the form just shown). By Taylor's formula f(z~,xi) = P_{z~}(xi) + O(|xi|^5), uniformly on compact sets, with P_{z~}(xi) = (1/24) D_xi^4 f(z~,0)[xi^4], a quartic with smooth coefficients. Thus the coordinate and Taylor hypotheses of Theorem 2.1 hold with l = 4 at each nearby base point. The j and a directions are in 𝒢 and independent modulo T N' since J and A vanish identically on N_q. Hence k >= m(b_1 + b_3) > 0. The negative-eigenvalue hypothesis is imposed only on the directions tested in Corollary 2.2.

For the identification of the quartic note that all derivatives of f of order at most 3 vanish at the centre, so the fourth order Taylor polynomial of f at 0 in the coordinates (z~,xi) is P_{z~_0}(xi), and the fourth order Taylor polynomial of f in the slow coordinates s is therefore P_{z~_0}(Lambda s). Hence for w in 𝒢 we have f(tw) = t^4 P_{z~_0}(Lambda w) + O(t^5). We compute f(tw) directly. By the a priori bound y*(tw) = O(t^2), put y = t^2 eta with eta bounded. Write w = (j,a,p,h',b,c,v_z), eta = (eta_u, (beta_y, gamma_y)) and Y = U(beta_y, gamma_y) in Uc (this ranges over Uc). Then B_t = B + t b + t^2 beta_y, C_t = C + t c + t^2 gamma_y, so, using U(b,c) = 0 and CB = 0, C_t B_t = t^2 (N + Y) + O(t^3) with N = cb. With J_t = t j, A_t = t a, H_t = H + t h', P_t = P + t p, the blocks of Psi are: Psi_22 = t^2 H(N+Y)P + O(t^3), Psi_12 = O(t^3), Psi_21 = O(t^3), Psi_11 = t^4 j(N+Y)a + O(t^5). Since u = t^2 eta_u, the u part contributes t^4 H_u(eta_u)/2 + O(t^5), and its coupling to the rest is of higher order. So

 L~(q + (tw, t^2 eta)) - L~(q) = t^4 { (1/2) H_u(eta_u) + (1/2)|H(N+Y)P|^2 - <D, j(N+Y)a> } + O(t^5)

uniformly for bounded eta. The braces are strictly convex in eta, with minimum at eta_u = 0 giving (7). Let Q_w(eta) denote the braces and eta_0 their unique minimizer. Shrink to a product neighbourhood with convex y-fibres on which L~_yy is positive definite. For t small and nonzero both y*(tw) and t^2 eta_0 lie in the same fibre. By stationarity and convexity the first has loss at most that of the second. Write eta_t = y*(tw)/t^2, which stays bounded. The expansion at eta_t and at eta_0 gives

t^4 Q_w(eta_0) - C|t|^5 <= t^4 Q_w(eta_t) - C|t|^5 <= f(tw) <= t^4 Q_w(eta_0) + C|t|^5,

using a common bound for the errors. Dividing by t^4 and taking the limit proves (7).

The secant: V-hat lies in K-tilde = 𝒢 (no stiff part), and the new coordinates are v = y - y*(s), slow part psi(s); since y = 0 and Dy*(0) = 0, Dphi'(q)V = (0, Dpsi(0) V-hat), whose xi component is Lambda V-hat. QED

**Lemma 8.6.** Let w_V = (j_V, a_V, b_V, c_V). If Hess 𝒫(w_V) is positive semidefinite on 𝒢, then c_V b_V is in Uc; equivalently c_f b_f = 0 in the notation of Lemma 7.2.

*Proof.* By (6.2) the expression |HYP| is a norm on Uc. For fixed N let Y_0 minimize |H(N+Y)P|^2 over Y in Uc and put R = N + Y_0, so <H R P, H Y' P> = 0 for all Y' in Uc. For Y = Y_0 + Y' the function in (7) equals (1/2)|HRP|^2 + (1/2)|HY'P|^2 - <D,jRa> - lambda_{j,a}(Y'), where lambda_{j,a}(Y') = <D, jY'a>. Minimizing over Y' gives

 𝒫 = (1/2)|HRP|^2 - <D,jRa> - (1/2) ||lambda_{j,a}||_*^2,

the dual norm being taken with respect to |HY'P| on Uc. Here R depends on (b,c) only, and lambda_{j,a} is bilinear in (j,a). Vary j alone by delta j: the term -<D,jRa> is linear in j, so the second derivative is -||lambda_{delta j, a_V}||_*^2. Positive semidefiniteness forces lambda_{delta j, a_V} = 0 for all delta j, that is <D, delta j Y a_V> = 0 for all Y in Uc, and in the same way (varying a alone) lambda_{j_V, delta a} = 0 for all delta a. Then lambda_{j_V,a_V} = 0 as well. Now vary (delta j, delta a): the second mixed derivative of 𝒫 at w_V is -<D, delta j R delta a> - <lambda_{delta j, a_V}, lambda_{j_V, delta a}> - <lambda_{j_V,a_V}, lambda_{delta j, delta a}> = -<D, delta j R delta a>. The form on (delta j, delta a) has both pure blocks zero, so positive semidefiniteness forces the mixed block to vanish: <D, delta j R delta a> = 0 for all delta j, delta a. Since D is invertible, R = 0, so N = -Y_0 is in Uc.

Now N_V = c_V b_V is in Uc iff N_V(ker B) is contained in im C (Lemma 8.4(a)). For x in ker B write b_V x = s + y with s in S, y = b_f x in F_0 (Lemma 7.2). Then c_V s = c_V B x' = -C b_V x' is in im C for s = B x', since U_V = 0, so N_V x = c_V s + c_V y has E_3 component c_f b_f x. Thus N_V in Uc iff c_f b_f = 0. QED

**Proposition 8.7.** Assume A = J = 0 at q, (6.2) holds, V is in K and C_V is positive semidefinite. Outside a null set of starts this is impossible.

*Proof.* Let O be a neighbourhood as in Proposition 5.1, beta, gamma integers, and let S_{O,beta,gamma} be the set of points of O with u = 0, A = J = 0, (B,C) in R_{beta,gamma} and (6.2). It is an open subset of the embedded submanifold of Section 8.5, consisting of non-strict points. By Proposition 8.5, every point of S_{O,beta,gamma} has a chart satisfying the assumptions of Theorem 2.1 with base S_{O,beta,gamma} locally, so Corollary 2.2 applies to this base. Fix the countable family of open charts O in the proof of Corollary 5.4. Use each chart throughout the analysis at its points, with coordinates translated at the point when necessary. In each O form all the finitely many sets S_{O,beta,gamma} above, dropping empty ones. Apply Corollary 2.2 separately to each set and take the countable union of the exceptional sets. This suffices for Section 10, where we choose any one of these O containing the limit. By Corollary 2.2, outside a null set either Lambda V-hat = 0 or Hess P_{z~_0}(Lambda V-hat) has no negative eigenvalue. Suppose Lambda V-hat = 0. Then V-hat projects into the tangent space of N', so j_V = a_V = 0 and (b_V, c_V) is tangent to R_{beta,gamma}; by Lemma 8.4(c), c_f b_f = 0. Suppose Hess P_{z~_0}(Lambda V-hat) is positive semidefinite. Since 𝒫 = P o Lambda, Hess 𝒫(V-hat) = Lambda^T Hess P(Lambda V-hat) Lambda is positive semidefinite, so c_f b_f = 0 by Lemma 8.6. In both cases Lemma 7.2 gives I = o(sigma) G, impossible by Lemma 7.1(d). QED

## 9. Product rank zero

**Lemma 9.1.** Let k = max(0, d_2 - d_1 - d_3). There is a null set Z_2 of starts outside which the following holds: if the limit q has product rank 0, A = J = 0 at q, and U_V = 0, then c_f b_f = 0 (so Lemma 7.2 excludes the situation).

*Proof.* The matrix D_2 = W_3^T W_3 - W_2 W_2^T is conserved (Lemma 3.1) and is a polynomial in the weights. Choose the weights with W_3^T W_3 = diag(I_a, 0) and W_2 W_2^T = diag(0, I_c, 0), a = min(d_3,d_2), c = min(d_1, d_2 - a). Then D_2 = diag(I_a, -I_c, 0) has rank a + c = min(d_2, d_1 + d_3) = d_2 - k. So some minor of size d_2 - k of D_2 is a nonzero polynomial, and the set Z_2 of starts at which all these minors vanish is null. Outside Z_2 the nullity of D_2(W(0)) is at most k, and it is at least k, since D_2 = (positive semidefinite of rank at most d_3) - (positive semidefinite of rank at most d_1) has rank at most d_1 + d_3.

Let N(t) = {v : W_2(t)^T v = 0 and W_3(t) v = 0}. For fixed v in N(0) put a(t) = W_2(t)^T v, b(t) = W_3(t) v. Then a' = -W_1 E^T W_4 b and b' = -W_4^T E W_1^T a, a linear system with continuous coefficients and zero initial data, so a = b = 0 for all t, and v is in N(t) for all t and in N(q) by continuity. Also N(t) is contained in ker D_2, because D_2 v = W_3^T W_3 v - W_2 W_2^T v = 0 for v in N(t). Now dim N(0) >= (d_2 - d_1) + (d_2 - d_3) - d_2 = d_2 - d_1 - d_3, hence N(0) = N(q) = ker D_2(0) when the nullity is k.

Now let q have product rank 0. In the frames of Lemma 4.1 the chart is X_i = W_i (after the fixed orthogonal frame changes), so B = X_2, C = X_3 and F_0 = ker C intersected with (im B)^perp = ker X_3 intersected with ker X_2^T, which is N(q) in these frames. For v in N(q), v^T X_2(t) = 0 for all t, hence v^T b_V = 0, so the F_0 component of b_V vanishes: b_f = 0. QED

## 10. Proof of Theorem 1 and Proposition 1.2

Part (a) is Lemma 3.2 and part (b) is Lemma 4.2(a). For (c) and Proposition 1.2 we remove from the starts the following null sets: the stationary starts (Lemma 3.2), the starts converging to strict saddles (Lemma 3.3), the set Z_2 of Lemma 9.1, the countably many null sets of [T4] on the patches of Corollary 5.4, and the countably many null sets of Proposition 8.7. Let W(0) be a remaining start. Its solution converges to a critical point q (Lemma 3.2), which is not a strict saddle. Suppose q is not a global minimizer; then q is a non-strict point. The solution is non-constant, with secant limit V ([T2]). Each patch of Corollary 5.4 is embedded in an open chart domain and hence in the whole weight space. Take U = R^N in [T4]. By Lemma 5.3 and Proposition 5.1 the rank, dimension and positivity hypotheses hold. Our nonconstant solution belongs to Omega(S) for any such patch S containing q. Hence V in K = ker Hess L(q) and C_V is positive semidefinite on K.

If J != 0 or A != 0 at q this is impossible by Proposition 8.1. So A = J = 0 and U_V = 0 (Proposition 6.2(b)). If the product rank r of q is 0, then c_f b_f = 0 by Lemma 9.1, which is impossible by Lemma 7.2. Let r >= 1. If (6.2) holds, this is impossible by Proposition 8.7. So (6.2) fails, hence B != 0 or C != 0 (if B = C = 0 then Uc = {0}). If P or H is absent, this is impossible by Proposition 8.3. Hence both P and H are present, that is d_0 >= rho + 1 and d_4 >= rho + 1. Finally if c_f b_f = 0 this is impossible by Lemma 7.2, so c_f b_f != 0. This requires ker B != 0, F_0 != 0 and E_3 != 0, that is b_1 > beta, b_2 - beta - gamma >= 1 (F_0 has dimension b_2 - gamma - beta since im B is contained in ker C), and b_3 > gamma. With b_i = d_i - r and beta + gamma >= 1 this gives all the assertions of Proposition 1.2, including 1 <= r < rho (r < R_* <= rho).

To see that this cannot happen outside the exceptional widths, suppose it happens. Then rho >= r + 1 >= 2, d_0, d_4 >= rho + 1, and beta + gamma >= 1. If beta = 0 then gamma >= 1 and d_1 >= r + 1 >= 2, d_2 >= r + gamma + 1 >= 3, d_3 >= r + gamma + 1 >= 3, so (d_1,d_2,d_3) >= (2,3,3). If beta >= 1 then d_1 >= r + beta + 1 >= 3, d_2 >= r + beta + gamma + 1 >= 3, d_3 >= r + gamma + 1 >= 2, so (d_1,d_2,d_3) >= (3,3,2). Thus the widths are exceptional. This proves Theorem 1(c), and Proposition 1.2 holds for all widths. QED

## References

[1] S. Lojasiewicz, Une propriete topologique des sous-ensembles analytiques reels, in: Les Equations aux Derivees Partielles, CNRS, Paris, 1963.
[2] K. Kurdyka, T. Mostowski, A. Parusinski, Proof of the gradient conjecture of R. Thom, Ann. of Math. 152 (2000), 763-792.
[3] M. Shub, Global Stability of Dynamical Systems, Springer, 1987.
[4] C. Eckart, G. Young, The approximation of one matrix by another of lower rank, Psychometrika 1 (1936), 211-218; L. Mirsky, Symmetric gauge functions and unitarily invariant norms, Quart. J. Math. Oxford 11 (1960), 50-59.
[5] Gradient flow of a three-layer linear network: almost every start converges to a global minimizer (Theorem 3.6 and Lemma 3.1 there, quoted in Section 2.1).

