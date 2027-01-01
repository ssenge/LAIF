# Cyclic coordinate descent on smooth convex functions: proofs

## Setting and statements

f is convex on a finite-dimensional space with p blocks of variables, and its gradient in block i is L_i-Lipschitz in this block. A cycle takes for i = 1, ..., p the step x_i <- x_i - grad_i f(x)/L_i. After the scaling x_i -> sqrt(L_i) x_i all L_i are 1, and distances are measured in the norm with weights L_i. x_k is the point after k cycles, x* a minimizer, f* the minimum, and |x_0 - x*| <= R. S(p,K) is the supremum of f(x_K) - f* over all such f and x_0.

- **Theorem 1 (upper bound, all p, K >= 1, any blocks).** S(p,K) <= (p R^2/2) (1+K)^(-1/(4p+1)).
- **Theorem 2 (lower bound, p >= 600, K >= 1, single variables).** S(p,K) >= 5e-5 p R^2 min(1, (e^(sqrt(p)/26) - 1)/K). The same holds for exact minimization over each coordinate.
- **Theorem 3 (bounded distances).** If |x_k - x*| <= D for k = 0, ..., K-1, then f(x_K) - f* <= 2 p^2 D^2/(K+4p). For p >= 20 and K >= p^2 there is a quadratic function whose level set {f <= f(x_0)} has radius D about x* and f(x_K) - f* >= 0.0016 p^2 D^2/K.

**Corollary.** S(p,K) has the exact order p R^2 for p >= 600 and K <= e^(sqrt(p)/26) - 1, since f(x_0) - f* <= p R^2/2. There are no constants C, a and b > 0, independent of p, with S(p,K) <= C p^a R^2/K^b for all p and K: for K = floor(e^(sqrt(p)/26) - 1) the left side is at least 5e-5 p R^2, and the right side tends to 0. If S(p,K) <= A(p) R^2/K for all K, then A(p) >= 5e-5 p (e^(sqrt(p)/26) - 1).

**Remark (Theorem 3 and known bounds).** For single variables and twice differentiable f, a bound of order p^2 R_0^2/K with the radius R_0 of the level set of x_0 is [2, Theorem 3.1]. If the distance D is bounded only for k = 1, ..., K, as in [1, Theorem 2.1], start the recursion at k = 1: then f(x_K) - f* <= 2 p^2 D^2/(K-1+4p). In the unscaled norm with distance D_0 one has D^2 <= L_max D_0^2, so the bound is 2 p^2 L_max D_0^2/(K+4p), without the ratio L_max/L_min.

## Common facts
(F1) For a point x, a block i and a step h in block i: |grad_j f(x+h) - grad_j f(x)| <= |h| for every block j. Proof: mollify f; the mollified function is smooth, convex,
with the same block constants. Its Hessian is positive semidefinite with diagonal blocks of norm <= 1, so the off-diagonal blocks have norm <= 1. Integrate, let the mollifier shrink.
(F2) Likewise the whole Hessian has norm <= p, so f(x) - f* <= p|x-x*|^2/2.
(F3) Let d_k = x_(k+1) - x_k with blocks d_(k,i). Each step lowers f by at least |d_(k,i)|^2/2, so f(x_k) - f(x_(k+1)) >= |d_k|^2/2.
(F4) |grad f(x_k)| <= p |d_k|. Proof: the gradient used in step i is -d_(k,i), and by F1 it differs from grad_i f(x_k) by at most sum_(j<i) |d_(k,j)|. So
|grad_i f(x_k)| <= sum_(j<=i) |d_(k,j)| <= sqrt(i) |d_k|; sum the squares: p(p+1)/2 <= p^2.

## Proof of Theorem 1 and of the upper half of Theorem 3
Let delta_k = f(x_k) - f*; assume all are positive. Let D_0 = R, D_(k+1) = D_k + |d_k|, so |x_k - x*| <= D_k. Convexity and F4: delta_k <= p |d_k| D_k. (1)
With s = |d_k|/D_k, F3 and (1) give delta_(k+1) <= delta_k (1 - s/(2p)), and D_(k+1) = D_k (1+s). As (1 - s/(2p)) (1+s)^(1/(2p)) <= e^(-s/(2p)) e^(s/(2p)) = 1, the product
delta_k D_k^(1/(2p)) does not increase. Hence D_k <= R (delta_0/delta_k)^(2p). By F3 and (1),

delta_k - delta_(k+1) >= delta_k^2/(2 p^2 D_k^2) >= delta_k^2 (delta_k/delta_0)^(4p)/(2 p^2 R^2).

Put y_k = delta_k/delta_0, N = 4p+1, c = delta_0/(2p^2R^2): y_(k+1) <= y_k (1 - c y_k^N), so y_(k+1)^(-N) >= y_k^(-N) (1 + N c y_k^N) = y_k^(-N) + N c.
Thus y_K <= (1+NcK)^(-1/N), and Nc >= 2 delta_0/(pR^2). So delta_K <= delta_0 (1 + 2 delta_0 K/(pR^2))^(-1/N). This increases with delta_0, and delta_0 <= pR^2/2 by F2. QED

If |x_k - x*| <= D for k < K, use D for D_k: 1/delta_(k+1) >= 1/delta_k + 1/(2p^2D^2), and 1/delta_0 >= 2/(pD^2) = 4p/(2p^2D^2). So delta_K <= 2p^2D^2/(K+4p). QED

## Proof of Theorem 2

In this section p >= 600.

**Idea.** One variable u reacts fast. The other two, v = (a,y), then move by a rotated gradient: along the level curve of a convex function psi, with an energy loss of only order 1/p per
unit of work. On a level curve that opens like a wide cone the iterate runs far away, and the gradient falls about like 1/distance.

**The function psi.** Let q > 0, T = e^q - 1, and for 0 <= r <= T: m(r) = 1 - ln(1+r)/q in [0,1], W(r) = 1 + r - ln(1+r). W is increasing, and ln x <= x/e gives W(r) >= (1-1/e)(1+r).
Let psi0(a,y) = max(0, max_r (y - m(r)a)/W(r)). It is convex, and its gradients lie in the convex hull of 0 and the (-m,1)/W, so they have norm <= sqrt 2.
psi0 >= 0 = psi0(0,0). Let eta = 1/200 and psi(v) = min_z psi0(z) + (eta/2)|v-z|^2 (Moreau envelope): convex, gradient eta-Lipschitz, psi >= 0 = psi(0).
With z the minimizing point, g = grad psi(v) = eta(v-z) is a subgradient of psi0 at z, and psi(v) = psi0(z) + |g|^2/(2 eta).

(P) *If psi0(z) > 0, then -g_y <= g_a <= 0, so |g| <= sqrt2 g_y. If also psi0(z) <= Delta and 0 <= a <= q Delta T, then g_y <= 1/W(a/(q Delta)).*
Proof. g is a convex combination of (-m(r),1)/W(r) over the maximizing r; this is the first claim. So z_a = a - g_a/eta >= a. The r-derivative of N/W, N = z_y - m z_a, is
(z_a/q - r N/W)/((1+r)W), since m' = -1/(q(1+r)) and W' = r/(1+r). At a maximizing r, N/W = psi0(z). If r = 0 then z_a <= 0, so a = 0. If 0 < r < T then
r = z_a/(q psi0(z)) >= a/(q Delta). If r = T then r >= a/(q Delta) by assumption. W is increasing. QED

**The function f.** theta_j = 2 pi j/p, b_j = (cos theta_j, -sin theta_j)/sqrt2 for all integers j (so b_0 = b_p), u = sum x_j/sqrt2, v = sum x_j b_j, f(x) = u^2/2 + lambda psi(v), 0 < lambda <= 1.
f is convex, and its second derivative along x_j is at most 1/2 + eta/2 <= 1. f >= 0 = f(0). Step j is: t_j = u/sqrt2 + <b_j,g>, u -= t_j/sqrt2, v -= t_j b_j. From now on g = lambda grad psi.
Start at v_0 = (0, 2000), and u_0 with t_1 = 0, so |u_0| <= |g| <= sqrt2 lambda. As sum b_j = 0, sum b_j b_j^T = (p/4) I, sum 1/2 = p/2, the shortest x_0 with these values has

R^2 = |x_0|^2 = 2u_0^2/p + 4*2000^2/p <= (1.6e7 + 4)/p, with x* = 0.

This gives one value of R. For other values replace f by c^2 f(x/c): the constants 1 stay, and R and all iterates are multiplied by c.

**Lemma 1 (small steps).** Let eps = |b_(j+1) - b_j| = sqrt2 sin(pi/p) <= 4.443/p. With g_j the gradient after step j, |t_(j+1)| <= 3 eps |g_j| always.
Proof. t_(j+1) = t_j/2 + <b_(j+1)-b_j, g_j> + <b_j, g_j - g_(j-1)>. The last term is -kappa t_j with 0 <= kappa <= eta/2 (mean Hessian of lambda psi along b_j), so
|t_(j+1)| <= |t_j|/2 + eps|g_j|. Also |g_j| >= |g_(j-1)| - eta|t_j|/sqrt2 >= (1 - 2.13 eta eps)|g_(j-1)| >= 0.75|g_(j-1)|. By induction |t_(j+1)| <= (1.5/0.75 + 1) eps |g_j|. QED

**Lemma 2 (one cycle, p >= 600).** Let g be the gradient at the start of the cycle and E, E' the values of f at its start and end.
(i) Within the cycle |g_j - g| <= 0.05|g|: with G = max|g_j|, the change is at most p (eta/sqrt2) 3 eps G <= 0.0472 G, so G <= 1.05|g|.
(ii) E - E' <= 200|g|^2/p. By convexity a step lowers f by at most t_j * t_j, and p (3 eps 1.05|g|)^2 <= 196|g|^2/p.
(iii) If -g_y <= g_a <= 0 then 1.6|g| <= a' - a <= 4|g|.
Proof of (iii). Let s_j = t_j - 2<b_j - b_(j-1), g>. By the recursion s_(j+1) = s_j/2 + <(b_j-b_(j-1)) - (b_(j+1)-b_j), g> + e_j, where
|e_j| <= (eta/2)(3.15 eps)|g| + 0.05 eps|g| <= 0.058 eps|g|, and the second difference of b has norm sqrt2 eps^2. Since |s_1| <= 5 eps|g|,
sum|s_j| <= 2|s_1| + 2p(0.058 eps + sqrt2 eps^2)|g| <= (0.075 + 0.516 + 0.094)|g|. So v' - v = -2 sum_j b_j <b_j - b_(j-1), g> + (error <= 0.5|g|).
With phi = 2 pi/p the sum gives the main term -(p/2)(1-cos phi) g + (p/2) sin(phi) (g_y, -g_a). Its a-part is >= 3.14 g_y >= 2.22|g|, and its norm is <= 3.17|g|. QED

**End of the proof.** Case A: K <= e^(sqrt(p)/26) - 1, lambda = 1. Case B: K larger, lambda = (e^(sqrt(p)/26) - 1)/K < 1. Let q = ln(1 + lambda K) <= sqrt(p)/26.
Then T = lambda K >= 1 (p >= 600) and q >= 0.69.
Let E_k, a_k, g_k belong to the start of cycle k+1. The affine piece r = 0 gives psi(v_0) >= 2000 - 2/(2 eta) = 1800, so E_0 >= 1800 lambda; and E_0 <= 2000 lambda + u_0^2/2 <= 2001 lambda.
*Claim: E_k >= 900 lambda for k <= K.* Suppose it holds up to k < K. For i <= k, Lemma 1 at the next step gives |u| <= (1+3 sqrt2 eps)|g_i|, so u^2/2 <= 1.1 lambda^2. Then
psi0(z) >= 900 - 2 - 200 > 0, and psi0(z) <= E_i/lambda <= 2001 = Delta. So (P) and Lemma 2 apply: a_i increases from a_0 = 0 by at most 6 lambda per cycle,
so a_(k+1) <= 6 lambda K <= 2001 q T. With (P), |g_i|/lambda <= sqrt2/W <= h(a_i), h(a) = 2.2374/(1 + a/(2001q)). By Lemma 2

E_0 - E_(k+1) <= sum 200|g_i|^2/p <= (125 lambda/p) sum h(a_i)(a_(i+1) - a_i) <= (125 lambda/p) * 1.0044 * 2.2374 * 2001 q ln(1 + a_(k+1)/(2001q)) <= 562875 lambda q^2/p.

(The factor 1.0044 compares h(a_i) with h(a_(i+1)); the last logarithm is <= ln(1+T) = q.) As q^2 <= p/676 this is < 900 lambda. The claim follows by induction.
Hence f(x_K) - f* >= 900 lambda >= 5e-5 lambda p R^2. QED

**Exact minimization over each coordinate (same theorem).** Now t_j is the zero of the directional derivative. Put b_0 = b_p and choose u_0 = -sqrt2 <b_p, g>. After each step the derivative along the last
coordinate is 0, so h_j t_(j+1) = <b_(j+1) - b_j, g_j> with h_j in [1/2, 1/2 + eta/2]. So |t_(j+1)| <= 2 eps|g_j|, a step lowers f by at most h_j t^2 <= t^2, and
|t_(j+1) - 2<b_(j+1)-b_j, g>| <= 0.11 eps|g|, so the error in (iii) is at most 0.35|g|. Lemmas 1 and 2 hold, |u| <= |g| at the start of a cycle, and the rest is unchanged. QED

**Blocks and other L_i.** Undo the scaling for general L_i. For larger blocks let f depend on one coordinate of each block.

## Proof of the lower half of Theorem 3
Let p >= 20, K >= p^2, lambda = p^2/(100K) <= 1/100, c = 1 - lambda, f = lambda|x|^2/2 + c(sum x_i)^2/2. Write X_s for the value set by the s-th step. The step gives
X_s + c sum_(s-p<i<s) X_i = 0. Subtracting two such equations: X_s = lambda X_(s-1) + c X_(s-p). Conversely X_s = z^s solves the first equation if z^p = lambda z^(p-1) + c and z != 1.
*A slow root.* Put z = e^((2 pi i + zeta)/p). The equation is zeta = F(zeta) = log(1 + lambda(e^w - 1)), w = zeta - (2 pi i + zeta)/p. On |zeta| <= 1/10: |w| <= 0.42, |F| <= 0.006, |F'| < 0.02,
so there is a solution, and |zeta| <= 0.081/p, |Im w| <= 6.4/p. Let Y = -Re zeta; suppose Y > 0. Then e^(-Y) = |c + lambda e^w| >= 1 - lambda Y - lambda (Im w)^2/2 and e^(-Y) <= 1 - Y + Y^2/2
give Y <= 21 lambda/p^2, so YK <= 0.21. Hence |z|^(2pK) = e^(-2YK) >= 0.65 (trivially if Y <= 0).
*Start.* Let h = (z, ..., z^p), and x_0 = Re(e^(i chi) h), with chi such that |x_K|^2 = |Re(e^(i chi) z^(pK) h)|^2 >= |z|^(2pK)|h|^2/2 (chi or chi + pi/2 works). The step equation at s = p gives sum x_0 = -lambda X_p/c, so
f(x_0) <= (lambda/2)|h|^2 (1 + lambda/c). The level set lies in {lambda|x|^2/2 <= f(x_0)}, so its radius satisfies D^2 <= 1.011|h|^2. So f(x_K) >= lambda|x_K|^2/2 >= 0.65 lambda|h|^2/4 >= 0.16 lambda D^2 = 0.0016 p^2D^2/K. QED

## References

1. Y. Kamri, F. Glineur, J. M. Hendrickx, I. Necoara. On the Worst-Case Analysis of Cyclic Block Coordinate Descent type Algorithms. 2025. arXiv:2507.16675
2. R. Sun, M. Hong. Improved Iteration Complexity Bounds of Cyclic Block Coordinate Descent for Convex Problems. NIPS 2015. arXiv:1512.04680
