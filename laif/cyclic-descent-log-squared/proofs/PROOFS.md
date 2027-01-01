# Proofs

Reference numbers are those of the [README](../README.md).

## Setting

g is convex on R^K with an L-Lipschitz gradient and a minimizer x*, and g* = g(x*). One cycle consists of the steps x_k <- x_k - (1/L) grad_k g for k = 1..K, and x_r is the point after r cycles. R0 is the largest distance of a point of the level set {g <= g(x_0)} from its nearest minimizer, and R = |x_0 - x*|. Put m = ceil(log2 K). By scaling g we take L = 1 in the proofs. All logs without base are natural. (With the largest distance from any minimizer, as in [1], R0 is larger, so the upper bounds hold as well; in the lower bound of Theorem 2 the minimizer is unique.)

## Theorem 1 (upper bound, all convex g)

**Lemma 1.** Let grad g be 1-Lipschitz (convexity not needed), and let w_1 = x, w_(k+1) = w_k + d_k e_k. Then the vector G with G_k = grad_k g(w_k) - grad_k g(x) satisfies |G| <= m |d|.

Proof. Pad the index set to 1..2^m with d_i = 0 and constant points (the extra components of gradients are 0). Let l_i(k) be the left end of the dyadic interval of length 2^(m-i) that contains k. So l_0(k) = 1, l_m(k) = k and
G_k = sum_(i=1..m) Y^i_k, Y^i_k = grad_k g(w_(l_i(k))) - grad_k g(w_(l_(i-1)(k))).
Fix i. Y^i_k = 0 unless k lies in the right half I'' of an interval I = I' u I'' of length 2^(m-i+1). For all k in I'' the same two points occur, w_a and w_b, with b, a the left ends of I' and I''. So
sum_(k in I'') |Y^i_k|^2 <= |grad g(w_a) - grad g(w_b)|^2 <= |w_a - w_b|^2 = sum_(j in I') d_j^2.
Sum over the disjoint I: |Y^i| <= |d|. Add the m levels. QED

(For g(x) = x^T A x/2 this says |T d| <= m |d| for the strictly lower triangular part T of A, 0 <= A <= I. We use this below.)

**Theorem 1.** g(x_r) - g* <= 2(1+m)^2 R0^2/(r + 4(1+m)^2).

Proof. Let d = x_(i+1) - x_i. Each step has d_k = -grad_k g(w_k), and the descent lemma gives g(x_i) - g(x_(i+1)) >= |d|^2/2. By Lemma 1, grad g(x_i) = -d - G, so |grad g(x_i)| <= (1+m)|d|. Let D_i = g(x_i) - g*. Convexity and |x_i - x*| <= R0 give D_i <= (1+m) R0 |d|. So D_i - D_(i+1) >= D_i^2/(2(1+m)^2 R0^2), hence 1/D_(i+1) >= 1/D_i + 1/(2(1+m)^2R0^2). Start: D_0 <= R0^2/2. QED

**Extensions (same proof).**
- *Any order in each cycle*, also a different one per cycle. Blocks instead of coordinates, K = number of blocks.
- *Steps 1/P_k with P_k >= L_k, global constant L.* Decrease >= S/2 with S = sum P_k|d_k|^2, and |grad g(x)| <= |(P_k d_k)| + mL|d| <= b sqrt(S), b = sqrt(Pmax) + mL/sqrt(Pmin). For single coordinates the lemma also holds with the sum of the L_k in place of mL [1], so mL can be replaced by min(mL, sum L_k). So g(x_r) - g* <= 2 b^2 R0^2/r <= 4 (Pmax + m^2L^2/Pmin) R0^2/r. In terms of K and L alone, the factor K L^2 of the known bound min(K L^2, (sum L_k)^2) [1] is thus replaced by m^2 L^2. If the sum of the L_k is of order L, the known bound is the better one.
- *Composite F = g + sum h_k(x_k)*, h_k convex (constraint sets included), proximal steps. Let x' be the point after a cycle from x, m' = ceil(log2(K+1)), b' = sqrt(Pmax) + m'L/sqrt(Pmin). The prox condition at block k is <grad_k g(w_k) + P_k d_k, x*_k - x'_k> + h_k(x*_k) - h_k(x'_k) >= 0. Add convexity of g at x':
 F(x') - F* <= sum_k <grad_k g(x') - grad_k g(w_k) - P_k d_k, x'_k - x*_k> <= b' sqrt(S) R0,
 by the following version of Lemma 1. Take dyadic intervals of the K+1 points w_1, ..., w_(K+1) = x' and compare right ends: for I = I' u I'' and k in I', the two points are w_(end I') and w_(end I''). They differ only in the steps end I', ..., end I'' - 1, which lie in I, so the sums over different I are disjoint, and m' levels suffice. Also F(x) - F(x') >= S/2. So D_i - D_(i+1) >= a D_(i+1)^2, a = 1/(2b'^2R0^2). In each cycle D halves or 1/D grows by at least a/2. Among r cycles one of the two happens at least r/2 times, so D_r <= max(2^(-r/2) D_0, 8 b'^2 R0^2/r).

## Theorem 2 (lower bound, quadratics)

**Theorem 2.** For every K >= 64 and every r >= 1 there are a symmetric A with eigenvalues in (0,1], norm 1, and x_0 such that f(x) = x^TAx/2 has f(x_r) >= (R0^2/8) min(1/30000, j^2/(16 r)) with j >= ln(K)/(8 pi). So f(x_r) >= R0^2 min(4e-6, 1.2e-5 ln^2(K)/r).

**The matrix.** t = floor(K/4), 0 <= eps < low <= 1/2. A is the symmetric circulant matrix with eigenvalue a(l) on the Fourier vector of frequency l (l mod K): a(l) = 1 for |l| < t, a(+-t) = eps, a(l) = low else. Here low = 1/2. All diagonal entries equal some d in [eps, 1], T is the strictly lower part, so T + T^T = A - dI. By Lemma 1 |T| <= m.
Let v = K^(-1/2)(e^(2 pi i t k/K))_k, N = real span of Re v, Im v (dimension 2), Pi its projector, Q = I - Pi. A commutes with Pi, A = eps on N.

**Lemma 2.** In a suitable orthonormal basis of N, Pi(I+T)Pi = sI + jJ, J = [[0,-1],[1,0]], s = 1 + (eps-d)/2 in [1/2,1], and
j >= (1-low)/(2 pi) (ln((K-5)/2) - 1). For low = 1/2, K >= 64: j >= ln(K)/(8 pi).

Proof. The symmetric part of T is (A - dI)/2, equal to (eps-d)/2 on N. The skew part on a 2-dimensional real space is jJ; the order of the basis makes j >= 0. Then j = |Im <v,Tv>|. With p = first column of A,
<v,Tv> = (1/K) sum_(n=1..K-1) (K-n) p_n z_t^(-n), z_l = e^(2 pi i l/K), p_n = (1/K) sum_l a(l) z_l^n. For z^K = 1, z != 1, sum_(n=1..K-1)(K-n)z^n = -K - K/(z-1), and 1/(z-1) = -1/2 - (i/2)cot(arg(z)/2). The term l = t is real. So
Im <v,Tv> = (1/2K) sum_(l != t) a(l) cot(pi(l-t)/K).
The sum of all cotangents is 0, so replace a by a - low. The terms |l| < t give -(1-low) sum_(n=1..2t-1) cot(pi n/K), all cotangents >= 0 since 2t <= K/2. The term l = -t gives +(low-eps) cot(2 pi t/K) <= (1-low) cot(pi(2t-1)/K), because low <= 1/2. So
j >= (1-low)/(2K) sum_(n=1..2t-2) cot(pi n/K). With cot x >= 1/x - 2/pi on (0, pi/2], the sum is >= (K/pi) ln(2t-1) - (2/pi)(2t-2) >= (K/pi)(ln(2t-1) - 1), and 2t-1 >= (K-5)/2. The last claim: ln((K-5)/2) - 1 >= ln(K)/2 at K = 64, and the difference increases. QED

Also m <= 1.7 ln K for K >= 64 (check K = 64 directly; for K >= 65 m < 1.4427 ln K + 1 <= 1.69 ln K). So m/j <= 42.8 and (1+m)/j <= 49.

**A slow eigenvalue.** One cycle is x -> Mx, M = I - (I+T)^(-1)A. Let 0 < eps <= 1/30000. *Claim: M has an eigenvalue 1 - lam with 0 < |lam| <= 2 eps/j.*
Proof. We need Ax = lam(I+T)x, x = y + z, y in N, z in the range of Q (complexified). Put lam = eps/w and consider only |w - w0| <= j/2, w0 = s + ij. There |w| >= j/2, |lam| <= 2eps/j, |lam|(1+m) <= 98 eps <= 1/4. The Q-part of the equation is (QAQ - lam Q(I+T)Q) z = lam QTy. As QAQ >= 1/2 on the range of Q, the operator on the left has an inverse of norm <= 4, analytic in w. The N-part becomes
(w - Pi(I+T)Pi - (eps/w) H(w)) y = 0, |H(w)| <= 4 m^2.
On the circle |w - w0| = j/2 the normal matrix w - (sI+jJ) has an inverse of norm 2/j (its eigenvalues are w - w0 and w - conj(w0)), and the perturbation has norm <= 8 eps m^2/j < j/2, since 16 eps (m/j)^2 <= 16 * 1832/30000 < 1. So for h in [0,1] the determinant of w - (sI+jJ) - h(eps/w)H(w) has no zero on the circle. It has one zero inside for h = 0, hence one for h = 1. The y there is nonzero and gives the eigenvector. QED

**Energy identity.** For d = Mx - x we have -Ax = (I+T)d, so f(x) - f(Mx) = d^T(I+T)d - d^TAd/2 = (1 - d_A/2)|d|^2 <= |d|^2 (d_A = the diagonal entry). For complex x use f(x) = x^*Ax/2; the identity holds for real and imaginary parts.
Apply it to the eigenvector h with factor mu = 1 - lam: f(h)(1 - |mu|^2) <= |lam|^2|h|^2 <= |lam|^2 2f(h)/eps, since A >= eps. So **1 - |mu|^2 <= 8 eps/j^2**.

**End.** Let x_0 = Re(e^(i chi)h). Then x_r = Re(e^(i chi)mu^r h), and the values of f(x_r) for chi and chi + pi/2 add up to f(mu^r h) = |mu|^(2r)f(h). Choose chi with f(x_r) >= |mu|^(2r)f(h)/2. Also f(x_0) <= f(h). On the level set eps|x|^2/2 <= f(x_0), so R0^2 <= 2f(h)/eps, and
f(x_r) >= (1 - 8eps/j^2)^r eps R0^2/4.
Take eps = min(1/30000, j^2/(16r)). Then 8 eps r/j^2 <= 1/2 and the power is >= 1/2. QED

Since |x_0| <= R0, the same function gives the same lower bound with |x_0 - x*|^2 in place of R0^2. For K < 64 the factor is bounded anyway (one variable, f = x^2/(8r), gives f(x_r) >= R0^2/(16r)).

## Theorem 3 (start distance, upper bound for convex g)

With R = |x_0 - x*| and B = 1 + m: g(x_r) - g* <= (R^2/2)(1 + r/B)^(-1/(4B+1)).

Proof. Let D_0 = R, D_(i+1) = D_i + |d_i|, so |x_i - x*| <= D_i, and del_i = g(x_i) - g*. As above del_i <= B|d_i|D_i and del_i - del_(i+1) >= |d_i|^2/2. With u = |d_i|/D_i: del_(i+1) <= del_i(1 - u/(2B)), and (1 - u/(2B))(1+u)^(1/(2B)) <= 1. So del_i D_i^(1/(2B)) does not increase and D_i <= R(del_0/del_i)^(2B). Then del_i - del_(i+1) >= del_i^2/(2B^2D_i^2) >= del_i^2(del_i/del_0)^(4B)/(2B^2R^2). With y = del/del_0, n = 4B+1, c = del_0/(2B^2R^2): y_(i+1) <= y_i(1 - c y_i^n), so y_(i+1)^(-n) >= y_i^(-n) + nc, and nc >= 2del_0/(BR^2). So del_r <= del_0(1 + 2del_0 r/(BR^2))^(-1/n). This increases in del_0 <= R^2/2. QED

## Theorem 4 (start distance, quadratics)

For f = x^TAx/2, 0 <= A <= I: f(x_r) <= 1.78 (1+m)^3 |x_0 - x*|^2/r. (Theorem 2 gives a lower bound of order log^2 K.)

Proof. Take x* = 0, S = A^(1/2), N = I - S(I+T)^(-1)S. Then SM = NS, so f(x_r) = |N^r S x_0|^2/2 <= |S N*^r|^2|x_0|^2/2. Let N* = I - G, G = S(I+T^T)^(-1)S. For a vector w put e = (I+T^T)^(-1)Sw, D = diagonal of A. Then Re<Gw,w> = Re<e,(I+T)e> = <e,(I+(A-D)/2)e> >= |e|^2/2, |<Gw,w>| <= (1+m)|e|^2, |Sw| <= (1+m)|e|, and |w|^2 - |N*w|^2 = 2|e|^2 - <De,e> >= |e|^2.
Let |w| = 1, g = <Gw,w>. Then |1-g|^2 <= |N*w|^2 <= 1 - |e|^2 <= 1 - |g|/(1+m). So on the numerical range of N*, |zeta^r(1-zeta)| <= |g|e^(-|g|r/(2(1+m))) <= 2(1+m)/(er). The Crouzeix-Palencia theorem (constant 1+sqrt2; classical, used as a citation) gives |N*^r G| <= 2(1+sqrt2)(1+m)/(er). For unit u and w = N*^r u, |w| <= 1:
|Sw|^2 <= (1+m)^2|e|^2 <= 2(1+m)^2 Re<Gw,w> <= 2(1+m)^2|G N*^r u| <= 3.56(1+m)^3/r. QED

The exact power of the logarithm between 2 and 3 is open for quadratics with the start distance.

## Theorem 5 (start distance, general convex: more than any power of log K)

Let S(K,r) = sup of (g(x_r) - g*)/|x_0 - x*|^2 over convex g with 1-Lipschitz gradient.

**Theorem 5.** For K >= 64 let j_K = (1/2 pi)(ln((K-5)/2) - 1) and q = sqrt(j/13). For every 0 < j < j_K: liminf_(r->inf) r S(K,r) >= 0.49 j q (e^q - 1). So a bound S(K,r) <= A(K)/r for all r forces A(K) >= exp((1+o(1)) sqrt(ln K/(26 pi))).

Proof. *Function.* Take the circulant matrix above with eps = 0 and low > 0 so small that Lemma 2 gives its constant >= j; write j for the actual constant from now on (the bound increases in j). Let E: R^K -> R^2 be the coordinates on N, so EE^T = I, EA = 0, E(I+T)E^T = sI + jJ, 1/2 <= s <= 1. Let psi >= 0 = psi(0) be convex on R^2 with eta-Lipschitz bounded gradient, and f(x) = x^TAx/2 + lam psi(Ex), lam eta <= 1. The two Hessian parts act on orthogonal subspaces, so grad f is 1-Lipschitz; f >= 0 = f(0). Start: x_0 = E^T v_0.

*Averaging.* K, psi, tau fixed; r -> inf, lam = tau/r. A cycle has (I+T)d = -Ax - lam(E^T grad psi(Ex) + rho), where rho_k is the change of the k-th component of E^T grad psi(E.) from x to w_k, so |rho| = O(|d|). Write x = E^Tv + z, z in range Q. Then d = -(I+T)^(-1)Az + O(lam) + O(lam|d|), so z' = QMz + O(lam). On range Q, with the norm f_A(z)^(1/2), f_A(z) = z^TAz/2, f_A(QMz) = f_A(Mz) < f_A(z) for z != 0 by the energy identity; finite dimension makes it a strict contraction with some factor theta < 1. For small lam, |d| <= C(|z| + lam), so in this norm z' <= (theta + C lam) z + C lam. As z_0 = 0, all z_i and d_i are O(lam), uniformly in i; the constants depend on K, low, psi and tau only. Sum the cycle equations over i < n and apply E (EA = 0):
E(I+T)(x_n - x_0) = -lam sum_(i<n) grad psi(v_i) + O(n lam^2), that is (sI+jJ)(v_n - v_0) = -lam sum_(i<n) grad psi(v_i) + O(lam) + O(n lam^2).
By Gronwall v_r -> v(tau), the solution of (sI+jJ)v' = -grad psi(v), v(0) = v_0. So f(x_r)/lam = f_A(z_r)/lam + psi(v_r) -> psi(v(tau)), and liminf r S(K,r) >= tau psi(v(tau))/|v_0|^2.

*The flow.* Coordinates v = (a,y), oriented so that v' = -(s g + j(-g_y, g_a))/(s^2+j^2), g = grad psi(v). (Reflect the plane if needed.) Let T0 = e^q - 1, n(rho) = 1 - ln(1+rho)/q, W(rho) = 1 + rho - ln(1+rho) >= (1-1/e)(1+rho) for 0 <= rho <= T0, psi0 = max(0, max_rho (y - n(rho)a)/W(rho)), and psi the Moreau envelope min_z psi0(z) + eta|v-z|^2/2 with eta = 100. Its gradient is g = eta(v-z), a subgradient of psi0 at the minimizing z, |g| <= sqrt2, psi(v) = psi0(z) + |g|^2/(2eta). Start v_0 = (0,1): 0.99 <= psi(v_0) <= 1 (slope (-1,1) at rho = 0).

(P) If 0 < psi0(z) <= 1 and 0 <= a <= qT0, then -g_y <= g_a <= 0 and g_y <= 1/W(a/q).
Proof. g is a convex combination of (-n,1)/W over the maximizing rho. This gives the first claim and z_a = a - g_a/eta >= a. The rho-derivative of (z_y - n z_a)/W is (z_a/q - rho X)/((1+rho)W), X the quotient. At a maximizer X = psi0(z) <= 1. If rho = 0 then z_a <= 0, so a = 0. If 0 < rho < T0 then rho = z_a/(qX) >= a/q. If rho = T0 then rho >= a/q by assumption. W increases. QED

Let tau = jqT0/sqrt2. As long as psi(v) >= 0.7 we have psi0(z) >= 0.69, psi0(z) <= psi(v) <= 1, so (P) applies while a <= qT0. Then a' = (j g_y - s g_a)/(s^2+j^2) >= j g_y/(s^2+j^2) >= 0, and a' <= |g|/sqrt(s^2+j^2) <= sqrt2/j, so a <= qT0 up to time tau. The loss is
-dpsi/dt = s|g|^2/(s^2+j^2) <= 2s g_y^2/(s^2+j^2) <= (2s/j) g_y a' <= (2/j) a'/W(a/q).
Integrated: at most (2/j) q/(1-1/e) ln(1 + qT0/q) = 3.17 q^2/j <= 0.244. So psi(v(t)) >= 0.99 - 0.244 > 0.7 up to tau, which closes the continuity argument. Hence r S(K,r) has liminf >= 0.7 tau >= 0.49 j q T0. QED

Why this does not contradict Theorem 1: the iterate moves out along a level curve to a distance that grows exponentially in q, so R0 is much larger than |x_0 - x*|.

Theorem 5 is for r -> inf at fixed K, without an explicit threshold for r. Whether S(K,r) = O_K(1/r) for fixed K is open.

## Lemma 3 (the lemma for maps, in two forms)

Let F be a map from R^N to R^N that is L-Lipschitz, where the coordinates are divided into K blocks. Let w_1, ..., w_(K+1) be points such that w_(k+1) and w_k differ only in block k, and let D = |w_(K+1) - w_1|. F^k is block k of F.

1. The vector with blocks F^k(w_k) - F^k(w_1) has norm at most ceil(log2 K) L D.
2. The vector with blocks F^k(w_(K+1)) - F^k(w_k) has norm at most ceil(log2(K+1)) L D.

Proof. Part 1 is the proof of Lemma 1, which uses only the Lipschitz condition. Part 2 is the version with right ends in the extension of Theorem 1 to composite functions. QED

## Theorem 6 (cyclic method with extrapolation, monotone operators)

Problem: F is monotone and L-Lipschitz, and h(x) = sum_k h_k(x^k) is proper, convex, lower semicontinuous and c-strongly convex, c >= 0. For a point u put Gap(x; u) = <F(u), x - u> + h(x) - h(u). The start x_0 lies in the domain of h. The method of [3, Algorithm 3.1] goes through the blocks in a fixed order, evaluates F^k at the current point, adds an extrapolation term and takes a proximal step. It has one parameter Lhat. Its step weights are a_i = (1 + c A_(i-1))/(2 Lhat), A_i = A_(i-1) + a_i, A_0 = 0. The output is the average x~_r of the points x_i with weights a_i.

In [3, Theorem 3.1] it is proved that A_r Gap(x~_r; u) <= |u - x_0|^2/2 if Lhat is the constant of a condition on the single blocks of F. In terms of L this constant is at most sqrt(K) L. For linear F and the best choice in this condition it is of order L log K already, since it is then the norm of a triangular part.

**Theorem 6.** With the parameter Lhat = ceil(log2(K+1)) L, for every r >= 1 and every u in the domain of h:
A_r Gap(x~_r; u) + (1 + c A_r)|u - x_r|^2/4 <= |u - x_0|^2/2, A_r >= max(r/(2 Lhat), (1 + c/(2 Lhat))^(r-1)/(2 Lhat)).
So Gap(x~_r; u) <= ceil(log2(K+1)) L |u - x_0|^2/r.

Proof. Let p_i be the vector whose block k is F^k at the point used for block k in cycle i. The proof in [3] uses the condition on the blocks only in (3.7) and (3.8), and once more in the last step, each time to get
|F(x_i) - p_i| <= Lhat |x_i - x_(i-1)|.
Here it is Lemma 3, part 2, with w_1 = x_(i-1) and w_(K+1) = x_i. The inequality between <F(x_i) - p_i, v> and the two squares is Young's inequality for the whole vector. All other steps of the proof do not use the condition. QED

If F is the gradient of a convex function f, the same bound holds for (f + h)(x~_r) - (f + h)(u) [3, Corollary 1]. This bound contains the start distance only.

## Theorem 7 (accelerated cyclic method)

Problem: f is convex with an M-Lipschitz gradient, h as in Theorem 6, and x* minimizes f + h. The accelerated cyclic method of [4, Algorithm 1] has one parameter L_A, and its weights satisfy a_i^2/A_i = 2(1 + c A_(i-1))/(5 L_A). In [4, Theorem 1] the bound (f + h)(y_r) - (f + h)(x*) <= |x_0 - x*|^2/(2 A_r) with A_r >= r^2/(10 L_A) is proved, where L_A is again the constant of a condition on the blocks, at most of order sqrt(K) M in terms of M.

**Theorem 7.** For K >= 2 and the parameter L_A = sqrt(2) ceil(log2 K) M,
(f + h)(y_r) - (f + h)(x*) <= 5 sqrt(2) ceil(log2 K) M |x_0 - x*|^2/r^2 for every r >= 1.

Proof. The proof in [4] uses the condition on the blocks in two places.
- *Smoothness*, in (14): f(y) <= f(x) + <grad f(x), y - x> + L_A|y - x|^2/2. This holds with M, and M <= L_A.
- *The error of the gradient*, in (17) and (18), and once more in the last step: |grad f(x_i) - p_i|^2 <= L_A^2 |y_i - x_i|^2/2, where the blocks of p_i are taken at points that run from x_i to y_i, with the blocks replaced in the order K, ..., 1. This is Lemma 3, part 1, with the blocks numbered in this order: |grad f(x_i) - p_i| <= ceil(log2 K) M |y_i - x_i|.
All other steps do not use the condition. QED

The order M|x_0 - x*|^2/r^2 is that of the accelerated full gradient method after r gradients, and no method that uses r full gradients has a better order in large dimension. So the error bound of the accelerated cyclic method after r cycles is within a factor of order log K of it.

## Remark on the conjecture

In [1] it is conjectured that a bound of order L R0^2/r cannot be achieved for general convex functions. Theorem 2 shows this for steps 1/L: a constant that holds for all K does not exist. Theorem 1 shows that the loss is not more than log^2 K.
