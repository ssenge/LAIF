# Proofs

Reference numbers are those of the [README](../README.md). "Method I" is [1, Algorithm 3.1] with its parameter Lhat, "method II" is [2, Algorithm 1] with its parameter L_A. Lemma 1, Theorem 6 and Theorem 7 are those of [3]. C and c are absolute positive constants. Blocks may have size 2, written as one complex coordinate; then a Hermitian A gives the real convex quadratic f(x) = Re<Ax,x>/2. All diagonal blocks used below are multiples of the identity, so the same instances work with 2K single coordinates.

## Notation

L = M = 1 by scaling, h = 0, c = 0 (no strong convexity). F(x) = Bx. T = strictly lower triangular block part in the order of processing, U = B - T (with the diagonal). m = ceil(log2 K); |T| <= m for 0 <= B <= I (Lemma 1). lam is a complex number, del = 1 - lam, z = 1/del. |lam| < 1 iff Re z > 1/2.

**Method I for linear F.** With a = 1/(2 Lhat), x_(-1) = x_0, d_i = x_i - x_(i-1): p_i = Bx_(i-1) + Td_i, q_i = p_i + Ud_(i-1), x_i = x_(i-1) - a q_i. That is
(1) (I + aT)x_i = (I - 2aU)x_(i-1) + aU x_(i-2), i >= 1.
We study the output S_r/r, S_r = x_1 + ... + x_r; the method also returns x_r. For X(lam) = sum_(i>=0) lam^i x_i this gives
(2) P(lam)X(lam) = (I + aT + lam aU)x_0, P(lam) = del I + a(T + sU), s = lam(2 - lam) = 1 - del^2.
Since T + U = B, also P = del I + aB - a del^2 U.

**Lemma 1' (blow-up).** Let w != 0, w^*P(lam) = 0, |lam| < 1, lam != 1, B invertible. Then there is x_0 for which |S_r| satisfies limsup |S_r|^(1/r) > 1.
Proof. If |S_r| is subexponential for every x_0, so is |x_r|, and (2) holds at lam with a convergent series. So w^*(I + aT + lam aU) = 0. Subtract this from w^*P = 0: w^*(-lam I + a(s - lam)U) = 0, and s - lam = lam del, so for lam != 0: w^* = del a w^*U. Then w^*P = del w^* + a w^*B - del^2 a w^*U = a w^*B = 0, so w = 0. For lam = 0, P = I + aT is invertible. QED

## Theorem A (method I, monotone operators: log K is necessary)

**Theorem A.** Let K >= 303. For every Lhat > 0, every r >= 1 and R > 0 there are a linear monotone F with Lipschitz constant <= L, F(0) = 0, and a start with |x_0| <= R, such that for s = r or for s = r+1
sup_(|u - x_0| <= R) Gap(x~_s; u) >= 7e-4 L R^2 min(1, ln(K)/r).
In particular, if for some choice of Lhat a bound Gap(x~_r; u) <= phi L |u - x_0|^2/r holds for all r, u and all such F, then phi >= 7e-4 ln K.

(F and x_0 are the same for s = r and s = r+1, and Lhat may depend on K, L and r. The factor min(1, .) cannot be dropped: a small parameter keeps the iterates near x_0.)

*1. Slow instance.* F(x) = eps x in one coordinate, eps = min(1, 1/(4ar)), x_0 = R, tau = a eps <= 1/(4r). Here T = 0 and (1) reads x_i = (1-2tau)x_(i-1) + tau x_(i-2): nonnegative weights with sum 1 - tau. So R >= x_i >= (1-tau)^i R >= 3R/4 for i <= r, and the same for the average x~. With u = x~/2, |u - x_0| <= R and Gap = eps x~^2/4 >= (9/64) eps R^2. So the error is at least (9/64) R^2 min(1, 1/(4ar)).
Put a0 = 3pi/(2(ln K - 1)) <= 1 (this is K >= 303). If a < a0, then 1/(4ar) >= (ln K - 1)/(6 pi r) >= 0.043 ln(K)/r, which gives the claim. If a0 <= a <= 1 and r < 12/a, then 1/(4ar) >= 1/48 and the error is >= 0.0029 R^2.

*2. Unstable instance, a0 <= a <= 1, r >= 12/a.* Let K' <= K be the smallest number with ln K' - 1 >= 3pi/(2a). Use K' blocks (the other components of F are 0). B = I/2 + H - G, where H_kj = 1/(2 pi (j-k)) for j > k, and G = H^T. By Hilbert's inequality |H - G| <= 1/2, so |B| <= 1, and Re<Bx,x> = |x|^2/2. Here T = -G, U = H + I/2, both G and U entrywise >= 0.
For l > 0 let rho(l) be the Perron root of a(G + l(2+l)U). At l = 1/2, l(2+l) = 5/4, so by monotonicity and the Rayleigh quotient of the constant vector
rho(1/2) >= a (1/K') sum_(n<K') 2(K'-n)/(2 pi n) >= a(ln K' - 1)/pi >= 3/2.
rho(0) = 0 < 1 since G is nilpotent. By continuity there is l in (0,1/2] with rho(l) = 1 + l, and a unit vector w >= 0 with (1+l)w^T = a w^T(G + l(2+l)U). [This is w^TP(-l) = 0.]
Put phi_i = w^T(I - aG)x_i - l a w^TU x_(i-1). From (1), w^T(I-aG)x_i = w^Tx_(i-1) - 2a w^TUx_(i-1) + a w^TUx_(i-2); by the eigenvector equation w^Tx = -(1/l)w^T(I-aG)x + (2+l)a w^TUx. Inserting gives phi_i = -(1/l)phi_(i-1) exactly. With x_(-1) = x_0 the eigenvector equation gives phi_0 = -l w^T(I - (1+l)aU)x_0 and (1+l)w^T(I - (1+l)aU) = a w^T(G - U) = -a w^TB, so phi_0 = (l a/(1+l)) w^TBx_0. Take x_0 parallel to B^Tw. As |B^Tw| >= 1/2, |phi_0| >= a l|x_0|/(2(1+l)).
Sum over i = 1..r, with q = 1/l >= 2 and |sum_(i<=r)(-q)^i| >= q^r/3:
|w^T(I-aG)S_r - l a w^TU(S_(r-1) + x_0)| >= a q^r|x_0|/(6(1+q)) >= a 2^(r-1)|x_0|/9.
Row sums give |G| <= (1 + ln K')/(2 pi), and ln K' <= 1.01 + 4.72/a, so |I - aG| <= 2.1 and l|aU| <= 0.8. So
2.1|S_r| + 0.8(|S_(r-1)| + |x_0|) >= a 2^(r-1)|x_0|/9.
If r >= 12/a, then not both |S_r| and |S_(r-1)| are < 2r|x_0|, since (12/r)2^(r-1)/9 > 5.8r + 0.8 for r >= 12. So |x~_s| >= 2|x_0| for s = r or s = r-1; used with r+1 in place of r this is the pair r, r+1.
*Gap.* Let |x_0| = R/2. For |u| = R/2, |u - x_0| <= R and Gap = <u, B^Tx~> - |u|^2/2. The best direction gives (R/2)|B^Tx~| - R^2/8 >= R|x~|/4 - R^2/8 >= R^2/8 for |x~| >= R.

*3. 1 < a <= 4.* Use B/a with the instance of steps 1 and 2 for a = 1. The iterates are the same, the gap is divided by a <= 4: at least 0.0029R^2/4.
*4. a >= 4.* F(x) = x in one coordinate, |x_0| = R/2. Then x_1 = -(a-1)x_0 and x_i = -(2a-1)x_(i-1) + a x_(i-2); the signs alternate, |x_i| >= 7|x_(i-1)|, |S_r| >= (6/7)*3*7^(r-1)|x_0| for r >= 2 and |S_1| >= 3|x_0|. So |x~_r| >= 2|x_0| for every r and the gap is >= R^2/4. QED

*Limit.* In step 2 the bound is for r or r+1, not for each single r.

## Lemma 2 (explicit spectrum)

beta(n) = (1/K)cot(pi n/K), Q_kj = beta(j-k) for j != k, Q_kk = 0. Q is a real skew circulant matrix with eigenvalues 0 and i(1 - 2l/K), 0 < l < K, so |Q| <= 1. Let T_Q, U_Q be its triangular parts. u0 = sum_(n<K/2)(1 - 2n/K)beta(n).

**Lemma 2.** (a) For complex s != 0 and a fixed logarithm, v_k = s^(-k/K) satisfies (T_Q + sU_Q)v = nu(s)v, nu(s) = sum_(n=1..K-1) beta(n)s^(1-n/K).
(b) For 0 < s < 1: nu(s) <= -s(1-s)u0. (c) u0 >= (ln K - 2.7)/pi. (d) For s -> 1: nu(s) = u0 log s + O(u0|log s|^2) for K >= 8, uniformly in K.

Proof. (a) The entries below the diagonal are beta(j-k) = beta(j-k+K). Put n = j-k above and n = j-k+K below the diagonal: the sum is v_k[sum_(n<=K-1-k) s beta(n)s^(-n/K) + sum_(n>=K-k) beta(n)s^(-(n-K)/K)], and both terms are s beta(n)s^(-n/K).
(b) beta(K-n) = -beta(n), so nu(s) = -sum_(n<K/2)beta(n)(s^(n/K) - s^(1-n/K)), and s^x - s^(1-x) = ln(1/s) int_x^(1-x) s^t dt >= s(1-s)(1-2x).
(c) cot x >= 1/x - 2/pi on (0,pi/2]. So u0 >= sum_(n<K/2)[1/(pi n) - 4/(pi K)] >= (ln(K/2) - 2)/pi.
(d) sum beta = 0 and sum beta(n)n/K = -u0. Expand s^(1-n/K) to first order in log s; the rest is O(|log s|^2)sum|beta|, and sum|beta| <= C u0. QED

## Theorem B (method I, convex quadratics: the power is 2/3)

**Theorem B.** (i) Let 0 <= A <= L, f(x) = <Ax,x>/2 - <b,x> with a minimizer x*. Method I with Lhat = 4 max(2, m^(2/3)) L has f(x~_r) - f* <= C max(2, m^(2/3)) L|x_0 - x*|^2/r for all r >= 1 (C = 1600 is enough).
(ii) If for some Lhat the bound f(x~_r) - f* <= phi L|x_0 - x*|^2/r holds for all convex quadratics with 0 <= A <= L and all r, then phi >= c(ln K)^(2/3), for K >= K0.

**Proof of (i).** x* = 0, |x_0| = 1, a = 1/(2Lhat) = 1/(8 max(2, m^(2/3))). So a <= 1/16 and a^3m^2 <= 1/512. Let s(lam) = sum_(r>=1)S_r lam^r; X = x_0 + del s. Then (2) becomes, with R(z) = P/del^2 = zI + aAz^2 - aU,
(3) R(z)s = lam z^2(z - aU)x_0, and also s = lam z^2x_0 - lam a z^4R(z)^(-1)Ax_0.
*Form bounds.* Let Rs' = h, N = |s'|, Q = |A^(1/2)s'|, |lam| < 1, so x = Re z > 1/2, z = x + iy. <Us',s'> = u + i om with 0 <= u <= N^2, |om| <= mN^2, as U = (A+D)/2 + skew part of norm <= m. F0 = <Rs',s'> = zN^2 + az^2Q^2 - a(u + i om).
- |z| >= 8am: |a conj(z)(u + i om)| <= |z|^2N^2/4, and |p + qz| >= (p + q|z|)/sqrt2 for p, q >= 0. So |conj(z)F0| >= 0.45|z|^2N^2 + 0.7a|z|^3Q^2. Hence N <= 2.3|h|/|z| and Q <= 1.9|h|/(a^(1/2)|z|^(3/2)).
- |z| < 8am: Re F0 >= N^2(1/2 - 64a^3m^2 - a) >= 0.3N^2, so N <= 3.4|h|.

So R(z) is invertible and s is analytic in |lam| < 1, and S_r = (1/2pi) int s(lam)lam^(-r)dtheta on |lam| = 1 - 1/(2r), where |lam^(-r)| <= 2 and |z| <= min(2r, 2.3/|theta|).
*Integral.* For p > 1, int_(|z|<=Z)|z|^p dtheta <= 4.6 Z^(p-1)p/(p-1).
- |z| >= a^(-1/2) (then |z| >= 8am): |z - aU| <= 1.25|z| and (3) give |A^(1/2)s| <= 2.4|z|^(3/2)a^(-1/2); integral <= 47(r/a)^(1/2).
- |z| < a^(-1/2): |s| <= |z|^2 + 2.3a|z|^3 in the first region, |s| <= |z|^2 + 3.4a|z|^4 in the second one (|z| < 8am <= (8a)^(-1/2)); integral <= 9.2a^(-1/2) + 16 + a^(-1/2).

Together |A^(1/2)S_r| <= 20(r/a)^(1/2), so f(x~_r) = |A^(1/2)S_r|^2/(2r^2) <= 200/(ar) = 1600 max(2, m^(2/3))/r. QED

**Proof of (ii).** The slow instance of Theorem A is the gradient of eps x^2/2 and gives error >= (9/32)min(1, 1/(4ar))R^2 for every r, so phi >= 9/(128a) (r large). It remains to show that no bound holds for a > 3u0^(-2/3), u0 = u0(K).
Let A = (3/4)I + (i/4)Q, so 1/2 <= A <= 1. By scaling A down it is enough to find blow-up at a = 3u0^(-2/3). T + sU = (3/4)sI + (i/4)(T_Q + sU_Q). By Lemma 2, P(lam) is singular if del + (3/4)as + (i/4)a nu(s) = 0, s = 1 - del^2. Multiply by z^2 and use (d), for |z| >= 2:
z + (3/4)a(z^2 - 1) = (i/4)a u0(1 + O(|z|^(-2))).
Without the O-term put z = iy + x, y0 = a u0/4 = (3/4)u0^(1/3). As a y0 -> 0, the root near iy0 is z = iy0 + (3/4)a y0^2 + o(1), and (3/4)a y0^2 = (3/64)a^3u0^2 = 81/64 > 1/2. In a disc of radius 1/2 about it the left side has derivative 1 + o(1), and the O-term is O(a u0/|z|^2) = O(u0^(-1/3)). By Rouche the full equation has a root with Re z > 1/2, so |lam| < 1, when K >= K0. Lemma 1' gives blow-up (A >= 1/2, and f >= |x|^2/4). QED

## Theorem C (method II: lower bound (log K)^(2/3) for every parameter)

**Method II for quadratics.** eta = 2/(5L_A), a_k^2 = eta A_k. T is strictly lower triangular in the order of processing. e_k = v_k - v_(k-1), e_0 = 0, b_k = a_kAx_k, and p_k = Ax_k + T(y_k - x_k), y_k - x_k = (a_k/A_k)e_k. Since a_k^2/A_k = eta for all k >= 1,
(4) e_k + eta T(e_k - e_(k-1)) + b_k = 0, k >= 1.
With g_k = a_ky_k and rho_k = a_(k-1)/a_k (g_0 = 0):
(5) g_k = rho_kg_(k-1) + eta v_k, a_kx_k = rho_kg_(k-1) + eta v_(k-1) = g_k - eta e_k.
From a_k^2 - a_(k-1)^2 = eta a_k: a_1 = eta, eta/2 <= a_k - a_(k-1) <= eta, eta(k+1)/2 <= a_k <= eta k.

**Theorem C.** Let K >= 2 and om = (1 + 1/2 + ... + 1/K)/(4 pi). If method II with some L_A > 0 satisfies f(y_r) - f* <= phi M|x_0 - x*|^2/r^2 for all r >= 1 and all convex quadratics with 0 <= A <= M, then phi >= min(om/256, om^(2/3)/102) >= 3e-4 (ln K)^(2/3).
If om >= 4, a single instance gives this for *all* L_A at once: A = (3/4)I + (i/4)H, H_kj = 1/(pi(j-k)) for j != k, H_kk = 0 (k, j in the order of processing), x_0 = (1,...,1). Here 1/2 <= A <= 1 and x* = 0.

Proof. Hilbert's inequality gives |H| <= 1. Let w = x_0/|x_0| and start at w.
*The test vector.* (T^*w)_j = (i/(4 pi))K^(-1/2)h_(K-j), h_N = 1 + ... + 1/N. So T^*w = i om w + xi with
|xi|^2 = (1/(16 pi^2K))sum_(N=0..K-1)(h_K - h_N)^2 = (1/(16 pi^2K))sum_(p,q<=K)1/max(p,q) <= 2/(16 pi^2), |xi| < 0.12.
*A priori bounds.* f >= |y|^2/4, so |y_k| <= 2 phi^(1/2)/k and |g_k| <= 2 eta phi^(1/2). By (5) |v_k| <= 4phi^(1/2). Let V = max(1, 4phi^(1/2)). Then |v_k| <= V for k >= 0, |e_k - e_(k-1)| <= 4V, |b_k| <= 1.5 eta V.
*The functional.* E_k = <w,e_k> (linear in e_k). Take the product of (4) with w: (1 - i eta om)E_k = -i eta om E_(k-1) - <w,b_k> - eta<xi,e_k - e_(k-1)>. As |1 - i eta om| >= eta om,
|E_k| <= |E_(k-1)| + (1.5 eta V + 0.48 eta V)/(eta om) <= |E_(k-1)| + 2V/om.
eta has cancelled. So |<w,v_k> - 1| <= V k(k+1)/om <= 2Vk^2/om. If r^2 <= om/(4V), this is <= 1/2 for k <= r, and y_r is an average of v_1,...,v_r, so |y_r| >= 1/2, f(y_r) >= 1/16, phi >= r^2/16.
If om >= 4V, take the largest such r >= 1; then r^2 >= om/(16V), so phi >= om/(256V). V = 1 gives phi >= om/256; V = 4phi^(1/2) gives phi^(3/2) >= om/1024, phi >= om^(2/3)/102. If 4 <= om < 4V, then V > 1, V = 4phi^(1/2) > om/4, and phi > om^2/256 >= om^(2/3)/102.
*Small om.* For om < 4 we have om/256 < 1/64, so phi >= 1/64 is enough. If eta >= 4, take f = x^2/2 in one coordinate, x_0 = 1: y_1 = 1 - eta, f(y_1) >= 9/2. If eta <= 4, take f = eps x^2/2, x_0 = 1, eps = min(1, 1/(2A_r)). As long as eps A_k <= 1, induction gives 0 <= x_k, y_k, v_k <= 1 and v_k >= 1 - eps A_k. So y_r >= 1/2 and f(y_r) >= eps/8. As A_r <= eta r^2, for large r phi >= r^2/(16 eta r^2) = 1/(16 eta) >= 1/64.
The last inequality of the theorem follows from om >= ln(K)/(4 pi) and om >= 3/(8 pi). QED

## Theorem D (method II, convex quadratics: upper bound)

**Theorem D.** Let K >= 2 and m = ceil(log2 K). Method II with L_A = 16.8 m^(2/3)(1 + ln m)^(1/3) M satisfies f(y_r) - f* <= 616 m^(2/3)(1 + ln m)^(1/3) M|x_0 - x*|^2/r^2 for all r >= 1 and all convex quadratics with 0 <= A <= M.

The theorem concerns the order only: with these constants the bound is smaller than the one of [3, Theorem 7] only for m above about 10^7.

**Proof.** Setting: x* = 0 (the method commutes with translations, a linear term is covered), |x_0| = 1, 0 <= A <= I, D = diagonal blocks of A, 0 <= D <= I, T + T^* = A - D, real inner products, 0 < eta <= 1/8, Lg = 1 + ln(1/eta). Fix n >= 1. Let |x|_A^2 = <Ax,x>, Z = max_(0<=k<=n)(A_kf(y_k) + |v_k|^2/2), pos_k = a_kf(x_k) + A_(k-1)f(y_(k-1) - x_k), Dn = sum_(k<=n)(|e_k|^2 + pos_k), t_q = sum_(k<=q)|e_k - e_(k-1)|^2, E_k = A_kf(y_k) + |v_k|^2/2 + eta<Te_k,v_k>, and del_k = e_k - e_(k-1). So |<Ts,s>| <= |s|^2/2, |T| <= m, Z >= |v_0|^2/2 = 1/2, |v_k| <= (2Z)^(1/2), and |y_k| <= (2Z)^(1/2), as y_k is an average of v_1..v_k. Steps 1 to 5 hold for every eta <= 1/8.

**1. Identity (D1).** Use f(y) = f(x) + <Ax,y-x> + f(y-x) at x = x_k, with A_k(y_k - x_k) = a_ke_k and A_(k-1)(y_(k-1) - x_k) = a_k(x_k - v_(k-1)) (from A_kx_k = A_(k-1)y_(k-1) + a_kv_(k-1)):
A_kf(y_k) = A_kf(x_k) + <b_k,e_k> + (eta/2)|e_k|_A^2,
A_(k-1)f(y_(k-1)) = A_(k-1)f(x_k) + <b_k,x_k - v_(k-1)> + A_(k-1)f(y_(k-1) - x_k).
The difference is a_kf(x_k) - <b_k,x_k> + <b_k,v_k> + (eta/2)|e_k|_A^2 - A_(k-1)f(y_(k-1) - x_k). As <b_k,x_k> = 2a_kf(x_k), it is <b_k,v_k> + (eta/2)|e_k|_A^2 - pos_k.
Add |v_k|^2/2 - |v_(k-1)|^2/2 = <e_k,v_k> - |e_k|^2/2. By (4), <e_k + b_k,v_k> = -eta<T del_k,v_k>. The T-terms of the functional change by eta<Te_k,v_k> - eta<Te_(k-1),v_(k-1)> = eta<T del_k,v_k> + eta<Te_(k-1),e_k>. The sum is
E_k - E_(k-1) = -|e_k|^2/2 + (eta/2)|e_k|_A^2 + eta<Te_(k-1),e_k> - pos_k.

**2. Summed form.** E_0 = 1/2. Split e_k = e_(k-1) + del_k in the T-term: eta<Te_(k-1),e_(k-1)> <= (eta/2)|e_(k-1)|^2. So the coefficient of sum|e_k|^2 is at most -1/2 + eta/2 + eta/2 <= -3/8. Cauchy-Schwarz for sum eta<Te_(k-1),del_k>, and -eta<Te_q,v_q> <= eta m|e_q||v_q|, give for every q <= n
(S) A_qf(y_q) + |v_q|^2/2 + (3/8)sum_(k<=q)|e_k|^2 + sum_(k<=q)pos_k <= 1/2 + eta m Dn^(1/2)t_q^(1/2) + eta m|e_q||v_q|.

**3. Bounds (D2).** v_(k-1) - x_k = (A_(k-1)/a_k)(x_k - y_(k-1)) and eta A_(k-1)^2/a_k^2 = A_(k-1)^2/A_k <= A_(k-1). So with P = A_(k-1)|y_(k-1) - x_k|_A^2 and Q = a_k|x_k|_A^2, P + Q = 2pos_k: eta|v_(k-1) - x_k|_A^2 <= P and eta|x_k|_A^2 <= Q (a_k >= eta). Hence eta|v_(k-1)|_A^2 <= 2P + 2Q = 4pos_k. For k >= 2, A_(k-1) >= eta gives eta|y_(k-1) - x_k|_A^2 <= P and eta|y_(k-1)|_A^2 <= 4pos_k.
Also b_k = A(a_kx_k) with a_kx_k = rho_ka_(k-1)y_(k-1) + eta v_(k-1), rho_k <= 1, |Ay| <= |y|_A, a_(k-1) = (eta A_(k-1))^(1/2): |b_k| <= (2 eta Z)^(1/2) + eta(2Z)^(1/2) <= 1.92(eta Z)^(1/2), k <= n.

**4. Start of (D3).** Claim: |e_q|^2 + t_q <= eta(32 Z Lg + 46 Dn) for all q <= n.
Multiply (4) by del_k. <e_k,del_k> = (|e_k|^2 - |e_(k-1)|^2 + |del_k|^2)/2 and eta<T del_k,del_k> >= -(eta/2)|del_k|^2. Sum over k <= q with e_0 = 0:
|e_q|^2/2 + (1-eta)t_q/2 <= -sum_(k<=q)<b_k,del_k> = -<b_q,e_q> + sum_(k<q)<b_(k+1) - b_k,e_k>,
and |<b_q,e_q>| <= |e_q|^2/4 + |b_q|^2 <= |e_q|^2/4 + 4 eta Z.
By (5), a_(k+1)x_(k+1) = rho_(k+1)g_k + eta v_k and a_kx_k = g_k - eta e_k. So b_(k+1) - b_k = A(eta v_k + eta e_k - sig_ky_k) with sig_k = a_k(a_(k+1) - a_k)/a_(k+1) = eta a_k/(a_k + a_(k+1)) <= eta/2. Here a_(k+1)/a_k = eta/(2a_k) + (1 + eta^2/(4a_k^2))^(1/2) decreases as a_k grows, so sig_k increases in k.
First part: <Av_k,e_k> = (|v_k|_A^2 - |v_(k-1)|_A^2 + |e_k|_A^2)/2, so sum_(k<q)(eta<Av_k,e_k> + eta|e_k|_A^2) <= (eta/2)|v_(q-1)|_A^2 + 1.5 eta Dn <= eta Z + 1.5 eta Dn.

**5. The sum Y** = -sum_(k=1..q-1)<c_k,v_k - v_(k-1)>, c_k = sig_kAy_k (empty for q = 1). Summation by parts:
Y = -<c_(q-1),v_(q-1)> + <c_1,v_0> + sum_(k=2..q-1)<c_k - c_(k-1),v_(k-1)>.
- The two boundary terms: at most 2(eta/2)(2Z) = 2 eta Z.
- c_k - c_(k-1) = (sig_k - sig_(k-1))Ay_(k-1) + sig_kA(y_k - y_(k-1)). As sig increases to at most eta/2, the first part gives at most (eta/2)(2Z) = eta Z.
- y_k - y_(k-1) = (a_k/A_k)(v_k - y_(k-1)) = (eta/a_k)(v_k - y_(k-1)). The second part gives at most (eta/2)sum_(k=2..q-1)(eta/a_k)|v_k - y_(k-1)|_A|v_(k-1)|_A, with eta/a_k <= 2/(k+1).
  - k <= N = floor(1/eta) (N >= 8): the product is at most 4Z, and sum_(k=2..N)1/(k+1) <= ln((N+1)/2) <= ln(1/eta). Total at most 4 eta Z(Lg - 1).
  - k > 1/eta: eta/a_k < 2 eta. By Young, eta|v_k - y_(k-1)|_A|v_(k-1)|_A <= eta(|v_k|_A^2 + |y_(k-1)|_A^2 + |v_(k-1)|_A^2/2) <= 4pos_(k+1) + 4pos_k + 2pos_k by step 3. Here k+1 <= q <= n and k >= 2. Total at most eta sum(4pos_(k+1) + 6pos_k) <= 10 eta Dn.

So |Y| <= 3 eta Z + 4 eta Z(Lg - 1) + 10 eta Dn. Together
|e_q|^2/4 + (1-eta)t_q/2 <= eta Z(4 + 1 + 3 + 4(Lg - 1)) + 11.5 eta Dn <= 8 eta Z Lg + 11.5 eta Dn.
Since (1-eta)/2 >= 1/4, multiply by 4. This is the claim.

**6. End.** kap = eta^(3/2)m, W = Z + Dn. By step 4 and Lg >= 1, |e_q| and t_q^(1/2) are at most (46 eta Lg W)^(1/2). With Dn^(1/2) <= W^(1/2) and |v_q| <= (2W)^(1/2), the two error terms of (S) sum to at most R = (1 + sqrt2)46^(1/2)kap Lg^(1/2)W <= 16.4 kap Lg^(1/2)W, for every q <= n.
Take q where Z is attained (for q = 0, Z = 1/2): Z <= 1/2 + R. Take q = n: (3/8)Dn <= 1/2 + R. So W <= (11/3)(1/2 + R) <= 11/6 + 60.2 kap Lg^(1/2)W. W is finite, so **if kap Lg^(1/2) <= 1/122, then Z <= W <= 11/3.**
*Choice of c0.* eta = c0(m^2(1 + ln m))^(-1/3), m >= 1, gives
kap^2Lg = c0^3(1 + ln(1/c0) + (2/3)ln m + (1/3)ln(1 + ln m))/(1 + ln m) <= c0^3(1 + ln(1/c0)), as ln(1 + ln m) <= ln m.
For c0 = 1/42 this is 6.40e-5 < 1/122^2 = 6.71e-5, and it increases with c0, so all c0 <= 1/42 work. Also eta <= 1/42 <= 1/8. K = 2 (m = 1, ln m = 0) is included.
*Result.* n was arbitrary, so with n = r and A_r = a_r^2/eta >= eta(r+1)^2/4, for all r >= 1 and K >= 2:
f(y_r) <= (11/3)/A_r <= 44/(3 eta r^2) = 616 m^(2/3)(1 + ln m)^(1/3)/r^2, with L_A = 2/(5 eta) = 16.8 m^(2/3)(1 + ln m)^(1/3). QED

## Remark on functions that are not quadratic

The proofs of Theorems B and D use that the triangular part T is the same in every cycle. For a convex f that is not quadratic, T is replaced by averages of Hessians along the cycle, which can change from cycle to cycle. For these functions the power of log K is open between 2/3 and 1, for both methods.

## Theorem E (a class of stationary cyclic methods)

**Class S.** A method is given by an integer p >= 0 and real numbers be_1..be_p, c_0..c_p that may depend on K and L, but not on the cycle. In cycle i = 1, 2, ... the blocks are updated in the order k = 1..K:
g_i^k = F^k(x_i^1, ..., x_i^(k-1), x_(i-1)^k, ..., x_(i-1)^K),
x_i^k = x_(i-1)^k + sum_(j=1..p) be_j(x_(i-j)^k - x_(i-j-1)^k) - sum_(j=0..p) c_j g_(i-j)^k,
with x_j = x_0 and g_j = 0 for j <= 0. The output after r cycles is x_r, or the average of x_1..x_r.
So F^k is evaluated once per cycle, only at the cyclic point, and any fixed memory of old steps and old gradient blocks is allowed. The cyclic method without extrapolation is in S. The full gradient method is not: F^k(x_(i-1)) is never available for k > 1. Methods I and II are *not* in S: they also use the full vector F(x_(i-1)) in the extrapolation. For method I, Theorem A applies.

**Theorem E.** Let u0(K) >= 12.4 (true for ln K >= 42), and let a method in S satisfy, with some phi and for all r >= 1, all x_0 and all u,
- Gap(out_r; u) <= phi L|u - x_0|^2/r for every linear monotone F with Lipschitz constant <= L,
- (only needed if the output is x_r) f(out_r) - f* <= phi L|x_0 - x*|^2/r if F is the gradient of a convex quadratic f.

Then phi >= u0(K)/320 >= (ln K - 2.7)/1010.

Proof. L = 1. Put q(lam) = 1 - sum be_jlam^j, c(lam) = sum c_jlam^j. For F = Bx, g_i = Tx_i + Ux_(i-1), so where the series converge
(6) [del q + c(T + lam U)]X = (q + cT)x_0.
Choose del in [3/u0, 3.1/u0] (so del <= 1/4) with q(lam) != 0 at the real point lam = 1 - del; q has finitely many zeros, as q(0) = 1. Let h = c(lam)/q(lam), a real number.

*Case |h| <= del.* Take F(x) = x in one coordinate and 0 in all others, x_0 = 1. There T = 0, U = 1. Then |x_i| <= (2phi/i)^(1/2) for the output x_r, or |x_1 + ... + x_i| <= (2phi i)^(1/2) for the average. (For the average, without the second condition: with e^2 = phi/i the Gap bound for |u| = e/sqrt(1+e^2), u of the sign of out_i, gives |out_i| <= 2e + 4e^2, so |X(lam)| <= 1 + 2(phi/del)^(1/2) + 4phi; with |X| >= 1/(2del) and del <= 1/4 this also gives phi >= 1/(32 pi del).) In both cases X(lam) converges; sum i^(-1/2)lam^i <= (pi/del)^(1/2) and sum i^(1/2)lam^i <= del^(-3/2), so |X(lam)| <= 1 + (2 pi phi/del)^(1/2). By (6), (del + lam h)X = 1, so |X| >= 1/(2del). Hence (2 pi phi/del)^(1/2) >= 1/(2del) - 1 >= 1/(4del) and phi >= 1/(32 pi del) >= u0/312.

*Case |h| > del.* Let B' = (I/10 + sgn(h)Q)/1.1. |B'| <= 1 and <B'x,x> = |x|^2/11. By Lemma 2, T' + lam U' has the real eigenvalue nu' = (lam/10 + sgn(h)nu(lam))/1.1, and sgn(h)nu' <= -lam(del u0 - 1/10)/1.1 <= -(3/4)(2.9)/1.1 < -1 (for h < 0 the term lam/10 helps). Put B = sB' with s = del/|h nu'| in (0,1). Then del + h s nu' = 0, so there is w != 0 with w^T[del q + c(T + lam U)] = 0. The Gap bound with |x_0| = 1, |u| = 1 gives <Bu,out_r> <= s/11 + 4phi, and the best u gives |out_r| <= C(B,phi) for all r. So X(lam) converges, and (6) gives w^T(q + cT)x_0 = 0 for all x_0. But q + cT is invertible, since q != 0 and T is nilpotent. So w = 0, a contradiction: in this case no phi exists. QED

**Proposition F (coefficients of period two: no logarithm).** Let the numbers be_j, c_j in class S be allowed to depend on the cycle i, but with period two for i >= 3. Then there is a method whose averages over the moving cycles satisfy Gap <= L|u - x_0|^2/floor(r/2) for all monotone L-Lipschitz F. If the coefficients may depend on i in any way and the memory is not bounded, there is one with f(y) - f* <= 5M|x_0 - x*|^2/floor((r-1)/2)^2 for convex f, r >= 3.
Proof. In an odd cycle let x not move. Then g_i = F(x_(i-1)) is the full vector at one point. In an even cycle ignore the new gradient blocks and step with the stored full vectors. So two cycles simulate any method that is linear in full gradients. Take method I with a single block, x <- x - (1/(2L))(2F(x) - F(x_old)), and F(x) in place of the bracket in the first step: Theorem 6 with K = 1 gives the first bound. For the second one take method II with a single block: the error of the gradient is 0, the proof of Theorem 7 works with L_A = M, and the iterates visit the points x_k; the last cycle moves to y. QED

So the logarithm is not a law for all methods that read one gradient block per step at cyclic points. In class S it is the price of repeating the same update in every cycle (Theorem E). A class that allows coefficients to change must exclude idle or almost idle cycles, or it contains the full gradient method at the cost of a factor 2. This also means that Theorems 6 and 7 are not optimal among all such methods, if cycles are counted.
