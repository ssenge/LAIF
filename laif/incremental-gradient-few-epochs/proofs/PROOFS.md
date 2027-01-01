# Incremental gradient descent with few epochs, strongly convex components: proofs

## 1. Setting and statements

n >= 2, f_i is mu-strongly convex and L-smooth, F is the average of the f_i, x* its minimizer, kappa = L/mu, |grad f_i(x*)| <= G with G > 0 (Assumption 2.5 of [1]). An epoch takes the steps x <- x - eta grad f_i(x) in a fixed order, with a constant step eta. x^k is the point after k epochs, D = |x_0 - x*|. No second derivatives are needed.

Notation: S = n eta (time per epoch), s = L S, Lambda = eta mu nK, so S = Lambda/(mu K) and s = Lambda kappa/K.

- **Theorem 1** (Section 2): upper bounds for the last iterate and every fixed order.
- **Theorem 2** (Section 3): upper bounds if the order changes from epoch to epoch.
- **Theorem 3** (Section 4): the fourth power of the logarithm is necessary for distant starts.

**Corollary (order for a fixed order of the components).** Let K >= 2, kappa >= 2, mu D/G >= C sqrt(kappa) with an absolute constant C, and nK >= kappa Lambda with Lambda = max(1, ln((1 + mu D/G) max(1, K^2/kappa))), which is at least the Lambda of each part of Theorem 1 that is used. Take the worst case over all components as above and all starts with |x_0 - x*| <= D. Then the best constant step gives, up to logarithms of kappa, K and mu D/G,

| epochs | order of F(x^K) - F* | upper bound | lower bound |
|---|---|---|---|
| K <= sqrt(kappa) | L G^2/mu^2 | Theorem 1 (iii) | [1, Theorem 3.3] for K <= kappa/(16 pi), and (L) |
| sqrt(kappa) <= K <= kappa | (L G^2/mu^2) kappa^2/K^4 | Theorem 1 (i) | [1, Theorem 3.3] for K <= kappa/(16 pi), and (L) |
| K >= kappa | L G^2/(mu^2 K^2) | Theorem 1 (ii); known, [1, Proposition 4.2] | [1, Theorem 4.1] |

(L) For 2 <= K <= kappa apply [1, Theorem 4.1] with the smaller smoothness constant L'' = mu K <= L, whose condition number is K. The instance is also L-smooth, and it gives F(x^K) - F* >= c L'' G^2/(mu^2 K^2) = c G^2/(mu K) = c (K/kappa)^3 (L G^2/mu^2) kappa^2/K^4. For K >= kappa/(16 pi) this is the order in the table up to a constant, since min(1, kappa^2/K^4) <= kappa^2/K^4. The instances of [1] start at distance of order at most sqrt(kappa) G/mu, which is the reason for the condition on D. For n >= 3 the lower bounds do not need the condition on nK.

**On the condition nK >= kappa Lambda.** Proposition 3.4 of [1] has a condition of the same kind. Some condition is needed for distant starts: for F = mu x^2/2 + L y^2/2, all f_i = F, start (D, D) and kappa >= 4, every constant step leaves at least (mu/2) e^(-8nK/kappa) D^2. (If eta > 2/L, y does not shrink; otherwise (1 - eta mu)^(2nK) >= e^(-4 eta mu nK) >= e^(-8nK/kappa).)

## 2. Upper bound, fixed order

Write g_i = grad f_i(x*) (sum zero), D_i(x) = f_i(x) - f_i(x*) - <g_i, x - x*>. D_i is convex, L-smooth, and has minimum 0 at x*. Hence
 (a) |grad D_i(x)|^2 <= 2 L D_i(x);
 (b) <grad D_i(x), x - x*> >= D_i(x) + |grad D_i(x)|^2/(2L)  (the left side is D_i(x) plus the Bregman divergence of D_i at x* from x, which is at least |grad D_i(x)|^2/(2L) as grad D_i(x*) = 0);
 (c) D_i(x) <= 2 D_i(y) + L |x - y|^2  (smoothness at y, (a), and sqrt(2L D_i(y)) r <= D_i(y) + L r^2/2);
 (d) the average of D_i(x) over i is F(x) - F*.
(c) also holds with F - F* in place of D_i.

**Lemma 1 (periodic orbit).** Let 0 < eta <= 1/L. The epoch map has a unique fixed point z_0. With z_i = z_(i-1) - eta grad f_i(z_(i-1)), z_n = z_0:
 (1) (1/n) sum_i D_i(z_(i-1)) <= L S^2 G^2/2;
 (2) |z_0 - z_i| <= S G (1 + s)/2 for all i;
 (3) F(z_0) - F* <= L S^2 G^2 (1 + (1+s)^2/4);
 (4) |z_0 - x*| <= G/mu, so F(z_0) - F* <= L G^2/(2 mu^2).

Proof. Each step map contracts by the factor 1 - eta mu (strong convexity, eta <= 1/L), so there is a unique fixed point. At x* step i
moves by at most eta G, so the largest distance m of the orbit from x* obeys m <= (1 - eta mu) m + eta G. This is (4).

Let p_i = -eta (g_1 + ... + g_i). Then p_0 = p_n = 0 and |p_i| <= eta G min(i, n-i) <= SG/2. Put y_i = z_i - x* - p_i and
h_i = grad D_i(z_(i-1)). Then y_i = y_(i-1) - eta h_i and y_n = y_0. Write D_i for D_i(z_(i-1)). By (b), (a) and sqrt(2 L D_i) q <= D_i/2 + L q^2 with q = SG/2,

 |y_i|^2 - |y_(i-1)|^2 = -2 eta <h_i, z_(i-1) - x*> + 2 eta <h_i, p_(i-1)> + eta^2 |h_i|^2
   <= -2 eta D_i - (eta/L)|h_i|^2 + eta D_i + eta L S^2 G^2/2 + eta^2 |h_i|^2
   <= -eta D_i + eta L S^2 G^2/2.                                                             (5)

Sum over the period: the left side vanishes, which is (1).
For (2): y_0 - y_i is the sum of eta h_j over j <= i and also minus the sum over j > i, so its norm is at most half of eta sum_j |h_j|. By (a), Cauchy-Schwarz and (1),
eta sum_j |h_j| <= S sqrt(2L L S^2 G^2/2) = S s G. Add |p_i| <= SG/2.
For (3): by (d), (c), (1), (2), F(z_0) - F* = avg D_i(z_0) <= 2 avg D_i(z_(i-1)) + L max_i |z_0 - z_(i-1)|^2 <= L S^2 G^2 + L S^2 G^2 (1+s)^2/4. QED

**Theorem 1.** For every 0 < eta <= 1/L, every fixed order, every dimension and every start,

 F(x^K) - F* <= 2 L S^2 G^2 (1 + (1+s)^2/4) + L e^(-2 eta mu nK) (D + G/mu)^2.                   (6)

Hence, with u = mu D/G and eta = Lambda/(mu nK):
 (i) sqrt(kappa) <= K <= kappa, Lambda = max(1, ln((1+u) K^2/kappa)), nK >= kappa Lambda:  F(x^K) - F* <= (4 Lambda^4 + 1) (L G^2/mu^2) kappa^2/K^4.
 (ii) K >= kappa, Lambda = max(1, ln((1+u) K)), nK >= kappa Lambda:  F(x^K) - F* <= (2 Lambda^2 (1 + (1+Lambda)^2/4) + 1) L G^2/(mu^2 K^2).
 (iii) every K with nK >= kappa Lambda, Lambda = max(1, ln(1+u)):  F(x^K) - F* <= 2 L G^2/mu^2, without a logarithm.

Proof. Contraction and (4) give |x^K - z_0| <= e^(-eta mu nK) (D + G/mu). Apply (c) to F between x^K and z_0, then (3). This is (6).
(i) Here s = Lambda kappa/K >= 1, so 1 + (1+s)^2/4 <= 2 s^2 and the first term is at most 4 L^3 S^4 G^2 = 4 Lambda^4 (L G^2/mu^2) kappa^2/K^4.
The choice of Lambda gives e^(-Lambda)(1+u) <= kappa/K^2, so the second term is at most (L G^2/mu^2) kappa^2/K^4.
(ii) Here s <= Lambda and e^(-Lambda)(1+u) <= 1/K. (iii) |x^K - x*| <= e^(-Lambda) D + G/mu <= 2G/mu, and F - F* <= (L/2)|x - x*|^2. QED

Strong convexity of the single components is used only for the contraction and for (4); (1) to (3) hold for any periodic orbit of convex components.

## 3. Upper bound, orders that change from epoch to epoch

**Theorem 2.** Let eta <= 1/L, K even, any order in each epoch. Let A be the average of F(x^k) - F* over k = K/2, ..., K-1 (epoch starts). Then

 A <= (2 + 4 s^2) ( (2/(SK)) (e^(-eta mu nK/2) D^2 + L S^2 G^2/mu) + L S^2 G^2/2 ) + L S^2 G^2/2.

For sqrt(kappa) <= K <= kappa, Lambda = max(1, 2 ln(u^2 K^2/kappa)) and nK >= kappa Lambda and eta = Lambda/(mu nK) this is at most 27.5 Lambda^4 (L G^2/mu^2) kappa^2/K^4.
By convexity the bound holds for F at the mean of these iterates, and the best of them satisfies it too.

Proof. (5) holds in every epoch, since p_0 = p_n = 0. With Dbar_k the average Bregman term in epoch k,
 S Dbar_k <= |x^k - x*|^2 - |x^(k+1) - x*|^2 + L S^3 G^2/2.
As in (2), now with the full sum, every iterate of the epoch is within S sqrt(2L Dbar_k) + SG/2 of x^k. So by (c), (d)
 F(x^k) - F* <= 2 Dbar_k + L (4 L S^2 Dbar_k + S^2 G^2/2) = (2 + 4s^2) Dbar_k + L S^2 G^2/2.
Sum over the second half and divide by K/2. The distance at epoch K/2 is bounded by inequality (21) of [1], unrolled:
|x^(K/2) - x*|^2 <= e^(-eta mu nK/2) D^2 + L S^2 G^2/mu. This gives the formula.
In the stated range s >= 1, 2/(SK) = 2 mu/Lambda <= 2 mu and 2 + 4s^2 <= 6 s^2, so A <= 15.5 L s^2 S^2 G^2 + 12 s^2 mu e^(-Lambda/2) D^2.
The choice of Lambda gives mu e^(-Lambda/2) D^2 <= L S^2 G^2. QED

For the last iterate with changing orders, (iii) and the bound of Proposition 3.4 of [1] hold; the rate above is not proved for it.

## 4. Lower bound: the fourth power of the logarithm is needed for distant starts

**Lemma 2.** Rotating instance of [1]: L' = L/2, f_1(x,y) = mu x^2/2 + L' y^2/2 - G x, f_i = f_1 rotated by (i-1) delta, delta = 2 pi/n, n >= 3,
kappa >= 4. If eta <= 2/L and s >= 8 pi^2/n, the fixed point w of the epoch map has |w| >= S^2 L' G/(2 (S^2 mu L' + 4 pi^2)).

Proof. Each step has the form w -> w - eta (Hw - G e_1) in a frame turned by delta, H = diag(mu, L'), so w solves (R_delta - I + eta H) w = eta G e_1.
With c = 1 - cos(delta) the determinant is Delta = (eta mu - c)(eta L' - c) + sin^2(delta) = eta^2 mu L' - c eta (mu + L') + 2c, positive because
eta (mu + L') <= 3/2, and the first coordinate of w is eta G (eta L' - c)/Delta. Now 2c <= delta^2 = 4 pi^2/n^2 <= eta L', so eta L' - c >= eta L'/2 and
Delta <= eta^2 mu L' + 4 pi^2/n^2. Multiply numerator and denominator by n^2. The solution is the fixed point, as the epoch map is a contraction. QED

**Theorem 3.** Let kappa >= 4, mu D/G >= max(kappa, e^4), Lambda_0 = (1/4) ln(mu D/G), n >= 3, Lambda_0 sqrt(kappa) <= K and
K <= n Lambda_0 kappa/(8 pi^2) (for n >= 79 every K <= kappa is allowed). There is a 4-dimensional F in the class of Theorem 3.3 of [1] and a start at
distance sqrt(2) D such that every constant step leaves

 F(x^K) - F* >= 5.0e-7 Lambda_0^4 (L G^2/mu^2) kappa^2/K^4.

Proof. F is the sum, in separate coordinates, of mu x^2/2 (start D), the rotating instance (start 0) and L v^2/2 (start D); in the first and last part all
components are equal. Put B = Lambda_0^4 (L G^2/mu^2) kappa^2/K^4. Since K >= Lambda_0 sqrt(kappa), B <= L G^2/mu^2 = kappa G^2/mu <= G D.
- eta > 2/L: |v| does not shrink, so the gap is at least L D^2/2 >= G D/2.
- eta <= 2/L, eta mu nK <= Lambda_0: eta mu <= 1/2, so the gap is at least (mu/2) e^(-4 Lambda_0) D^2 = G D/2.
- eta <= 2/L, eta mu nK >= Lambda_0 >= 1: S >= S_0 = Lambda_0/(mu K), so s >= Lambda_0 kappa/K >= 8 pi^2/n. The start 0 gives |x^K| >= (1 - 1/e)|w|. The bound
  of Lemma 2 increases with S, and S_0^2 mu L' = Lambda_0^2 kappa/(2K^2) < 4 pi^2, so |w| >= S_0^2 L G/(32 pi^2). The gap of this part is
  (mu + L')/4 |x^K|^2 >= (L/8)(1 - 1/e)^2 S_0^4 L^2 G^2/(32 pi^2)^2 >= 5.0e-7 B. QED

For K <= kappa, (i) of Theorem 1 has in this range Lambda <= ln((1+u) kappa) <= 2 ln(1+u), so for nK >= kappa Lambda the two bounds agree up to an absolute constant factor, logarithms included. (Here the start has distance sqrt(2) D, which changes u by the factor sqrt(2).)

## References

1. Y. Kim, J. Cha, C. Yun. Incremental Gradient Descent with Small Epoch Counts is Surprisingly Slow on Ill-Conditioned Problems. ICML 2025. arXiv:2506.04126
