# A constant that works in all degrees: proof of Theorem 1 and of Propositions 2 and 3

C_n: polynomials f = sum a_j X^j of exact degree n, all a_j > 0, only real zeros. T_p f = sum a_j^p X^j.
E = set of p > 0 such that T_p f is real-rooted for every f in C_n and every n.

**Theorem 1.** There is an absolute constant p0 such that for every real p ≥ p0, every n and every f in C_n
the polynomial T_p f has n distinct real zeros.

**Proposition 2.** E is closed and closed under addition, and contains 1, 2, 3, ... In particular [2,oo) is contained in E if and only if [2,3] is.

**Proposition 3.** Let q > 0. The statement "for every n and f in C_n, sum_j binom(n,j) a_j^q X^j is real-rooted" holds if and only if q is in E.

**Proposition 4.** For f in C_n and p > log 4 / log(1/M_n), M_n = max_j j(n-j)/((j+1)(n-j+1)), T_p f has n distinct real zeros.

Classical facts used:
- Newton: a_{j-1}a_{j+1} ≤ [j(n-j)/((j+1)(n-j+1))] a_j^2 for f in C_n.
- Malo/Schur: if sum a_j X^j and sum b_j X^j have nonnegative coefficients and only real zeros, so has sum a_j b_j X^j.
- Hurwitz, Rouche, Cauchy estimates, Chebyshev's inequality, Cauchy-Binet.

C denotes absolute constants, which may change from line to line.

## 1. The short propositions

*Prop. 2.* Closed: Hurwitz. If p, p' in E, then a_j^{p+p'} = a_j^p a_j^{p'} and Malo/Schur applies. 1 is in E. If [2,3] is in E, adding 1 repeatedly gives [2,oo). ∎

*Prop. 3.* If q in E, apply Malo/Schur to T_q f and (1+X)^n. Conversely assume the statement for q, let f in C_d. For M ≥ 1, e > 0 let
F = f(X) (X+e)^M (1+eX)^M in C_n, n = 2M+d. As e → 0 its coefficients tend to those of X^M f. By the statement for F and Hurwitz,
sum_{i≤d} binom(2M+d, M+i) a_i^q X^i is real-rooted. Divide by binom(2M+d,M); for fixed i, binom(2M+d,M+i)/binom(2M+d,M) → 1 as M → oo.
By Hurwitz T_q f is real-rooted. ∎

**Lemma 1 (sign test).** f in C_n, 1 ≤ j ≤ n-1, N_j = a_{j-1}a_{j+1}/a_j^2, rho_j = (a_{j-1}/a_{j+1})^{1/2}. If N_j^p < 1/4 then (-1)^j T_p f(-rho_j^p) > 0.
Proof. The numbers a_k^p rho_j^{pk}, divided by the one at k = j, are 1 at j and u = N_j^{p/2} < 1/2 at j-1 and j+1. By strict log-concavity they decrease strictly on both sides of j. So the
alternating sum on each side of j lies in [-u, 0], and the total has sign (-1)^j since 1 - 2u > 0. ∎

rho_1 < rho_2 < ... < rho_{n-1} by strict log-concavity. T_p f is positive at 0 and has sign (-1)^n at -oo.
So it is enough to find points 0 < x_1 < ... < x_{n-1} with sign (-1)^j of T_p f(-x_j^p). (S)
With x_j = rho_j this and Newton prove Prop. 4. For Theorem 1, x_j = rho_j is used when the local variance is at most p/4, and a saddle point value close to rho_j otherwise.

## 2. Set-up, and small variance

f = c prod(1+r_i X). For rho > 0 put p_i = rho r_i/(1+rho r_i), q_i = 1-p_i, pi_k = a_k rho^k/f(rho). (pi_k) is the law of a sum K of independent Bernoulli(p_i) variables;
mu = sum p_i, s2 = sum p_i q_i are its mean and variance. Let phi(u) = E e^{iuK}. Then |phi(u)|^2 = prod(1 - 4p_iq_i sin^2(u/2)), so  
&emsp;|phi(u)| ≤ exp(-2 s2 sin^2(u/2)) ≤ exp(-2 s2 u^2/pi^2) for |u| ≤ pi.   (1)  
Also d mu/d log rho = s2 and |d log s2/d log rho| = |sum p_iq_i(1-2p_i)|/s2 ≤ 1.   (2)
For the choice rho = rho_j write s2_j for s2; then pi_{j-1} = pi_{j+1} and pi_j is the largest of the pi_k.

**Lemma 2.** For every M there is c(M) > 0 with N_j ≤ 1 - c(M) whenever s2_j ≤ M (all n, f, j).
Proof. Let m be the number of p_i > 1/2. K = m + X - Y with X, Y independent sums of Bernoulli variables with parameters p_i (p_i ≤ 1/2), resp. q_i (p_i > 1/2). So
EX + EY ≤ 2 s2 ≤ 2M. Let x_k, y_l be their laws. pi_{j+b-a} = sum_k x_{k-a} y_{k-b+m-j} for a, b in {0,1}. By Cauchy-Binet
D = pi_j^2 - pi_{j-1}pi_{j+1} is a sum of products of a 2x2 minor of (x_{k-a}) and one of (y_{k-b+m-j}); all these are ≥ 0 by log-concavity. Keep only adjacent columns, and use Newton for X
and Y in the form x_k^2 - x_{k-1}x_{k+1} ≥ x_k^2/(k+1):  
&emsp;D ≥ sum_k x_k^2 y_l^2/((k+1)(l+1)),  l = k+m-j.  
By Chebyshev P(|K-mu| ≤ sqrt(2 s2)) ≥ 1/2, so pi_j = max ≥ g := 1/(2(2 sqrt(2M)+1)). Take an integer R ≥ 4M/g. By Markov P(X > R or Y > R) ≤ 2M/R ≤ pi_j/2 (the event is contained in {X>R} u {Y>R}).
So pi_j/2 ≤ sum_{k,l≤R} x_k y_l ≤ D^{1/2} (sum_{k,l≤R}(k+1)(l+1))^{1/2} ≤ D^{1/2}(R+1)^{3/2} (sums over k, with l = k+m-j), and 1 - N_j = D/pi_j^2 ≥ 1/(4(R+1)^3). ∎

## 3. An analytic interpolation of log pi_k

Let K(z) := log E e^{zK} = sum log(q_i + p_i e^z) (the function is written K( . ), the variable K), analytic in |Im z| < pi.

**Lemma 3.** For complex |t| ≤ 1: |K''(t)| ≤ 6 s2. For |t| ≤ 1/2: |K'''| ≤ 12 s2, |K''''| ≤ 48 s2. For |t| ≤ r0 := 1/120: |K''(t) - s2| ≤ s2/10.
Proof. With e^c = p_i/q_i the i-th term of K'' is 1/(4cosh^2((c+t)/2)), and |cosh((x+iy)/2)|^2 = (cosh x + cos y)/2. As cos(Im t) > 0 and cosh(c+Re t) ≥ e^{-|Re t|}cosh c, its modulus is at most
p_iq_i (1+cosh c) e^{|Re t|}/cosh c ≤ 2e p_iq_i. The rest is Cauchy's estimate on discs of radius 1/2 and integration. ∎

So K' is injective on |t| < r0 and maps |t| < r onto a set containing |z-mu| < 0.9 r s2, for r ≤ r0. For z = K'(t): |z-mu| is between 0.9 s2|t| and 1.1 s2|t|.

Define the entire function a(z) = (1/2pi) int_{-pi}^{pi} phi(u) e^{-iuz} du. For integers a(k) = pi_k (0 outside 0..n). a is real on R.

**Lemma 4.** There are absolute r1, M1 > 0 such that for s2 ≥ M1, |t| < r1, z = K'(t):  
&emsp;a(z) = e^{K(t)-zt} (2 pi K''(t))^{-1/2} (1 + eps), |eps| ≤ C/s2 ≤ 1/2.  
Proof. a(z) = (1/2 pi i) int e^{K(s)-zs} ds from -i pi to i pi, and e^{K(s)} is entire. Let b = r0/2 and use the polygon -i pi, -ib, t-ib, t+ib, ib, i pi. Choose r1 ≤ b/25 with 1.1 pi r1 + 0.55 r1^2 ≤ b^2/pi^2.
 - Outer parts s = iu, b ≤ |u| ≤ pi: by (1) the integrand is at most exp(-2 s2 u^2/pi^2 + pi|Im z|), |Im z| ≤ 1.1 s2|t|. Since K(t)-tK'(t) = -t^2 int_0^1 xK''(xt)dx has modulus ≤ 0.55 s2|t|^2, the quotient by  
&emsp;|e^{K(t)-zt}| is at most exp(-s2 b^2/pi^2).  
 - Inner parts s = t+v: since K'(t) = z, K(t+v) - z(t+v) - (K(t)-zt) = v^2 int_0^1 (1-x)K''(t+xv)dx, with real part at most (s2/2)(Re v^2 + |v|^2/10).  
&emsp;On the two connecting segments v = ±ib - tx, 0≤x≤1, so Re v^2 ≤ -0.9b^2, |v|^2 ≤ 1.1 b^2, and the quotient is at most exp(-0.39 s2 b^2).  
&emsp;On v = iu, |u| ≤ b, the real part is at most -0.45 s2 u^2, and the exponent is -K''(t)u^2/2 + W, W = -iK'''(t)u^3/6 + O(s2 u^4). As |e^W - 1 - W| ≤ (|W|^2/2) max(1, e^{Re W}), the integral is  
&emsp;int e^{-K''(t)u^2/2}(1+W)du + O(int (s2^2u^6) e^{-0.45 s2 u^2}du); the cubic term is odd and drops out, and the rest is (2 pi/K''(t))^{1/2}(1+O(1/s2)). ∎  

So a has no zeros on {K'(t): |t| < r1}, and l(z) := log a(z) (real on the real axis) is analytic there.

**Lemma 5.** There are absolute r > 0, M2 such that for s2 ≥ M2 on the disc |z-mu| ≤ r s2:  
&emsp;|l''(z) + 1/s2| ≤ C(|z-mu|+1)/s2^2 and ≤ 1/(20 s2);  |l'''(z)| ≤ C/s2^2;  |l'(mu)| ≤ C/s2.  
Proof. l = [K(t)-zt] + [-log(2 pi K''(t))/2 + log(1+eps)]. The first bracket has z-derivatives -t, -1/K''(t), K'''(t)/K''(t)^3. The second is a constant plus an analytic function bounded by C, so by Cauchy (discs of radius c s2)
its first, second, third derivatives are O(1/s2), O(1/s2^2), O(1/s2^3). Finally |1/K''(t) - 1/s2| ≤ C|t|/s2 and |t| ≤ |z-mu|/(0.9 s2). Decrease r. Since s2 ≤ min(mu, n-mu) and r < 1, the real window lies in [0,n]. ∎

Take rho = rho_j with s2 = s2_j ≥ M2 (M2 enlarged if needed). l is strictly concave on the real window with maximum within C of mu, so by log-concavity the sequence (pi_k) is strictly monotone at distance > C from mu on either side; as pi_{j-1} = pi_{j+1},
|j - mu| ≤ C. From l(j+1) = l(j-1): |l'(j)| ≤ C/s2^2.   (3)
 log N_j = l(j+1)+l(j-1)-2l(j) ≤ -0.95/s2_j.   (4)
 log(rho_{j+1}/rho_j) = -(1/2)[l(j+2)-l(j+1)-l(j)+l(j-1)] = (1+O(1/s2_j))/s2_j  (if j+1 ≤ n-1), and the same with s2_{j+1} in place of s2_j if s2_{j+1} ≥ M2.   (5)
 (rho_{j+1}^2/rho_j^2 = a_j a_{j+1}/(a_{j+2}a_{j-1}), and powers of rho cancel.)

**Corollary (regime A).** If p ≥ p0 and s2_j ≤ p/4, then N_j^p < 1/4.
Proof. If s2_j ≥ M2, N_j^p ≤ e^{-3.8} by (4). If s2_j < M2 use Lemma 2 and p0 > log 4/(-log(1-c(M2))). ∎

## 4. Large variance (regime B)

Fix r, M2 and the constants C, C3 first. Then take p0 ≥ 8 M2 so large that 40 th ≤ r/2 for th = pi/p, p ≥ p0, and that every C th below is as small as required.
Let p ≥ p0, th = pi/p, j with s2 := s2_j ≥ p/8, rho = rho_j, l as above, h = s2/p ≥ 1/8. For real |lam| ≤ 3 th consider rho' = rho_j e^{lam}:  
&emsp;S(lam) = sum_k (-1)^k (pi_k e^{lam k})^p = (positive factor)·T_p f(-(rho')^p).  
C th is as small as we like for p0 large, and 1/s2 ≤ 8/p ≤ 3 th. All points used below, up to x0 ± (R+3), lie in |z-j| ≤ 40 th s2, where by Lemma 5 and |j-mu| ≤ C  
&emsp;|l'' + 1/s2| ≤ C th/s2,  |l'''| ≤ C/s2^2.   (6)  

**Saddle.** z → z + s2(l'(z)+lam+i th) is a contraction of the disc |z-j| ≤ 5 th s2 into itself (by (3), (6)). So there is exactly one z· = z·(lam) = x0 + iH in it with l'(z·) = -lam - i th; it is smooth in lam.
From Im l'(z·) = int_0^H Re l''(x0+iy)dy we get H = th s2 (1+O(th)). Put L = l + lam z. From Re L'(z·) = 0 and |Im l''(x0+iy)| ≤ Cy/s2^2: |L'(x0)| ≤ C H^2/s2^2 ≤ C th^2.   (7)
Define Psi(lam) = (1/pi) Im[ p L(z·) + i pi z· ]. As pL + i pi z is stationary at z·, Psi'(lam) = pH/pi = s2(1+O(th)) > 0.   (8)

**Lemma 6.** S(lam) = B [cos(pi Psi(lam)) + e], B > 0, |e| < 1/2.
Proof. Let R = 10 th s2 (= 10 pi h ≥ 3.9), let c-, c+ be half-integers with x0 - c- and c+ - x0 in [R,R+1), and integrate e^{pL(z)}/(2i sin(pi z)) over the boundary of [c-,c+] x [-H,H]. The residue theorem gives sum_{c-<k<c+} (-1)^k e^{pL(k)}.
On Im z = H, 1/sin(pi z) = -2i e^{i pi z}/(1-e^{2 pi i z}). By symmetry the horizontal sides give
 2 Re I, I = int_{c-}^{c+} e^{pL(x+iH) + i pi(x+iH)} (1-e^{2 pi i(x+iH)})^{-1} dx.
 (a) Put G = |e^{pL(z·)+i pi z·}|. Along the line, with t = x - x0, the exponent is that at z· plus -(p t^2/(2 s2))(1+O(th)), by (6). So without the last factor the integral is  
&emsp;e^{pL(z·)+i pi z·} (2 pi h)^{1/2} (1+O(th)+O(e^{-40})); truncation costs e^{-R^2/(2h)} ≤ e^{-50 pi^2 h}. The last factor is 1 + O with |O| ≤ e^{-2 pi H}/(1-e^{-2 pi H}) ≤ 0.11, as 2 pi H ≥ 0.95·2 pi^2 h ≥ 2.34.  
 (b) Size of G: Re L(z·) = L(x0) - int_0^H (H-y) Re l''(x0+iy) dy, so log G ≥ pL(x0) + pH^2/(2 s2) (1-C th) - pi H = pL(x0) - (1+O(th)) pi^2 h/2.
 (c) Vertical sides: at c+ + iy (same at c-), using (7), p|L'(x0)|(R+1) ≤ C th h, and (6),  
&emsp;p Re L ≤ pL(x0) + C th h - (1-C th) pR^2/(2 s2) + (1+C th) pH^2/(2 s2) ≤ pL(x0) - 49 pi^2 h,  
&emsp;as pR^2/(2s2) = 50 pi^2 h, pH^2/(2 s2) = (1+O(th)) pi^2 h/2 (the loss O(th)h is covered by the remaining 0.5 pi^2 h). |sin(pi z)| ≥ 1 there. Both sides together: at most 2H e^{pL(x0)-49 pi^2 h}.  
 (d) Terms with k > c+ (same for k < c-): the first is at most e^{pL(x0)-49 pi^2 h}, and there p L' ≤ C th - 0.9·10 pi < -28, so the first ratio is below e^{-28}; by log-concavity of (pi_k e^{lam k}) all later ratios are smaller. Sum at most 1.1 times the first.
 By (b), (c), (d) the terms (c), (d) together are at most (2H+3) e^{-48 pi^2 h} G ≤ 1e-20 (2 pi h)^{1/2} G for h ≥ 1/8. With B = 2(2 pi h)^{1/2} G and p0 large the lemma follows. ∎

**Lemma 7.** |Psi(0) - j| ≤ C th^2 s2. So there is a unique lam_j with |lam_j| ≤ C3 th^2 ≤ th/4 and Psi(lam_j) = j, and S(lam_j) has sign (-1)^j.
Proof. lam = 0: by (3), (7), (6): |x0 - j| ≤ C s2(th^2 + 1/s2^2) ≤ C th^2 s2. Im l(z·) = H l'(x0) - int_0^H (H-y) Im l''(x0+iy)dy, so |Im l(z·)| ≤ C th^2 H + CH^3/s2^2 ≤ C th^3 s2.
As Psi(0) = x0 + (p/pi) Im l(z·) and p/pi = 1/th, the first claim follows. Then use (8) and Lemma 6. ∎

## 5. Order of the points; end of the proof

x_j := rho_j if s2_j ≤ p/4 (type A), x_j := rho_j e^{lam_j} if s2_j > p/4 (type B). Signs: Corollary and Lemma 1, resp. Lemma 7. We show x_j < x_{j+1}; then (S) proves Theorem 1.

*Both type A.* rho_j < rho_{j+1}.

*One of each.* Let i be the type B index. By (5) and (2), s2_j and s2_{j+1} differ by a factor 1+O(1/p), so s2_i ≤ p/3, and log(rho_{j+1}/rho_j) ≥ 0.9/s2_i ≥ 2.7/p, while |lam_i| ≤ C3 pi^2/p^2.

*Both type B.* Compare the interpolations l_j, l_{j+1} for the radii rho = rho_j < rho' = rho_{j+1}; d := log(rho'/rho) ≤ 1.1/s2_j, s2 = s2_j.
On the slit plane let Q_rho(z) = (1/2 pi i) int_{|w|=rho} f(w) w^{-z-1} dw (arg from -pi to pi). Then a_j(z) = rho^z Q_rho(z)/f(rho), likewise for j+1. By Cauchy's theorem Q_rho' - Q_rho is the sum of two integrals along the sides of the slit, so
 |Q_rho'(z) - Q_rho(z)| ≤ (1/pi) e^{pi|Im z|} int_rho^rho' |f(-y)| y^{-Re z-1} dy.
By (1) at u = pi, |f(-y)| ≤ f(y) e^{-2 s2(y)}, with s2(y) ≥ 0.9 s2; and f(y)y^{-x} ≤ C f(rho)rho^{-x} for |x-mu| ≤ s2, y in [rho,rho'], since |log y/rho| ≤ 1.1/s2. For |z-j| ≤ 45 th s2 (th small) Lemma 4 gives |a_j(z)| ≥ e^{-0.1 s2}, and
pi|Im z| ≤ 0.1 s2. Hence |Q_rho'/Q_rho - 1| ≤ e^{-s2}, that is
 l_{j+1}(z) = l_j(z) + d z + const + w(z), const real, |w| ≤ 2e^{-s2} for |z-j| ≤ 45 th s2.
By Cauchy's estimate |w'|, |w''|, |w'''| ≤ C e^{-s2} on |z-j| ≤ 40 th s2, so (3) and (6) hold for l_j + s w, s in [0,1]. The saddles for j and for j+1 lie in this disc, where Re(l_j + s w)'' < 0, so (l_j + s w)' is injective there and they coincide at s = 1. The derivative in s of the critical value of p(l_j + s w + lam z) + i pi z is p w(z·_s), so for |lam| ≤ 3 th, |lam - d| ≤ 3 th
 |Psi_j(lam) - Psi_{j+1}(lam - d)| ≤ (2p/pi) e^{-s2} ≤ 1/2   (s2 > p/4, p0 large).
Take lam = lam_{j+1} + d; |lam| ≤ th/4 + 4.4/p ≤ 3 th. Then Psi_j(lam) ≥ j+1-1/2 > j = Psi_j(lam_j), and Psi_j is increasing on |lam| ≤ 3 th, so lam > lam_j, i.e. x_{j+1} = rho_j e^{lam_{j+1}+d} > x_j. ∎

