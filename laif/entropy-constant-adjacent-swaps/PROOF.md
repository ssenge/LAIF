# Proof: the entropy constant of random adjacent swaps for 4 <= n <= 10

References as in [README.md](README.md): [1] is the paper with the result for all large n, [2] its companion.  

## 0. Statement

**Theorem 1.** kappa_perm(n) = 1 - cos(pi/n) for 4 <= n <= 10.  

The proof is computer-assisted. Sections 1 to 6 are written arguments. They reduce the theorem to finitely many inequalities, and those are checked in ball arithmetic with the library Arb (through python-flint) at 80 bits. An inequality counts as proved only if it holds for the whole ball.  

## 1. Reduction

Let m >= 4. For an array h >= 0 on the ordered pairs (i,j) of distinct labels in [m] let  
 Th({i,k},{j,l}) = (h_ij + h_il + h_kj + h_kl)/4 for distinct i,k,j,l.  
All norms are for uniform probability measures. Put x = pi/(2n) and  
 p_{m,n} = sin((m-1)x)/(sin((m-1)x) - sin((m-3)x)).  

**Proposition ([1], Section 2).** Let n >= 4. If, for every m in {n, n-2, n-4, ...} with m >= 4,  
 ||Th||\_{2p-1} <= ||h||\_p for all h >= 0, with p = p_{m,n},   (1.1)  
then kappa_perm(n) = 1 - cos(pi/n).  

This is what the proof of Theorem 1 in [1] shows. There the two outermost labels are revealed step by step, with m labels left at each step. The last two or three sites are handled by an exact argument for every n, and kappa_perm(n) <= 1 - cos(pi/n) holds for every n. In [1] large n is used only to obtain (1.1).  

So Theorem 1 follows from (1.1) for these 16 pairs (m,n):  

| n | m |
|---|---|
| 4 | 4 |
| 5 | 5 |
| 6 | 6, 4 |
| 7 | 7, 5 |
| 8 | 8, 6, 4 |
| 9 | 9, 7, 5 |
| 10 | 10, 8, 6, 4 |

**Theorem 2.** (1.1) holds for these 16 pairs.  

Put t = 1/(2p-1), s = 1+t, q = 2p-1, H = h^{q/2}, normalized to EH = 1. For all 16 pairs 0 < t < 1/2. E is the uniform mean over ordered pairs i != j, or over i.  
Let M_r be the power mean of order r. For the four entries z = (a,b,c,d) = (H_ij, H_il, H_kj, H_kl) of a rectangle, E(Th)^q = E M_{2t}(z)^2 and (E h^p)^{q/p} = ||H||\_s^2. So (1.1) is the inequality E M_{2t}(z)^2 <= ||H||\_s^2.  

## 2. A family of quadratic majorants

**Lemma 2.** Let c1 >= 0 satisfy xy + (t/2)(x-y)^2 - M_{2t}(x,y)^2 >= c1 (x-y)^4/(x+y)^2 for x,y >= 0 not both 0. For tau >= 0 put  
 beta = t/2 - 2 c1 tau + c1 tau^2, gamma = (1-t)/2 + 2 c1 tau + c1 tau^2, and assume beta >= 0. Then  
 M_{2t}(z)^2 <= beta^2 (a^2+b^2+c^2+d^2) + 2 beta gamma (ab+cd+ac+bd) + 2 gamma^2 (ad+bc).  
Proof. u^4/sg^2 >= 2 tau u^2 - tau^2 sg^2 since (u^2 - tau sg^2)^2 >= 0. With u = x-y, sg = x+y, xy = (sg^2-u^2)/4 this gives  
 M_{2t}(x,y)^2 <= b1 sg^2 - b2 u^2,  b1 = 1/4 + c1 tau^2,  b2 = 1/4 - t/2 + 2 c1 tau,  beta = b1-b2, gamma = b1+b2.   (2.1)  
Let M' = M_{2t}(a,b), M'' = M_{2t}(c,d). Then M_{2t}(z) = M_{2t}(M',M''). By (2.1) M_{2t}(z)^2 <= beta (M'^2+M''^2) + 2 gamma M'M'', with beta, gamma >= 0.  
Bound M'^2, M''^2 by (2.1). For M'M'' put s1 = a+b, u1 = a-b, s2 = c+d, u2 = c-d and use (b1 s1^2 - b2 u1^2)(b1 s2^2 - b2 u2^2) = (b1 s1 s2 - b2 u1 u2)^2 - b1 b2 (s1 u2 - s2 u1)^2, where b1 s1 s2 - b2 u1 u2 >= 0 because b1 >= b2 >= 0, |u_i| <= s_i.  
So M'M'' <= b1 (a+b)(c+d) - b2 (a-b)(c-d) = beta (ac+bd) + gamma (ad+bc). Collect terms. QED  
For tau = 0 this is the majorant (6.3) of [1]. tau > 0 is used only for n = m >= 8.  
c1 is certified by maj.c1: with U = ((x-y)/(x+y))^2 the claim is 1-(1-2t)U - (1-X(U))^{1/t} >= 4 c1 U^2, X = -sum_{j>=1} binom(2t,2j)U^j with all terms >= 0.  
For tau = 0 only c1 = 0 is needed, which is Lemma 8 of [1]. Where tau > 0 is used, c1 < 0.00953, tau <= 0.3 and t > 0.0514, so beta >= t/2 - 2 c1 tau > 0. For U <= 1/4 use X >= the sum of its first three terms (m = 8, 9) or first seven terms (m = 10) and the fourth-order Taylor bound of (1-x)^{1/t} (valid for 1/t > 4). For U >= 1/4 use that M_{2t}^2 decreases in U, on 8000 cells.  

Averaging: E M_{2t}(z)^2 <= <H, K_tau H> with <F,G> = E(FG) and K_tau = 4 beta^2 I + 4 beta gamma (Q_1+Q_2) + 4 gamma^2 Q. Here Q_1, Q_2 and Q average over all ways to replace the first, the second, or both labels by unused ones.  
Write q0 = 4 beta^2, b0 = 8 beta gamma, o0 = 4 gamma^2. Eigenvalues: constants s0 = 4(beta+gamma)^2; symmetric additive lam = q0 + b0(1/2 - 1/(m-2)) - 2 o0/(m-2); antisymmetric additive lm = q0 + b0/2;  
symmetric with zero row sums k = q0 - b0/(m-2) + 2 o0/((m-2)(m-3)); antisymmetric with zero row sums ka = q0 - b0/(m-2).  
It suffices that Phi := ||H||\_s^2 - <H,K_tau H> >= 0 for some tau (tau may depend on H).  

## 3. An exact identity

w = (H+H^T)/2, v = (H-H^T)/2; R_i, C_i row and column means; W_i = (R_i+C_i)/2 - 1, phi_i = (m-1)(R_i-C_i)/(2m); alpha = (m-1)/(m-2); c_s = k - lam, c_a = lm - ka. For all pairs and all tau used, c_s > 0, c_a > 0 and ka <= 0 (checked in ball arithmetic). Let y = mean phi_i^2, e = mean phi_i^4. Then  
 Phi = ||H||\_s^2 - s0 + k - k E w^2 - lm E v^2 + c_s E[(alpha(W_i+W_j))^2] + c_a E[(v_ij - (phi_i - phi_j))^2].   (3.1)  
Proof: alpha(W_i+W_j) and phi_i - phi_j are the additive parts of w-1 and v, on which K_tau has eigenvalues lam and lm instead of k and ka. QED  
Moments used, for D = phi_i - phi_j, S = phi_i^2 + phi_j^2, x = phi_i phi_j: E S = 2y, E x = -y/(m-1), E(phi_i^4+phi_j^4) = 2e, E(S x) = -2e/(m-1), E x^2 = (m y^2 - e)/(m-1).  
Range: y^2 emin(m) <= e <= y^2 (m^2-3m+3)/(m-1), emin = 1 (m even), emin = (m^2+3)/(m^2-1) (m odd). S <= m y, |phi_i| <= sqrt((m-1)y).  

## 4. Certificates: each one implies Phi >= 0 on its cell

Cells are rectangles Va <= V <= Vb, y1 <= y <= y2, V = E H^s. Let P be the polynomial p0 + p2 S + p11 x + p4 (S^2-2x^2) + p31 S x + p22 x^2, l = (H_ij^s + H_ji^s)/2, A > 0. Write H = H_ij, H' = H_ji, w = w_ij, v = v_ij and sigma = alpha(W_i+W_j).  
 V^{2/s} >= A V + cV,  cV = min_{Va<=V<=Vb}(V^{2/s} - A V), explicit since the function is convex.  
tau is constant on a cell: tau = 0 unless n = m >= 8; then, with kap = m/(2(m-1)), tau = min(0.3, kap sqrt(y1 y2)) if Va = 1 and tau = min(0.3, 0.35 kap (y1+y2)) if Va > 1.  
In each Kind the pointwise inequalities are checked for all admissible D, S with y1 <= y <= y2 (Section 5), and the resulting lower bound of Phi is checked to be >= 0 for all y in [y1,y2] and all e in the range of Section 3.  

**Kind 1** (eta, g, theta, p1). For psi_i = (g/(2 c_s))(phi_i^2 - y) + theta alpha W_i: c_s E[sigma^2] >= c_s(2E(w-1)(psi_i+psi_j) - E[(psi_i+psi_j)^2]). Here E sigma = 0. If pointwise  
 A l - k w^2 - lm v^2 + c_a(v-D)^2 + (eta+gS)(w-1) + c_s(2 theta sigma(w-1) - theta^2 sigma^2) - g theta S sigma - p1 sigma >= P(D,S),   (4.1)  
then Phi >= cV - s0 + k + E P - c_s (g/(2 c_s))^2 (2e + 2(my^2-e)/(m-1) - 4y^2).   (4.2)  
(4.1) is concave in sigma, and 2 alpha(w/(m-1) - 1) <= sigma <= min(alpha(m/2 + w/(m-1) - 2), 2 alpha(rc-1)), so only the two ends matter. The program uses one of the two upper bounds on a cell, which is a weaker and still valid condition.  
**Kind 2** (mu, g, g2, rho, p1). For any function mu: sum_j (w_ij - 1 - W_i) = 0 and E W_i = 0. c_s E[sigma^2] = E[L0(W_i^2+W_j^2)], L0 = alpha c_s. Split L0 = L1 + L2, L2 = rho L0, and L2 W^2 >= g2 r W - g2^2 r^2/(4 L2) with r = phi_i^2. If rho = 0, then g2 = 0 and the terms with L2 are absent. If  
 A l - k w^2 - lm v^2 + c_a(v-D)^2 + g2 S(w-1) + sum over (W,r) = (W_i,phi_i^2), (W_j,phi_j^2) of [L1 W^2 + mu(W)(w-1-W) + p1 W + g r(w-1-W)] >= P,  
then Phi >= cV - s0 + k + E P - 2e g2^2/(4 L2). Pointwise w/(m-1) - 1 <= W <= rc - 1. (E phi_i^2 (w_ij-1) = E phi_i^2 W_i was used.)  
The minimum over W is concave in r, so it is bounded below by its chord on [0, a^2], a = the cap on |phi_i|.  

**Kind 3** (F, g2, rho, p1, r0; row level; L1 and L2 as in Kind 2). F is a piecewise linear function on [0, wtop], wtop >= wcap. If  
 A l - k w^2 - lm v^2 + c_a(v-D)^2 + g2 S(w-1) >= F(w) + P(D,S) for all pairs, and  
 2 L1 W^2 + p1 W + (1/(m-1)) sum_j F(w_j) >= r0 for every row (w_1..w_{m-1}) in [0,wtop]^{m-1} with W = mean(w_j) - 1 <= rc - 1,  
then Phi >= cV - s0 + k + E P + r0 - 2e g2^2/(4 L2), since E F(w_ij) is the mean over i of the row means of F(w_ij).  
The row minimum: F is linear on every cell of the grid (1/20)Z. For fixed W the sum is linear on a product of such cells, so some minimiser has at most one entry off the grid. On its cell (length de) 2 L1 W^2 is at least its chord minus 2 L1 (de/(m-1))^2/4. The minimum over grid rows is an exact integer dynamic program over the row sum (F is rounded down to multiples of 2^-44).  
Kind 3 sees that one row cannot hold a fraction of a large entry. Kind 2 does not use this.  

**Caps** (by Jensen; checked in ball arithmetic by verify.caps): V <= Vb bounds one entry H_ij <= hcap, one pair mean w <= wcap, one row mean 1+W_i <= rc, and |phi_i| <= amax. For amax: H is replaced by three averages, over row i, over column i, over the rest.  
Also y <= amax^2 and y <= amax (m-1)/m, V <= (m(m-1))^t.  

## 5. How an inequality f >= P is checked on all of its domain

For fixed (H,H') resp. (w,v,W) the left side minus c_a D^2 is affine in (D,S). So its minimum is concave in (D,S) and lies above the bilinear interpolation of node lower bounds on any rectangle.  
T = P - c_a D^2 is a polynomial; on a rectangle it lies below its bilinear interpolation plus h_D^2/8 max(-T_DD)+ + h_S^2/8 max(-T_SS)+, both maxima exact. A quadtree in (D,S) refines until node(f) - T >= this error at the four corners.  
Domain: 0 <= D (exchange i and j), D^2/2 <= S <= m y2, (D + sqrt(2S-D^2))/2 <= a, where a = min(amax, sqrt((m-1) y2)).  
Node bounds (each a rigorous lower bound for any float input):  
 (a) core (w <= wc for a chosen wc, Kind 1 with theta = 0): with d = H-X, d' = H'-Y for a chosen point (X,Y) and any om > 0, HH' = XY + Y(H-X) + X(H'-Y) + dd' and dd' <= (om d^2 + d'^2/om)/2, then two one-variable functions, convex then concave: tangent bound at X resp. Y, and the right end.  
 (b) tail (w >= wc), all other certificates of Kind 1, and Kinds 2 and 3: on a w-cell, the chord of -k w^2 and of the W-minimum (concave in w), -ka v^2 >= 2(-ka) v0 v + ka v0^2 for any v0, a multiplier for the cell bounds, then the minimum of (A/2)H^s + b H over H >= 0 in closed form. In Kind 1 sigma = a0 + a1 w at each end, and k is replaced by k' = k - 2 c_s theta a1 + c_s theta^2 a1^2; if k' < 0 the tangent at the midpoint replaces the chord.  
(4.2) is affine in e and quadratic in y: both ends of e, Bernstein coefficients in y.  

## 6. Small y: 0 <= y <= 0.002, V near 1

A certificate of Kind 1 with theta = p1 = 0 is used, with parameters that depend on y. Take A = (2/s)(1+al y), eta = -(2-2k) + e1 y, tau = kap y with kap = m/(2(m-1)) for n = m >= 8 and kap = 0 otherwise, P = 2/s - k + (2/s) al y + p0 y^2 + y(p2 S + p11 x) + p4 (S^2-2x^2) + p31 S x + p22 x^2, and S = y S^, D^2 = y d. All inequalities are divided by y^2. The terms (lm-t)/y and (s0-1)/y^2 are polynomials in y, since tau = kap y, so no division by y remains. Put P^ = (P - 2/s + k - (2/s) al y)/y^2. The domain is 0 <= d <= 2 S^, S^ <= m, (sqrt(d) + sqrt(2S^-d))/2 <= sqrt(m-1).  
 (i) cV >= -(2/s-1)(1+al y)^{2/(2-s)}, the minimum over all V > 0; its second-order Taylor bound is used. (4.2) becomes a condition on finitely many numbers.  
 (ii) H, H' <= hc, where 1 < hc <= hcap is a number chosen by the program: the left side f of (4.1) is strongly convex there in (w,v) with constant nu = 2 min(t u hc^{t-1} - k, t u hc^{t-1} - lm + c_a), u = 1+al y. So min f >= f(z*) - |grad f(z*)|^2/(2 nu) at an explicit trial point  
   w = 1+yZ, v = D(1+y xi), Z = -(2al+e1+gS^-t(1-t)d)/(2(t-k)), xi = -(t al - (lm-t)/y - t(1-t)Z + 2cd)/c_a, c = t(1-t)(2-t)/12.  
   f(z*) is bounded below by a polynomial, because the dropped terms of (1+z)^s, (1+z)^{t-1}, (1+z)^{t-3} and of the even series in v/(1+z) are nonnegative. The gradient is O(y) in scaled units: its leading terms cancel identically and the rest is enclosed with explicit remainders.  
   The polynomial f(z*) - P is checked on (d,S^) rectangles by the interpolation argument of Section 5 with ball bounds of the two pure second derivatives.  
 (iii) H in [hc, hcap] (or H'), empty for hc = hcap: cells in H, D; the minimum over H' as in (a). Margin compared with sup|P^| y^2.  
V slightly above 1 and y <= 0.002 is covered by strips with certificates from Section 4.  

## 7. The cells

For each pair the cells cover the whole domain {1 <= V <= (m(m-1))^t, 0 <= y <= ymax(V)}, where ymax(V) comes from the caps in Section 4. The program tile.py checks the covering, and recheck.py checks the certificate of every cell. Number of cells, by certificate file:  

| (m,n) | small y, loc2 (Section 6) | ver (Kind 1) | mu (Kinds 1 to 3) | strips, mus (Kinds 2 and 3) | total |
|---|---|---|---|---|---|
| (4,4) | 9 | 54 | 0 | 0 | 63 |
| (5,5) | 9 | 87 | 0 | 4 | 100 |
| (4,6) | 9 | 54 | 0 | 0 | 63 |
| (6,6) | 9 | 96 | 0 | 3 | 108 |
| (5,7) | 9 | 74 | 0 | 0 | 83 |
| (7,7) | 20 | 46 | 55 | 3 | 124 |
| (4,8) | 9 | 23 | 45 | 2 | 79 |
| (6,8) | 9 | 27 | 53 | 2 | 91 |
| (8,8) | 9 | 29 | 74 | 4 | 116 |
| (5,9) | 9 | 26 | 48 | 3 | 86 |
| (7,9) | 9 | 27 | 53 | 2 | 91 |
| (9,9) | 12 | 28 | 58 | 4 | 102 |
| (4,10) | 9 | 23 | 45 | 2 | 79 |
| (6,10) | 9 | 27 | 53 | 3 | 92 |
| (8,10) | 9 | 110 | 56 | 3 | 178 |
| (10,10) | 9 | 30 | 162 | 4 | 205 |

The strips are cells with V slightly above 1 and y <= 0.002, checked with certificates of Kinds 2 and 3. The total is 1660 cells.  

The correctness of the proof rests on Sections 1 to 6, on Arb and python-flint, and on the programs recheck.py, verify.py, mucert.py, rowcert.py, local2.py, maj.py and tile.py.  
