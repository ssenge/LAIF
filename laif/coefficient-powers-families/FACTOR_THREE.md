# All zeros within a factor 3, and two clusters of zeros

T_p f = sum a_j^p X^j for f = sum a_j X^j. Property S: all zeros real and simple. "The Claim holds for f" means: T_p f has only real zeros for every real p ≥ 2. Throughout n ≥ 1, N = n+1, R = N/2, t_j = j/(N-j) (1 ≤ j ≤ n), so binom(n,j-1)/binom(n,j) = t_j.

| | statement (every degree n, every real p ≥ 2) |
|---|---|
| Lemma 2 | an explicit kernel on n+1 integer-spaced points is positive definite |
| Proposition 3 | a quadratic form attached to (1+X)^n is definite |
| Theorem 1 | sum binom(n,j)/prod Phi(t_i) X^j has S, Phi = w^{1+th}F^th, F positive real |
| Theorem 2 | criterion: the ratios of q_j = a_j/binom(n,j) are interpolated by a positive real F |
| Corollaries 2.1, 2.2 | polynomial form and finite matrix form of the criterion |
| **Theorem 3** | **the Claim holds for all f whose zeros -r_i satisfy max r_i ≤ 3 min r_i** |
| Theorem 4 | the Claim holds for (X+1)^m(X+c)^k, 0 < c ≤ 1, c(m+1) ≥ k |
| Theorem 5 | the Claim holds for (X+1)^m prod_{l≤k}(X+c_l), c_l in [c0,1], m+1 ≥ 18.6 k/c0 |

Classical facts used: (PS) Polya-Schur for one n: if l_j > 0 and sum binom(n,j)l_jX^j is real-rooted then sum g_jl_jX^j is real-rooted for each real-rooted g of degree n with positive
coefficients (l is an "n-multiplier"); 1/j! is a multiplier sequence, and l_{n-j} is an n-multiplier if l_j is; Jacobi triple product; Nevanlinna-Pick; Grace-Walsh-Szego (GWS).

**Lemma 0.** g of degree n with positive coefficients and S, l an n-multiplier => sum g_jl_jX^j has S.

Proof. Suppose it has a multiple zero x0 < 0. Replace one zero -r_i of g by -(r_i+e). The polynomial changes by e H_i, H_i = sum (g/(X+r_i))\_j l_jX^j, and stays real-rooted for small e of both signs. If H_i(x0) != 0 the local
equation (x-x0)^mu = -e c(1+o(1)), mu ≥ 2, has a nonreal root for one sign of e. So H_i(x0) = 0 for all i; the g/(X+r_i) span all polynomials of degree < n, among them 1, so l_0 = 0, a contradiction. ∎

## 1. The sign inequality

**Lemma 1.** Phi continuous on Re w ≥ 0, analytic in Re w > 0, real on (0,oo), |Phi(w)| = O(|w|^2) at oo, Re Phi(i xi) ≤ 0 for real xi. If w_1..w_M > 0 are distinct, v real, sum v_k = 0, then sum_{j,k} v_jv_k Phi(w_j)/(w_j+w_k) ≤ 0.

Proof. V(w) = sum v_k/(w+w_k) = O(|w|^-2). V(-w) has the poles w_j with residue -v_j. The integrand V(w)V(-w)Phi(w) is O(|w|^-2) at oo, so closing the contour on the right gives
(1/2 pi i) int_{iR} V(w)V(-w)Phi(w)dw = sum_j v_jV(w_j)Phi(w_j). On iR V(w)V(-w) = |V(i xi)|^2, so the (real) sum is (1/2 pi) int |V(i xi)|^2 Re Phi(i xi)d xi ≤ 0. ∎

## 2. The positive definite kernel

**Lemma 2.** Let nu = n/2, R = nu+1/2, a, b in P = {-nu, -nu+1, ..., nu}, d = a-b, D(a,b) = R^2-(a+1/2)(b-1/2). Then D > 0 on P x P and the symmetric matrix  
&emsp;K(a,b) = (1+d)/D(a,b) + (1-d)/D(b,a) is positive definite.  

Proof. a+1/2 lies in [-nu+1/2,R], b-1/2 in [-R,nu-1/2]. If the product is positive, one factor has modulus ≤ R and the other ≤ nu-1/2 < R; so D > 0. Also D(a,b) = R^2+1/4-ab+d/2 and ab = (a^2+b^2-d^2)/2. With q = e^{-s}:  
&emsp;K(a,b) = int_0^oo [(1+d)e^{-sD(a,b)}+(1-d)e^{-sD(b,a)}]ds = int_0^oo e^{-s(R^2+1/4)} e^{sa^2/2}e^{sb^2/2} T_s(a-b) ds,  T_s(d) = (1+d)q^{d(d+1)/2}+(1-d)q^{d(d-1)/2}.  
The differences d are integers. So it suffices that the Toeplitz matrix T_s(a-b) is positive definite for every s > 0, i.e. that its symbol is positive. By symmetry in d the symbol is  
&emsp;sum_{d in Z} T_s(d)e^{id phi} = 2 Re sum_d (1+d)q^{d(d+1)/2}z^d = 2 Re (J+zJ'(z)), z = e^{i phi}, J(z) = sum_d q^{d(d+1)/2}z^d = prod_{m≥1}(1-q^m)(1+zq^m)(1+z^{-1}q^{m-1}).  
On |z| = 1: J = (1+1/z)H, H = prod(1-q^m)|1+zq^m|^2 > 0, and zJ'/J = -1/(1+z) + i sg, sg = sum_m 2q^m sin(phi)/|1+zq^m|^2 (the terms zq^m/(1+zq^m) minus their conjugates). Hence
J+zJ' = (1+1/z)H[z/(1+z)+i sg] = H[1+i sg(1+1/z)], with real part H[1+sg sin(phi)] = H[1+2sin^2(phi) sum_m q^m/|1+zq^m|^2] ≥ H > 0. (At z = -1 by continuity.) ∎

(The integer spacing of the points is used: d is an integer.)

**Prop. 3.** Let U_0..U_n be real, not all 0, U_j = binom(n,j)A_j, with sum_j A_jb_j = sum_j A_jb_{j-1} = 0, b = (1+X)^{n-1}, b_j = binom(n-1,j). Put x_j = A_{j-1}b_{j-1}, y_j = A_jb_{j-1}, j = 1..n. Then sum_{j,k} x_jy_k (1+t_jt_k)/(t_j+t_k) < 0.

Proof. (1+t_jt_k)/(t_j+t_k) = N^2/(N(j+k)-2jk) - 1, and N(j+k)-2jk = 2(R^2-(j-R)(k-R)). As sum x_j = 0, the sum is 2R^2 S, S = sum x_jy_k/(R^2-(j-R)(k-R)).
Write j = i+1; x_{i+1} = U_i(n-i)/n, y_k = U_k k/n; the terms i = n and k = 0 are 0 and may be added. With a = i-nu, b = k-nu: i+1-R = a+1/2, k-R = b-1/2, so S = n^{-2} sum_{a,b} U_aU_b (nu-a)(nu+b)/D(a,b).
Now (nu-a)(nu+b) = nu^2-ab-nu d and D = (nu^2-ab)+R+d/2 (as R^2+1/4 = nu^2+R). With 2R = 1+2nu this gives (nu-a)(nu+b)/D(a,b) = 1 - R(1+d)/D(a,b).
Symmetrizing, S = n^{-2}[(sum U)^2 - (R/2) sum U_aU_bK(a,b)]. sum_j U_j = sum A_j(b_j+b_{j-1}) = 0, and Lemma 2 gives S < 0. ∎

## 3. The criterion

**Positive real function** here: F continuous on Re w ≥ 0 with a finite limit at oo, analytic in Re w > 0, real on (0,oo), F != 0 everywhere including oo, Re F ≥ 0. So F > 0 on (0,oo) and arg F in [-pi/2,pi/2] is continuous.

**Theorem 1.** F positive real, 0 ≤ th ≤ 1, l_j = prod_{i≤j} t_i^{-(1+th)}F(t_i)^{-th}. Then G_th = sum_j binom(n,j)l_jX^j has n simple negative zeros.

Proof. Suppose G_th has a multiple real zero -rho; rho > 0 since the coefficients are positive. A_j = (-rho)^jl_j satisfies sum A_jbinom(n,j) = 0 and sum jA_jbinom(n,j) = 0. As b_{j-1} = (j/n)binom(n,j), b_j = ((n-j)/n)binom(n,j), the hypotheses of Prop. 3 hold.
Let Phi(w) = w^{1+th}F(w)^th. Then Phi(t_j)A_j = -rho A_{j-1}, so Phi(t_j)y_j = -rho x_j, and sum x_j = sum y_j = 0. For xi > 0, arg Phi(i xi) = (1+th)pi/2+th arg F(i xi) lies in [pi/2, pi/2+th pi], so Re Phi ≤ 0 on iR (xi < 0 by conjugation). |Phi| is of exact order |w|^{1+th} at 0 and oo.  
&emsp;- Lemma 1 with v = y, w_j = t_j: sum x_jy_k/(t_j+t_k) ≥ 0.  
&emsp;- Phi^#(w) = 1/Phi(1/w) has the same properties, and Phi^#(1/t_j)x_j = -y_j/rho. Lemma 1 with v = x, w_j = 1/t_j: sum y_jx_k t_jt_k/(t_j+t_k) ≥ 0.  
The sum of the two contradicts Prop. 3. So G_th has no multiple real zero for th in [0,1]. G_0 = sum binom(n,j)^2X^j has n simple negative zeros (Legendre polynomial). The coefficients are continuous in th and the first and last do not vanish, so the number n of simple negative zeros is constant. ∎

**Theorem 2.** Let f = sum binom(n,j)q_jX^j be real-rooted, q_j > 0. If there are lam > 0 and a positive real F with F(t_j) = lam q_{j-1}/q_j, 1 ≤ j ≤ n, then T_p f has n simple negative zeros for every real p ≥ 2.

Proof. Scaling X we may take lam = 1. Write p = 2+M+th, M ≥ 0 integer, 0 ≤ th < 1. In Theorem 1 l_j = binom(n,j)^{1+th}(q_j/q_0)^th. So up to a constant a_j^p = [binom(n,j)l_j] · binom(n,j)^M · q_j^{2+M}.
binom(n,j) = n!/(j!(n-j)!) is an n-multiplier, and so is q_j by (PS), as f is real-rooted. Apply Lemma 0 M+2+M times. ∎

**Cor. 2.1.** Let f be real-rooted, a_j = binom(n,j)q(j) > 0, q a real polynomial, Dc = {z: |z-N/2| ≤ N/2}. If q(z) != 0, q(z-1) != 0 and Re q(z-1)/q(z) ≥ 0 on Dc, then T_p f has S for all p ≥ 2.

Proof. z = Nw/(1+w) maps {Re w ≥ 0} u {oo} onto Dc and t_j to j. F(w) = q(z-1)/q(z) is positive real (q has constant sign on [-1,N]). ∎

**Cor. 2.2 (finite test).** tau_j = q_{j-1}/q_j. If the n x n matrix [(tau_j+tau_k)/(t_j+t_k)] is positive definite, then T_p f has S for all p ≥ 2 (f real-rooted).

Proof. For small e > 0 it stays positive definite with the nodes s_j = (t_j+e)/(1+e t_j) in place of t_j. By Nevanlinna-Pick there is F0 analytic on Re w > 0, Re F0 > 0 (F0 is not an imaginary constant), F0(s_j) = tau_j; replace F0(w) by the mean of F0(w) and conj F0(conj w) to make it real.
F(w) = F0((w+e)/(1+ew)) is positive real, since w -> (w+e)/(1+ew) maps {Re w ≥ 0} u {oo} into a compact subset of the open half-plane. ∎

## 4. All zeros within a factor 3

**Theorem 3.** Let f = C0 prod_{i=1}^n (X+r_i), C0, r_i > 0, max r_i ≤ 3 min r_i. Then T_p f has n simple negative zeros for every real p ≥ 2.

In particular the Claim holds for (X+1)^m(X+c)^k with all m, k ≥ 0 and 1/3 ≤ c ≤ 3, and for all f with zeros in [-3,-1], in every degree.

Notation. B = closed disc with centre 2/sqrt3 - i/10 whose boundary contains 1/sqrt3 and sqrt3; it contains [1/sqrt3, sqrt3] and lies in Re c > 0 (Re c ≥ 2/sqrt3 - sqrt(1/3+1/100) > 0.56).
This circle passes through sqrt3 and 1/sqrt3 and is mapped to itself by c -> 1/conj(c) (sqrt3 · (1/sqrt3) = 1, so it is orthogonal to the unit circle; 0 is outside), hence **B is invariant under c -> 1/conj(c)**.
mu = max_B abs(c-1)/abs(c) = max_B abs(c-1) (by this invariance), m0 = min_B abs(c). For 0 ≤ be ≤ pi/2: C = cos be, S = sin be, y = C e^{i be}; these y form the upper half of the circle abs(y-1/2) = 1/2, and abs(1-y) = S.
For c in B let E(x,c) = 1 - c^{-x} sum_{i=0}^{N-1} binom(x,i)(c-1)^i (principal power).

**Lemma 4.** abs(binom(Ny,N)) = P_N(be) := prod_{l=1}^N (C^2+S^2(N/l-1)^2)^{1/2} ≤ exp(N h0(be)), h0 = C^2 log C + S^2 log S + (pi/2) S C.

Proof. abs(Ny-l)^2 = C^2(N-l)^2 + S^2 l^2 (as N^2C^2-2NlC^2+l^2). The product over l = 0..N-1, divided by N!^2, with l -> N-l, is P_N^2. Let psi(t) = (1/2)log(C^2+S^2(1/t-1)^2); it is nonincreasing on (0,1],
so log P_N = sum_l psi(l/N) ≤ N int_0^1 psi. And int_0^1 psi = 1 + int_0^1 log abs(y-s) ds = Re[y log y - (y-1)log(y-1)] with y-1 = S e^{i(be+pi/2)}, which is
C^2 log C - SC be + S^2 log S + SC(be+pi/2) = h0. ∎

**Lemma 5.** For N ≥ 1, x = Ny, c in B: abs(E(x,c)) ≤ D · P_N(be) · exp(N K(be,c)), where K = log abs(c-1) - C^2 log abs(c) + S C arg c and D = min{ 1/(1-mu S), 1/(m0(1-mu C)) }.

Proof. abs((c-1)^N c^{-x}) = e^{NK}. Taylor's formula with integral remainder and the substitution v = (c-1-u)/(1+u) give  
&emsp;E(x,c) = N binom(x,N) int_0^{c-1} v^{N-1}(1+v)^{-x-1} dv, and with w = v/(1+v): E(x,c) = N binom(x,N) int_0^{(c-1)/c} w^{N-1}(1-w)^{x-N} dw.  
&emsp;The paths may be any paths on which 1+v = 1/(1-w) stays in Re > 0.  
&emsp;(a) v = t(c-1), 0 < t ≤ 1: c_t = 1+v is in B (1 is in B, B convex). Let k(t) = log abs(v^N(1+v)^{-x}). Then t k'(t) = N Re(1 - y v/(1+v)) ≥ N(1-C mu) > 0, abs(dv/v) = dt/t and abs(1/(1+v)) ≤ 1/m0. So  
&emsp;N int abs(v^{N-1}(1+v)^{-x-1})abs(dv) ≤ (m0(1-mu C))^{-1} int e^{k}k'dt ≤ e^{NK}/(m0(1-mu C)).  
&emsp;(b) w = t(c-1)/c: 1/c_t = 1-w is on the segment from 1 to 1/c, inside 1/B = conj(B), so c_t is in B. With k(t) = log abs(w^N(1-w)^{x-N}), x-N = -N(1-y): t k'(t) = N Re(1+(1-y)w/(1-w)), w/(1-w) = c_t-1, so t k' ≥ N(1-S mu) > 0,  
&emsp;and at t = 1 the modulus is again e^{NK}. ∎  

**Lemma 6 (certified constants).** max_B abs(arg c) < 0.6184, and abs(E(Ny,c)) < 0.3865 for all c in B, be in [0,pi/2], N ≥ 4.

Proof. E(Ny,.) is analytic on B, so c on the boundary suffices. The script [`sim/certificate.py`](sim/certificate.py) (ball arithmetic with outward rounding; 900 arcs covering the boundary of B, 450 intervals covering [0,pi/2]) gives mu < 0.7725, m0 > 0.5727, max abs(arg c) < 0.61834, D < 2.934;
for N = 4,...,60 the bound of Lemma 5 is at most 0.38639 (largest at N = 4); and h0(be)+K(be,c) ≤ -0.03658 for all be, c. For N ≥ 61 Lemmas 4 and 5 give abs(E) ≤ D e^{-0.03658 N} < 0.3151. ∎

**Lemma 7.** N ≥ 4, z on the circle abs(z-N/2) = N/2, Im z ≤ 0, c in B, q(z) = sum_{i=0}^n binom(n-z,i)(c-1)^i. Then q(z) != 0 and Re q(z-1)/q(z) > 0.

Proof. z = N(1-y) with y as above. n-z+1 = Ny, so q(z-1) = c^{Ny}(1-E(Ny,c)) and q(z) = c^{Ny-1}(1-E(Ny-1,c)).
Both z -> c^{-n}q(z) and z -> sum_{i=0}^n binom(z,i)(1/c-1)^i have degree ≤ n and the values c^{-j} at j = 0..n, so they are equal. Hence E(Ny-1,c) = E(n-z,c) = E(z,1/c) = conj E(conj z, 1/conj c).
Here conj z = N conj(1-y) = N S e^{i(pi/2-be)} is of the form Ny' (be' = pi/2-be), and 1/conj c is in B. So Lemma 6 applies to both terms, and
abs(arg q(z-1)/q(z)) ≤ 0.6184 + 2 arcsin(0.3865) < 0.6184+0.7938 < pi/2. ∎

Proof of Theorem 3. n = 1 is trivial. n = 2: a_1^2 ≥ 4a_0a_2 gives a_1^{2p} ≥ 4^p (a_0a_2)^p > 4(a_0a_2)^p. Let n ≥ 3, N ≥ 4. Scaling X, let all r_i be in I = [1/sqrt3, sqrt3].
Let q(z;c_1..c_n) be the polynomial in z of degree ≤ n with value e_{n-j}(c)/binom(n,j) at z = j; it is symmetric and affine in each c_i, and q(z;c,..,c) is the q of Lemma 7.

*On the circle.* Fix z on abs(z-N/2) = N/2, Im z ≤ 0, and Re w0 ≥ 0. By Lemma 7 neither q(z;c,..,c) nor q(z-1;c,..,c)+w0 q(z;c,..,c) vanishes for c in B. By Grace-Walsh-Szego (B a closed disc) q(z;r) and q(z-1;r)+w0 q(z;r) do not vanish for r in I^n.
So q(z;r) != 0 and Re q(z-1;r)/q(z;r) > 0. For Im z ≥ 0 use conjugation (r is real).
*Inside.* Move r in I^n to (1,..,1), where q = 1. No zero of q(.;r) crosses the circle, so q(.;r) has no zero in the closed disc Dc. Then q(z-1;r)/q(z;r) is analytic on Dc with positive real part on the boundary, hence on Dc; in particular q(z-1;r) != 0 there.
Cor. 2.1 applies. ∎

## 5. Two distinct zeros of unequal multiplicity

**Theorem 4.** m, k ≥ 1, 0 < c ≤ 1, c(m+1) ≥ k => T_p((X+1)^m(X+c)^k) has S for all real p ≥ 2. (After X -> 1/X: also for c ≥ 1, m+1 ≥ ck.)

Proof. c = 1: Theorem 2 with q = 1. Let c < 1, n = m+k. Then a_j = binom(n,j)q(j), q = c^kK_k, K_i(z) = 2F1(-i,-z;-n;1-1/c), K_0 = 1. For 0 ≤ i ≤ k ≤ n:  
&emsp;(a) c(n-i)K_{i+1} = [c(n-i)-i+(1-c)z]K_i + iK_{i-1};   (b) z(K_i(z)-K_i(z-1)) = i(K_i(z)-K_{i-1}(z)).  
((a) is the Krawtchouk recurrence, (b) follows termwise from z[(-z)\_l-(1-z)\_l] = l(-z)\_l and i[(-i)\_l-(1-i)\_l] = l(-i)\_l.)
Let Re z ≥ 0 and define lam_0 = 0, lam_{i+1} = (i+1)(1-lam_i)/(c(n-i)+(1-c)z(1-lam_i)). *Assertion:* for i ≤ k, K_i(z) != 0, |lam_i-1/2| ≤ 1/2 and K_i(z-1)/K_i(z) = 1-(1-c)lam_i.
i = 0 is clear. Let i < k. If lam_i = 1 then lam_{i+1} = 0. Otherwise 1/lam_{i+1} = [c(n-i)/(1-lam_i)+(1-c)z]/(i+1), and Re 1/(1-lam_i) ≥ 1 because 1-lam_i is in the same disc. So Re 1/lam_{i+1} ≥ c(n-i)/(i+1) ≥ c(m+1)/k ≥ 1: lam_{i+1} is in the disc.
From (a), (b): K_{i+1}/K_i = 1+(1-c)z(1-lam_i)/(c(n-i)), which is 1 if lam_i = 1, and otherwise (1-lam_i)/(c(n-i)) times a number with real part ≥ c(n-i) > 0; so K_{i+1}(z) != 0. By (b) for i+1, for z != 0, 1-K_{i+1}(z-1)/K_{i+1}(z) = ((i+1)/z)(1-K_i/K_{i+1}) = (1-c)lam_{i+1}; z = 0 by continuity.
So q != 0 and Re q(z-1)/q(z) ≥ 1-(1-c) = c > 0 on Re z ≥ 0, hence also q(z-1) != 0. Dc lies in Re z ≥ 0, and Cor. 2.1 applies. ∎

## 6. Many zeros equal, the others arbitrary in an interval

**Theorem 5.** 0 < c0 < 1, k ≥ 1, m+1 ≥ 18.6 k/c0, all c_l in [c0,1] (or all in [1,1/c0]). Then T_p((X+1)^m prod_{l≤k}(X+c_l)) has S for all real p ≥ 2.

Proof. The second case is the first after X -> 1/X. n = m+k; q(z;c_1..c_k) = sum_i e_{k-i}(c) z(z-1)..(z-i+1) · (n-z)..(n-z-k+i+1)/(n(n-1)..(n-k+1)) satisfies a_j = binom(n,j)q(j) and is symmetric and multiaffine in the c_l. By Cor. 2.1 and conjugation it suffices to prove
q(z) != 0 and Re q(z-1)/q(z) > 0 for Re z ≥ 0, Im z ≥ 0. Let C0 = c0/(1-c0), Hh = {C: Re(e^{-i pi/4}C) ≥ C0/sqrt2} and B = {C/(1+C): C in Hh} u {1}. As -1 is not in Hh, B is a closed disc; it contains [c0,1]. By GWS (applied to q(z;.) and to q(z-1;.)+w0q(z;.), Re w0 ≥ 0) we may take all c_l = c in B.
For c = 1 q = 1. Let c = C/(1+C), C in Hh; then 1-c = 1/(1+C), c != 0, q = c^kK_k as in Theorem 4, and (a), (b) hold for complex c. Bounds:  
&emsp;- |1/c| = |1+1/C|. 1/C lies in the disc with centre (1-i)/(2C0) and radius 1/(sqrt2 C0), so |1/c| ≤ 1+sqrt2/C0 ≤ sqrt2(1+1/C0) = sqrt2/c0.  
&emsp;- |1+C| ≥ Re(e^{-i pi/4}(1+C)) > 1/sqrt2.  
Put mu_0 = 0, mu_i = 1-K_i(z-1)/K_i(z). (a), (b) give, with 1+eps_i = 1/(1-(1+C)mu_i): K_{i+1}/K_i = 1+z/(C(n-i)(1+eps_i)), 1/mu_{i+1} = [C(n-i)(1+eps_i)+z]/(i+1).
*Assertion:* K_i(z) != 0 and |(1+C)mu_i| ≤ 1/5 for i ≤ k. True for i = 0. Step: |eps_i| ≤ (1/5)/(4/5) = 1/4. arg C is in [-pi/4,3pi/4], so C(1+eps_i) has an argument in [-pi/4-as,3pi/4+as], as = arcsin(1/4), and arg z is in [0,pi/2].
The angle between them is at most 3pi/4+as < pi, so |C(n-i)(1+eps_i)+z| ≥ (n-i)|C|(3/4)sin(pi/4-as) ≥ 0.3809(m+1)|C|. This is not 0, so K_{i+1}(z) != 0. And |1/mu_{i+1}| ≥ 0.3809 (m+1)|C|/k = 0.3809 (m+1)|c||1+C|/k ≥ 0.3809 · 18.6 |1+C|/sqrt2 > 5|1+C|.
For z = 0 the recurrences give K_i(0) = 1 and mu_i(0) by continuity, with the same bounds. So |mu_k| ≤ 1/(5|1+C|) < sqrt2/5 < 1, and Re q(z-1)/q(z) = 1-Re mu_k > 0. ∎
