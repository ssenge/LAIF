# Cyclic Kaczmarz: the worst case is of order T^{3/2}/m

References as in the README.

## 0. Setting

T tasks. Task j has a matrix X_j with r_j orthonormal rows in R^d (one-row case: r_j = 1, X_j = x_j^T). P_j = I - X_j^T X_j,
M = P_T...P_1, F = (1/T) sum_j |X_j M^m w_0|^2 with |w_0| = 1. tau = r_1 + ... + r_T (one-row case: tau = T). Tasks of rank 0 contribute nothing to F or M; if all ranks are 0, F = 0.
Delta_m = sup_{|w_0|=1} ( |M^m w_0|^2 - |M^{m+1} w_0|^2 ), the loss of squared norm in the cycle after m cycles.
|.| is the operator norm and |.|_2 the Hilbert-Schmidt norm. A contraction is a matrix X with |X| <= 1; then |XY|_2 <= |Y|_2 and |YX|_2 <= |Y|_2.
If the rows of X_j are not orthonormal but |X_j| <= 1, F is at most the F of the projections, so the upper bounds stay true.

## 1. Theorems

**Theorem 1 (upper bound).** For all T, d, r_j, m >= 1:  Delta_m <= 864 sqrt(tau)/(m+1), and
F <= 432 (T-1) sqrt(tau)/(m+1).  In the one-row case F <= 432 T^{3/2}/m, for every dimension d.

**Theorem 2 (lower bound).** Let T >= 2, r >= 1, q >= 1, m >= 1, Q = min( sqrt(rT), T, q ). There are T tasks with r orthonormal rows
each in R^{r+q}, and a unit w_0, with  F >= min( 1/2300 , T Q/(3.3*10^6 m) ).

Phi_1(T,m,d) is the supremum of F over all choices of T unit vectors in R^d and of w_0.

**Corollary 3 (one row).** For all T >= 2, d >= 2, m >= 1, up to absolute constants from both sides,

    Phi_1(T,m,d) = Theta( min( 1, T min(sqrt T, d-1)/m ) ),   and   sup_d Phi_1 = Theta( min(1, T^{3/2}/m) ).

*Proof.* Lower: Theorem 2 with r = 1, q = d-1. Upper: 1, Theorem 1, and the known F <= (T-1)(d-1)/(2m) (proved in 2.2). QED

**Corollary 4 (every common rank).** Let T >= 2 and tasks of common rank r in R^d, q = d-r >= 1. The worst case is
Theta( min( 1, T min( sqrt(rT), T, q )/m ) ). For r < T the upper bound is Theorem 1 with tau = rT, and 2.2. For r >= T it uses the known
F = O(T^2/m) of [1]. For T = 2 this bound is elementary: x^k(1-x) <= 1/(k+1) on the squared cosines x of the principal angles gives F <= (1/2) max x^{2m-1}(1-x) <= 1/(4m). QED
So order T^2/m needs rank at least of order T, and nullity at least of order T.

**Corollary 5 (residual of Kaczmarz).** For T >= 2 unit rows and m >= 1, let X be the matrix with these rows, w* the solution, and w_{mT} the point after m cycles. Then |X(w_{mT}-w*)|^2 = T F has worst case (over all dimensions) Theta(min(T, T^{5/2}/m)) for |w_0-w*| = 1.

## 2. Identities

**2.1.** Stack A = (X_1; ...; X_T), a tau x d matrix, H = A A^T >= 0, tr H = tau. Let L be the block lower triangular part of H including the
diagonal blocks, which are identities. So L is lower triangular with diagonal entries 1, L + L^T = I + H, and L is invertible. Put

    E = L^{-1} A,   E' = L^{-T} A,   D = I - M.

Then
(a) E^T E = I - M^T M,   (b) E'^T E' = I - M M^T,   (c) **D = E'^T L E**.

*Proof.* For w let y_0 = w, y_j = P_j y_{j-1}, e_j = X_j y_{j-1}. Then y_j = w - sum_{i<=j} X_i^T e_i, so
X_j w = e_j + sum_{i<j} X_j X_i^T e_i, that is A w = L e, e = E w. Now M w = w - A^T e gives D = A^T L^{-1} A, and
|w|^2 - |Mw|^2 = sum |e_j|^2 is (a). M^T = P_1...P_T = I - A^T L^{-T} A; exactly as (a), with L^T in place of L (reversed order), (b) holds.
E'^T L E = A^T L^{-1} L L^{-1} A = D. QED

By (a), Delta_m = |E M^m|^2 <= 1.

**2.2 (known, [2]).** For m >= 1, F <= (T-1) Delta_m/2: with y = M^m w_0, |X_j y|^2 <= |y - y_j|^2 <= j sum_{i<=j} |y_{i-1}-y_i|^2 <= j Delta_m, and
X_T y = 0. Also Delta_m <= q/m, with q the smallest nullity of a task, so F <= (T-1)q/(2m): s_t = |E M^t|_2^2 is nonincreasing (|B M|_2 <= |B|_2), and
s_1+...+s_m <= |M|_2^2 <= rank M <= q; Delta_m <= s_m.

## 3. A trace identity and a key bound

**Lemma 6.** For z > 0 let S = (I+zL)^{-1}. Then (2+z)|S|_2^2 + z|A^T S|_2^2 = 2 tau/(1+z), and |I-S|_2^2 <= z tau/2.

*Proof.* S is lower triangular with diagonal entries 1/(1+z), so tr S = tau/(1+z). From L + L^T = I + A A^T,

    S^T + S = S^T [(I+zL) + (I+zL)^T] S = S^T [(2+z)I + z A A^T] S,

and the trace gives the identity. So |S|_2^2 <= 2 tau/((1+z)(2+z)), and
|I-S|_2^2 = tau - 2 tr S + |S|_2^2 <= tau - 2 tau/(1+z) + 2 tau/((1+z)(2+z)) = z tau/(2+z) <= z tau/2. QED

**Lemma 7.** Let Y be a tau x d matrix and z > 0. There is an orthogonal projection Pi on R^d with tr(I-Pi) <= 2 z tau and z^2 |L Y Pi|_2^2 <= |Y|_2^2.

*Proof.* Let N = I - S = zLS. N^T N has at most 4|N|_2^2 <= 2 z tau eigenvalues above 1/4. Let c_i, i in I_0, be orthonormal eigenvectors for them. If w is
orthogonal to all c_i, then |Nw| <= |w|/2. Let Pi be the orthogonal projection onto {y : <c_i,(I+zL)Yy> = 0 for i in I_0}, so tr(I-Pi) <= |I_0| <= 2 z tau. For y in
this space put v = Yy, w = (I+zL)v. Then v = Sw = w - Nw and zLv = Nw, so |zLv| <= |w|/2 <= |w| - |Nw| <= |v|. Apply this to the columns of Pi. QED

**Lemma 8.** Let l, z > 0, and let K and W = (1/l) K X^T L Y be contractions on R^d, with tau x d matrices X, Y. Then
|W|_2^2 <= 2 z tau + |X|_2 |Y|_2/(l z).

*Proof.* With Pi from Lemma 7, |W|_2^2 = |W Pi|_2^2 + |W(I-Pi)|_2^2, and the second term is at most |I-Pi|_2^2 = tr(I-Pi) <= 2 z tau. By the Cauchy-Schwarz inequality the first one is
(1/l) tr((X K^T W Pi)^T L Y Pi) <= (1/l) |X K^T W Pi|_2 |L Y Pi|_2 <= (1/l) |X|_2 (1/z) |Y|_2. QED

## 4. Proof of Theorem 1

**4.1 Low and high part.** For l > 0 let J_l = D(D+l)^{-1}, G_l = l(D+l)^{-1} = I - J_l. As |M| <= 1, <v,Dv> >= 0, so
|(D+l)v|^2 >= |Dv|^2 + l^2|v|^2: the inverse exists, |J_l| <= 1, |G_l| <= 1. All these matrices are functions of M and commute, and
J_l G_a = a D (D+l)^{-1} (D+a)^{-1} = (a/l) G_l J_a.

(i) |E G_l w|^2 <= (l/2)|w|^2. *Proof.* For v = G_l w, Mv = (1+l)v - lw, so by (a) |Ev|^2 = |v|^2 - |Mv|^2 = -(2l+l^2)|v|^2 + 2l(1+l)<v,w> - l^2|w|^2
<= (l^2(1+l)^2/(2l+l^2) - l^2)|w|^2 = l/(2+l) |w|^2. QED

(ii) |J_l|_2^2 <= tau, since J_l = (D+l)^{-1} A^T E has rank at most tau and is a contraction.

**4.2.** If B commutes with M then |E M^t B|_2^2 <= |B|_2^2/(t+1) and |E' (M^T)^t B^T|_2^2 <= |B|_2^2/(t+1).
*Proof.* By (a), sum_{i<=t} |E M^i B|_2^2 = |B|_2^2 - |M^{t+1}B|_2^2, and the terms are nonincreasing in i, as E M^{i+1} B = (E M^i B) M.
The second claim is the same for M^T with (b). QED

**4.3 The number of fast modes. Claim: l |M^u J_l|_2^2 <= Z tau/(u+1) for all u >= 0 and 0 < l <= 1**, Z = 23328.

*Proof.* Strong induction. u = 0 is 4.1(ii). Let u' >= 1, v = floor(u'/2), u = floor(v/2), t = v-u, a = l/36, and

    V = M^{2v} J_l,   W = V J_a^2,   X = E'(M^v J_a)^T,   Y = E M^v J_a.

By (c) and commutation W = (1/l) G_l (M^v J_a) D (M^v J_a) = (1/l) G_l X^T L Y, and W is a contraction. By 4.2 with B = M^u J_a and the claim for u and a,
|X|_2^2 and |Y|_2^2 are at most 36 Z tau/(l(u+1)(t+1)). Let rho = 4/(u'+1). Since (u+1)(t+1) >= (v+1)^2/4 (check v = 2u, 2u+1) and v+1 >= (u'+1)/2, we have
1/((u+1)(t+1)) <= rho^2. Lemma 8 with z = 648 rho/l gives

    l |W|_2^2 <= 1296 rho tau + 36 Z rho^2 tau/(648 rho) = 2592 rho tau = 10368 tau/(u'+1) =: C^2.

From J_a + G_a = I: V = W + V J_a G_a + V G_a, and V G_a = (1/36) G_l M^{2v} J_a. So phi(l) = sqrt(l) |M^{2v} J_l|_2 satisfies
phi(l) <= C + 2 (1/36) 6 phi(l/36) = C + phi(l/36)/3 for 0 < l <= 1. By 4.1(ii) phi <= sqrt(tau), so its supremum is finite and at most 3C/2, and
phi(l)^2 <= (9/4) C^2 = Z tau/(u'+1). Finally |M^{u'} J_l|_2 <= |M^{2v} J_l|_2, as 2v <= u'. QED

**4.4 End of the proof.** Let |w| = 1, m_1 = floor(m/2), m_2 = m - m_1, 0 < l <= 1. By 4.1(i), 4.2 with B = M^{m_1} J_l, and 4.3,

    |E M^m w|^2 <= 2|E G_l M^m w|^2 + 2|E M^{m_2} (M^{m_1} J_l) w|^2 <= l + 2 Z tau/(l(m_1+1)(m_2+1)) <= l + 8 Z tau/(l(m+1)^2).

Take l = 432 sqrt(tau)/(m+1); 432^2 = 8Z. If l <= 1, Delta_m <= 864 sqrt(tau)/(m+1). If l > 1, this holds because Delta_m <= 1. Then 2.2. QED

*Why T^{3/2}.* At most C tau/Lambda modes move faster than Lambda/m per cycle, and each can lose about 1/m; the slower part changes too little to lose more
than Lambda/m. Balance: Lambda = sqrt tau.

## 5. Proof of Theorem 2

In this section L is a number (the length of the excursion), and A, B, b_t, a_t in 5.3 are local.

**5.1 Conventions.** C^D = R^{2D} with Re<.,.>, inner products conjugate linear in the first slot. A complex task with b orthonormal normals x_i is the
product of two commuting real tasks of rank b, with normals (x_i) and (i x_i); the two losses at a state y add up to sum_i |<x_i,y>|^2.
Monotone: for fixed tasks sup_{w_0} F is nonincreasing in m (put M w_0, of norm <= 1, for w_0), so tasks made for m' >= m serve for m.
Padding: extra directions in all row spaces, or in all solution spaces, change nothing.

**5.2 Setup.** Let N >= 1, I = {-floor((N-1)/2),...,floor(N/2)}, m >= N, theta_k = 2 pi k/m, space = sum of N blocks C^2, k in I.
*Loop.* Let n >= 3, al = 2pi/n. For x in [0,1/2], s = +-1, u_j = (sqrt(1-x), sqrt(x)e^{i s al j}), <u_j,u_{j-1}> = 1-x+x e^{-i s al}, u_n = u_0. This number runs along the chord
from 1 to e^{-i s al}: phase psi in [0,pi/n] and modulus cos(pi/n)/cos(pi/n-psi). With psi = |theta_k|/n and the right s, projecting u_0 in turn on the lines of
u_1..u_n multiplies it by r_k e^{i theta_k}, log r_k = -int_0^{|theta_k|} tan((pi-t)/n)dt >= -|theta_k| tan(pi/n). Let h_k be u_0 in block k, h'_k orthogonal to h_k in block k,
V = span{h_k}, rho = min r_k. Then project on the line of cos(be_k)h_k + sin(be_k)h'_k and back on h_k, with cos^2 be_k = rho/r_k. Result on V: rho U,
U h_k = e^{i theta_k}h_k, and rho^{2m} >= exp(-2 pi N tan(pi/n)), as |theta_k| <= pi N/m.
*Excursion.* g = N^{-1/2} sum h_k, f = h'_0, L >= 2 even, a_j = delta min(j,L-j), normals w_j = cos(a_j) f - sin(a_j) g, j = 1..L. The state stays V minus g plus the line of
v_j = cos(a_j)g + sin(a_j)f. As v_L = g, the product is K = I-(1-kappa)gg* on V, kappa = cos^L delta >= 1-L delta^2/2, and |<w_j,y>|^2 = sin^2(a_j)|<g,y>|^2 for y in V.
sum a_j^2 = delta^2 (L^3/12 + L/6) >= delta^2L^3/12.

**5.3 Survival.** M = K rho U on V. |(M*)^m g|^2 >= rho^{2m}(1 - 16(m/N)(1-kappa)/(1+kappa)).
*Proof.* y_t = (U*K)^t g, b_t = <g,y_t>, a_t = <g,U*^t g>. |Ky|^2 = |y|^2-(1-kappa^2)|<g,y>|^2, so |y_m|^2 = 1-(1-kappa^2) sum_{t<m}|b_t|^2. From
y_t = U*y_{t-1}-(1-kappa)b_{t-1}U*g: b_t = a_t-(1-kappa) sum_{s<t} a_{t-s}b_s, so the generating functions satisfy B = A/(kappa+(1-kappa)A) in |z| < 1.
A is a mean of terms 1/(1-ze^{-i theta_k}), of real part > 1/2, so |B| <= 2|A|/(1+kappa). By Parseval on |z| = p, p^{2m} = 1/2, and since a_t has period m with
sum_{t<m}|a_t|^2 = m/N (the theta_k are distinct multiples of 2pi/m): sum_{t<m}|b_t|^2 <= 2*(4/(1+kappa)^2)*(m/N)/(1-1/2) = 16m/(N(1+kappa)^2). QED

**5.4.** Let m >= NL, delta^2 = N/(8mL), w_0 = (M*)^m g normalized. Then 1-kappa <= N/(16m) <= 1/16, the bracket is >= 1-16/31 = 15/31, and
|<g,M^m w_0>|^2 >= (15/31)rho^{2m}. a_j^2 <= NL/(32m) <= 1/32, sin^2 a >= (95/96)a^2. Counting only the excursion losses,

    T F >= rho^{2m} (15/31)(95/96) N L^2/(96 m) >= rho^{2m} N L^2/(201 m).

**5.5 Rank b tasks and the count.** The loops of b different blocks run in the same b-row tasks. Let b = min(r,N), split I into B = ceil(N/b) <= 2N/b batches of b blocks (the last one filled
up with idle blocks, normal h'_k, which do not act on the state). Each batch takes n+2 complex tasks: normals orthogonal to u_j in each block of the batch, then
cos(be_k)h'_k - sin(be_k)h_k, then h'_k. The excursion tasks get b-1 more normals h'_k, k != 0; they are orthogonal to the state. Real tasks: 2(B(n+2)+L), rank b, in R^{4N}, nullity 4N-b.
Take n = 20N, L = 2 floor(T/8). Then 2B(n+2) <= 88N^2/b <= T/2 if N <= min(T/176, sqrt(rT/176)), and 2L <= T/2. Repeat the last task to reach T.

*Case Q >= 352.* N = floor(Q/176) >= Q/352, N >= 2. All conditions hold, and N <= (q+1)/4 gives 4N-b <= q; pad rows by r-b and solution spaces by q-(4N-b).
L >= T/4-7/4 >= 0.245T, and rho^{2m} >= exp(-2pi N tan(pi/(20N))) >= exp(-2pi tan(pi/20)) >= 0.3695. For m >= NL: F >= 0.3695*0.245^2 NT/(201m) >= NT/(9100m) >=
QT/(3.3*10^6 m). For m < NL use the tasks for m' = NL: F >= T/(9100L) >= 4/9100 > 1/2300.

*Case Q < 352.* Tasks in the real plane, rank 1, nullity 1, padded: lines at angles a_j = delta min(j,L-j), j = 1..L, L = 2 floor(T/2) >= 2T/3, last one repeated if T is odd, delta^2 = 1/(Lm),
w_0 = the line of angle 0. For m >= L: a_j <= 1/2, |M^m w_0|^2 = cos^{2Lm} delta >= (1-1/(Lm))^{Lm} >= 1/4, so
TF >= (1/4)(11/12)L^2/(12m) and F >= T/(118m) >= QT/(41600 m). For m < L use m' = L: F >= (1/4)(11/12)(L/T)/12 >= 1/80. QED

## 6. Cyclic coordinate descent on quadratic functions

Let f(y) = (1/2) y^T H y - c^T y + const on R^n, H positive semidefinite with H_jj = l_j > 0, with a minimizer y*. One cycle minimizes f exactly
over y_1, then over y_2, ..., then over y_n. Put |y|_l^2 = sum_j l_j y_j^2.

**Corollary 6.** After k >= 1 cycles, f(y^k) - f(y*) <= 216 n^{5/2} |y^0 - y*|_l^2 / k. The supremum of
(f(y^k) - f(y*))/|y^0 - y*|_l^2 over all such f and y^0 is Theta(min(n, n^{5/2}/k)) for all n >= 2, k >= 1.

*Proof.* The map y_j -> sqrt(l_j) y_j and a shift reduce the claim to l_j = 1, y* = 0 and f(y) = (1/2) y^T H y. Write H = A A^T; the rows x_j of A are unit vectors, and every
choice of n unit vectors occurs. The exact step in coordinate j is y_j -> y_j - (Hy)_j. For w = A^T y it reads w -> w - x_j <x_j,w> = P_j w. So w^k = M^k A^T y^0 with
M = P_n...P_1, and f(y^k) = |w^k|^2/2. Therefore

    sup_{|y^0|=1} 2 f(y^k) = |M^k A^T|^2 = |A (M^T)^k|^2 = sup_{|w|=1} |A (M^T)^k w|^2.

M^T = P_1...P_n is the cycle in the reversed order, so the right side is n F for the reversed order after k cycles. Theorem 1 gives the upper bound
432 (n-1) n^{1/2} n/(k+1) for 2 f(y^k), and Corollary 3 the order of the supremum. QED

## 7. Limits

- The constants are far apart: 432 in the upper bound, about 3*10^{-7} in the lower bound.
- For r >= T the upper bound T^2/m is quoted from [1]. The one-row case does not use it.
- Theorem 1 covers tasks of different ranks, the lower bound only a common rank.
- The tasks of Theorem 2 depend on m. For fixed tasks F decays exponentially in m.
