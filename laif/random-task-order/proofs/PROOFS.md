# One random order, reused in all cycles: forgetting of order T^2/m

References as in the README. The question is in Section 5 of [1]. The lower bounds hold for T >= 40 and m >= 1000 T^9, with tasks that may depend on m; the dimensions are given in each statement.

## 0. Setting

P_1..P_T orthogonal projections on R^d, pi a permutation, M_pi = P_{pi(T)}...P_{pi(1)}, |w_0| = 1,
F_pi(m) = (1/T) sum_j |(I-P_j) M_pi^m w_0|^2. Complex spaces are allowed: C^D is R^{2D}, and projections and norms are unchanged.

## 1. Theorem

**Theorem 1.** Let T >= 40, 1 <= N <= T/40. There are T projections on R^d, d <= 5 T^2 N, and a unit w_0 such that
(a) F_pi(m) is the same number F(m) for all permutations pi, for every m;
(b) lim_{m->inf} m F(m) for the m-dependent instance is >= 1.1e-9 N T, and F(m) >= 2.7e-10 N T/m for every m >= 1000 T^9.
(The tasks and w_0 depend on T, N, m and not on pi.)

**Corollary 2.** For T >= 40, m >= 1000 T^9: sup over tasks and w_0 of E_pi F_pi(m) is Theta(T^2/m); precisely it is
between 3e-12 T^2/m and T^2/m. The same holds with E_pi replaced by any quantile, by the minimum over all orders, or with w_0 chosen after pi.
Dimension d >= T^3/8 suffices; for 5T^2 <= d <= T^3/8 the supremum is at least c d/(T m).
*Proof.* N = floor(T/40) >= T/80 in Theorem 1 gives 2.7e-10/80 >= 3e-12. For smaller d take N = floor(d/(5T^2)), capped at T/40. Unused
dimensions are added to all solution spaces. The upper bound F <= T^2/m holds for each order ([1]; explicit constant in Section 8). QED

So for m >= 1000 T^9 a saving in terms of the dimension is possible only for d < T^3/8, and a bound o(T/m) fails already at d = 5T^2.

## 2. Reduction to a differential equation

K, K' finite-dimensional complex spaces, X_1..X_T: K -> K' linear, eps > 0. S_j = {(k, eps X_j k)} in K+K', P_j = projection on S_j.
For the order 1..T, indices cyclic (X_0 = X_T), let

    G = sum_{j=1..T} X_j^*(X_j - X_{j-1}).    Then Re<k,Gk> = (1/2) sum_j |(X_j-X_{j-1})k|^2 >= 0, so e^{-tG} is a contraction.

**Lemma 1.** Let |X_j|^2 <= Xi, Xi >= 1, eps^2 = 1/m, k_0 in K a unit vector, w_0 = (k_0,0). Then M^m w_0 = (k', eps X_T k') with
|k' - e^{-G} k_0| <= 10 T^2 Xi^2/m, and
F(m) >= (1/m)(1+Xi/m)^{-1} (1/T) sum_j |(X_j-X_T)k'|^2. In particular m F(m) -> (1/T) sum_j |(X_j-X_T)e^{-G}k_0|^2.

*Proof.* Projecting (k_{i-1}, eps X_{i-1}k_{i-1}) on S_i gives (k_i, eps X_i k_i) with the normal equation
k_i - k_{i-1} = -eps^2 X_i^*(X_i k_i - X_{i-1} k_{i-1}). All |k_i| <= 1, so |k_i-k_{i-1}| <= 2 eps^2 Xi. Replacing all k_i by the k at the
start of the cycle changes the sum over one cycle by at most T * 2 eps^2 Xi * 2T eps^2 Xi = 4T^2 Xi^2 eps^4. Also |G| <= 2T Xi and
|e^{-eps^2 G}-1+eps^2 G| <= eps^4|G|^2/2 <= 2T^2 Xi^2 eps^4. So one cycle differs from e^{-eps^2 G} by at most 6T^2 Xi^2 eps^4. In the first cycle
the K'-component starts at 0 (put X_0 k = 0 there); the k-part moves by <= 2T eps^2 Xi, and so does e^{-eps^2 G}k_0. As e^{-eps^2 G} is a contraction the
errors add up to (4T Xi + 6T^2 Xi^2)/m. Finally, the squared distance of (k', eps X_T k') to S_j is eps^2 <y,(1+eps^2 X_jX_j^*)^{-1}y> with
y = (X_T-X_j)k'. QED

## 3. The tasks

nu = 2pi/T. Constants Lam = 64, eta = 0.008, rho = 0.01. lam = Lam N, h = eta lam, gam = rho N, l2 = 2-2cos(nu) = 4 sin^2(pi/T).

*Lines.* Y = C^{2N} with basis: the source e_*, and e_y for |y| <= N-1 (the "comb"). v = sum_y sqrt(w_y) e_y, w_y = (1/N)(1-|y|/N), |v| = 1.
Theta = diag(2 pi y) on the comb. beta = lam/l2, beta'' = gam/l2, b = 2 pi N/sin(nu).

    D = 2 beta |e_*><e_*| + b I_comb + 2 beta'' |v><v|,     H = (1/sin nu) ( Theta + h(|e_*><v| + |v><e_*|) ),
    B = (D+H)/2,  B' = (D-H)/2.

B, B' >= beta''|v><v|: with kap = 1/cos(nu/2) one has h^2/(2 beta sin^2 nu) = eta^2 lam kap^2/2 < 0.003 N, and
b - 2pi(N-1)/sin nu = 2pi/sin nu >= T > 0.003 N, so the 2x2 block criterion holds for D - 2beta''|v><v| +- H.

*K* = functions Z: [T]x[T] -> Y with |Z|_K^2 = sum_{(j,l)} |Z(j,l)|^2 + (T-1) sum_j |<e_*,Z(j,j)>|^2: the source line has weight T on the
diagonal, all other weights are 1.

*Tasks.* X_j Z = ( B^{1/2} Z(j,l) )_l  +  ( B'^{1/2} Z(l,j) )_l, in Y^T + Y^T: task j reads row j and column j. To have the term beta''|v><v|
separately, B^{1/2} is replaced by the pair (B - beta''|v><v|)^{1/2}, sqrt(beta'')<v,.>, and B'^{1/2} in the same way.
Start: Z_0(j,j) = e_*/T, zero elsewhere; |Z_0|_K = 1.

*Dimension.* complex: 2N T^2 + 2T(2N+1), so d = 4NT^2 + 8NT + 4T <= 5T^2 N for T >= 40.

*Proof of (a).* A permutation s acts by (U_s Z)(s(j),s(l)) = Z(j,l), and on K' by permuting the index l. This is unitary,
X_{s(j)} = U_s X_j U_s^*, so P_{s(j)} = U_s P_j U_s^*, and U_s w_0 = w_0. So M_pi = U_pi M_id U_pi^* and F_pi(m) = F_id(m). QED

From now on the order is 1..T.

## 4. The equation on a ring

Z_0 is circulant: Z(j,l) = c(j-l)/sqrt(T), c: Z_T -> Y. Write c_* = <e_*,c> and psi for the comb part. The weight on Z_T is mu_0 = T,
mu_s = 1 (s != 0) for c_*. Put n(f) = sum mu_s|f(s)|^2. Then |Z|_K^2 = n(c_*) + |psi|^2.
With (Sc)(s) = c(s-1): Z(j,l)-Z(j-1,l) gives (1-S)c and Z(l,j)-Z(l,j-1) gives (1-S^{-1})c. So the flow dZ/dt = -GZ preserves
circulants and reads (weight)·dc/dt = -[(1-S)B + (1-S^{-1})B']c. In Fourier modes c(s) = T^{-1/2} sum_a c^(a) e^{i a nu s} the bracket is

    (1-cos a nu) D + i sin(a nu) H.

With s_a = sin(a nu)/sin(nu), d_a = (1-cos a nu) b, gam_a = 2 beta''(1-cos a nu) (so gam_1 = gam = rho N), p_a = <v, psi^(a)>:

    (1)  mu dc_*/dt = -beta (2-S-S^{-1}) c_*  - i h [s_a p_a]            ([.] = function with these Fourier coefficients)
    (2)  d psi^(a)/dt = -(d_a + i s_a Theta) psi^(a) - gam_a p_a v - i s_a h c_*^(a) v
    start: c_*(s) = T^{-1/2} for s = 0, else 0;  psi = 0.

*What has to be shown.* Counting only the components sqrt(beta'')<v,.> of K', with z = <v,Z>:
(1/T) sum_j |(X_j-X_T)Z|^2 >= q(Z)^2 := (beta''/T) sum_{j,l} ( |z(j,l)-z(T,l)|^2 + |z(l,j)-z(l,T)|^2 ), and for circulant Z
the double sum is 2 * sum_a |p_a|^2 (1/T) sum_j |e^{ia nu j}-1|^2 = 4 sum_{a != 0} |p_a|^2. Hence

    (3)  q(Z)^2 >= 4 beta'' |p_1|^2 / T.

**Proposition 3.** At time 1, |p_1(1)| >= 0.131 eta > 0.00104.

## 5. Proof of Proposition 3

All integrals are over [0,1] unless marked. E(f) = sum_s |f(s+1)-f(s)|^2 = sum_a (2-2cos a nu)|f^(a)|^2.

**Kernel.** Q(x) = sum_y w_y e^{-2 pi i y x} = ( sin(pi N x)/(N sin(pi x)) )^2: real, even, period 1, 0 <= Q <= 1, int_0^1 Q = w_0 = 1/N,
int_0^1 Q^2 = sum w_y^2 <= 1/N. Let q_a(t) = <v, e^{-(d_a+i s_a Theta)t} v> = e^{-d_a t} Q(s_a t).
If s_a != 0 then |s_a| >= 1/2 (T even: |sin a nu| >= sin nu; T odd: >= sin(pi/T) = sin(nu)/(2cos(pi/T))). So
(4) int |q_a| <= (1/|s_a|) int_0^{ceil|s_a|} Q = ceil|s_a|/(|s_a| N) <= 2/N, and int |q_1| <= 1/N, int q_1^2 <= 1/N.

**Volterra equation.** (2) gives p_a = f_a - gam_a q_a*p_a with f_a = -i s_a h q_a*c_*^(a), where * is convolution on [0,t].
q_a(|t|) is positive definite (product of e^{-d|t|} and a trigonometric sum with weights w_y >= 0), so Re int conj(g)(q_a*g) >= 0 for
all g, hence |g + gam_a q_a*g| >= |g| in L^2, and
(5) |p_a|_{L^2} <= |f_a|_{L^2} <= (2/N)|s_a| h |c_*^(a)|_{L^2} (with 1/N instead of 2/N for a = 1). If s_a = 0 then p_a = 0.

**Energy.** H is Hermitian, so d/dt(n(c_*)+|psi|^2) <= -2 beta E(c_*). So
(6) int beta E(c_*) <= 1/2, and as beta(2-2cos nu) = lam: lam int |c_*^(1)|^2 <= 1/2.
By sin^2(a nu) <= 2-2cos(a nu) and l2/sin^2 nu = kap^2:
(7) sum_a s_a^2 |f^(a)|^2 <= E(f)/sin^2 nu = (kap^2/lam) beta E(f).
From (5), (6), (7): (8) int sum_a |p_a|^2 <= (4/N^2)(h^2 kap^2/lam)/2.

**Splitting.** c_* = c0 + c1, where c0 solves (1) with h = 0 and the given start, and c1(0) = 0. Then at t = 1

    p_1(1) = -i h (q_1*c0^(1))(1)  - i h (q_1*c1^(1))(1)  - gam (q_1*p_1)(1).

*Third term.* <= gam |q_1|_2 |p_1|_2 <= rho N * N^{-1/2} * (h/N)(2 lam)^{-1/2} = rho eta sqrt(Lam/2) = 0.05657 eta.

*Second term.* By (7) and Cauchy-Schwarz d/dt n(c1) <= -2 beta E(c1) + 2 (h kap/sqrt lam) sqrt(beta E(c1)) |p| <= -beta E(c1) + (h^2kap^2/lam)|p|^2,
|p|^2 = sum_a|p_a|^2. With (8) and h^2/lam = eta^2 Lam N: int beta E(c1) <= 2 eta^4 Lam^2 kap^4. So the term is at most
h N^{-1/2} (int beta E(c1)/lam)^{1/2} <= sqrt2 kap^2 Lam^{3/2} eta^3 <= 0.04664 eta (kap^2 <= 1/cos^2(pi/40)).

*First term.* This is the heat equation mu dc/dt = -beta(2-S-S^{-1})c on the ring with a heavy site 0.
(i) c0^(1)(t) >= 0. c0 is even in s. For D_s = c0(s)-c0(s+1), s = 0,1,.. up to half the ring, the equations are
dD_0/dt = -(2beta/T)D_0 - beta D_0 + beta D_1 and dD_s/dt = beta(D_{s-1}-2D_s+D_{s+1}), closed at the far end by D_L = 0 (T = 2L+1) or D_L = -D_{L-1} (T = 2L).
Off-diagonal coefficients are >= 0 and D(0) >= 0, so D >= 0: c0 decreases in |s|, as cos(nu s) does. As sum_s cos(nu s) = 0, Chebyshev's sum
inequality gives c0^(1) = T^{-1/2} sum c0(s)cos(nu s) >= 0.
(ii) Let cbar = sqrt(T)/(2T-1) be the limit (conserved mean). Integrating the equation from t_0 to infinity and taking the mode a = 1:
lam int_{t_0}^inf c0^(1) = T^{-1/2} sum_s mu_s (c0(t_0,s)-cbar) e^{-i nu s}. For t_0 = 0, sum mu_s e^{-i nu s} = T-1 and the value is
1-(T-1)/(2T-1) = T/(2T-1) >= 1/2.
(iii) For general t_0 the right side is at most T^{-1/2}(2T-1)^{1/2} n(c0(t_0)-cbar)^{1/2} <= sqrt2 e^{-g t_0}, g = spectral gap.
For f with mu-mean zero, n(f) <= n(f-f(0)) = sum_{s != 0}|f(s)-f(0)|^2 <= E(f)/(2-2cos(pi/T)) (Dirichlet path with T-1 inner points). So
g >= beta(2-2cos(pi/T)) >= lam/4 (since sin(pi/T) <= 2 sin(pi/2T)).
Take t_0 = 1/(4N): g t_0 >= Lam/16 = 4. So int_0^{t_0} c0^(1) >= (1/2 - sqrt2 e^{-4})/lam.
As Q has period 1 and is even, q_1(1-t) = e^{-d_1(1-t)}Q(t) >= e^{-d_1} Q(t), and Q(t) >= (sin(pi/4)/(pi/4))^2 on [0,t_0].
d_1 = 2 pi N tan(pi/T) <= (pi/20)*40 tan(pi/40) <= 0.4945. By (i) the first term is at least
h e^{-d_1} (8/pi^2) (1/2 - sqrt2 e^{-4})/lam >= 0.2343 eta.

Total: (0.23436 - 0.05657 - 0.04664) eta = 0.13115 eta > 0.131 eta. QED

*Reading.* The heavy diagonal turns the fixed start into the order-dependent wave e^{2 pi i(pos(j)-pos(l))/T} with constant weight in a time 1/N. The
comb stores it with loss O(N/T) and returns it at the time of evaluation as a pulse of length 1/N. So a fixed fraction of the energy is being
lost at rate N, N times the average rate, while a smooth path through the T tasks makes F about T times the loss of one cycle.

## 6. Proof of Theorem 1(b)

By (3) and Prop. 3, q(e^{-G}Z_0)^2 >= 4 beta'' p^2/T with p = 0.131 eta, beta'' = rho N/(4 sin^2(pi/T)) >= rho N T^2/(4 pi^2). So
lim m F >= rho N T p^2/pi^2 >= 1.1e-9 N T.
Finite m: |X_j|^2 <= |B|+|B'| <= 2|D| (weights are >= 1), and 4 sin^2(pi/T) >= 39.39/T^2, so |D| = 2 beta <= 3.25 N T^2 <= 0.082 T^3; take Xi = 0.17 T^3.
For any e in K, q(e)^2 <= (2/T)(2 beta''|e|^2) + 2*2 beta''|e|^2 <= 8 beta''|e|^2. With e = k' - e^{-G}k_0 and |e| <= 10T^2Xi^2/m <= 0.29 T^8/m,
q(e) <= q(e^{-G}k_0)/2 as soon as |e| <= p/sqrt(8T), which holds for m >= 1000 T^9. Then q(k')^2 >= beta'' p^2/T, and
m F >= (1+Xi/m)^{-1} rho N T p^2/(4 pi^2) >= 2.7e-10 N T. QED

## 7. Limits

- The range m < 1000 T^9 is not covered. The power 9 comes from the simple error estimate in Lemma 1.
- Dimension below T^3/8: for 5T^2 <= d < T^3/8 the bounds are c d/(Tm) and T^2/m; for d < 5T^2 no lower bound is proved here. The question about the dimension in [1] remains open in this whole range.
- T < 40 is not covered, and the constants are not optimized.
- Tasks with one data point are not covered: the tasks here have high rank and solution spaces of large dimension.
- The tasks depend on m, as in the known lower bounds for a fixed order. For fixed tasks F decays exponentially in m.

## 8. The upper bound with an explicit constant

For every T >= 3, every fixed order, every m >= 1 and every unit w_0: F <= min(1, T^2/m). This is the bound of [1] with its constant made explicit. The order is 1..T, M = P_T...P_1.

*Proof.* F <= 1 is trivial. For y = M^m w_0 let y_0 = y, y_j = P_j y_{j-1}. Then |(I-P_j) y|^2 <= |y-y_j|^2 <= j sum_{i<=j}|y_{i-1}-y_i|^2 =
j(|y|^2-|y_j|^2) <= j Delta, Delta = |M^m w_0|^2 - |M^{m+1} w_0|^2. For j = T the loss is 0, as y is in the range of P_T. So
F <= (T-1)Delta/2. This step is from [2].

*Dimension-free part.* Delta <= 2|M^m(I-M)|. By [1, Corollary 8] the numerical range of M lies in the convex set Gamma_K, K = T+1, which consists of the points
rho e^{i theta}, |theta| <= pi, with log rho <= - int_0^{|theta|} tan((pi-t)/K) dt <= -(pi|theta|-theta^2/2)/K <= -pi|theta|/(2K).
There |z^m(1-z)| <= rho^m(1-rho) + rho^{m+1}|theta| <= 1/(e m) + 2K/(pi e m) <= (0.368+0.235K)/m. By the theorem of Crouzeix and Palencia (SIAM J. Matrix Anal. Appl. 38, 2017: |f(M)| <= (1+sqrt 2) max |f| on the numerical range)
|M^m(I-M)| <= (1+sqrt 2)(0.235 T + 0.603)/m, so F <= (T-1)|M^m(I-M)| <= 2.415 (T-1)(0.235 T+0.603)/m <= T^2/m for T >= 3
(T = 3: 6.33 <= 9; the quadratic coefficient is 0.568 and the linear one 0.889). QED
