# The memory-3 discrete Hawkes chain with inhibition

Source of the model and of Conjecture 2.5: arXiv:2409.01660.

## 0. Definitions

- X_{n+1} given the past is Poisson(s_n), s_n = (a X_n + b X_{n-1} + c X_{n-2} + lam)_+, lam > 0 inside the positive part. State (x1,x2,x3) in N^3, **newest first**. |x| = x1+x2+x3.
- P(X) = X^3 - aX^2 - bX - c. Disc(P) = a^2b^2 + 4b^3 - 4a^3c - 18abc - 27c^2. Disc < 0: one simple real root and a non-real conjugate pair.
- From every state, three zeros in a row have positive probability, so 0 = (0,0,0) is an accessible atom. The chain is irreducible in this weak sense (not every state of N^3 need be reachable), and aperiodic, since P(0,0) = e^{-lam}.
- Ergodic = there is an invariant probability and the law converges to it. An invariant probability charges the accessible atom, so it exists iff E_0[tau_0] < infinity (Kac). "Transient" = P_0(tau_0 = infinity) > 0. "Null recurrent" = tau_0 finite a.s. from every state, with E_0[tau_0] = infinity.

Notation: l(x) = a x1 + b x2 + c x3, and F(x) = (l(x)_+, x1, x2), the fluid map on the cone R_+^3. F is continuous, Lipschitz and homogeneous of degree 1.

Identity used throughout, with roots z1, z2, z3 of P:

    ab + c = -(z1+z2)(z1+z3)(z2+z3).                               (1)

(Here a = e1, b = -e2, c = e3 are the elementary symmetric functions up to sign, and e1 e2 - e3 is the product of the pair sums.)

## 1. Results

**Theorem 1 (fluid criterion, any memory p).** If F^n(x) -> 0 for every x in the cone, the chain is geometrically ergodic for every lam > 0.

**Theorem 2 (complete answer for c < 0).** Let c < 0 and lam > 0.
- (i) If b < 1 and P has no real root in [1, infinity), the chain is geometrically ergodic.
- (ii) If b > 1, or P has a real root > 1, the chain is transient.
- (iii) If b = 1 and P has no real root in [1, infinity), the chain is transient for lam > 1/2 and null recurrent for 0 < lam <= 1/2.

The only case left for c < 0 is: b <= 1 and the largest real root of P is exactly 1 (then a+b+c = 1).

**Corollary (Conjecture 2.5).** Let c < 0 and Disc(P) < 0. The chain is geometrically ergodic for b < 1, never ergodic for b = 1 (transient if lam > 1/2, null recurrent if lam <= 1/2), and transient for b > 1. So the conjecture holds for all b < 1, and "b <= 1" has to be replaced by "b < 1". Proof: P(0) = -c > 0 and there is one real root, so that root is negative. Theorem 2.2 of arXiv:2409.01660 is the case b < 0, and Theorem 2.1 there contains the case 0 <= b < 1, a_+ + b < 1. The condition Disc < 0 can be weakened to "no real root in [1, infinity)". At c = 0 the same condition (b < 1, no root of X^2-aX-b in [1, infinity)) is the known memory-2 condition b < b*(a).

**Theorem 3 (c > 0, ergodic regions).** The chain is geometrically ergodic if one of these holds.
- (E1) a < 0 < b < 1, c > 0, ab + c <= 0. Here c may be arbitrarily large.
- (E2) a > 0, c > 0, a^2 + b <= 0, ab + c <= 0, ac < 1. Here c or a may be arbitrarily large.
- (E3) a <= 0 and (a^2+b)_+ + (ab+c)_+ + (ac)_+ < 1; or a > 0, b_+ + c_+ < 1 and the same inequality. (All signs of b, c.)
- (E4) a_+ + b_+ + c_+ < 1 (Theorem 2.1 of arXiv:2409.01660).

**Theorem 4 (c > 0, transient regions).** The chain is transient if one of these holds.
- (T1) c > 0, ab < 0, P has a simple real root r > 1 and the other two roots have modulus < r. Explicit form if a < 0 < b: a+b+c > 1, ab+c > 0, b + a c^{1/3} > 0. If Disc < 0, the modulus condition alone is b + a c^{1/3} > 0.
- (T2) b > 1, ab + c < 0 (Proposition 2.4 of arXiv:2409.01660).
- (T3) a > 0, a^2 + b < 0, ab + c < 0, ac > 1.
- (T4) a > 0. Let g_0 = 1, g_{-1} = g_{-2} = 0, g_n = a g_{n-1} + b g_{n-2} + c g_{n-3}. For some k >= 2: g_1,...,g_{k-1} > 0 > g_k, b g_{k-1} + c g_{k-2} < 0, and c g_{k-1} > 1. ((T3) is k = 2; k = 3 reads a^2+b > 0, a^3+2ab+c < 0, b(a^2+b)+ac < 0, c(a^2+b) > 1.)
- (T5) c > 0, ab < 0, and F^m(x) = rho x for some x != 0, rho > 1, where l(F^j x) != 0 for all j < m, some coordinate of the cycle is 0, and rho is a simple eigenvalue of the linear map F^m near x that strictly dominates the others in modulus.
- (T6) a, b < 0, c > 1. a, b, c >= 0 with a+b+c > 1. (Proposition 2.4 of arXiv:2409.01660 and its appendix.)

**Consequences.** For c < 0, for a,b,c > 0 and for a,b < 0 < c the chain is classified off a surface. In (E2)/(T3), the part a > 0, a^2+b < 0, ab+c < 0 is also classified off a surface: the threshold is ac = 1, not c = 1. So a small excitation a > 0 at lag 1 with strong inhibition at lag 2 makes a chain with c > 1 ergodic, while for a, b < 0 every c > 1 is transient.

**Remark (critical surfaces).** If a > 0, a^2+b < 0, ab+c < 0 and ac = 1, the chain is not positive recurrent for any lam, and it is transient for lam > 1/2. The proof is that of Section 4 with the embedded chain Y ~ Poi(aZ+lam), Z' ~ Poi(cY+lam): mean increment (c+1)lam, variance (c+1)Z + O(1), so the ratio is again lam against 1/2. The same holds on c = 1 with a, b < 0 (embedded chain Poi(Z+lam)). At b = 1 it holds for all a, c with a + c < 0, for either sign of c. For c < 0 with a real root > 1 the chain is transient for every lam, by Theorem 2 (ii).

## 2. Proof of Theorem 1

Uniform decay. For each x with |x| = 1 there is n(x) with |F^{n(x)} x| < 1/4. By continuity and compactness finitely many n's suffice, n <= T0. By homogeneity and |F(x)| <= M|x| there is one T with |F^T x| <= |x|/2 for all x.

Noise. If X_n = x, then |X_{n+1} - F(x)| <= |Poi(s) - s| + lam with s <= M|x| + lam, so its mean is at most lam + sqrt(M|x|+lam). F is Lipschitz and E|X_j| <= C(|x|+1) for j <= T, so by induction E_x|X_T - F^T x| <= C sqrt(|x|) + C, and E_x|X_T| <= (3/4)|x| + C.

One-step drift function. Let q = (3/4)^{1/T} and

    V(x) = 1 + sum_{j=0}^{T-1} q^{-j} E_x|X_j| .

Then PV(x) = 1 + q (V(x) - 1 - |x| + q^{-T} E_x|X_T|) <= qV(x) + C', and V >= |x|, so V is large off finite sets. Finite sets are small, since 0 is reached in p steps with probability bounded below. The geometric drift theorem gives the claim. []

The same proof works for every p.

## 3. Proof of Theorem 2 (i), and of Theorem 3: all fluid orbits tend to 0

**Lemma A (orbits without truncation).** If l(F^n x) >= 0 for all n, then x_n is a nonnegative solution of the linear recursion. For c != 0 and x != 0 it is not eventually 0, and by Pringsheim's theorem the radius of convergence of sum x_n z^n is a singularity, so 1/radius is a positive real root of P. Hence if all positive roots of P are < 1, then x_n -> 0.

**Lemma B.** Let 0 <= r1 <= s <= r2 < 1, let P have roots r1, r2, -s, and let u_n solve the linear recursion with (u_0,u_{-1},u_{-2}) = (0,1,0). Then sup_{n>=1} u_n < 1. Moreover g_n >= 0 for the fundamental solution g.

Proof. sum g_n z^n = 1/((1-r1 z)(1-r2 z)(1+sz)), and 1/((1-r2 z)(1+sz)) has coefficients (r2^{n+1}-(-s)^{n+1})/(r2+s) >= 0, so g >= 0. Put e_n = u_n - r1 u_{n-1}. It solves the recursion with roots r2, -s, e_0 = -r1, e_1 = b = s(r1+r2) - r1r2. So e_n = A r2^n - (r1+A)(-s)^n with A = r2(s-r1)/(r2+s) < (s-r1)/(1+s) (if s > r1; else A = 0). Then u_n = r1^2 u_{n-2} + (e_n + r1 e_{n-1}) and, for both parities,

    e_n + r1 e_{n-1} <= A r2^{n-1}(r1+r2) + (r1+A) s^{n-1}(s-r1)
                     <= A(1+r1) + (r1+A)(s-r1) = A(1+s) + r1(s-r1)
                     <= (s-r1)(1+r1) < (1-r1)(1+r1) = 1 - r1^2 .

With kappa = (s-r1)(1+r1) and u_0 = 0, u_{-1} = 1, induction gives u_n <= r1^2 + kappa < 1 for n >= 1. []

**Fluid for c < 0, b < 1, no root in [1, infinity).** By Lemma A, an orbit that is never truncated tends to 0. Otherwise it reaches a state (0,x,y).
- b <= 0: next value (bx+cy)_+ = 0, then (cx)_+ = 0. The orbit is 0.
- 0 < b < 1 and ab + c <= 0: next value u = (bx+cy)_+ <= bx. If u > 0, the next one is (au+cx)_+, which is 0: clear for a <= 0, and for a > 0 au + cx <= (ab+c)x <= 0. The state is (0,u,0), and then (0,bu,0) two steps later, and so on. If u = 0 the orbit is 0.
- 0 < b < 1 and ab + c > 0: P(0) > 0, so P has a negative root -s. If the others are a non-real pair z, conj z, then b = 2s Re z - |z|^2 > 0 gives Re z > 0, and (1) gives ab + c = -2 Re z |z-s|^2 < 0, a contradiction. If the others are negative, b < 0, a contradiction. So they are 0 < r1 <= r2 < 1, and (1) reads ab + c = -(r1+r2)(s-r1)(s-r2) > 0, so r1 < s < r2. From (0,x,y) up to the next truncation the orbit is x_n = x u_n + c y g_{n-1} <= x u_n <= rho x, rho < 1 (Lemma B). So the value just before the next zero is at most rho x (if the first value is 0 the orbit is 0). After k zeros all values are <= rho^{k-1} x. If the zeros stop, Lemma A applies. []

**(E1).** Here c <= -ab gives P(1) = 1-a-b-c >= (1-a)(1-b) > 0, and by the rule of signs P has exactly one positive root, which is < 1. Lemma A covers untruncated orbits. After a zero, (0,x,y) -> u = bx+cy, then au + cx = (ab+c)x + acy <= 0. The state is (0,u,0), and it contracts by b every two steps. []

**(E2).** Here b < 0. Two facts:
- (F1) If x_{n+1} > 0, then x_{n+2} = ((a^2+b)x_n + (ab+c)x_{n-1} + ac x_{n-2})_+ <= ac x_{n-2}.
- (F2) (x,0,0) -> ax, 0, 0, then acx: the state after 4 steps is (acx,0,0), because (a^2+b)x <= 0 and (ab+c)x <= 0.

An orbit with no zero after some time tends to 0 by (F1). An orbit with two zeros in a row reaches (x,0,0) or 0 and tends to 0 by (F2). It remains to treat an orbit with infinitely many zeros, all isolated. Take a block z_1,...,z_k > 0 between two zeros, and let p, q be the two values before the first of these zeros (p >= 0, q > 0). Then z_1 = cp + bq.
- k = 1 is impossible: the state (0,z_1,0) gives (b z_1)_+ = 0, a second zero.
- k = 2 is impossible: z_2 = a z_1 + cq = (ab+c)q + acp, and the value after the zero is the positive part of c z_1 + b z_2 = c(ab+c)p + b(ab+2c)q. If ab+2c >= 0, both terms are <= 0. If ab+2c < 0, use p > -bq/c (from z_1 > 0) and ab+c <= 0: the sum is at most -b(ab+c)q + b(ab+2c)q = bcq < 0. So there is a second zero.
- k >= 4 is impossible: by (F1), z_4 <= ac * (the zero before z_1) = 0.
So k = 3 for every block after the first. Then z_1' <= c z_2, z_2' = (ab+c)z_3 + ac z_2 <= ac z_2, z_3' <= ac z_3 for consecutive blocks z, z'. So z_2, z_3 decay like (ac)^j and z_1' <= c z_2 -> 0. []

**(E3).** x_{n+1} = (a x_n + b x_{n-1} + c x_{n-2})_+. If a <= 0, use x_n >= l_{n-1} := a x_{n-1} + b x_{n-2} + c x_{n-3}, so x_{n+1} <= ((a^2+b)x_{n-1} + (ab+c)x_{n-2} + ac x_{n-3})_+. If a > 0, x_n is either 0, which gives x_{n+1} <= b_+ x_{n-1} + c_+ x_{n-2}, or l_{n-1}, which gives the same bound as before. So x_{n+1} <= theta max(x_{n-1},x_{n-2},x_{n-3}) with theta < 1. []

## 4. Proof of Theorem 2 (iii): b = 1

Let c < 0, b = 1, no root in [1, infinity). Then ab + c = a + c < 0. (No positive root: as in Section 3. Roots 0 < r1 <= r2 < 1 and -s: 1 = b = s(r1+r2) - r1r2 gives s = (1+r1r2)/(r1+r2) > 1 > r2 by (1-r1)(1-r2) > 0, then use (1).)

**Two-step cycle.** From (0,z,0) the next value is Y ~ Poi(z+lam). If aY + cz + lam <= 0 the value after it is exactly 0 and the state is (0,Y,0). Fix theta > 1 with a theta + c < 0 (any theta if a <= 0). For z >= z1 the cycle is kept whenever Y <= theta z. So, as long as it is kept, the even values Z_k satisfy Z_{k+1} ~ Poi(Z_k + lam). Let "bad exit" be Y > theta z; P(bad exit | z) and E[Y; bad exit | z] are at most e^{-kappa z} for large z. Take z0 >= z1 large, and sigma = first k with Z_k < z0 or a bad exit at step k (then Z_k denotes the value Y of the bad exit). The state 0 is not visited before sigma. (0,z,0) is accessible from 0 for each z: draw X = z, then 0.

**(a) Never positive recurrent, every lam > 0.** Suppose E_0[tau_0] < infinity. Then E[sigma] < infinity from every accessible (0,z,0). Take z > z0. Let g be smooth, concave, nondecreasing, g(u) = u on [0,1], constant for u >= 2, and f_L(x) = L g(x/L). Then |E f_L(Poi(x+lam)) - f_L(x)| <= C uniformly in x and L: for x <= 4L by Taylor's formula; for x > 4L, f_L(x) is the maximum of f_L and the difference is at most 2L P(Poi(x+lam) < 2L) <= C. For fixed x, E f_L(Poi(x+lam)) - f_L(x) tends to lam as L -> infinity. Dynkin's formula and dominated convergence (dominating variable C sigma) give

    lim_L E f_L(Z_sigma) = z + lam E[sigma].

But f_L(x) <= x, so the left side is at most E[Z_sigma] <= z0 + E[sum_{k<sigma} e^{-kappa Z_k}] <= z0 + e^{-kappa z0} E[sigma]. With e^{-kappa z0} < lam and z > z0 this is a contradiction. []

**(b) lam > 1/2: transient.** Let 0 < delta < 2 lam - 1 and h(x) = x^{-delta}. For large x, with y = Poi(x+lam),

    E[h(y); y >= x/2] - h(x) = -delta x^{-delta-1} (lam - (1+delta)/2 + o(1)) < 0,

and P(y < x/2) + P(bad exit) is exponentially small. For x >= z0 the expected value after one step of M = h(Z)/h(z0) (set to 1 at sigma) is at most [h(x) - c' x^{-delta-1}]/h(z0) + P(y < x/2) + P(bad exit), with a constant c' > 0, because 1 <= h(y)/h(z0) for y < z0. Since z0^{-delta} C e^{-kappa x} <= c' x^{-delta-1} for all x >= z0, z0 large, M is a supermartingale. Hence P_z(sigma < infinity) <= (z/z0)^{-delta} < 1 for z > z0. On {sigma = infinity} the chain never visits 0. (0,z,0) is accessible from 0 without returning to 0 first, so the chain is transient. []

**(c) lam <= 1/2: recurrent.** Let K = {(0,z,0): z >= 0} and W(x) = log(1+|x|). Constants do not depend on the state.

*Step 1, K is reached from every state x, and E_x[W at the hitting time] <= C(1+W(x)).* Let A be the companion matrix, so that Ax = (l(x),x1,x2) without positive part, for x in R^3. Here |x| = |x1|+|x2|+|x3|, and |l(x)| <= M|x|. Let N = {x >= 0, |x| = 1, l(A^n x) >= 0 for all n >= 0}. N is compact. By Lemma A, A^n x -> 0 for x in N, hence on the finite-dimensional span of N, hence uniformly there. Take J1 with |A^{J1}x| <= 1/4 on N. The compact sets N_{J,d} = {x >= 0, |x| = 1, l(A^n x) >= -d for n <= J} decrease to N as J -> infinity, d -> 0, so there are J >= J1 and d > 0 with |A^{J1}x| <= 1/2 on N_{J,d}. Take eta <= 1/6 with M eta <= d/2.
Let B be the event that l(X_n) + lam < 0 for some n <= J. Off B, X_{n+1} - AX_n has first coordinate Poi(m) - m + lam with m = l(X_n) + lam, so off B and off an event G with P_x(G) -> 0 as |x| -> infinity, |X_n - A^n x| <= eta|x| for all n <= J. Then l(A^n x) >= -lam - M eta|x| >= -d|x| for |x| large, so x/|x| is in N_{J,d} and |X_{J1}| <= (1/2+eta)|x| <= (2/3)|x|.
On B, at the first such n the next state is (0,u,v). From (0,u,v), K is reached in at most two more steps with probability >= p0 > 0: if u >= u0, the next value is Y with mean at most u + lam (c < 0), aY + cu + lam < 0 with probability near 1, and the state is (0,Y,0). If u < u0, the next value is 0 with probability >= e^{-u0-lam}, the state is (0,0,u), and the value after is 0 with probability >= e^{-lam}.
The increments of W over at most J+3 steps have positive parts with second moment <= C2^2, since E[(1+|X_{n+1}|)^2 | X_n = x] <= C(1+|x|)^2. Choose eps > 0 with C2 sqrt(2 eps) <= 0.1.
Type I, P_x(B) < eps: use a block of J1 steps. For |x| >= R, E_x[W(X_{J1})] - W(x) <= -(1-2 eps)(log(3/2) - 0.01) + C2 sqrt(2 eps) <= -1/4 (eps <= 0.01).
Type II, P_x(B) >= eps: use a block of J+3 steps. K is hit in it with probability >= p1 = eps p0, and E_x[W; K not hit] <= sqrt(1-p1)(W(x)+C2) <= W(x) - 1/4 for |x| >= R.
So W, set to 0 once K is hit, has drift <= -1/4 per block for |x| >= R. For |x| < R use blocks of three steps: 0 in K is reached with probability >= p2 > 0, and E W after the block is <= C. Add a constant C3 with p2 C3 >= C + 1/4 to W as long as K is not hit. The sum then has drift <= -1/4 per block from every state, so the number T of blocks until K is hit has E_x T <= 4(W(x)+C3) <= C(1+W(x)). In each block the expected value of max W minus W at its start is <= C, so E_x[W at the hit] <= W(x) + C E_x T <= C(1+W(x)).
Here C2 bounds, for all x, the second-moment norm of the maximum over the block of (W - W(x))^+. In Type II, E[W^2]^{1/2} <= W(x) + C2 by Minkowski's inequality.

*Step 2, the chain watched at K.* Let Z' be the next point of K from (0,z,0) after two steps if the cycle is kept, otherwise the next hit of K after the exit. Take f(z) = log log(z + e^2). With y = Poi(z+lam), Taylor's formula to order 3 with E|y-z|^3 = O(z^{3/2}) gives

    E f(y) - f(z) = (lam - 1/2)/(z log z) - 1/(2 z (log z)^2) + O(z^{-3/2}),

negative for large z when lam <= 1/2. The bad exits change this by at most C e^{-kappa z}(1 + log z), by Step 1 and f <= W + C. So E f(Z') <= f(z) for z >= z2, and f -> infinity. By the recurrence criterion, the watched chain returns to {z < z2} infinitely often a.s. From this finite set 0 is reached in three steps with probability bounded below. So tau_0 < infinity a.s. from every state. Together with (a): null recurrent. []

## 5. Proofs of transience

**Lemma C (linear growth).** Let r > 1 be a real root of P of maximal modulus, and let every other root of modulus r have multiplicity at most that of r. Let mu be the multiplicity of r. If the chain can reach from 0, without returning to 0, states close in direction to (u_0,u_{-1},u_{-2}) with u_n = (n+3)^{mu-1} r^n, of arbitrarily large size N, then it is transient.

Proof. Put eps_k = X_k - (linear argument at k, without lam). While all arguments are positive, X_n = N u_n(1+o(1)) + sum_{k<=n} g_{n-k} eps_k with |g_m| <= C (m+1)^{mu-1} r^m. With probability tending to 1 as N -> infinity, |eps_k| <= (N u_k)^{0.6} for all k >= 1 for which the argument at k is positive and X_{k-1} etc. are below 2N u. On this event the noise sum is at most C (n+1)^{mu-1} r^n N^{0.6} sum_k r^{-k}(u_k)^{0.6}, which is small against N u_n. By induction all arguments are positive and X_n >= N u_n/2 for all n. []

**Theorem 2 (ii).** c < 0. P has a negative root -s.
- Suppose the largest real root is r2 > 1, so 0 < r1 <= r2. If s > r2: b = s(r1+r2) - r1r2 > r2^2 > 1 and ab + c < 0 by (1), which is (T2). If s <= r2: Lemma C with mu = 1 (r1 < r2) or mu = 2 (r1 = r2; then use s <= r2). Reachability: a = r1+r2-s > 0. For mu = 1 the direction is (r2^2,r2,1), and a r2 + b = r2^2 - c/r2 > 0, so from (0,0,0) one draws N, then any value near r2 N (its argument aN + lam is > 0), then any value near r2^2 N (argument > 0). For mu = 2 (roots r,r,-s; a = 2r-s, b = 2rs-r^2) the direction is (3, 2/r, 1/r^2), of ratio 2r, and 2ra + b = 3r^2 > 0.
- Suppose b > 1 and no root > 1. No positive root gives ab + c < 0 as in Section 3. With 0 < r1 <= r2 <= 1: s > (1+r1r2)/(r1+r2) >= 1 >= r2, so ab + c < 0 by (1). Apply (T2). []

**(T1).** Lemma C with mu = 1. Reachability of the direction (r^2,r,1): a r + b = r^2 - c/r > 0, since c = r * (product of the other two roots) < r^3. If a > 0, draw N, rN, r^2 N as before. If a < 0 < b: draw N, then 0, then a value M < cN/(2|a|) (argument bN + lam > 0; state (M,0,N)), then a value near rM (argument aM + cN > 0), then a value near r^2 M (argument M(ar+b) > 0). Explicit form for a < 0 < b, c > 0: P has exactly one positive root r, r > 1 iff a+b+c > 1. If ab + c > 0, then by (1), with S = r - a > 0 minus the sum and p the product of the other two roots, r^2 - rS + p > 0, so if they are real, both have modulus on the same side of r. So all moduli are < r iff p < r^2 iff c < r^3 iff P(c^{1/3}) < 0 iff b + a c^{1/3} > 0. For Disc < 0 the last three equivalences hold for every sign of a and b. []

**(T2).** Choose 0 < eps < b - 1 with |a| eps < |ab + c|. From (0,z,0), z large, the next value Y ~ Poi(bz+lam) satisfies |Y - bz| <= eps z off an event of probability e^{-kappa z}. Then aY + cz + lam <= (ab + c + |a| eps) z + lam < 0, so the state after two steps is (0,Y,0) with Y >= (b - eps) z and b - eps > 1. The failure probabilities are summable along the growth, and (0,z,0) is reached from 0 by drawing z and then 0. []

**(T3), (T4).** From (x,0,0), x large, the first k-1 new values follow g_1 x,...,g_{k-1} x up to o(x), all positive. The next two arguments are (g_k + o(1))x < 0 and (b g_{k-1} + c g_{k-2} + o(1))x < 0, so the next two values are exactly 0. (After the first zero the state is (0,g_{k-1}x,g_{k-2}x).) The state is then (0,0,g_{k-1}x(1+o(1))), and the next value is Poisson with mean c g_{k-1} x(1+o(1)). So the state returns to the axis multiplied by a factor > 1, with failure probability O(e^{-x^{0.1}}), summable along geometric growth. (x,0,0) is reached from 0 in one step. []

**(T5).** The signs of l(F^j x) are constant on a neighbourhood of the ray, where F^m is a linear map M with Mx = rho x. In an adapted norm there is a closed cone neighbourhood of the ray, K_eta, with M K_eta inside K_{eta'} , eta' < eta, and the size grows by a factor > 1. Negative arguments give exact zeros, and positive ones are followed up to relative error |x|^{-0.4} off an event of probability e^{-|x|^{0.1}}. So from large states of K_eta the chain stays there for ever with positive probability. Reachability from 0: it is enough to reach a neighbourhood of the ray of some F^j x, since the hypothesis holds for every point of the cycle. The cycle contains a zero. Take a zero of the cycle, with u the value before it and v the value after it, not both 0. If u = 0 the state is (v,0,0). If v = 0 the state is (0,0,u), and the next one is (cu,0,0) since c > 0. An axis state is reached from 0 in one step. If u, v > 0 the state is (v,0,u). For a < 0 < b, c > 0: draw u, then 0, then any v (argument bu + lam > 0). For a > 0, take the state (v',v,0) one step later: draw v, then any v' (argument av + lam > 0). []

## 6. Cases not covered

1. c < 0: only the surface where b <= 1 and the largest real root of P is 1.
2. c > 0, ab < 0: the parameters outside (E1) to (E4) and (T1) to (T5), except the points that the Remark in Section 1 shows to be transient (lam > 1/2 and either ac = 1 in the region of (T3), or b = 1 and a + c < 0). This contains a < 0 < b < 1, 0 < c < 1, ab + c > 0, a + b + c < 1 outside (E3), (E4) and (T5), and part of a > 0 > b. It also contains the points where P has a real root > 1 that is not of largest modulus and none of (T2) to (T5) applies.
3. c > 0, ab >= 0: a + b + c = 1 with a, b >= 0; c = 1 with a, b < 0 and lam <= 1/2 (not positive recurrent by the Remark); c >= 1 with one of a, b equal to 0 and the other negative.

## 7. Classical theorems used

1. Geometric drift: for an irreducible aperiodic chain, PV <= qV + C 1_S with V >= 1 finite, q < 1, S small implies geometric ergodicity (Proposition 3.3 of arXiv:2409.01660).
2. Recurrence criterion: if f >= 0 has finite sublevel sets, Pf <= f off a finite set S, and S can be reached from every state (here because S contains the accessible state 0), then S is hit a.s. from every state.
3. An invariant probability exists iff the accessible atom has finite mean return time.
4. Pringsheim: a power series with nonnegative coefficients and finite radius of convergence R is singular at z = R.
5. Poisson tails: P(|Poi(m)-m| >= t) <= 2 exp(-t^2/(2(m+t))). Optional stopping, Dynkin's formula, dominated convergence.
6. Proposition 2.4 (1) and Proposition A.1 of arXiv:2409.01660 for (T6), and Theorem 2.1 there for (E4).
