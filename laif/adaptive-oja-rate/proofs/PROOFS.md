# Oja's rule with an adaptive step (one component): the exact n^(-1/2) law, and 1/n by averaging

The rule is the one-sample, one-component form of AdaOja [2]; the question is in Section 6 of [1]. References as in the README.

## 0. Setting

Subscripts: x_t with a time index t is a sample; within one step the sample is x and x_i = <x,v_i> is its coordinate. Letters are local to their section where they are defined again.

x_1, x_2, ... i.i.d. in R^d, d >= 2, |x| <= 1, A = E xx^T with eigenvalues l1 > l2 >= ... >= l_d and orthonormal eigenvectors v_1, ..., v_d; gap = l1 - l2.

    g_t = x_t <x_t, w_{t-1}>,  b_t^2 = b_{t-1}^2 + |g_t|^2,  w_t = (w_{t-1} + g_t/b_t)/|w_{t-1} + g_t/b_t|,   b_0 > 0, |w_0| = 1.

If instead |x| <= R, replace x by x/R and b_0 by b_0/R^2: the iterates w_t do not change. So R = 1 loses nothing.

Notation: a = <x,v_1>, x_i = <x,v_i>, r = |x| (so r, |a| <= 1), x_perp = x - a v_1. For a unit vector w: p = <w,v_1>, u = p^2, e = 1-u (the error), w_perp = w - p v_1, z = <x,w>, G(w) = l1 - w^T A w = sum_{i>=2} (l1 - l_i) w_i^2. Hence **gap·e <= G <= e**.

    M = E[r^2 xx^T],  s^2 = v_1^T M v_1 = E[|x|^2 a^2],
    N = E[a^2 x_perp x_perp^T] on v_1^perp,  V_i = E[a^2 x_i^2] (i >= 2),  V = tr N = sum V_i,
    nu = lambda_min(N),  m = lambda_min(M),
    L = (1/(2s)) sum_{i>=2} V_i/(l1 - l_i).

s^2 >= l1^2, because l1 = E a^2 <= (E r^2a^2)^(1/2) (as |a| <= r). F_t is the history up to time t, eta_t = 1/b_t, and in a step from t-1 to t we write h = 1/b_{t-1} (known before x_t). A prime denotes the value after the step, and eta = 1/b_t.

**Nondegeneracy (ND): nu > 0.** That is, E[<x,v_1>^2 <x,w>^2] > 0 for every unit w orthogonal to v_1. Then for unit w orthogonal to v_1, w^T A w >= E[a^2<x,w>^2] >= nu, and l1 >= l2 >= nu, so A >= nu I. Also w^T M w >= (w^T A w)^2 (Cauchy-Schwarz with |z| <= r), so **m >= nu^2 > 0**. Note nu <= V/(d-1) <= 1/(4(d-1)). ND forces l_d > 0, so a rank-deficient covariance and one-hot data do not satisfy it; a distribution with a density does. It cannot simply be dropped: if v_3 is seen only through samples parallel to v_3, then the start w_0 = v_3 never moves, even with V > 0.

## 1. Theorems

**Theorem A (warm start; no ND needed).** Let e_0 <= 1/4 and b_0 >= 56/gap. There is an event S with

    P(S^c) <= e^{-c v}(1 + (16/l1^2)(v/c + 1/c^2)) + (64/l1^4) e^{-l1^2 b_0^2/4},   c = gap/80, v = b_0/sqrt 2,

on which e_t <= 1/2 for all t, and for all n >= 1

    E[e_n 1_S] <= (1/4) exp(-2 gap (sqrt(b_0^2+n) - b_0)) + 49/(gap l1^2 sqrt(b_0^2+n)).

So P(S^c) <= delta as soon as b_0 >= (C/gap) log(C/(gap l1 delta)), C numerical. This choice of b_0 uses the gap, and at b_0 = 56/gap the bound on P(S^c) exceeds 1.

**Theorem B (every start, every b_0 > 0, exact constant).** Assume ND. For every unit w_0 (also w_0 orthogonal to v_1) and every b_0 > 0:

1. (finite n) with c = nu gap/2048, for all n with m n/4 >= (2048/(nu gap))^2,

        E[e_n] <= 819200 sqrt(b_0^2+n)/(nu gap m n) + sqrt(b_0^2+n) exp(-c(n-1)/(2 sqrt(b_0^2+n))) + (1+2/m^2) e^{-m^2 n/4};

2. (exact limit) lim sqrt(n) E[e_n] = L, with 0 < V/(2s(l1-l_d)) <= L <= V/(2 s gap);
3. (constant probability) liminf_n P(e_n >= L/(2 sqrt n)) >= c' > 0, with c' depending only on the distribution. For each k: E[e_n^k] <= C_k n^{-k/2}, where C_k may depend on b_0. Almost surely e_n = O(n^{-1/2+eps}) for every eps > 0.

So the rule converges from every state, at order exactly n^(-1/2), and not at the rate 1/n of a tuned decreasing step. For l2 = ... = l_d the limit is V/(2 gap s).

**Theorem C (no noise).** Let V = 0, that is, almost every x is either parallel or orthogonal to v_1 (this contains rank-one covariance). For every b_0 > 0 and every w_0 with <w_0,v_1> != 0, almost surely

    limsup n^(-1/2) log e_n <= -4 gap/s.

If d = 2 and 0 < e_0 < 1, the limit exists and equals -4 gap/s.

**Theorem D (average of the second half).** Assume ND. Let W_n = sum_{n/2 < t <= n} w_{t-1}, and let w^_n = W_n/|W_n| (any unit vector if W_n = 0), with the unchanged iterates. For every w_0 and b_0 > 0 there is C (depending on the distribution, including gap, nu and d, and on b_0) with

    E[1 - <w^_n, v_1>^2] <= C/n   for all n >= 1.

The algorithm uses none of gap, l1, nu.

## 2. One-step expansion

**Lemma 1.** Let h <= 1. For i = 1..d (x_1 = a, w_1 = p) let xi_i = 2 w_i z (x_i - w_i z), q_i = x_i^2 z^2 - w_i^2 r^2 z^2. Then

    w_i'^2 - w_i^2 = h xi_i + h^2 (q_i - 2 z^2 xi_i) + R_i,   |R_i| <= 35 h^3.

Also |q_i| <= 1, |xi_i| <= 2 and E[xi_i|F] = 2 w_i^2 (l_i - w^T A w). For i = 1: |xi_1| <= 2 sqrt(ue) <= 1, so |q_1 - 2z^2 xi_1| <= 3.

*Proof.* Put D = |w+eta g|^2 = 1 + D0, D0 = 2 eta z^2 + eta^2 r^2 z^2 in [0, 3 eta]. Then w_i'^2 - w_i^2 = ((w_i + eta z x_i)^2 - w_i^2 D)/D = (eta xi_i + eta^2 q_i)/D. As 1 - D0 <= 1/D <= 1 - D0 + D0^2, 1/D = 1 - 2 eta z^2 + rho, |rho| <= 9 eta^2. Multiplying out gives eta xi_i + eta^2(q_i - 2z^2 xi_i) + R with |R| <= 2eta^3 + 18 eta^3 + 9 eta^4 <= 29 eta^3. Finally 0 <= h - eta = h(1 - (1+h^2|g|^2)^{-1/2}) <= h^3/2. Replacing eta by h costs at most h^3/2·2 in the first term and (h^2-eta^2)·5 <= 5h^4 in the second: total at most 35 h^3. q_i is a difference of two numbers in [0,1], and |xi_i| <= 2 because xi_i = 2(w_i z x_i - w_i^2 z^2) with |x_i|,|z| <= 1, and y = w_i z, |y(x_i - y)| <= 1 since |x_i - w_i z| = |<x, v_i - w_i w>| <= 1. For i = 1, |v_1 - p w| = sqrt e gives |xi_1| <= 2 sqrt u sqrt e. The mean uses E[z x_i|F] = l_i w_i. QED

This is where the dependence of the step on x_t is handled: it costs only h^3.

**Lemma 2.** E[e'|F] <= e - 2 u G h + 3h^2 + 35 h^3, and |e'-e| <= 2h sqrt(ue) + 3h^2 + 35h^3. (Lemma 1 with i = 1.)

## 3. Proof of Theorem A

For e <= 1/2 and h <= 1/56, Lemma 2 gives (2uG >= gap e)

    (3.1)  E[e'|F] <= (1 - gap h) e + 6h^2,    |X| <= 2h sqrt(ue) + 6h^2,  X = e'-e.

Let T be the first t with e_t > 1/2.

*Growth of b.* For t <= T, E[|g_t|^2|F_{t-1}] = w^TMw >= (w^TAw)^2 >= (l1 u)^2 >= l1^2/4, and |g_t|^2 in [0,1]. Let G_j: b_j^2 >= b_0^2/2 + l1^2 j/8. If G_j fails with j <= T, then the martingale part of sum_{s<=j}|g_s|^2 is below -(alpha j + beta), alpha = l1^2/8, beta = b_0^2/2. By Azuma-Hoeffding (stopped at T; conditional ranges of length 1) the probability is at most exp(-2(alpha j+beta)^2/j) <= exp(-4 alpha beta - alpha^2 j), as (alpha j+beta)^2 is at least both 4 alpha j beta and alpha^2j^2. The sum over j >= 1 is at most alpha^{-2} e^{-4 alpha beta} = (64/l1^4) e^{-l1^2 b_0^2/4}.

*Leaving e <= 1/2.* If T is finite, let j < T be the last time with e_j <= 1/4. By (3.1) e_{j+1} <= 1/4 + 0.87/56 + 6/56^2 < 0.27. Fix j and let lambda = kappa b_j, kappa = gap/16. While 1/4 < e <= 1/2 after time j, h <= 1/b_j, so lambda h <= kappa and lambda|X| <= kappa(1+6h) <= 1. With e^y <= 1+y+y^2 for |y| <= 1 and X^2 <= 8h^2 e + 72 h^4,

    E[e^{lambda X}|F] <= exp(lambda h(-gap e + 6h + 8 kappa e + 72 kappa h^2)) <= exp(lambda h(-gap e/2 + 7h)) <= 1,

since e >= 1/4 and h <= gap/56. So e^{lambda e_t}, started at time j+1 and stopped on leaving (1/4,1/2], is a supermartingale, and the probability given F_j to pass 1/2 before returning to [0,1/4] is at most e^{-lambda(0.5-0.27)} <= e^{-gap b_j/80}. On G_j, b_j >= sqrt(b_0^2/2 + l1^2 j/8). Summing over j >= 0,

    sum_j e^{-c sqrt(v^2 + l1^2 j/8)} <= e^{-cv} + (16/l1^2) int_v^infty y e^{-cy} dy = e^{-cv}(1+(16/l1^2)(v/c+1/c^2)).

Let S = {T = infinity} and all G_j. This proves the bound on P(S^c).

*Error.* Let S_t = {T > t, G_j for j <= t}, E_t = E[e_t 1_{S_t}] and theta_t = b_0^2 + t. On S_{t-1}: b_{t-1}^2 <= theta_{t-1} and b_{t-1}^2 >= (l1^2/8) theta_{t-1}. By (3.1) E_t <= (1 - gap theta_{t-1}^{-1/2})E_{t-1} + 48/(l1^2 theta_{t-1}). The sequence Q theta_t^{-1/2} with Q = 49/(gap l1^2) is a supersolution of this recursion: theta^{-1/2} - (theta+1)^{-1/2} <= theta^{-3/2}/2 and sqrt(theta) >= 56/gap give Q gap/theta - Q theta^{-3/2}/2 >= (1-1/112) Q gap/theta >= 48/(l1^2 theta). Hence E_n <= (1/4) prod(1-gap theta_t^{-1/2}) + Q theta_n^{-1/2}, and sum_{t<n} theta_t^{-1/2} >= 2(sqrt(b_0^2+n)-b_0). As S is contained in S_n, done. QED

## 4. The global potential, and Theorem B part 1

On v_1^perp the mean dynamics has no component along v_1; the escape comes from the noise N. One function handles escape and convergence together:

    f = 1/y,  y = K h + u,    **Z = 1/(K h + u) - 1 + K h**,   K >= 64/gap.

As 1/y >= 2-y, **Z >= e**; also Z <= f if K h <= 1. The next value is Z' = 1/(K eta+u') - 1 + K eta.

**Proposition 3.** Assume ND, K = 64/gap, c = nu gap/2048. If b_{t-1} >= 2048/(nu gap), then for every w_{t-1}

    E[Z'|F] <= (1 - c h) Z + 100 h^2.

*Proof.* The hypothesis on h implies (2+32/nu)h <= gap/4, (35+K/2)h <= nu/16, 144 h/K <= nu/32, K h <= 1/16, h <= 1/34 (use nu, gap <= 1). Let Delta = y'-y = u'-u - K(h-eta) and rho = Delta/y. By Lemma 1 and h - eta <= h^3/2:

    |Delta| <= 2h sqrt(ue) + 6h^2,   Delta^2 <= 8h^2ue + 72h^4,
    E Delta >= 2huG + h^2 E[q_1 - 2z^2 xi_1] - (35+K/2)h^3.

As y >= Kh and y >= 2 sqrt(Khu), |rho| <= sqrt(h/K) + 6h/K <= 1/2, so 1/y' = f/(1+rho) <= f(1 - rho + 2rho^2). As eta <= h,

    (4.1)  E[Z'|F] <= Z - f E[rho - 2rho^2].

*Case e >= 1/2.* With z = pa + <x,w_perp> and (s+t)^2 >= t^2/2 - s^2: E[a^2z^2] >= w_perp^T N w_perp/2 - u >= nu e/2 - u. So E q_1 >= nu e/2 - 2u >= nu/4 - 2u. Next E|2z^2xi_1| <= 4 sqrt u <= nu/8 + 32u/nu. Together

    E Delta >= h u gap + h^2 nu/8 - h^2u(2+32/nu) - (35+K/2)h^3 >= (3/4) h u gap + h^2 nu/16,
    2 E Delta^2/y <= (16h^2u + 144h^4)/(Kh) <= h u gap/4 + h^2 nu/32.

Hence

    (4.2)  f E[rho - 2rho^2] >= (f/y)(h u gap/2 + h^2 nu/32) >= f h min(gap/2, nu/(32K)) = c h f >= c h Z.

*Case e < 1/2.* Then 1/2 <= u <= y <= 1 + 1/16, u/y >= 7/8, u/y^2 >= 3/4, 1/y^2 <= 4. So
f E rho >= (2hu gap e - 4h^2)/y^2 >= (3/2) h gap e - 16h^2, and 2f E rho^2 <= 16(8h^2ue+72h^4) <= 33h^2 (ue <= 1/4, h <= 1/34). As 1/y - 1 = (e-Kh)/y, Z <= 2e + Kh, so e >= (Z-Kh)/2. By (4.1), E Z' <= (1-(3/4)gap h)Z + (3/4)gap K h^2 + 49h^2 <= (1-ch)Z + 97h^2. QED

**Lemma 4 (growth of b).** Under ND, for all t, P(b_t^2 < m t/2) <= e^{-m^2t/2}. Always b_t^2 <= b_0^2 + t.
*Proof.* E[|g_t|^2|F_{t-1}] = w^TMw >= m, |g_t|^2 in [0,1], Azuma-Hoeffding with deviation mt/2. QED

**Proof of B.1.** Let t0 = ceil(n/2), and let tau be the first t >= t0 with b_t^2 < mt/2. P(tau <= n) <= sum_{t>=n/2} e^{-m^2t/2} <= (1+2/m^2) e^{-m^2n/4}. While tau > t: b_t^2 >= mn/4 >= (2048/(nu gap))^2, so Proposition 3 applies, with h^2 <= 4/(mn) and h >= (b_0^2+n)^{-1/2} =: alpha. So Y_t = E[Z_t 1_{tau>t}] satisfies Y_t <= (1-c alpha)Y_{t-1} + 400/(mn), and Y_{t0} <= E[b_{t0}/K] <= sqrt(b_0^2+n) whatever w_{t0} is. Hence Y_n <= sqrt(b_0^2+n) e^{-c alpha (n-1)/2} + 400/(mn c alpha). With e_n <= Z_n on {tau > n} and e_n <= 1 otherwise, this is the claim (400·2048 = 819200). QED

Early steps of any size are covered: the state at time n/2 is arbitrary in this proof.

## 5. All moments

**Proposition 5.** Under ND, for each integer k >= 1, w_0, b_0: E[e_n^k] <= C n^{-k/2} for all n >= 1; C depends on k, b_0 and the distribution. Moreover limsup n^{k/2} E[e_n^k] <= C'_k, where C'_k depends only on k and the distribution.

*Proof.* C denotes constants depending on k, K, nu, gap, b_0. Take Z with K = C_k/gap, C_k >= 64 large (chosen below), and h small depending on k, K, nu, gap. The proof of (4.2) holds for any K >= 64/gap and small h. We claim

    (5.1)  E[Z'^k|F] <= (1 - c_k h)Z^k + C h^{k+1},  c_k > 0.

*Case e >= 1/2.* Here y <= 3/4, so f >= 4/3 and Z >= f-1 >= f/4, Z <= f. Z'-Z = f(1/(1+rho)-1) - K(h-eta), so (Z'-Z)^2 <= 8f^2rho^2 + K^2h^6/2, and |Z'-Z| <= Z for small h (|rho| <= 2 sqrt(h/K)). Taylor's formula gives

    E Z'^k <= Z^k + kZ^{k-1}E[Z'-Z] + k^2 2^k Z^{k-2}E(Z'-Z)^2.

By (4.2) the second term is at most -kZ^{k-1}(f/y)(hu gap/2 + h^2nu/32). The third is at most C'_k Z^{k-1}[ f(8h^2u+72h^4)/y^2 + K^2h^6 ] (C'_k depends on k only), and by y >= Kh it is at most C'_k Z^{k-1}(f/y)[8hu/K + 72h^3/K + K^2h^6] (as f/y >= 1). For C_k large, 8C'_k/K <= k gap/4, and for h small the other two terms are at most k h^2nu/64. So E Z'^k <= Z^k - kZ^{k-1}(f/y)(hu gap/4 + h^2nu/64) <= Z^k(1 - k min(gap/4, nu/(64K)) h).

*Case e < 1/2.* |Z'-Z| <= C(h sqrt e + h^2) <= C(h sqrt Z + h^2), and E[Z'-Z] <= -(3/4)gap h Z + Ch^2 as in Proposition 3. For k = 1 this is (5.1). For k >= 2,
E Z'^k <= Z^k + kZ^{k-1}E[Z'-Z] + C(Z^{k-2}E(Z'-Z)^2 + E|Z'-Z|^k). The error terms are bounded by C times h^2Z^{k-1}, h^4Z^{k-2}, h^kZ^{k/2}, h^{2k}. By Young's inequality each is at most eps h Z^k + C_eps h^{k+1}: h·(hZ^{k-1}) leaves h^k; h·(h^3Z^{k-2}) leaves h^{3k/2} <= h^k; h·(h^{k-1}Z^{k/2}) leaves h^{2(k-1)} <= h^k; and 2k >= k+1. This proves (5.1).

Now proceed as for B.1 with tau: on tau > t, h <= C n^{-1/2} and h >= (b_0^2+n)^{-1/2}. So E[Z_n^k 1_{tau>n}] <= (b_0^2+n)^{k/2} e^{-c sqrt n} + C n^{-(k+1)/2} sqrt n, and P(tau <= n) is exponentially small. Small n are absorbed in C. The constants in (5.1) do not involve b_0, h >= (2n)^{-1/2} once n >= b_0^2, and the first term vanishes faster than any power, so the limsup has a bound without b_0. QED

In particular P(e_t > 1/8) <= C_k t^{-k/2} for each k, and P(e_t > t^{-1/2+eps}) <= C_k t^{-k eps}, which is summable for k > 1/eps; Borel-Cantelli gives the almost sure statement of Theorem B.

## 6. Proof of Theorem B, parts 2 and 3

**Step size.** w^TMw is a quadratic form, and w is within sqrt(2e) of v_1 or -v_1, so |w^TMw - s^2| <= C sqrt e. With E sqrt(e_t) <= C t^{-1/4} and a martingale with bounded increments, E|b_t^2 - s^2 t| <= b_0^2 + C sum_{j<=t} j^{-1/4} + C sqrt t <= C t^{3/4}. Put h*_t = 1/(s sqrt t) and B_t = {b_t^2 >= mt/2}, P(B_t^c) <= e^{-m^2t/2}. On B_t,

    |1/b_t - h*_t| = |b_t^2 - s^2t|/(b_t s sqrt t (b_t + s sqrt t)) <= C t^{-1/2} D_t,  D_t = min(C, |b_t^2/t - s^2|),  E D_t^2 <= C E D_t <= C t^{-1/4}.

**Recursion.** Fix i >= 2, delta_i = l1 - l_i, A_t = E[w_{t,i}^2]. By Lemma 1, with l_i - w^TAw = -delta_i + G,

    E[w_i'^2|F] = w_i^2 - 2 delta_i h w_i^2 + 2hG w_i^2 + h^2 Q_i(w) + O(h^3),  Q_i(w) = E[q_i - 2z^2xi_i | w].

Q_i is an even polynomial in w with Q_i(v_1) = E[x_i^2a^2] = V_i, so |Q_i(w) - V_i| <= C sqrt e. Take expectations; h = 1/b_{t-1}. The event B_{t-1}^c contributes an exponentially small term, because |w_i'^2 - w_i^2| <= 1. On B_{t-1}:
- E|h - h*|w_i^2 <= C t^{-1/2}(E D^2)^{1/2}(E e^2)^{1/2} <= C t^{-1/2 - 1/8 - 1/2} = o(1/t);
- E hG w_i^2 <= C t^{-1/2}E e^2 <= C t^{-3/2};
- E|h^2 - h*^2| <= C t^{-1}E D <= C t^{-5/4};  E h^2 sqrt e <= C t^{-5/4};  E h^3 <= C t^{-3/2}.

Replacing h*_{t-1} by h*_t costs O(t^{-3/2}). So

    A_t = (1 - (2 delta_i/s) t^{-1/2})A_{t-1} + (V_i/s^2 + o(1))/t.

**Lemma 6.** If A_t = (1 - c t^{-1/2})A_{t-1} + (v+o(1))/t with c > 0, then sqrt t A_t -> v/c.
*Proof.* B_t = sqrt t A_t satisfies B_t = (1 - c t^{-1/2} + O(1/t))B_{t-1} + (v+o(1))t^{-1/2}. So B_t - v/c = (1 - c t^{-1/2}(1+o(1)))(B_{t-1} - v/c) + o(t^{-1/2}). As sum t^{-1/2} diverges, B_t - v/c -> 0. QED

Hence sqrt n E[w_{n,i}^2] -> V_i/(2 s delta_i). The sum over i >= 2 is L. The bounds on L follow from gap <= delta_i <= l1 - l_d, and V >= (d-1)nu > 0.

**Part 3.** The moment bound is Proposition 5. With limsup n E[e_n^2] <= C'_2 and Cauchy-Schwarz, E e_n - L/(2 sqrt n) <= E[e_n; e_n >= L/(2 sqrt n)] <= (E e_n^2)^{1/2}P(e_n >= L/(2 sqrt n))^{1/2}, so the liminf of the probability is at least L^2/(4C'_2). QED

## 7. Proof of Theorem C

V = 0 means a^2|x_perp|^2 = 0 a.s. Let W_t be the iterate without normalization, P_t = <W_t,v_1>, and T_t = e_t/u_t. A step with x = a v_1 multiplies P by 1 + eta a^2 and keeps W_perp; a step with x orthogonal to v_1 keeps P. So |P_t| never decreases, P_t != 0, and T_t is finite.

*b_t -> infinity a.s.* Suppose b_t stays below an integer B with positive probability; argue on this event. sum|g_t|^2 < infinity, so by the conditional Borel-Cantelli lemma for bounded variables sum w_t^TMw_t < infinity, so w_t^TMw_t -> 0. As ker M = ker A (both are {w: <x,w> = 0 a.s.}) and the sphere is compact, w_t^TAw_t -> 0, and by the martingale law of large numbers (1/n) sum z_t^2 -> 0. Now log|W_n| <= sum (eta_t + eta_t^2/2) z_t^2 <= (1/b_0 + 1/(2b_0^2)) sum z_t^2 = o(n), but log|P_n/P_0| >= sum_{t<=n} log(1 + a_t^2 1{x_t parallel v_1}/B), which grows linearly by the law of large numbers. This contradicts |P_n| <= |W_n|.

*Drift.* Let h <= 1. If x is parallel to v_1, T' = T(1+eta a^2)^{-2} <= T(1 - 2eta a^2 + 3eta^2a^4) <= T(1 - 2h a^2 + 4h^2). If x is orthogonal to v_1, T' = T + (2eta z^2 + eta^2r^2z^2)/u <= T + 2h z^2/u + h^2T, as z^2 <= e. The parts of A on v_1 and on v_1^perp come from the two kinds of samples, so E[z^2 1{x orthogonal v_1}|F]/u = w_perp^TAw_perp/u <= l2T. Hence E[T'|F] <= T pi, pi = 1 - 2 gap h + 5h^2 > 0 (the discriminant 4gap^2 - 20 is negative). From the first time with b_t >= 1 on, T_t/prod pi is a nonnegative supermartingale, so it is a.s. bounded, and

    (7.1)  log T_n <= O(1) - 2 gap sum_{t<n} h_t + 5 sum_{t<n} h_t^2,   h_t = 1/b_t.

As h_t -> 0 and sum h_t >= sum (b_0^2+t)^{-1/2} = infinity, T_n -> 0. So w_n^TMw_n -> s^2 and by the martingale law of large numbers b_n^2/n -> s^2. Then sum_{t<n} h_t ~ 2 sqrt n/s and sum h_t^2 = O(log n), and (7.1) gives limsup n^{-1/2} log T_n <= -4gap/s. e_n <= T_n.

*Equality for d = 2.* Now W_2 is multiplied by exactly 1 + eta x_2^2 for x parallel to v_2. So log T_n - log T_0 = sum[-2log(1+eta_t a_t^2) + 2log(1+eta_t x_{t,2}^2)] = -2 sum h_{t-1}(a_t^2 - x_{t,2}^2) + O(1 + sum h^2). The conditional mean of a_t^2 - x_{t,2}^2 is l1 - l2, and the martingale part has quadratic variation O(sum h^2) = O(log n), so it is O(log n) a.s. QED

## 8. Proof of Theorem D

It is enough to take n large. Let J = {n/2 < t <= n}, |J| between (n-1)/2 and (n+1)/2, and let Omega be the event that e_t <= 1/8 and b_t^2 >= mt/2 for all n/2 - 1 < t <= n. By Proposition 5 with k = 4 and Lemma 4, P(Omega^c) <= sum C t^{-2} + n e^{-cn} <= C/n; there the error is at most 1.

On Omega, |w_t - w_{t-1}| <= 2/b_{t-1} is small and |<w_t,v_1>| >= sqrt(7/8), so <w_t,v_1> has one sign for all these t. Hence |<W_n,v_1>| >= |J| sqrt(7/8), and 1 - <w^_n,v_1>^2 <= (8/7)|S|^2/|J|^2 with S = sum_J w_{t-1,perp}. So it is enough to show E[|S|^2 1_Omega] <= C n.

As 1/sqrt D = 1 - eta z^2 + O(eta^2), w'_perp - w_perp = eta(z x_perp - z^2w_perp) + O(eta^2). Divide by eta_t = 1/b_t:

    b_t(w_{t,perp} - w_{t-1,perp}) = z_t x_{t,perp} - z_t^2 w_{t-1,perp} + O(1/b_t).

The conditional mean of the first two terms on the right is A_perp w_perp - (w^TAw)w_perp = -H w_perp + G w_perp, H = l1 - A_perp >= gap on v_1^perp. With bounded martingale differences zeta_t,

    H w_{t-1,perp} = zeta_t + G w_{t-1,perp} - b_t(w_{t,perp} - w_{t-1,perp}) + O(1/b_t).

Sum over J and bound the norm in L^2 on Omega:
- ||sum zeta_t|| <= C sqrt n (orthogonality, before restricting to Omega);
- ||sum G w_perp|| <= sum (E e^3)^{1/2} <= C n·n^{-3/4} = C n^{1/4};
- sum 1/b_t <= C sqrt n on Omega;
- summation by parts, with t1 the first index of J: sum_J b_t(w_{t,perp} - w_{t-1,perp}) = b_n w_{n,perp} - b_{t1} w_{t1-1,perp} - sum_{t1<t<=n} (b_t - b_{t-1})w_{t-1,perp}. As b_t <= sqrt(b_0^2+n), the boundary terms are O(n^{1/2}n^{-1/4}). As 0 <= b_t - b_{t-1} <= 1/(2b_{t-1}) = O(n^{-1/2}) on Omega, the sum is O(n·n^{-1/2}·n^{-1/4}).

So ||S 1_Omega|| <= C sqrt n/gap. QED

## 9. Standard parts

Azuma-Hoeffding, conditional Borel-Cantelli, the one-step expansion of the normalized rule, Lemma 6, Paley-Zygmund, and two principles of stochastic approximation: a slowly varying step eta gives an error of order eta, and averaging the iterates of slowly decreasing steps gives an error of order 1/n (for streaming PCA with prescribed steps t^{-alpha}, 1/2 < alpha < 1, see [4]; see also [5]). Specific to this rule are the potential 1/(K/b_t + u) - 1 + K/b_t, which gives convergence in expectation from every state and every b_0, and the treatment of the self-generated step.

## 10. Limits

- Theorem B needs ND. For nu = 0 < V only the warm start of Theorem A is covered, without a lower bound.
- The constants of B.1 are far from sharp and hide a dependence on d; only the limit L is sharp. The bound of Theorem A is below 1 only if sqrt(b_0^2+n) > 49/(gap l1^2).
- Theorem D has no explicit constant, and the averaged window depends on n.
- Only one component and one sample per step are treated.
