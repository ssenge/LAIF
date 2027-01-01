# Proofs

Reference numbers are those of the [README](../README.md). G = (V,E) is a finite connected graph, V = I + B with I and B nonempty, n = |V|, 1 < p < inf. Values on B are fixed, and in each step a uniform vertex of I is set to the l^p mean of its neighbours.
tau_p(eps) is the first time at which the profile is within eps of its p-harmonic extension in the sup norm. T_p(eps) is the supremum of E tau_p(eps) over all f_0 in [0,1]^V (boundary values included, as in [1, Question 6.1]).
T_p^const(eps) is the same supremum over f_0 that are constant on B. w = 1+Sw on I, w = 0 on B, W_p = max w (W_2 = t_B, the maximal mean hitting time of B). H_m is the harmonic number. C, c > 0 depend only on p, and 0 < eps <= 1/2.

## 1. Notation and quoted facts

phi(s) = |s|^{p-1} sgn s. x = m_p(y) iff sum phi(y_v-x) = 0. Sf(u) = m_p(f on N(u)). m_p is monotone, and commutes with adding constants, positive scaling and sign change.

*Quoted.* [3]: w exists and is unique, and v <= 1+Sv on I, v <= 0 on B imply v <= w. [2, Lemma 4]: if m_p(z) = 0 there are weights alpha_v > 0 of sum 1, depending on z and not on h,
with m_p(z+h) <= log(K sum alpha_v e^{h_v}), K = K_p > e. Scaling by s > 0 (weights of z/s):

    m_p(z+h) <= s log( K sum_v alpha_v e^{h_v/s} ).                                        (1)

[2, proof of Theorem 1], with updates in I only (the process W_t there is set to 1 on B; each vertex of I is chosen with probability 1/|I|):
if f_0 - Sf_0 <= psi on I for some psi > 0 (a one-sided condition) then

    E f_t(u) >= f_0(u) - eK psi t/|I|.                                                     (2)

The distance |f_t-h|_inf to the p-harmonic extension h never increases, as S is nonexpansive and h = Sh on I. So |f_t-h|_inf > eps at one time t implies tau_p(eps) > t.

## 2. Theorem 1: constant boundary values

**Lemma 1.** Let q' = max(p-1,1), A = (p-1)6^{p-2} for p >= 2 and A = 6/(p-1) for p < 2. For real z and g >= 0:
phi(z+g)-phi(z) <= A (1+g)^{q'} [phi(z)-phi(z-1)].
*Proof.* p >= 2: [2] shows phi(z)-phi(z-1) >= 6^{2-p}(|z|+1)^{p-2}, and the left side is <= (p-1)g(|z|+g)^{p-2} <= (p-1)(1+g)^{p-1}(|z|+1)^{p-2}.
p < 2: [2] shows the left side is <= (6/(p-1)) g [..] for g >= 1, and for g < 1 it is at most its value at g = 1. QED

Put L = max(q', log(A+1)) >= 1, k = 8 L W (W = W_p >= 1), and **g = W + w on V**. So g = W on B, W <= g <= 2W, and Sg = g-1 on I.

**Lemma 2.** Let u in I. There are weights alpha_v > 0 on N(u) of sum 1, depending only on g, such that for all r_v >= 0
m_p( (g_v r_v)_v ) <= g(u) ( e^{-L} sum_v alpha_v r_v^k )^{1/k}.
*Proof.* Let m = Sg(u) = g(u)-1, z_v = g_v-m, so sum phi(z_v) = 0. Let beta_v = phi(z_v)-phi(z_v-1/2), alpha = beta/sum beta, N = sum alpha r^k. If N = 0 all r_v = 0. Otherwise scale so that
N = eta := 1/(A+1). Claim: m_p(gr) <= m+1/2. Put gamma_v = g_v r_v - g_v - 1/2, so g_v r_v-(m+1/2) = z_v+gamma_v.
- r_v <= 1: gamma_v <= -1/2 and the increment phi(z_v+gamma_v)-phi(z_v) is <= -beta_v. By Markov these v have alpha-mass >= 1-eta.
- r_v > 1, gamma_v <= 0: increment <= 0.
- gamma_v > 0: Lemma 1, scaled by 2, gives increment <= A beta_v (1+2gamma_v)^{q'}. Here 1+2gamma_v = 2g_v(r_v-1) <= 4W(r_v-1) <= r_v^{4W}, and 4Wq' <= k. So increment <= A beta_v r_v^k.

The sum of all increments is <= (sum beta)(A eta - (1-eta)) = 0, so sum phi(g_v r_v-m-1/2) <= 0, which is the claim. Undoing the scaling,
m_p(gr) <= (m+1/2)((A+1)N)^{1/k}. Finally m+1/2 = g(u)(1-1/(2g(u))) <= g(u)e^{-1/(4W)} = g(u) e^{-2L/k}, and e^{-2L}(A+1) <= e^{-L}. QED

**Theorem 1 (upper bound).** If f_0 in [0,1]^V is constant on B, then for 0 < eps < 1

    E tau_p(eps) <= 1 + (1-1/e)^{-1} |I| ( log(2|I|) + 8 L_p W_p log(2/eps) + 1 ).

*Proof.* Subtract the boundary value, so f = 0 on B and |f_0| <= 1. Let M_0 = W^{-k} on I, M = 0 on B, and at an update of u let M_t(u) = e^{-L} sum alpha^u_v M_{t-1}(v).
Then f_t <= g M_t^{1/k}: true at t = 0 as g >= W; kept by monotonicity and Lemma 2. The same M works for -f. The recursion is linear with fixed coefficients and u_t is independent of the past,
so E M_t(u) <= (1-(1-1/e)/|I|)^t W^{-k} on I. If |f_t(u)| > eps, then M_t(u) > (eps/(2W))^k. Hence P(tau > t) <= 2|I|(2/eps)^k e^{-(1-1/e)t/|I|}.
Sum min(1, .) over t >= 0. QED

*Remarks.* (i) One potential over the whole run replaces the rounds in which every vertex is updated, so log|I| is added and not multiplied. (ii) p = 2: the difference to the limit is again a solution, with zero boundary values.
So for **every** boundary data E tau_2(eps) <= 1+1.6|I|(8 t_B log(2/eps)+log(2|I|)+1). Compare [1, (16)]: 4|I| t_B log(n/eps). Up to the constant this separates log n from t_B, and at fixed eps it meets the lower bound [1, (17)] up to a constant.
(iii) Synchronous updates: M_t <= e^{-Lt}W^{-k} on I, so tau <= 8W log(2/eps)+1, deterministically.

**Theorem 1 (lower bound).** T_p^const(1/2) >= max( |I| H_|I|, |I| W_p/(8eK_p) ).
*Proof.* Start from 1 on I and 0 on B: a vertex of I not yet updated has value 1, which gives the coupon collector bound. Next start from f_0 = w/W in [0,1]. Then f_0-Sf_0 = 1/W on I.
Let w(a) = W, t = floor(|I|W/(4eK)). By (2), E f_t(a) >= 3/4, and f_t <= 1, so P(f_t(a) > 1/2) >= 1/2 and E tau(1/2) >= (t+1)/2. QED

Not claimed: that W_p log(1/eps) is the truth as eps -> 0. For p = 2 the rate there is the top eigenvalue of the killed walk, which can be better than 1/t_B.

## 3. W_p and quantities of the graph

**Theorem 2.** For p >= 2, W_p <= 2^{p-1}(p-1)|E| max_v dist(v,B) <= 2^{p-1}(p-1)|E| Diam(G). Hence E tau_p(eps) <= C|I||E|Diam(G) log(2/eps) for constant boundary data.
*Proof.* For x in I and y ~ x let d = w_x-w_y, b_xy = phi(d)-phi(d-1) > 0. As sum_y phi(d-1) = 0,

    sum_{y~x} phi(w_x-w_y) = sum_{y~x} b_xy  (x in I),   b_xy <= (p-1)(|d|+1)^{p-2}.        (3)

Let M = max over edges of |w_x-w_y|, attained at w_x-w_y = M. M >= 1, since a maximum vertex of w has a neighbour lower by at least 1. Sum (3) over U = {w >= w_x}, a subset of I. Edges inside U cancel on the left, and all edges
leaving U contribute positively, so M^{p-1} <= 2|E|(p-1)(M+1)^{p-2} <= 2^{p-1}(p-1)|E|M^{p-2}. So M <= 2^{p-1}(p-1)|E|. Go from v to B along a shortest path. Finally log(2|I|) <= C|E|. QED

**Torsion.** Let T solve sum_{y~x} phi(T_x-T_y) = deg(x) on I, T = 0 on B. Since phi(z)-phi(z-1) >= 2^{2-p} for p >= 2 and <= 2^{2-p} for p <= 2, (3) and the comparison principle of the p-Laplacian give

    w >= 2^{-(p-2)/(p-1)} T  (p >= 2),     w <= 2^{(2-p)/(p-1)} T  (p <= 2).

The reverse bounds fail. On a path with both ends in B, S is the midpoint for every p, so W_p is of order L^2, while max T is of order L^{p/(p-1)}. Summing over level sets, T <= Diam (2|E|)^{1/(p-1)}, so for p < 2 W_p <= C Diam(G)|E|^{1/(p-1)}.

**Theorem 7(a) (trees).** Let G be a tree, B = {root}. With s_x = w_x-w_parent(x),

    s_x = 1 + ( sum_{children c} (s_c+1)^{p-1} )^{1/(p-1)},   W_p = max_v sum_{x on the path from the root to v} s_x.

So w is pointwise nonincreasing in p. (p = 2: s_x = 2|subtree(x)|-1.)
*Proof.* The equation at x is phi(s_x-1) = sum_c phi(s_c+1). By induction from the leaves, s_c decreases in p, and the l^{p-1} (quasi-)norm of a fixed vector decreases in p. QED

**Theorem 7(b) (radial graphs).** Let layers 0 = B, 1, .., L be such that edges join consecutive layers only and the numbers of neighbours in the previous and next layer depend only on the layer. Let e_j = number of edges between layers j-1 and j,
th = 1/(p-1). Then W_p = L + 2 sum_{i>j} (e_i/e_j)^th, and for p_1 < p_2

    W_{p_2} <= ( 1 + 2e^{th_1}(1+1/(1-e^{-th_2})) ) W_{p_1}.

*Proof.* The increment s_j satisfies e_j phi(s_j-1) = e_{j+1}phi(s_{j+1}+1), s_L = 1, so s_j = 1+2sum_{i>j}(e_i/e_j)^th; sum over j. Terms with e_i >= e_j decrease in p.
For the others let N_k be the number of i with log e_i in [k,k+1). Pairs with j in class k and i in class k-m, m >= 0, have (e_i/e_j)^{th_2} <= min(1,e^{-th_2(m-1)}), and sum_k N_k N_{k-m} <= sum N_k^2. So they contribute at most
2 sum N_k^2 (1+1/(1-e^{-th_2})) to W_{p_2}. Pairs inside a class have ratio >= 1/e, so W_{p_1} >= L + e^{-th_1} sum N_k(N_k-1) >= e^{-th_1} sum N_k^2. QED

## 4. Theorems 3 and 4: the comb

**Graph G_L** (L even). Spine x_0,..,x_L; leaves y_i ~ x_i for 1 <= i <= L-1; a hub z joined to x_0, x_L and all y_i. I = {x_1,..,x_{L-1}}, all other vertices are in B.
|E| = 3L, n = 2L+1, Diam <= 4 (x_i, y_i, z, y_j, x_j). Boundary values: x_0 = 0, x_L = 1, **y_i = i/L**, z arbitrary in [0,1]. Each spine vertex has differences -1/L, 1/L, 0 to its neighbours, so h(x_i) = i/L for every p.

**Theorem 3.** Let p > 2, a = L^{-p/(p-2)}/8, eps = a/2. For L >= L_p there is f_0 in [0,1]^V with E tau_p(eps) >= c_p |I| L^2 >= c_p' L^3.
*Proof.* Let f_0(x_i) = i/L + a psi_i, psi_i = 4i(L-i)/L^2. As 4a <= 1, f_0 <= 1. Let g be the defect f_0-Sf_0 at x_i. It is the zero of the decreasing function

    F(g) = phi(1/L + a d - g) + phi(-1/L + a e - g) + phi(a psi_i - g),   |d|,|e| <= 4/L,  d+e = 8/L^2.

As 4a <= 1/2, both |1/L+ad| and |-1/L+ae| are <= 3/(2L), so 0 <= F(0) <= (p-1)(3/(2L))^{p-2} 8a/L^2 + a^{p-1} <= C a L^{-p}, because a^{p-2} <= L^{-p}. For 0 <= g <= 1/(4L) the first term has argument >= 1/(4L), so F' <= -(p-1)(4L)^{-(p-2)}.
Hence 0 <= g <= C' a/L^2, if L is so large that C'a/L^2 <= 1/(4L). Now use (2) with psi = C'a/L^2 at the midpoint: for t = floor(|I|L^2/(4eKC')), E f_t(x_{L/2}) >= h+3a/4.
Also f_t <= h+a, since S(h+a) = h+a. So P(f_t(x_{L/2})-h > a/2) >= 1/2 and E tau_p(a/2) >= (t+1)/2. QED

*Consequences.* |I||E|Diam(G)log(n/eps) <= C L^2 log L on G_L, so the bound asked for in [1, Question 6.2] cannot hold for any p > 2 with a constant C_p, if boundary data are arbitrary and eps is arbitrary.
This agrees with the upper bound C n^3 log(n/eps) that [1, Theorem 1.3] gives on bounded average degree.

**Larger eps.** For p > 2, L >= L_p and eps <= c_p/L, T_p(eps) >= c |I| min( L^2, (eps L)^{-(p-2)} ) on G_L.
*Proof.* Take the start of Theorem 3 with a = 2 eps. The bound F(0) <= C a L^{-p} + a^{p-1} did not use the choice of a. Divide by the slope (p-1)(4L)^{-(p-2)}: 0 <= g <= psi := C'( a/L^2 + a (aL)^{p-2} ), which is allowed
if psi <= 1/(4L); this holds for L >= L_p and aL small, as a(aL)^{p-2} = (aL)^{p-1}/L. Now (2) with t = floor(|I| a/(4eK psi)) gives the bound as before. QED

**Theorem 4.** On G_L, t_B <= 3, as every vertex of I has a neighbour in B and degree 3. So T_2(eps) <= 12|I|log(n/eps) <= C L log L by [1, (16)] at the eps of Theorem 3, and T_p(eps)/T_2(eps) >= c n^2/log n for p > 2. This is a negative answer to
Question 6.1 for p_1 = 2 < p_2, in the uniform form asked there (one constant for all eps).

**Accuracy a power of 1/log n.** Take k disjoint combs with spines of length l and one common hub. Then Diam <= 4, |I| = k(l-1), n = 2kl+1 and t_B <= 3. Start one comb as in Theorem 3 (with L = l) and the others at h. The defect is unchanged, so (2) gives
T_p(eps) >= c |I| l^2 at eps = l^{-p/(p-2)}/16, and T_2(eps) <= 12|I|log(n/eps). With l = ceil(log n), which is possible for suitable n -> inf, the ratio is at least c log n, and eps is a fixed power of 1/log n up to a constant.
So Question 6.1 in the uniform form already fails at such eps.

*Mechanism (heuristic).* Near h the process for p > 2 is a walk with conductances |grad h|^{p-2}. The leaf edges have gradient 0 and do not absorb; absorption sets in only at heights above about L^{-p/(p-2)}. For p = 2 they absorb with probability 1/3 per step.
For constant boundary values W_p <= 3 on G_L for p >= 2 (for c >= 1+2^{1/(p-1)} the function c on I, 0 on B is a supersolution of w = 1+Sw). So W_p alone does not control T_p(eps) for general boundary data.

## 5. Theorem 5: general boundary values

For b in [0,1]^B let h = h_b be the p-harmonic extension. For lam > 0 let h_lam solve u = lam+Su on I, u = b on B, and D_b(lam) = max(h_lam-h).
*Well posed.* Iterate u -> lam+Su from h: this increases and stays below 1+lam w, a supersolution. Uniqueness is the argument of [3]. By uniqueness and compactness h_lam is continuous in lam. It increases in lam, D_b(0) = 0, and D_b(lam) >= lam. Define

    Theta(eps) = sup{ D_b(lam)/lam : b in [0,1]^B, lam > 0, eps <= D_b(lam) <= 1 }.

For constant b, D_b(lam) = lam W_p. So Theta(eps) >= W_p for all eps <= 1, and for p = 2 Theta = t_B. Solutions of u = -lam+Su are covered by u -> 1-u.

**Theorem 5.** (a) T_p(eps/4) >= c|I| max(Theta(eps), H_|I|) for eps <= 1. (b) T_p(eps) <= C|I| log(2/eps)(Theta(eps/2)+log(2|I|)) for eps <= 1/2.

*Proof of (a).* Let D = D_b(lam) in [eps,1]. Start from f_0 = h_lam/2, with boundary b/2 and limit h/2. As h_lam <= 1+D <= 2, f_0 in [0,1]. f_0 is a supersolution, so f_t <= f_0. Let h_lam-h = D at v. By (2) with psi = lam/2, for
t = floor(|I|D/(4eK lam)) E(f_t-h/2)(v) >= 3D/8, and f_t-h/2 <= D/2 there, so P(f_t(v)-h(v)/2 > D/4) >= 1/2. Hence E tau(eps/4) >= |I|D/(8eK lam). The coupon bound is as in Theorem 1.

*Proof of (b).* Let |f_0-h| <= D with eps < D <= 1. Choose lam with D_b(lam) = D/2, del = min( 1/(2log K), D/(4lam log(8|I|)) ).
Let M_0 = e^{D/(lam del)} on I, M = 1 on B, and at an update of u let M(u) = e^{-1/del}K sum alpha^u_v M(v), alpha^u being the weights in (1) for z_v = h_lam(v)-Sh_lam(u), s = lam del. Then **f_t <= h_lam + lam del log M_t**:
it holds at t = 0 since f_0 <= h+D and h <= h_lam, and at an update
f_t(u) <= Sh_lam(u) + lam del log(K sum alpha M) = h_lam(u) - lam + lam del log(K sum alpha M) = h_lam(u)+lam del log M_t(u).
By the choice of del, e^{-1/del}K <= e^{-1/(2del)} <= 1/K <= 1/e. As M = 1 on B, X_t = max_I E M_t satisfies X_t <= (1-(1-1/e)/|I|)X_{t-1} + 1/(e|I|). So max_I E M_t <= 1+(1-(1-1/e)/|I|)^t e^{D/(lam del)}, which is <= 2 for t >= t_D := ceil( (1-1/e)^{-1}|I|D/(lam del) ). By Markov, with probability >= 3/4 all M <= 8|I|, and then
f - h <= D/2 + lam del log(8|I|) <= 3D/4. The same for 1-f (with its own lam). So with probability >= 1/2 the distance falls from D to 3D/4 within max t_D steps, and it never increases. The expected time for this is <= 2 max t_D, where
t_D <= 1+C|I| max( D/lam, log(8|I|) ), and D/lam = 2D_b(lam)/lam <= 2Theta(eps/2). About log(1/eps)/log(4/3) such levels are needed. QED

*What this gives for Question 6.2.* T_p is determined, up to log(1/eps) and the factor 8 in the argument, by a stationary problem: how far can a profile with defect at most lam be from its p-harmonic extension.
The difference of two solutions is never used. For constant data it is the single number W_p.

**Theorem 6.** For p >= 2, all b and lam > 0, D_b(lam) <= 2^{p+1}((p-1)2^{p-2}+2) n|E| lam. So T_p(eps) <= C|I||E|n log(2/eps).
*Proof.* Let u = h_lam, v = u-h >= 0. For an edge xy write du = u_x-u_y, dh, dv likewise. As in (3), for x in I, sum_y[phi(du)-phi(dh)] = rho(x), 0 < rho(x) <= sum_y (p-1)lam(|du|+lam)^{p-2}.
Write phi(du)-phi(dh) = c_xy dv, with c_xy = (p-1)|du|^{p-2} if dv = 0. Then c_xy >= kap max(|du|,|dh|)^{p-2}, kap = 2^{-p}. (Let s be the one of larger modulus, s > 0, t the other. If t <= s/2, the quotient is >= (phi(s)-phi(s/2))/(2s) >= s^{p-2}/4. If t > s/2 the derivative on [t,s] is >= (p-1)(s/2)^{p-2}.)
Put m_xy = max(|du|,|dh|,lam) and c' = max(c, kap lam^{p-2}), so c' >= kap m^{p-2}. Where c' differs from c, |du|,|dh| < lam and |(c'-c)dv| <= 2lam^{p-1}. So in the linear network c'

    sum_y c'_xy (v_x-v_y) = rho'(x) <= C_1 lam sum_y m_xy^{p-2},  C_1 = (p-1)2^{p-2}+2,  x in I,  v = 0 on B.

*Claim.* For each edge xy with x in I the effective resistance in c' satisfies R(x<->B) <= kap^{-1} n m_xy^{-(p-2)}.
If m_xy = lam, take a simple path to B; each edge has c' >= kap lam^{p-2}. Otherwise m_xy = |k_x-k_y| =: d with k = u or k = h. Let y' be the lower end for k. If y' is not in B, the flow J_e = phi(k difference), directed downwards, has outflow >= inflow at each vertex of I, as k >= Sk there.
So the amount J = d^{p-1} that enters y' through xy can be passed on downwards to B by a flow th with 0 <= th_e <= min(J,J_e) (at each vertex split the inflow in proportion to the outflow J). It decomposes into descending paths with at most n-1 edges, so sum th_e <= (n-1)J.
As c'_e >= kap J_e^{(p-2)/(p-1)} >= kap th_e^{(p-2)/(p-1)}, Thomson's principle gives
R(y'<->B) <= J^{-2} sum th_e^2/c'_e <= kap^{-1}J^{-2} sum th_e^{1+1/(p-1)} <= kap^{-1}J^{-2}(n-1)J d = kap^{-1}(n-1)d^{-(p-2)}. The other end adds at most 1/c'_xy <= kap^{-1}d^{-(p-2)}. This proves the claim.

With the Green function g(a,x) <= g(x,x) = R(x<->B) of the network killed on B,
v(a) = sum_x g(a,x)rho'(x) <= sum_x sum_{y~x} C_1 lam m^{p-2} kap^{-1} n m^{-(p-2)} <= 2C_1 kap^{-1} n|E| lam. The time bound is Theorem 5(b) with log(2|I|) <= C|E|. QED

*Remark.* On G_L, n|E| is of the right order.
