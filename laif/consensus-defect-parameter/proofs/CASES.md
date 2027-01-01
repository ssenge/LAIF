# Proofs: cases, and the energy parameter

Reference numbers are those of the [README](../README.md). "(LB)" is the lower bound T_p(G,1/2) >= c n/kappa_p(G), proved in [3, Corollary 2].

Notation as in [PROOFS.md](PROOFS.md): phi(s) = |s|^{p-1} sgn s, q = p/(p-1), b = 1/(p-1), so q = 1+b; S f(u) = m_p(f on N(u)); H = 1/kappa_p; w_A, W_A from Theorem A there.
C, c > 0 depend only on p.
Quoted: [1, (39)] T_p <= C n log(en)/lambda_2 for p >= 2; [1, Thm 6.3] the upper bound on boxes.
(Cmp) If v >= 1+Sv off A and v >= 0 on A, then w_A <= v (the iteration w^k that defines w_A stays below v).

## 1. Anchored relaxation

Fix s > 0 and a profile f0. Update a uniformly random vertex by x_u <- (f0(u) + s Sx(u))/(1+s), starting at x = f0.

**Theorem 1.** With s = 4H, and with the anchor reset once per epoch, the oscillation goes from 2 to 1/2 in at most C n log(en) H expected updates, on every finite connected graph.

*Proof.* Let osc f0 = R. The synchronous map is a sup-norm contraction with factor r = s/(1+s). Its fixed point J satisfies J-SJ = (f0-J)/s and min f0 <= J <= max f0 (maximum principle), so kappa osc J <= R/s, i.e. osc J <= R/4.
Each update does not increase e = |x-J|_inf, and an updated vertex has error at most r times the earlier e. So after a sweep in which every vertex was chosen, e has dropped by the factor r. A sweep takes at most n(1+log n) expected updates.
Initially e <= R. After m = ceil((1+s) log 8) sweeps e <= R/8 and osc x <= R/4+2R/8 = R/2. Two epochs suffice, and H >= 1. QED

So n/kappa_p is, up to one logarithm, an upper bound for a relaxation that remembers one old profile.

## 2. A flow with almost constant speed that is fast on every graph

**Theorem 2.** Let eps in (0,1] and f' = -|g|^eps g, g = f-Sf, osc f0 = 1. Then |f'(t)|_inf <= 1/(eps t), and osc f(t) <= 1/2 for t >= (2H)^{1+eps}/eps. For eps = 1/log(eH) this is at most C H log(eH).

*Proof.* (Benilan-Crandall scaling.) The right side is locally Lipschitz; its u-th component is nondecreasing in f_v, v != u, and it is invariant under adding constants. So the flow is order preserving and sup-norm nonexpansive. It is homogeneous of degree 1+eps, so for L > 0
the function f_L(t) = L^{1/eps} f(Lt) is the solution from L^{1/eps} f0. Hence |L^{1/eps} f(Lt)-f(t)|_inf <= |L^{1/eps}-1||f0|_inf. Divide by L-1 and let L -> 1: |f(t)/eps + t f'(t)|_inf <= |f0|_inf/eps, so |f'(t)|_inf <= 2|f0|_inf/(eps t).
Normalize |f0|_inf = 1/2. If osc f(t) > 1/2, then |g|_inf > kappa/2, so (kappa/2)^{1+eps} < 1/(eps t). Finally (2H)^eps <= 2e for the stated eps. QED

*Remark.* The speed factor |g|^eps lies in [e^{-C},1] at every vertex with |g| >= H^{-C}. So this is the flow f' = Sf-f up to state-dependent speeds of constant order, except where a vertex hardly moves.

## 3. p >= 2 and abelian Cayley graphs

Let t_rel = 1/mu, mu the least positive eigenvalue of I-P, P simple random walk. lambda_2 = mu: for p = 2, D(f,u) = deg(u)((I-P)f(u))^2 and E(f) = sum deg f (I-P)f, so lambda_2 is the least positive eigenvalue. Also t_rel <= 1/kappa_2 (PROOFS.md, Section 0).

**Theorem 3.** Let p >= 2. (i) On every finite connected graph c n/kappa_p <= T_p(G,1/2) <= C log(en) n t_rel <= C log(en) n/kappa_2. In particular kappa_2 <= C log(en) kappa_p.
(ii) If G is a Cayley graph of a finite abelian group with symmetric generating set of size k that does not contain 0, then for every 1<p<inf: kappa_p <= (2/3) k/t_rel. So for p >= 2
      c n/kappa_p <= T_p(G,1/2) <= C k log(en) n/kappa_p.

*Proof.* (i) is (LB), [1, (39)], lambda_2 = 1/t_rel and t_rel <= 1/kappa_2.
(ii) The eigenfunctions of P are the characters. Take chi nontrivial with (1/k) sum_s (1-Re chi(s)) = 1/t_rel, so e_s = 1-Re chi(s) <= k/t_rel =: e for each generator s. Let f = Re chi. Then f(x+s)+f(x-s) = 2(1-e_s)f(x).
Fix x and put y_s = f(x+s)+e_s f(x). Then y_s+y_{-s} = 2f(x), also when s = -s. So the multiset {y_s} is symmetric about f(x) and m_p(y) = f(x). Since |y_s-f(x+s)| <= e and m_p is nonexpansive, |Sf(x)-f(x)| <= e.
The image of chi is the group of r-th roots of unity for some r >= 2, so osc f >= 3/2. The last claim follows from (i). QED

This covers cycles with chords and tori of any side lengths and dimension. For k larger than polylog(n) the factor k remains.

## 4. Boxes

**Theorem 4.** For d, L >= 2, n = L^d, 1<p<inf: c n/kappa_p <= T_p <= C log(en) n/kappa_p. Moreover T_p >= c U, with U = n d L^2 for p >= 2 and U = n d^b L^q for p < 2.

*Proof.* [1, Thm 6.3]: T_p <= C U log(en). So we need 1/kappa_p >= c U/n; the rest is (LB). Profiles with this defect, up to constants, are also in the proof of [1, Thm 6.3], at (55) and (57); we give short ones.
*p >= 2.* f(x) = (1/d) sum_j c(x_j), c(t) = cos(pi(t+1/2)/L), e = 1-cos(pi/L). Then osc f = 2cos(pi/(2L)) >= sqrt 2. For a coordinate j with two neighbours the two increments have mean -e c(x_j)/d, of size <= e/d; subtract this mean from both.
For a coordinate with one neighbour the increment is -2e c(x_j)/d; replace it by 0. The new multiset of increments is symmetric about 0, so its p-mean is 0. Every entry moved by at most 2e/d and m_p is nonexpansive, so |Sf-f| <= 2e/d <= C/(d L^2).
*p < 2.* Let f depend on x_1 with increments s_j = (min(j,L-j))^b L^{-q}, 1 <= j <= L-1, s_0 = s_L = 0. At least L/4 of them are >= (L/4)^b L^{-q}, so osc f >= 4^{-q}. Let B = sum_v phi(f_u-f_v) = phi(s_{x_1})-phi(s_{x_1+1}) up to sign, so |B| <= L^{-p}.
Let g = f_u-Sf(u) >= 0, say. Then sum phi(f_u-f_v-g) = 0, every term is at most phi(f_u-f_v), and at least d-1 terms have f_v = f_u and equal -g^{p-1}. So (d-1)g^{p-1} <= B <= L^{-p}, g <= (d-1)^{-b} L^{-q}. Hence 1/kappa >= c d^b L^q = c U/n. QED

The lower bound T_p >= c U is the one in [1, (6)] without the factor 1/log(en).

## 5. lambda_p against kappa_p for p < 2

**Graph.** 1<p<2, L >= 2, N = L^2, d = ceil(L^p), J = ceil(L^b), r = ceil(L^{p-1}). One copy has the layers V_0 (6LN vertices), V_1,...,V_J, R_1 (N vertices each), R_2 (rN vertices). Complete joins: V_i to V_{i+1} for 1 <= i < J, V_J to R_1, R_1 to R_2.
V_0 to V_1: biregular, degree d at V_0 and 6Ld at V_1 (cyclic windows; d <= N). Take two copies and a vertex z joined to all V_i, 0 <= i <= J, of both copies. All sizes are polynomial in L.

**Theorem 5.** (a) lambda_p <= C L^{-2b}. (b) c L^{-q} <= kappa_p <= L^{-q}/2. Hence lambda_p <= C kappa_p^{2/p}, and n/lambda_p exceeds n/kappa_p by at least c L^{b-1}, a power of n.
(c) The flow f' = Sf-f started from the profile f of (a) halves its oscillation in time C L^q, while 1/lambda_p >= c L^{2b}.
The consensus time T_p of these graphs is not determined here. The theorem shows that lambda_p >= kappa_p/polylog(n) fails for 1 < p < 2.

*(a)* Let f = 1 on copy one, -1 on copy two, f(z) = 0. By antisymmetry Sf(z) = 0 and D(f,z) = 0. On R_1, R_2 also D = 0. A vertex u of V_i has one neighbour at distance 1 and d_u others at its own value, so with g = |f_u-Sf(u)|: d_u^b g = 1-g and D(f,u) <= 1-(1-g)^p <= p g <= p d_u^{-b}.
Here d_u >= N for i >= 1 and d_u = d >= L^p for i = 0. So sum D <= 2pN (J L^{-2b} + 6L L^{-q}) <= 16 p N L^{-b}, as J <= 2L^b and L^{1-q} = L^{-b}. And E(f) >= 2NJ >= 2N L^b. So lambda_p <= 8p L^{-2b}.

*(b)* Upper bound: the profile f of (a) has oscillation 2 and defect at most max(L^{-2b}, L^{-q}) = L^{-q}, with defect 0 at z, R_1 and R_2. Lower bound: we bound W_{z} by a supersolution w, the same on both copies. Let rho = r^b, which lies in [L, 2^b L], sigma = 1+2 rho, Y = 1+(6L^p)^b, and w(z) = 0, w = Y on V_0, Y+2 on V_1, then increments sigma along V_1,...,V_J,R_1, and +1 from R_1 to R_2.
The claim w_u-Sw(u) >= 1 means X(u) := sum_{v~u} phi(w_u-1-w_v) >= 0.
- R_2: w-Sw = 1. R_1: X = N(2 rho)^{p-1} - rN 2^{p-1} = 0.
- V_i, 2 <= i <= J: X = N[phi(2 rho)-phi(2 rho+2)] + (w_u-1)^{p-1} >= -2(p-1)N(2 rho)^{p-2} + (Y-1)^{p-1} >= -2L^p + 6L^p > 0.
- V_1: X >= 6Ld - N(2 rho+2)^{p-1}. As 2 rho+2 <= 3 rho, the last term is <= 3Nr <= 6 L^{p+1} <= 6Ld.
- V_0: X = -d 3^{p-1} + (Y-1)^{p-1} >= -3d+6L^p >= 0, as d <= 2L^p.
By (Cmp), W_{z} <= max w <= Y+3+(J+1)sigma <= C L^{1+b} = C L^q.
If osc f = 1 and |Sf-f| <= kappa, then (f-f(z))/kappa and (f(z)-f)/kappa are <= 1+S(.) and vanish at z, so both are <= w_{z} (comparison in PROOFS.md, Section 1). So 1 = osc f <= 2 kappa W_{z}. QED (b)
Since 2q/p = 2b, kappa^{2/p} >= c L^{-2b}.

*(c)* By symmetry z stays at 0. Put W = W_{z}. On copy one, Z = (1+w_{z}/W) e^{-t/(2W)} satisfies SZ-Z = -e^{-t/(2W)}/W <= Z' off z, and Z(z) >= 0, Z(0) >= f. So f(t) <= Z <= 2e^{-t/(2W)}, which is 1/2 at t = 2W log 4. QED

*Mechanism (heuristic).* For p < 2 flat edges are strong and sloped edges are weak. In the flat profile each layer is held by N flat edges and loses height only at rate N^{-b}. The exit at V_0 draws a flux through the whole chain; it carries little energy but tilts all layers, which weakens the flat edges and speeds up the loss everywhere.
The energy ratio of the flat profile does not see this, and kappa does.
