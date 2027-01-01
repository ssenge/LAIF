# Proofs: general bounds

Reference numbers are those of the [README](../README.md). "(LB)" is the lower bound T_p(G,1/2) >= c n/kappa_p(G), proved in [3, Corollary 2]. The cases are in [CASES.md](CASES.md).

Notation. phi(s) = |s|^{p-1} sgn s; q = p/(p-1); kappa = kappa_p(G); S f(u) = m_p(f on N(u)); x = m_p(y) iff sum phi(x-y_v) = 0;
E(f) = sum_edges |f_u-f_v|^p; B_f(u) = sum_{v~u} phi(f_u-f_v); D(f,u) = energy drop of an update at u; lambda_p = inf sum_u D(f,u)/E(f);
Phi_p = sup_f inf_c sum deg(u)|f_u-c|^p / E(f). C, c > 0 depend only on p and change from line to line.
Quoted: (T4.2) = [1, Theorem 4.2], (T4.4) = [1, Theorem 4.4].
(T4.2) E tau_p(eps;f0) <= (n/lambda_p)(log(2^p|E|D^{p-1}/eps^p)+3), so T_p(G,1/2) <= C n log(en)/lambda_p;
(T4.4) lambda_p >= c Phi_p^{-1/(p-1)} for p < 2 and lambda_p >= c Phi_p^{-2/p} for p >= 2.
Two elementary facts: (F1) for p >= 2, phi(z)-phi(z-g) >= 2^{2-p} g^{p-1} for g >= 0. (F2) for p <= 2, phi(z)-phi(z-1) >= (p-1)(|z|+1)^{p-2}.
Also kappa <= 1, since osc f = 1 gives |Sf-f| <= 1.

## 0. The case p = 2

Let P be simple random walk, L = I-P, t_rel = 1/(first positive eigenvalue mu of L), pi = deg/(2|E|). **t_rel <= 1/kappa_2 <= 2 t_rel(1+log n).**
Left: an eigenfunction with osc 1 has |f| <= 1 and |Lf| <= mu. Right: let osc f = 1, g = Lf, psi = |g|_inf. Then pi(g) = 0 and
f - pi(f) = int_0^inf e^{-tL} g dt. Further |e^{-tL}g|_inf <= psi and |e^{-tL}g|_inf <= pi_min^{-1/2} e^{-mu t} psi, with pi_min >= n^{-2}. Split at t = t_rel log n:
1 = osc f <= 2 psi t_rel (log n + 1). QED
Two steps are linear: superposition (the integral of a flow solves the stationary equation), and self-adjointness with respect to a *fixed* measure, which turns
mu into decay. For p != 2 the linearized walk has conductances |f_u-f_v|^{p-2} that move with the solution.
Nonexpansiveness alone is not enough: the lazy walk on a directed N-cycle is linear, order preserving and translation invariant, has defect constant
of order 1/N (take a linear ramp up and down), but relaxation time of order N^2. So the exponent 2 from the theory of averaged maps cannot be improved in that class.

## 1. Theorem A: kappa as a two-sided hitting time

For a nonempty A in V let w_A solve w = 0 on A, w = 1+Sw off A, and W_A = max w_A (W_V = 0).

*Well posed.* Iterate w^0 = 0, w^{k+1} = 1+Sw^k off A, 0 on A. This increases. If M_k = max w^k -> inf, a limit z of w^k/M_k has max z = 1, z = 0 on A, z <= Sz off A;
at a point with z = 1 all neighbours have z = 1, so z = 1 on A by connectivity, a contradiction. So the limit w_A exists.
*Comparison.* If v <= 1+Sv off A and v <= 0 on A, then v <= w_A. Else let d = max(v-w_A) > 0, attained at u off A. Then d <= Sv(u)-Sw_A(u) <= d, and since m_p is
strictly increasing in each coordinate, v-w_A = d at all neighbours. Connectivity gives v = d > 0 on A, a contradiction. In particular w_A is unique and A in A' implies W_A' <= W_A.

**Theorem A.** 1/(2 kappa) <= max_A min(W_A, W_{V\A}) <= 1/kappa (A nonempty and proper).

*Left.* Take f with values in [0,1], osc 1, |Sf-f| <= kappa, and A = {f <= 1/2}. Then v = (f-1/2)/kappa satisfies v <= 1+Sv and v <= 0 on A, so W_A >= 1/(2 kappa).
Likewise (1/2-f)/kappa gives W_{V\A} >= 1/(2 kappa).
*Right.* Let B = V\A, M = max(W_A,W_B), g1 = w_A, g2 = M-w_B. The supports of w_A and w_B are disjoint, so g1 <= g2. Also Sg1 >= g1-1 and Sg2 <= g2+1 everywhere.
Iterate f_0 = g1, f_{k+1} = max(f_k, Sf_k-1). By monotonicity f_k increases, f_k <= g2, and f_k <= Sf_k+1 is preserved (if f_{k+1}(u) = Sf_k(u)-1, use Sf_k <= Sf_{k+1}).
The limit f has Sf-1 <= f <= Sf+1. Finally max f >= W_A and min f <= M-W_B, so osc f >= W_A+W_B-M = min(W_A,W_B). By homogeneity kappa <= 1/min. QED

**Corollary (generalized median).** Put H = 1/kappa and call A big if W_A <= H. Every f has a value c with {f <= c} and {f >= c} both big.
*Proof.* Let c be the least value of f with {f <= c} big. If {f < c} is empty then {f >= c} = V. Otherwise {f < c} is not big, so its complement is, by Theorem A. QED

*Resolvent form.* Write J_s f0 for the solution of f + s(f-Sf) = f0. Then |f-Sf| <= osc(f0)/s, so osc(J_s f0) <= osc(f0)/(s kappa): one implicit step of length 2/kappa halves the oscillation on every graph.


## 2. Theorem B

**Theorem B.** (i) Phi_p <= C kappa^{-(p-1)} for p >= 2, and Phi_p <= C kappa^{-p/2} for 1 < p <= 2. (ii) lambda_p >= c kappa^a and T_p(G,1/2) <= C n log(en) kappa^{-a}, with
a = 2(p-1)/p = 2/q for p >= 2 and a = p/(2(p-1)) = q/2 for p <= 2.

(ii) follows from (i), (T4.4) and (T4.2).

*Proof of (i), p >= 2.* Let f attain Phi_p (compactness), c the minimizer, osc f = 1, so |f-c| <= 1. The Euler equation is deg(u) phi(f_u-c) = Phi_p B_f(u), so |B_f(u)| <= deg(u)/Phi_p.
With g = f_u-Sf(u), sum phi(f_u-f_v-g) = 0, so (F1) gives |B_f(u)| >= deg(u) 2^{2-p}|g|^{p-1}. Hence kappa <= |f-Sf|_inf <= C Phi_p^{-1/(p-1)}. QED

**Lemma 3 (Picone with remainder).** For 1<p<inf, r >= 0, s > 0 let P(r,s) = |1-r|^p - phi(1-s)(1-r^p s^{1-p}). Then P >= 0, and there are eta, c > 0 (depending on p) such that
P(r,s) >= c rho^p whenever |1-r| <= eta rho, where rho = min(1,|1-s|).
*Proof.* P >= 0 is the discrete Picone inequality: for s < 1, convexity with the weights 1-s and s gives 1 <= (1-s)^{1-p}|1-r|^p + s^{1-p}r^p; for s > 1, the weights (s-1)/s and 1/s give r^p <= ((s-1)/s)^{1-p}|r-1|^p + s^{p-1}; each rearranges to P >= 0. At r = 1, drop |1-r|^p: the value is Q = phi(1-s)(s^{1-p}-1) >= 0, and the change of phi(1-s) r^p s^{1-p} between 1 and r is at most
C eta rho |1-s|^{p-1}s^{1-p}. If s > 1, then Q = (s-1)^{p-1}(1-s^{1-p}) >= c rho^p and |1-s|^{p-1}s^{1-p} <= rho^{p-1}. If 1/2 <= s < 1, then Q >= (p-1)(1-s)^p and the change is at most C eta rho^p.
If s < 1/2, then Q >= (1-2^{1-p})(1-s)^{p-1}s^{1-p} >= c, and the change is at most C eta (1-s)^{p-1}s^{1-p}. Take eta small. QED

*Proof of (i), 1 < p <= 2.* Put H = 1/kappa >= 1. Let f be nonconstant, c its generalized median, h = (f-c)_+, A = {f <= c}, so h = 0 on A and W_A <= H. If A = V then h = 0. Let w = w_A; then 1 <= w <= H off A.
For u off A and v ~ u put z = w_u-w_v and b_uv = phi(z)-phi(z-1) >= (p-1)(|z|+1)^{p-2}. As sum_v phi(z-1) = 0, sum_v b_uv = B_w(u). Summation by parts gives

    E(h) = sum_edges R_e + sum_{u not in A} sum_{v~u} b_uv h_u^p/w_u^{p-1},

where R_e = h_u^p P(h_v/h_u, w_v/w_u) >= 0 if both ends are off A and h_u > 0 (all such edges; h > 0 off A), and R_e = 0 if an end is in A. Claim: for u off A, v ~ u,

    h_u^p H^{-p/2} <= C ( |h_u-h_v|^p + R_e + b_uv h_u^p/w_u^{p-1} ).          (*)

If v is in A, h_v = 0 and the first term suffices. Otherwise let s = w_v/w_u, rho = min(1,|1-s|).
- rho >= H^{-1/2}: if |h_u-h_v| > eta rho h_u the first term suffices, else R_e >= c rho^p h_u^p by Lemma 3.
- rho < H^{-1/2} and w_u >= H^{1/2}: |z|+1 <= 2 w_u H^{-1/2}, so b_uv/w_u^{p-1} >= c w_u^{-1} H^{1-p/2} >= c H^{-p/2}.
- rho < H^{-1/2} and w_u < H^{1/2}: |z|+1 <= 2, so b_uv/w_u^{p-1} >= c H^{-(p-1)/2} >= c H^{-p/2}.

Summing (*) over directed edges, sum deg h^p <= C H^{p/2} E(h). The same holds for (f-c)_-, and E((f-c)_+)+E((f-c)_-) <= E(f) because (x+y)^p >= x^p+y^p on crossing edges. So Phi_p <= C H^{p/2}. QED

Check on a path of length L: H is of order L^2 and Phi_p of order L^p, so the bound for p <= 2 is attained.

## 3. Corollary C: trees and expanders

The constant for expanders depends on the conductance h_0 as well.

*Trees.* [1, Cor. 7.5] gives T_p <= C n T_G log(en)^b with b = 1 for p >= 2 and b = q for p < 2, and [1, (92)] gives kappa <= 1/T_G. With (LB): on every nontrivial tree
c n/kappa <= T_p <= C n log(en)^b/kappa. *Expanders.* T_p <= C n log n [1, Thm 8.2] and kappa <= 1. More generally Theorem B's inputs give the answer yes on
any family with Phi_p <= polylog(n). QED (quoted results are not reproved)

## 4. Theorem D: lambda_p is not the right parameter for p > 2

**Graph.** p > 2, L >= 2, m = ceil(L^p). Layers V_1,...,V_{2L} of m vertices, consecutive layers completely joined, plus a hub z joined to all N = 2Lm layer vertices; n = N+1.

**Theorem D.** (a) lambda_p <= C L^{-2}. (b) c L^{-q} <= kappa <= C L^{-q}. (c) c n L^q <= T_p(G,1/2) <= C n log(n) L^q.

So T_p and n/kappa agree up to log n, lambda_p <= C kappa^{2/q}, and n/lambda_p exceeds T_p by at least c L^{2-q}/log n, a power of n.

*(a)* Let s_j = (min(j,2L-j)/m)^{1/(p-1)}, 1 <= j <= 2L-1, s_0 = s_{2L} = 0; let f increase by s_j from V_j to V_{j+1}, antisymmetric about the middle, f(z) = 0. Then osc f <= 2L (L/m)^{1/(p-1)} <= 2. By symmetry Sf(z) = 0, so D(f,z) = 0.
For u in V_j, B_f(u) = m phi(s_{j-1}) - m phi(s_j) + phi(f_u), so |B_f(u)| <= 1+2^{p-1}. With g = f_u-Sf(u) and s = max(s_{j-1},s_j) >= (i/m)^{1/(p-1)}, i = min(j,2L+1-j), one group of m neighbours has
difference +-s. As |phi(x)-phi(x-g)| >= c|g||x|^{p-2}, |g| <= C m^{-1}(i/m)^{-(p-2)/(p-1)}. Convexity gives D(f,u) <= p|B_f(u)||g|. Since (p-2)/(p-1) < 1,
sum_u D <= C m * m^{-1/(p-1)} sum_{i<=L} i^{-(p-2)/(p-1)} <= C m (L/m)^{1/(p-1)} <= C m L^{1/(p-1)-q} = C m/L. And E(f) >= m^2 sum s_j^p >= c m^2 L (L/m)^q >= c m L. So lambda_p <= C L^{-2}.

*(b)* Put th = 1/(1+(2m)^{1/(p-1)}), of order L^{-q}. If u is a layer vertex, and the current values lie in [mi,M], the updated value x' satisfies

    mi + th (f(z)-mi) <= x' <= M - th (M-f(z)).          (1)

Indeed, raise the at most 2m layer neighbours to M; the mean is then M-g with d phi(g) = phi(M-f(z)-g), d <= 2m, so g >= th (M-f(z)). Now let osc f = 1. Then M-f(z) >= 1/2 or f(z)-mi >= 1/2, and the vertex with value M
(resp. mi) is a layer vertex; by (1) its defect is >= th/2. So kappa >= th/2. By Theorem B and (a), c kappa^{2/q} <= lambda_p <= C L^{-2}, so kappa <= C L^{-q}.

*(c)* The lower bound is n/kappa ((LB)) and (b). Upper bound: start with osc = R and consider times with osc > R/2 (an epoch). The windows restart at the start of each epoch (strong Markov property), and the window in which the epoch ends adds 1 to the count. Let Z(x) be the p-mean of the N layer values. Let K = ceil(3 n log n), and cut time into
disjoint windows of 4 blocks of length K. All vertices are updated in all 4 blocks with probability >= 1-4n^{-2} > 1/2, independently over windows; call such a window covered. Call it bad if Z moves by more than R/8 within it.

*Covered, not bad:* in blocks 3 and 4 all values of z are values of Z taken in this window, so they lie in an interval [a,b] of length <= R/8. Let [mi,M] be the range at the start of block 3, of width w > R/2. By (1) each layer update in blocks 3 and 4 lands in
I = [mi+th(a-mi), M-th(M-b)], of width <= (1-th)w+th R/8 <= (1-3th/4)w. After block 3 all layer values are in I and stay there, and in block 4 z is updated into I. So the oscillation shrinks by 1-3th/4; at most C/th such windows fit in an epoch.

*Bad:* there are two layer vectors x, x' in the window, in either order of time, with Z(x')-Z(x) > R/8. By (F1), sum phi(x'_u-Z(x)) >= N 2^{2-p}(R/8)^{p-1}, while sum phi(x_u-Z(x)) = 0; phi is Lipschitz with constant (p-1)R^{p-2} on [-R,R], so sum_u |x'_u-x_u| >= c N R. Hence the
layer updates of the window have sizes g_i with sum |g_i| >= c N R. By (F1), an update of size g at a vertex of degree d lowers E by at least c d|g|^p, here d >= m. Hoelder over at most 4K steps gives a total drop >= c m (NR)^p/K^{p-1} >= c m N R^p/(log n)^{p-1}.
At the start of the epoch E <= (2Lm^2+N)R^p <= 2mN R^p, and E never increases. So there are at most C(log n)^{p-1} bad windows per epoch.

By Wald's identity the expected number of windows in an epoch is <= C(1/th+(log n)^{p-1}) <= C L^q, as log n <= C log(2L). From osc <= 2 to 1/2 there are two epochs, so T_p <= C n log(n) L^q. QED

*Mechanism (heuristic).* The steep middle of the profile carries almost all energy and relaxes diffusively in L^2 rounds: its high conductance m s^{p-2} screens the hub. The flat top is not screened and loses height at rate th. This erosion empties the
profile in 1/th = L^q rounds, long before diffusion acts. The sup-norm parameter kappa sees the erosion, and the energy ratio lambda_p does not.
