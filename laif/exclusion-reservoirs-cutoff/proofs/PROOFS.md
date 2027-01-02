# Exclusion with reservoirs of different densities on general graphs: mixing time and cutoff

## Setting
Sites V, n = |V|. Edge e = {u,v} rings at rate eta_e and swaps the contents of u and v. Site v is refreshed at rate xi_v to an independent Bernoulli(h_v). Every component of the graph contains a site with xi_v > 0.
L = killed generator (symmetric), lambda = smallest eigenvalue of -L, u_t = e^{tL} 1, S(t) = |u_t|_2^2, tau = tau_hit = max_x E_x[killing time].
P_eta^t = law at time t from the deterministic start eta. dbar(t) = max over eta, zeta of TV(P_eta^t, P_zeta^t). d(t) = max over eta of TV(P_eta^t, pi). So d <= dbar <= 2d. t_mix(eps) = inf{t : d(t) <= eps}. T_s = inf{t : S(t) <= s}, t* = T_1.

Facts: S(t) = sum_x u_{2t}(x). S(t+s) <= e^{-2 lambda s} S(t). S is continuous and decreasing, S(0) = n.

## Results

**Theorem 1 (all rates, all densities in [0,1]).**
(a) S(t)/(1+S(t)) <= dbar(t) <= S(t/2), and d(t) >= S(t)/(4+S(t)).
(b) T_{4 eps/(1-eps)} <= t_mix(eps) <= 2 T_eps for 0 < eps < 1. With T = T_{1/4}: T/2 <= t_mix(1/4) <= 2T.
(c) d(t) >= (1/2) max_x u_t(x) >= (1/2) max(1 - t/tau, e^{-lambda t}). So t_mix(eps) >= (1-2 eps) tau for eps < 1/2, and t_mix(1/4) <= tau log(4n).
(d) Both orders tau and tau log n occur.

**Theorem 2 (densities away from 0 and 1).** Let h_v in [q/2, 1-q/2] whenever xi_v > 0, with 0 < q <= 1. Put k = min(q/2, 1/4). For every graph, all rates and all t,

    dbar(t) <= C(q) S(t)^{1/4},   C(q) = 800 k^{-9/(4 k^3)}.

C depends on q only.

**Corollary 3 (cutoff).** Under the condition of Theorem 2, for n >= 2 and s >= 0:

    d(t* - s) >= 1 - 4/(4 + e^{2 lambda s})  (s <= t*),      d(t* + s) <= C(q) e^{-lambda s/2}.

Hence |t_mix(eps) - t*| <= C(q,eps)/lambda for each eps in (0,1). A sequence of such systems with q fixed has cutoff if and only if lambda t_mix(1/4) -> infinity. The cutoff is then at t*, with window O(1/lambda).

The density condition cannot be dropped for the location t*: for n isolated sites with rate 1 and h = 0, dbar(t) = 1-(1-e^{-t})^n falls at log n, while t* = (1/2) log n.

## Proof of Theorem 1
Graphical construction: the content of x at time t is traced back along a path that is a walk with generator L until it is refreshed. A = set of sites whose path reaches time 0. P(x in A) = u_t(x).

*Upper bound.* Use the same rings and refresh labels for both starts. They differ at most on A, so dbar(t) <= sum_x u_t(x) = <1, e^{tL} 1> = S(t/2).

*Strong Rayleigh property.* A deterministic start has generating polynomial prod z_x^{eta_x}, which is real stable. A swap with probability theta keeps stability (Borcea, Branden, Liggett). A refresh with probability theta is a swap with probability theta with a new site holding an independent Bernoulli(h_v) label, followed by setting the variable of the new site to 1; so it keeps stability. The time evolution is a limit of products of such steps (Trotter), and limits of stable polynomials are stable or 0. So P_eta^t and its limit pi are strongly Rayleigh, and labels at different sites are not positively correlated.

*Lower bound.* Let Z = sum_x u_t(x) sigma(x). For the starts all 1 and all 0 the means differ by sum_x u_t(x)^2 = S. By negative correlation each variance is at most S/4. For two laws P, Q with mean difference D and variances V, W, Cauchy-Schwarz for the integral of (Z - midpoint)(dP - dQ) gives D^2 <= 2 TV (V + W + D^2/2), so TV >= D^2/(D^2 + 2(V+W)). With D = S this is S/(1+S). The mean of Z under pi has distance at least S/2 from one of the two means, and Var_pi Z <= S/4, so d >= (S^2/4)/(S^2/4 + S) = S/(4+S).

*(b)* d(t) <= dbar(t) <= S(t/2) <= eps at t = 2T_eps. If d(t) <= eps, then S/(4+S) <= eps, so S <= 4 eps/(1-eps). For eps = 1/4 and t = t_mix(1/4): dbar(t) <= 1/2, so S(t) <= 1, and by (c) max u_t <= 1/2. Then u_{2t} = e^{tL} u_t <= u_t/2, so S(2t) <= S(t)/4 <= 1/4 and T <= 2t.

*(c)* The marginal at x for the starts all 1 and all 0 differs by u_t(x), so dbar >= max u_t. At the maximizer x, tau = E_x[killing time] <= t + u_t(x) tau. With the eigenfunction f >= 0 of lambda, u_t >= e^{tL} f/max f = e^{-lambda t} f/max f. For the upper bound, (-L)^{-1} has norm tau on l^infinity and is symmetric, so 1/lambda <= tau and S(t) <= n e^{-2t/tau}; hence 2 T_{1/4} <= tau log(4n).

*(d)* No edges, all xi = 1: tau = 1, S = n e^{-2t}, so t_mix(1/4) >= T_{4/3} = (1/2) log(3n/4). One site with xi = 1 and n-1 sites with xi = log n, no edges: tau = 1 and S(t) = e^{-2t} + (n-1) n^{-2t}, so T_{1/4} <= 2 for large n and t_mix(1/4) is of order tau. By continuity, edges of very small rate make both graphs connected. QED

## Proof of Theorem 2

### Step 0: product starts and ghosts
For p in [0,1]^V let P_p be the law at time t from independent labels Bernoulli(p_y). Fix U, a subset of V, give the sites of U the common parameter a, and fix the other p_y. For y in U attach to the start label eta_y a variable y_y for the event eta_y = 0, so that the start polynomial has the factors (y_y + z_y). By the argument above, the joint polynomial of (1-eta_y)_{y in U} and the final labels is real stable. Set all y_y = r. The result G(r, z) is real stable with nonnegative coefficients, and with k_U = |U|

    P_a(sigma) = a^{k_U} [z^sigma] G((1-a)/a, z).                            (1)

Fixing labels at some sites J (a coefficient in the variables z_J) and setting other z to 1 keeps stability.

**Lemma 1.** For each sigma, a -> P_a(sigma) is a product of affine functions that are nonnegative on [0,1].
Proof. [z^sigma] G(r, z) is 0 or real stable in r, so it is real rooted, and its coefficients are nonnegative. So it is a product of factors c r + c' with c, c' >= 0. Insert r = (1-a)/a and use a^{k_U}. QED

**Lemma 2.** Fix J and a value rho of the labels on J with positive probability. Conditionally on rho, let m_z, v_z be mean and variance of the label at z, c_zy = -Cov(z,y) for z != y outside J, and let ' be the derivative in a. Put D_z = m_z'. Then for 0 < a < 1

    c_zy >= 0,   D_z >= 0,   (c_zy')^2 <= 4 c_zy D_z D_y.

Proof. Let F(r, x1, x2) be the polynomial of (1) after fixing rho, with x1 = z_z, x2 = z_y and the other variables 1. It is real stable and affine in x1 and in x2. Write F_1, F_2, F_12 for the partial derivatives and take all at x1 = x2 = 1. The power of a in (1) cancels in conditional quantities, so m_z = F_1/F, m_y = F_2/F and c_zy = R/F^2 with R = F_1 F_2 - F F_12. If F_1 or F_2 vanishes identically, all is trivial.
(i) For fixed real r the polynomial F(r, ., .) is stable or 0, so R(r) >= 0 for all real r, not only for r > 0.
(ii) F + (x1 - 1) F_1 has no zero with Im r > 0, Im x1 > 0 (with x2 = 1). So Im(F_1/F) <= 0 for Im r > 0. Also deg F_1 <= deg F in r, since F is the sum of its value at x1 = 0 and F_1, both with nonnegative coefficients. Hence F_1/F = const + sum_i alpha_i/(r + l_i) with alpha_i >= 0 and distinct l_i >= 0. In the same way F_2/F = const + sum_i beta_i/(r + l_i), beta_i >= 0, and F_12/F_1 has only simple poles with nonnegative residues. In particular dm_z/dr <= 0 for r > 0, and since r decreases in a, D_z >= 0.
(iii) deg R <= 2 deg F and R >= 0 on the real line, so R = |Q|^2 there for a complex polynomial Q with deg Q <= deg F. By (ii), R/F^2 = (F_1/F)(F_2/F) - (F_12/F_1)(F_1/F) has at -l_i a pole of order at most 2, and its leading coefficient there is at most alpha_i beta_i. So w = Q/F = const + sum_i g_i/(r + l_i) with |g_i|^2 <= alpha_i beta_i (if alpha_i beta_i = 0, the order is at most 1, hence 0, since |w|^2 has even order), and c_zy = |w|^2 on the real line.
(iv) For r > 0, by Cauchy-Schwarz, |dw/dr| <= sum_i sqrt(alpha_i beta_i)/(r+l_i)^2 <= sqrt(|dm_z/dr| |dm_y/dr|). Therefore |dc_zy/dr|^2 <= 4 |w|^2 |dw/dr|^2 <= 4 c_zy |dm_z/dr| |dm_y/dr|. Both sides scale with (dr/da)^2. QED

The constant 4 is attained in the tests up to rounding.

### Step 1: interior starts
**Proposition.** Let all p_y, p'_y lie in {1/4, 1/2, 3/4}, with p constant on U and on V\U, and the same for p'. If one is the constant 1/2, then TV(P_p, P_p') <= e0 := M sqrt(S(t)), M = (1/3) k^{-9/(2k^3)}.

Proof. Change first the value a on U, then the value on V\U; the total length of the path is at most 1/2, and all start labels and all h_v stay in [k, 1-k].

*Erasure.* A Bernoulli(f) label with f in [k,1-k] is, with probability k, a fair coin, and otherwise Bernoulli(f^) with f^ = (f - k/2)/(1-k), which lies in [k/2, 1-k/2]. Apply this to the label that ends at each site. So sigma is obtained as follows: run the process with parameters f^ to get labels tau_x; take an independent set J containing each site with probability 1-k; keep tau on J and put fair coins outside J. The last step does not depend on the parameter. So it is enough to bound the distance of the laws of (J, tau_J). Along the path the parameter a^ moves by at most (1/2)/(1-k) <= 2/3 in total. If I is the Fisher information of (J, tau_J) in a^, the distance is at most (1/2) times the integral of sqrt(I).

*Revealing.* Give the sites independent exponential clocks of rate 1 and reveal tau_x when the clock of x rings, up to time log(1/k). The revealed set is then J. At time s let W be the unrevealed set, rho the revealed labels, and use Lemma 2 for the tau-process with derivative in a^. Put Phi(s) = E sum_{z in W} D_z(rho)^2. At s = 0, D_z = P(z in A, origin in U) <= u_t(z), so Phi(0) <= S(t).
Since each refreshed or initial label is Bernoulli with parameter in [k/2, 1-k/2], independently given the types, k/4 <= v_z(rho) <= 1/4. The chain rule gives I' = E sum_{y in W} D_y^2/v_y <= (4/k) Phi.

*Growth of Phi.* Suppose y is revealed with value b. With g = c_zy/v_y: m_z(rho,b) = m_z - g (b - m_y), so D_z(rho,b) = D_z - g'(b - m_y) + g D_y, and

    E_b D_z(rho,b)^2 = (D_z + g D_y)^2 + (g')^2 v_y.

The matrix c = (c_zy), zero on the diagonal, has nonnegative entries, and diag(v) - c is a covariance matrix. So <x, c x> <= |x|^2/4 for all x, and by Perron-Frobenius the norm of c is at most 1/4; thus sum_z c_zy^2 <= 1/16. Also |v_y'| <= D_y, so by Lemma 2
(g')^2 v_y <= 2 (c_zy')^2/v_y + 2 c_zy^2 D_y^2/v_y^3 <= 8 c_zy D_z D_y/v_y + 2 c_zy^2 D_y^2/v_y^3.
Sum over z != y in W:
- sum 2 g D_z D_y + 8 c_zy D_z D_y/v_y <= 10 (4/k)(1/4) |D|^2 = (10/k) |D|^2,
- sum g^2 D_y^2 <= (1/k^2) |D|^2,
- sum 2 c_zy^2 D_y^2/v_y^3 <= (8/k^3) |D|^2.
For k <= 1/4 the sum of the three constants is at most 9/k^3. So Phi' <= (9/k^3) Phi, Phi(s) <= S(t) e^{9s/k^3}, and
I <= (4/k)(k^3/9) k^{-9/k^3} S(t) <= k^{-9/k^3} S(t). The distance is at most (1/2)(2/3) sqrt(I). QED

### Step 2: from interior starts to deterministic starts
**Lemma 3.** Let F be a product of affine functions that are nonnegative on [0,1]. If |F(x) - 1| <= e for x = 1/4, 1/2, 3/4 with e <= 1/100, then |F(0) - 1| <= 40 e and |F(1) - 1| <= 40 e.
Proof. F(1/2) > 0, so F(1/2 + x) = F(1/2) prod_i (1 + r_i x) with |r_i| <= 2. From F(1/4)F(3/4)/F(1/2)^2 = prod(1 - r_i^2/16) we get sum r_i^2/16 <= 2 log((1+e)/(1-e)) <= 4.02 e, so R = sum r_i^2 <= 64.4 e < 1. From |log(1+y) - y| <= y^2 for |y| <= 1/2 and x = 1/4: |sum r_i|/4 <= 2.01 e + R/16, so |sum r_i| <= 24.2 e. All |r_i|/2 <= 1/2, so for x = -1/2 and 1/2: |log F(1/2+x) - log F(1/2)| <= |sum r_i|/2 + R/4 <= 28.2 e. So |log F(0)|, |log F(1)| <= 29.3 e, which gives the claim. QED

**End of the proof.** Let eta be a deterministic start, U = {eta = 1}, and P_{a,b} the law from independent labels with parameter a on U and b on V\U. So P_{1,0} = P_eta^t. Let mu = P_{1/2,1/2}; it does not depend on eta and is positive everywhere. Put L_{a,b} = dP_{a,b}/dmu. By Step 1, E_mu |L_{a,b} - 1| <= 2 e0 at the 8 other points of the grid {1/4,1/2,3/4}^2. For e > 0 let B be the event that |L_{a,b} - 1| > e at some grid point; mu(B) <= 16 e0/e.
Let sigma be outside B and 40 e <= 1/100. By Lemma 1, L_{a,b}(sigma) is a product of nonnegative affine functions in a for fixed b, and in b for fixed a. Lemma 3 in a gives |L_{1,b} - 1| <= 40 e for b = 1/4, 1/2, 3/4. Lemma 3 in b gives |L_{1,0} - 1| <= 1600 e. So

    TV(P_eta^t, mu) = E_mu (1 - L_{1,0})_+ <= 1600 e + 16 e0/e.

With e = sqrt(e0)/10 this is 320 sqrt(e0), if e <= 1/4000. Otherwise sqrt(e0) > 1/400 and 400 sqrt(e0) > 1. In all cases TV(P_eta^t, mu) <= 400 sqrt(e0). So dbar(t) <= 800 sqrt(M) S(t)^{1/4} <= 800 k^{-9/(4k^3)} S(t)^{1/4}. QED

## Proof of Corollary 3
S(t*) = 1 for n >= 2. S(t* - s) >= e^{2 lambda s} with Theorem 1(a), and S(t* + s) <= e^{-2 lambda s} with Theorem 2, give the two bounds and |t_mix(eps) - t*| <= C(q,eps)/lambda.
If lambda t_mix(1/4) -> infinity, then lambda t* -> infinity and t_mix(eps)/t* -> 1 for every eps. Conversely, if lambda t_mix(1/4) <= K along a subsequence, Theorem 1(c) gives t_mix(eps) >= log(1/(2 eps))/lambda >= (log(1/(2 eps))/K) t_mix(1/4). For small eps the ratio stays above 2, so there is no cutoff. QED

## Scope
- The power 1/4 and C(q) are not optimized. The loss in the power comes only from Step 2, and the size of C(q) from Step 1. In check.py the ratio dbar(t)/sqrt(S(t)) stays below 1.5; it can be larger when the densities are closer to 0 or 1.
- C(q) grows very fast as q -> 0. Cutoff with densities equal or close to 0 or 1 is not covered.

## What check.py covers
Exact matrix exponentials: Theorem 1(a),(c) for all pairs of starts; Lemma 2 for all J, all values and all pairs; Newton inequalities for Lemma 1; the growth constant of Phi; Lemma 3 on random products; the examples. Theorem 2 itself is not tested at its constant, which is far above 1 for such small n; the observed maximum of dbar/sqrt(S) is printed.
