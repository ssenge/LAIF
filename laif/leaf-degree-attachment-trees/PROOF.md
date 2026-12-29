# Trees grown by leaf-degree attachment: exact joint law and degree tail

Numbers in square brackets refer to the list at the end. Labels: PROVED (written proof here, using named standard theorems), COMPUTED (supports the text, not part of a proof), HEURISTIC, OPEN.

## 0. Model and notation

A leaf is a vertex with exactly one neighbour. The leaf degree l of a vertex is the number of its neighbours that are leaves. The model of [1], called leaf-PA(a) there, grows a tree by one vertex per step. The new vertex is joined to one existing vertex, chosen with probability proportional to l + a, where a > 0 is fixed. n_k and m_l are the limit fractions of vertices with degree k and leaf degree l.

From [1]:
- p. 18: "Here we analyze a leaf-based PA mechanism with attachment probability proportional to l + a, where l is the leaf degree of the target vertex and a > 0. (In contrast with delta in PA(delta), the shift a cannot be negative, since leaf degree can be zero)."
- p. 3-4: "A leaf is a vertex of degree one"; the leaf degree l_i "is the number of leaves among its neighbors"; "For any vertex i, 0 <= l_i < k_i, with the exception of the central vertex in a star graph, for which k_i = l_i = N - 1."
- p. 4, an assumption of [1]: "we argue that N_k and M_l are self-averaging random variables".
- p. 6-7: "We conjecture that in leaf-PA(a), the degree distribution is also powerlaw with the same tail exponent as the leaf degree distribution, at least within the regime gamma in (2, 3]."
- p. 21, caption of Fig. 7 (a = 1): "The degree distribution (n_k)_{k>=1} appears to also be consistent with a stretched exponential form."
- p. 27: "Analytically, we neither have the leaf degree distribution (m_l) for PA(delta) nor the ordinary degree distribution (n_k)_{k>=1} for leaf-PA(a), but we conjecture that they are powerlaw-tailed".
- p. 29-30: "Analytical tractability for the exact leaf degree distribution is more challenging in regime a < 1".

The normaliser is K = N_1 + aN for a tree with N vertices and N_1 leaves. Start: one vertex, or any fixed finite tree. From one vertex the tree with 3 vertices is always the path.

**Notation.** n1 = leaf fraction, theta = n1 + a = 1/2 + sqrt(a^2 + 1/4), so **theta^2 = theta + a^2**.
(K,L) is the Markov chain on pairs (k,l), started at (1,0), with

 (k,l) -> (k+1,l+1) at rate l + a, and (k,l) -> (k,l-1) at rate a l.

B_t = K_t - 1 counts the births. T is an independent Exp(theta) time.

 y_c = (1+a)^2/(4a), kappa0 = (1+a)(a-1)/(4a), theta' = theta - a(a-1)/2, rho = 1 - a, s = theta/(1-a).

## 1. Limit law [PROVED]

**Theorem 1.** Start from any finite tree. Almost surely, for all (k,l) at once, the fraction of vertices with degree k and leaf degree l converges to p(k,l) = P(K_T = k, L_T = l). The convergence also holds in total variation, and in mean. p is the unique summable solution of

 (theta + l + a + a l) p(k,l) = (l-1+a) p(k-1,l-1) + a(l+1) p(k,l+1) + theta 1{(k,l)=(1,0)}.

*Proof.*
(i) Blocks. A tree with 1 or 2 vertices becomes the path with 3 vertices, which is one block (2,2) in the sense below; so assume at least 3 vertices. Then each leaf has exactly one neighbour, and that neighbour is not a leaf. So the vertex set is the disjoint union of blocks, one block per nonleaf vertex v, made of v and its l_v leaf neighbours. Describe a block by (k_v, l_v). Attachment to v: (k,l) -> (k+1,l+1), weight l + a. Attachment to one of the l leaves (leaf degree 0, weight a each): v goes to (k,l-1), and the leaf becomes a nonleaf vertex of degree 2 with one leaf neighbour, i.e. a new block (2,1). No other block changes. This is exact; there is no exceptional root.

(ii) Continuous time. Give each vertex an independent exponential clock with its current rate l + a. The jump chain is the model (total rate K). Blocks evolve independently, each new block starts at (2,1). So the blocks form a Crump-Mode-Jagers (CMJ) process, that is, a branching process in which every individual gives birth at random times of its own life, independently of the others. An individual is a block, it never dies, and it gives birth at the times when its l goes down.

(iii) Malthusian parameter (the growth rate alpha of the process). For a block started at l = 1, d/dt E l_t = (1-a) E l_t + a. For alpha > max(0, 1-a),

 int e^{-alpha t} E l_t dt = (alpha + a)/(alpha(alpha + a - 1)).

The reproduction intensity is a E l_t, so the Malthusian equation is a(alpha + a) = alpha(alpha + a - 1), i.e. alpha^2 - alpha - a^2 = 0, i.e. **alpha = theta**. Since theta > 1 > 1 - a, the reproduction transform is finite at some beta < theta. The reproduction measure has a density, so it is non-lattice. Every block has infinitely many children a.s. (l is refilled at rate >= a), so there is no extinction and the process is infinite. Means are finite for each t, so there is no explosion.

(iv) Counting. A characteristic phi(t) is a nonnegative random function of the age t of an individual, determined by its own life; Z^phi_t is the sum of the characteristics of all individuals present at time t, Z_t their number, nu the number of children of one individual, Xi its birth point process, mu = E Xi. Nerman's theorem ([3], Theorem 6.3) in the form given in [4], (A1)-(A6) and (5.5):

 (A1) mu{0} < 1; (A2) mu is not concentrated on a lattice hZ; (A3) E nu > 1, and nu >= 1 a.s.; (A4) there is a real alpha with int e^{-alpha t} mu(dt) = 1; (A5) int e^{-beta t} mu(dt) < infinity for some beta < alpha; (A6) sup_t e^{-beta t} phi(t) has finite expectation for some beta < alpha.

 Then Z^phi_t/Z_t -> alpha int e^{-alpha t} E phi(t) dt a.s.

 By (iii), (A1)-(A5) hold (mu has a density, nu = infinity a.s.). No x log x condition is needed. We divide two such limits.

 Take phi = 1{block in state (k,l)} (bounded) and psi = 1 + l_t. For psi: sup_t e^{-beta t}(1 + l_t) <= 2 + int e^{-beta t} dB_t, whose mean is 2 + int e^{-beta t}(E l_t + a) dt < infinity for beta in (max(0,1-a), theta). Z^psi is the total number of vertices. By (iii) at alpha = theta, a int e^{-theta t} E l_t dt = 1, so theta int e^{-theta t} E psi dt = 1 + theta/a.

 Hence the nonleaf vertices in state (k,l) have limit fraction (a/(a+theta)) P_{(2,1)}((K_T,L_T) = (k,l)).

 The leaves have total fraction (theta/a)/(1 + theta/a) = theta/(a+theta) = theta - a = n1 (use theta^2 = theta + a^2).

 The chain from (1,0) stays there until Exp(a), then is at (2,1). T comes first with probability theta/(a+theta), otherwise T is memoryless. So the two pieces together are exactly p.

(v) Initial tree. The start is a finite set of blocks. A clan (a block together with all blocks descending from it) started from l >= 2 is the clan started from l = 1 conditioned on the positive-probability event that the first l-1 events are births in the ancestor; an a.s. statement survives such conditioning. A clan from l = 0 waits for its first birth and is then a clan from l = 1. Each clan has the same limit ratio and Z^psi -> infinity, so the sum over finitely many clans has it too. A wrong degree offset touches only the finitely many ancestors.

(vi) p sums to 1, so convergence of all entries gives total variation (Scheffe). Fractions are bounded, so means converge. The recursion is the resolvent equation theta p = p Q + theta delta. Uniqueness: the difference d of two summable solutions solves the homogeneous recursion. Suppose d(k-1,.) = 0 (true for k = 1). Then (theta + l + a + a l) d(k,l) = a(l+1) d(k,l+1), so d(k,.) is zero or its ratio of consecutive terms tends to (1+a)/a > 1, which is not summable. Induct on k. []

**Consequence.** The rate equation (73) of [1] with the value (75) of n1, and the asserted concentration of N_k/N, M_l/N and N_1/N, are theorems for every a > 0.

**Leaf-degree law, all a > 0 [PROVED].** L is a linear birth-death process with immigration (birth 1, death a, immigration a, start 0), so L_t is negative binomial (Kendall): P(L_t = l) = Gamma(l+a)/(Gamma(a) l!) (1-q)^a q^l, with q = (1-e^{-rho t})/(1 - a e^{-rho t}) (a != 1) and q = t/(1+t) (a = 1). Therefore

 **m_l = theta Gamma(l+a)/(Gamma(a) l!) int_0^inf e^{-theta t} (1-q_t)^a q_t^l dt.**

Laplace/Watson asymptotics of this one integral:
- a < 1: m_l ~ s (1-a)^{-s} Gamma(a+s)/Gamma(a) l^{-1-s}. (With y = 1-q: m_l = Gamma(l+a)/(Gamma(a) l!) s rho^{-s} int_0^1 y^{a+s-1}(1-y)^l (1+ay/rho)^{-1-s} dy.)
- a = 1: m_l = theta int e^{-theta t} t^l (1+t)^{-l-1} dt = theta l! U(l+1,1,theta) ~ sqrt(pi) theta^{3/4} e^{theta/2} l^{-1/4} e^{-2 sqrt(theta l)}.
- a > 1, r = theta/(a-1): m_l ~ Gamma(1+r)/Gamma(a) (1-1/a)^{a-r} l^{a-1-r} a^{-l}.
The exponents are those of [1], (76)-(77); the constants are not given there.

## 2. Degree tail

### 2.1 0 < a < 1: the conjecture, in the full range [PROVED]

**Theorem 2.** For every 0 < a < 1, with s = theta/(1-a),

 **n_k ~ s (1-a)^{-2s} Gamma(a+s)/Gamma(a) k^{-lambda(a)}, lambda(a) = 1 + s = (1+n1)/(1-a).**

Hence n_k/m_k -> (1-a)^{-s}. The degree and leaf-degree exponents agree for all a in (0,1), not only for lambda in (2,3].

*Proof.*
(i) e^{-rho t}L_t minus its mean is an L^2-bounded martingale; by the negative binomial law e^{-rho t}L_t -> W a.s., W ~ Gamma(shape a, scale 1/rho). With M_t = B_t - int_0^t (L_u + a)du, int e^{-rho u}dM_u is L^2-bounded, so e^{-rho t}M_t -> 0 (Kronecker) and V_t := e^{-rho t}B_t -> V = W/rho > 0 a.s. In particular L_t/B_t -> rho.
(ii) sup_t E V_t^m < infinity for every m: the factorial moments of L_t are `(a)_m (q/(1-q))^m` = O(e^{m rho t}). `[M]_t = B_t`, so Burkholder-Davis-Gundy gives, for `x = ||B_t||_m`, x <= C e^{rho t} + C(1 + x^{1/2}), hence x = O(e^{rho t}) (x is finite since B is dominated by a Yule process with immigration).
(iii) For any r > 0 let T_r ~ Exp(r). Substituting u = j e^{-rho t}, j^{r/rho} P(B_{T_r} >= j) = (r/rho) int_0^j u^{r/rho-1} P(V_{t(u)} >= u) du, bounded in j by (ii).
(iv) Let sigma_k be the time when K reaches k. Then E e^{-r sigma_k} = P(B_{T_r} >= k-1) = O(k^{-r/rho}) for every r, so k^s e^{-theta sigma_k} is bounded in every L^p. By (i) it tends a.s. to V^s.
(v) n_k = theta E int_{sigma_k}^{sigma_{k+1}} e^{-theta t}dt = theta E[e^{-theta sigma_k} h(L_{sigma_k})], where h(l) is the mean time to the next birth or killing from l. h(l) = (1 + a l h(l-1))/(theta + a + l(1+a)), so h <= 1/a and l h(l) -> 1. With L_{sigma_k}/k -> rho, k h(L_{sigma_k}) -> 1/rho a.s.
(vi) Domination: at every jump the probability of a birth is >= 1/(1+a) > 1/2, so the number of deaths before the (k-1)-th birth is dominated by a sum of k-1 geometric variables of mean a < 1. So P(L_{sigma_k} < eps k) <= e^{-ck} for eps < 1-a. Off this event k h(L_{sigma_k}) is bounded, on it k h <= k/a. So k^{s+1} n_k -> theta E[V^s]/rho = s E V^s, and E V^s = rho^{-2s} Gamma(a+s)/Gamma(a). []

### 2.2 Exact generating function [PROVED]

One immigrant line (birth 1, death a) has progeny function (generating function of the total number of births in the line) x' = y x^2 - (1+a)x + a, x(0) = 1. Put x = -u'/(yu): u'' + (1+a)u' + a y u = 0, u(0) = 1, u'(0) = -y, and E y^{B_t} = exp(a int_0^t (yx-1)) = (e^t u(t))^{-a}. With omega^2 = a(y - y_c):

 **sum_k n_k y^{k-1} = theta int_0^inf e^{-theta' t} Phi(t,y)^{-a} dt, Phi = cos(omega t) + kappa(y) sin(omega t)/omega, kappa(y) = (1+a)/2 - y = kappa0 - omega^2/a.** (G)

**Lemma A.** For t > 0 all zeros of the entire function Phi(t,.) are real, simple and > y_c. (In its proof lambda = omega^2 is a variable, not the exponent lambda(a).)
*Proof.* Let phi(x) = Phi(x,y), lambda = omega^2, phi(t) = 0. Then -phi'' = lambda phi, phi(0) = 1, phi'(0) = kappa0 - lambda/a. Multiply by conj(phi) and integrate: int|phi'|^2 + kappa0 = lambda(int|phi|^2 + 1/a). For a >= 1 kappa0 >= 0, so lambda is real and > 0. Simple: with psi = d phi/d lambda, Lagrange's identity gives psi(t)phi'(t) = 1/a + int phi^2 > 0. [] (This lemma is used for a >= 1 only.)

Phi has order 1/2 in y, so with zeros y_1(t) < y_2(t) < ... Hadamard gives Phi(t,y) = Phi(t,0) prod(1 - y/y_i(t)). So for a >= 1, B_t is a sum of independent negative binomials (index a, parameters 1/y_i(t)).

**Lemma B (t -> infinity).** Phi(t,z)/(kappa0 t) -> sin z/z (a > 1), Phi -> cos z (a = 1), z = omega t, locally uniformly. So omega_1 t -> pi, omega_2 t -> 2pi (a > 1); pi/2, 3pi/2 (a = 1). More precisely omega_1 = pi/(t + 1/kappa0) + O(t^{-4}) for a > 1, omega_1 = pi/(2(t+1)) + O(t^{-4}) for a = 1. And D(t) := -y_1 d_y Phi(t,y_1) ~ (1+a)^2 kappa0 t^3/(8 pi^2) for a > 1, ~ t^2/pi for a = 1.
*Proof.* Hurwitz, tan(omega t) = -omega/kappa(y), and d_y = (a/(2 omega)) d_omega. []

### 2.3 a = 1 and 1 < a < a_c: stretched exponential 1/3 [PROVED]

**a_c** is the only root larger than 1 of **a^3 - 2a^2 - 5a + 2 = 0**: a_c = 2/3 + (2 sqrt(19)/3) cos((1/3) arccos(26/(19 sqrt 19))) = 3.3234042760865. It is the solution of theta = a(a-1)/2, i.e. theta' = 0 (insert into theta^2 = theta + a^2). theta' > 0 for 1 <= a < a_c, theta' < 0 for a > a_c. (The cubic is -4 at a = 1, decreases, then increases, so there is one root > 1.)

**Theorem 3.** (a = 1; here theta = g = (1+sqrt5)/2)

 **n_k ~ 2 theta e^theta sqrt(pi/3) k^{-1/2} exp(-3 (pi theta/4)^{2/3} k^{1/3}).**

**Theorem 4.** (1 < a < a_c)

 **n_k ~ C y_c^{-k} k^{-5/6} exp(-3 (pi theta'/(1+a))^{2/3} k^{1/3}), y_c = (1+a)^2/(4a),**

 C = (theta y_c/Gamma(a)) (theta'/kappa0)^a e^{theta'/kappa0} sqrt(2pi/(3 theta')) (8 pi^2/((1+a)^2 theta'))^{1/6}.

*Proof of both.* Let j = k-1 and c_j(t) = [y^j] Phi(t,y)^{-a} >= 0, so n_k = theta int e^{-theta' t} c_j(t)dt, and P(B_t = j) = e^{(theta-theta')t} c_j(t).
(i) t <= eps k^{1/3} =: S. B_t is nondecreasing in t, so P(B_t = j) <= r^{-j} E r^{B_S} for r > 1. Choose r by omega_r = omega_1(S)/2: r^{-j} <= y_c^{-j} exp(-c k^{1/3}/eps^2), and Phi(S,r) is bounded below (Lemma B), so E r^{B_S} <= C e^{C eps k^{1/3}}. Negligible for small eps.
(ii) t >= k^{1/3}/eps: c_j(t) <= y_c^{-j} Phi(t,y_c)^{-a} = y_c^{-j}(1+kappa0 t)^{-a} <= y_c^{-j}; the factor e^{-theta' t} makes this negligible for small eps.
(iii) t = x k^{1/3}, eps <= x <= 1/eps. Phi^{-a} = (1-y/y_1)^{-a} H_t(y), H_t has nonnegative coefficients h_i and radius y_2. So c_j y_1^j = sum_{i<=j} h_i y_1^i Gamma(j-i+a)/(Gamma(a)(j-i)!). Fix delta in (0,1). The Gamma ratio Gamma(m+a)/m! is nondecreasing in m (a >= 1), so for i <= delta j it lies between (1-delta)^{a-1}(1+o(1)) j^{a-1} and (1+o(1)) j^{a-1}. For the part i > delta j take r between y_1 and y_2 with omega_r = 1.4 omega_1: it is <= (y_1/r)^{delta j} H_t(r) <= e^{-c delta k^{1/3}} O(H_t(y_1)). Let first k -> infinity, uniformly in x, and then delta -> 0. Hence, uniformly in x,
  c_j(t) = (1+o(1)) (j^{a-1}/Gamma(a)) y_1(t)^{-j} D(t)^{-a}.
(iv) By Lemma B, y_1^{-j} = y_c^{-j} exp(-j b/tau^2 + O(j t^{-4})), with b = pi^2/(a y_c) = 4pi^2/(1+a)^2, tau = t + 1/kappa0 for a > 1; b = pi^2/4, tau = t+1 for a = 1. The error is O(k^{-1/3}).
(v) Laplace's method for exp(-theta' tau - j b/tau^2): saddle tau_0 = (2bk/theta')^{1/3}, value (3/2) theta' tau_0, second derivative 3 theta'/tau_0. The shift gives e^{theta'/kappa0} (resp. e^theta). Inserting D(tau_0) gives the constants; for a > 1 use (1+a)^2 kappa0 tau_0^3/(8pi^2) = k kappa0/theta'. []

**Not continuous at a = 1.** As a -> 1+ the constant c in exp(-c k^{1/3}) tends to 3(pi theta/2)^{2/3}, at a = 1 it is 3(pi theta/4)^{2/3}. Reason: kappa0 = 0 changes the first zero of Phi from omega t = pi to pi/2.

**Exact integral for a = 1, 2, 3 (derivation in outline; used only as a check).** For n_k = (1/(2 pi i)) contour int F(y) y^{-k} dy, F the function (G), move the contour onto the cut [y_c, infinity). For y = y_c + w^2/a on the cut write Phi = R sin(wt + phi) with R^2 = 1 + kappa^2/w^2, phi = arccot(kappa/w) in (0,pi), kappa = kappa0 - w^2/a. The two boundary values of F differ by the residues at the zeros t = (m pi - phi)/w, m >= 1, which form a geometric series:

 (E) n_k = theta int_{y_c}^inf y^{-k} G_a(w) e^{-theta'(pi-phi)/w} dy, with q = e^{-pi theta'/w},

 G_1 = 1/(Rw(1+q)), G_2 = theta'/((Rw)^2(1-q)), G_3 = (theta'^2+w^2)/(2(Rw)^3(1+q)).

### 2.4 a = a_c [PROVED]

**Theorem 5.** At a = a_c: **n_k ~ (theta y_c Gamma(a/2)/(2 sqrt(pi))) kappa0^{-a} ((1+a)/2)^{a-1} y_c^{-k} k^{-(a+1)/2}.**
*Proof.* theta' = 0. By Lemma A, Phi(t,y) != 0 for y off [y_c,inf) and also at y_c, so (G) continues analytically to C \ [y_c,inf): put omega = i nu, Re nu > 0; Phi grows like (1+kappa/nu)e^{nu t}/2. (kappa + nu = 0 means -y = r_-(y) in the notation of 2.5, so y^2 - y = 0, y in {0,1}; but there -y = r_-(y) fails for a > 1, since r_-(0) = -(1+a), r_-(1) = -a.) Near y_c put Phi = R sinh(nu t + phi), R sinh phi = 1, R cosh phi = kappa/nu, phi = artanh(nu/kappa), R^2 = kappa^2/nu^2 - 1. Then

 int Phi^{-a}dt = R^{-a} nu^{-1} int_phi^inf sinh^{-a}(w)dw,

 int_phi^inf sinh^{-a} = M + phi^{1-a} (power series in phi^2), M = Gamma((1-a)/2)Gamma(a/2)/(2 sqrt(pi)) (a is not an odd integer).

 (Path rotation is allowed: sinh has zeros only on i pi Z.) R^{-a}nu^{-1}phi^{1-a} is analytic and even in nu, i.e. analytic in y at y_c. So near y_c

 F(y) = analytic + theta M kappa^{-a} (1-nu^2/kappa^2)^{-a/2} (a(y_c - y))^{(a-1)/2}.

 Singularity analysis (Flajolet-Odlyzko transfer): Gamma((1-a)/2) in M cancels against 1/Gamma(-(a-1)/2), and a y_c = ((1+a)/2)^2. []

**Corollary (age at a_c).** Let a = a_c, and let Y have Laplace transform (lambda here is not the exponent lambda(a)) E e^{-lambda^2 Y} = (lambda/sinh lambda)^a, f its density, C_0 = a y_c = ((1+a)/2)^2. Given K_T = k, T/sqrt(k) converges in law; the limit has density proportional to x^{-a-2} f(1/(C_0 x^2)) on x > 0.
*Proof.* theta' = 0, so P(T in dt, K_T = k) = theta c_j(t)dt, j = k-1. Put t = x sqrt(j). By 2.2, c_j(t) = y_c^{-j} Phi(t,y_c)^{-a} P(S = j), with S a sum of independent negative binomials of index a and parameters p_i = y_c/y_i(t). By Lemma B, applied near y_c, E e^{iuS/j} = (Phi(t,y_c)/Phi(t,y_c e^{iu/j}))^a tends to (lambda/sinh lambda)^a with lambda^2 = -iu C_0 x^2, i.e. S/j -> C_0 x^2 Y in law. The first factor alone gives |E e^{iuS/j}| <= C(1+|u|)^{-a} for |u| <= pi j, because 1 - p_1 is of order 1/j; a > 1, so Fourier inversion with dominated convergence gives j P(S = j) -> f(1/(C_0x^2))/(C_0x^2). With Phi(t,y_c) ~ kappa0 x sqrt(j), the density of T/sqrt(j) on {K_T = k}, multiplied by y_c^j j^{(a+1)/2}, converges for each x to h(x) = theta kappa0^{-a} x^{-a-2} f(1/(C_0x^2))/C_0. Its integral is (theta/2) kappa0^{-a} C_0^{(a-1)/2} E Y^{(a-1)/2}, and E Y^{(a-1)/2} = Gamma(a/2)/sqrt(pi) (analytic continuation in q of Gamma(q) E Y^{-q} = 2 int_0^inf lambda^{2q-1+a} sinh^{-a}(lambda) d lambda to q = (1-a)/2). This is the constant of Theorem 5, so no mass is lost, and Scheffe's lemma gives the claim. []

### 2.5 a > a_c [PROVED]

**Theorem 6.** With X = 1 + theta/a, **y_p = X(1+a-X)/a**, D = 1+a-2X > 0, A = (1+a-X)(a-X)/(aD) > 0:

 **n_k = (theta D/(a^2 A^a)) y_p^{-k} (1 + O(e^{-ck})), 1 < y_p < y_c.**

*Proof.* For y off [y_c,inf) let r_+-(y) = (-(1+a) +- sqrt((1+a)^2 - 4ay))/2, principal root. u = A(y)e^{r_+ t} + (1-A(y))e^{r_- t}, A = (-y-r_-)/(r_+-r_-). A(y) != 0 for every such y: A(y) = 0 means r_-(y) = -y, so -y solves r^2+(1+a)r+ay = 0, i.e. y in {0,1}; but r_-(0) = -(1+a) and r_-(1) = -a, not 0 and -1. So by Lemma A and local uniformity F(y) = theta A(y)^{-a}/(theta + a + a r_+(y)) + (function analytic where Re(theta + a + a r_+ + sqrt(...)) > 0). Since Re sqrt(z) >= sqrt(m) for Re z >= m > 0, Re r_+(y) >= r_+(|y|), with equality only for y = |y|. So on |y| <= y_p + eps the only zero of theta + a + a r_+(y) is where r_+ = -X, i.e. y = y_p; this needs X < (1+a)/2, i.e. theta' < 0. There r_+' = -a/D, so the pole is simple with the stated residue. X < (1+a)/2 < a gives A > 0. []

**What changes at a_c [PROVED].** Below a_c the radius of convergence is the critical point y_c of the progeny function, independent of theta, and n_k y_c^k has the factor exp(-c k^{1/3}). c -> 0 as a -> a_c-. Above a_c it is a killing pole (a pole caused by the stopping rate theta) y_p < y_c, and the exponential is pure. y_p and y_c meet at a_c, where the slopes also agree (y_c - y_p = (theta')^2/a^3). For a -> infinity y_p -> 2, the random recursive tree value 2^{-k}.

 Law of the age T given K_T = k (T = time since birth in CMJ time):

 T/log k -> 1/(1-a) for a < 1; T/k^{1/3} -> (2b/theta')^{1/3} for 1 <= a < a_c (b as in 2.3(iv)); T/k -> D/(a^2 y_p) for a > a_c; all in probability. (a < 1: e^{-rho T}k is tight by 2.1. Middle: Laplace step. a > a_c: E[e^{-zT/k}; K_T = k] is Theorem 6 with killing rate theta + z/k, and d log y_p/d theta = D/(a^2 y_p).) At a_c the scale is sqrt(k), by the corollary in 2.4.

 The leaf degree has no transition at a_c: its tail (Sec. 1) is one formula for all a > 1. For every a > 1 the degree tail is exponentially fatter: y_c < a.

## 3. Comparison with [1]

1. The conjecture (p. 6-7, 27) is correct and holds for all 0 < a < 1. The amplitudes differ by the factor (1-a)^{-s}. For exponents above 3 the convergence in k is slow, which fits the numerical agreement reported in [1] for exponents in (2,3].
2. At a = 1 the logarithm of the degree tail grows like k^{1/3}, that of the leaf-degree tail like l^{1/2}. For 1 < a < a_c the exponential degree tail carries the extra factor exp(-c k^{1/3}); this factor disappears at a_c.
3. Amplitude in (70) of [1]: the exact value is C = sqrt(pi) g^{3/4} e^{g/2} = 5.7104 (g = golden ratio); the rough estimate in [1], made for a figure, is 5.3. The method used there does not fix C, as [1] says. The effective amplitude m_l l^{1/4} e^{2 sqrt(gl)} is 4.67, 4.85, 5.10, 5.23, 5.56 at l = 20, 30, 60, 100, 1000, so an estimate at visible l comes out lower.
4. For a < 1 the leaf-degree law has the same explicit integral as for a >= 1 (Section 1).
5. (B7) of [1], maximal leaf degree for a > 1: the criterion (B1) with the tail (76) (m_l ~ const l^{-lambda} a^{-l}, where for a > 1 lambda = 2 - a + (1+n1)/(a-1) = 1 + theta/(a-1) - a, by (77)) gives l log a + lambda log l = log N, hence l_max ~ log N/log a - (lambda/log a) log log N; in (B7) the factor 1/log a of the second term is missing. This concerns the criterion only; it is not a theorem on the maximum.
6. The formulas (56)-(62), (73)-(79), (B5), (B6) of [1] agree with the results here.

HEURISTIC (criterion N sum_{k >= k_max} n_k ~ 1, not proved): k_max ~ 16 (log N)^3/(27 pi^2 g^2) at a = 1, against (log N)^2/(4g) for the leaf degree.

## 4. What is standard, what was known, what is added

**Standard.** CMJ processes and Nerman's theorem [3], and their use for local statistics of random trees [4]; the negative binomial law of a birth-death process with immigration (Kendall); the linearisation of a Riccati equation; Hadamard products; singularity analysis; Laplace's method. Theorem 1 is an application of the general theory once the blocks are seen. Theorem 2 is a growing birth process stopped at an exponential time.

**Joint description.** The joint distribution of degree and leaf degree, with a closed two-index recursion, was introduced in [2] (which notes a similar quantity in earlier work on complete redirection) and worked out there for attachment proportional to the degree, for uniform attachment and for a redirection model. For the rate l + a, [2] states that no closed recurrence for n_k exists and continues (Section V): "Yet we anticipate that the joint distribution n_{k,l} would be tractable, from which n_k could be obtained", naming a = 1 and a = 1 - 1/sqrt 3 as cases of interest. It gives no result for this model. The recursion in Theorem 1 is of the type used in [2].

**Known in form: Theorems 3 to 6.** The tail y_c^{-k} k^{-5/6} exp(-c k^{1/3}) and a transition between three cases are known for trees and lattice paths weighted by their height. There the size plays the role of k, and the height plays the role of the time t here; the factor e^{-theta' t} is the height weight.
- Dyck paths (lattice paths with steps up and down that stay above the axis) of length 2n weighted by y^h, h the height (y < 1 is understood): the sum behaves like B 4^n mu_1^{n^{1/3}} n^{-5/6}, with B and mu_1 known functions of y [6], as quoted in [7], eq. (7). For one related count the constant is recorded in [8]: ((4 pi)^{5/6} (log 2)^{1/3}/sqrt 3) 4^n exp(-3(pi log 2/2)^{2/3} n^{1/3}) n^{-5/6}, attributed there to a preprint of 2024 and to [6]. It has the shape of Theorem 4, with 3(pi theta'/(1+a))^{2/3} in the place of 3(pi log 2/2)^{2/3}.
- Planar trees of size N weighted by e^{-mu h} for every real mu, h the height [5]: asymptotics of the total weight, with a transition at mu = 0. The three cases correspond to theta' > 0, = 0, < 0 here. A further preprint [9] treats weights that depend on the size.
- A stretched exponential with k^{1/2} at a critical point between a power law and an exponential law is known for networks with node deletion [10].

**Added here.** The proof of the conjecture of [1] in the full range, the joint law and the degree law of this model, all constants (including the index a, which changes the intermediate powers but not the final k^{-5/6}), the value a_c, and the different exponents 1/3 and 1/2 of degree and leaf degree at a = 1.

**Reading depth.** [1]: Sections 1, 4, 5 and Appendices B.2 and F. [4]: Section 5 up to the statement used. [7], [8]: the passages quoted. [3] was not opened; its theorem is taken from [4]. [5], [6], [9], [10] are known to us only from abstracts, summaries and the quotations in [7] and [8]; the constants there were not compared with ours. [2]: arXiv version 1, Sections I, II, V and Appendix D in the parts on the recursion, the leaf-degree tail and the degree distribution; the published version was not compared.

## 5. Checks [COMPUTED] (sim/check.py)

- Enumeration of all trees in exact fractions, a = 1/2, 1, 3: the law of the full (k,l) profile equals that of the block process for N = 3..7. E N_1/N at N = 2000: 0.707128, 0.618077, 0.541397; limits 0.707107, 0.618034, 0.541381.
- n_k from the recursion of Theorem 1 divided by the tail formula at k = 3200: 0.9902 (a = 0.3), 0.9721 (a = 1 - 1/sqrt 3), 1.045 (a = 1), 0.953 (a = 2), 1.046 (a = 3), 0.9961 (a = a_c), 1.00000 (a = 5 and 8).
- The integral (E) equals the recursion to 12 digits at k = 5, 100, 3200. (E) divided by the tail formula, minus 1:

| k | a = 1 | a = 2 | a = 3 |
|---|---|---|---|
| 3200 | 4.5e-2 | -4.7e-2 | 4.6e-2 |
| 10^4 | 3.1e-2 | -6.9e-3 | 2.7e-2 |
| 10^9 | 6.7e-4 | 1.0e-3 | 4.1e-4 |
| 10^12 | 6.7e-5 | 1.1e-4 | 4.1e-5 |

 The error falls like k^{-1/3}, the order expected from the proof.

- The single-pole form of c_j(t) in 2.3(iii), taken by itself, converges slowly: at a = 3, k = 3200 the recursion is 37 percent below it. This is an error of that intermediate step only; at this k it nearly cancels against the error of Laplace's method.
- The leaf-degree integral satisfies (73) of [1] to 1e-11. m_1000 divided by its tail formula: 0.995, 0.973, 0.993, 1.009 for a = 0.3, 1, 2, 5.
- One simulated tree, a = 1, N = 200000: seven entries of p agree to within 6e-4.

## 6. OPEN

- Maximum degree of the finite tree (needs bounds uniform in k ~ k_max(N)).
- Gaussian fluctuations of the counts ((5)-(6) of [1] for this model); candidate tool: CMJ central limit theorems.

## References
- [1] Statistics of leaves in growing random trees. J. Stat. Mech. (2026) 023210, doi 10.1088/1742-5468/ae3a6a. arXiv 2511.04085.
- [2] Leaves of preferential attachment trees. J. Phys. A: Math. Theor. (2026), doi 10.1088/1751-8121/ae5bd7. arXiv 2602.01021.
- [3] On the convergence of supercritical general (C-M-J) branching processes. Z. Wahrsch. Verw. Gebiete 57, 365 (1981).
- [4] Fringe trees, Crump-Mode-Jagers branching processes and m-ary search trees. Probab. Surveys 14, 53 (2017), doi 10.1214/16-PS272.
- [5] Trees with exponential height dependent weight. Probab. Theory Relat. Fields 186, 999 (2023), doi 10.1007/s00440-023-01188-7. arXiv 2112.06570.
- [6] Analysis of series expansions for non-algebraic singularities. J. Phys. A: Math. Theor. 48, 045209 (2015), doi 10.1088/1751-8113/48/4/045209. arXiv 1405.5327.
- [7] On 1324-avoiding permutations. Adv. Appl. Math. 64, 50 (2015).
- [8] On-Line Encyclopedia of Integer Sequences, A287709.
- [9] On exponentially height-penalized random trees. Preprint (2025), arXiv 2512.17747.
- [10] Phase transition in evolving networks that combine preferential attachment and random node deletion. J. Stat. Mech. (2025) 013401, doi 10.1088/1742-5468/ad99c7.
