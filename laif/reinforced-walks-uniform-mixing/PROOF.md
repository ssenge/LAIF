# Step-reinforced random walks: mixing at rate (1-alpha)n on every finite group, with explicit constants

Labels: PROVED (Theorems 1 to 4 and 1', complete proofs below), COMPUTED (`sim/check.py`, support only, no part of a proof), OPEN (Section 7). References in square brackets are listed at the end. Not peer reviewed.

The question is from [1], *Mixing times of step-reinforced random walks*. Its Proposition 1.3 states, for an irreducible and aperiodic walk, ||P(S_n = .) - U||_TV <= C rho^((1-alpha)n) for all n >= 1, with C = C(G,mu) and rho = rho(G,mu,alpha) in (0,1); this is bound (2) there. The text continues: "We believe that the constant ρ in (2) can be chosen to be independent of α ∈ [0, 1)." Theorem 2 below proves this. The question is also posted as [3].

## 1. Setting and results

G is a finite group with |G| >= 2, e its identity, U the uniform law on G (also the matrix with all entries 1/|G|), mu a law on G, Gamma its support, mu_* = min over Gamma of mu. The walk with step law mu is irreducible and aperiodic ([1], Assumption 1.2; kernel P_mu(x,y) = mu(x^-1 y)).

*Walk.* X_1 ~ mu. For m >= 2: with probability 1-alpha, X_m = g_m is a fresh sample of mu; with probability alpha, X_m = X_J with J uniform on {1,...,m-1}. All choices are independent. S_n = X_1 X_2 ... X_n, in this order. alpha is in [0,1).

*Distances.* d_inf(n) = max_g | |G| P(S_n = g) - 1 |. Total variation is at most d_inf(n)/2. t_inf(eps) and t_mix(eps) are the first times after which d_inf, respectively the total variation distance, stays at most eps. The superscript (alpha) shows the reinforcement.

*Contraction numbers.* (R_g f)(x) = f(xg), T = sum_y mu(y) R_y = P_mu, acting on L^2_0(G), the functions with mean zero. ||.|| is the l^2 operator norm there. Put

- kappa_m = 1 - ||T^m||^2, for m >= 1;
- tau = min{ m : ||T^m|| <= 1/2 };
- eta_m = max( kappa_m/(2 + alpha m(m-1)), kappa_m^2/(16(1 + alpha m)) ).

T^m - U, as a matrix on all functions, has absolute row and column sums at most 2 max_x ||P_mu^m(x,.) - U||_TV, so tau <= t_mix^(0)(1/4). If P_mu is normal (mu symmetric, or a class function), then ||T^m|| = lambda_*^m, with lambda_* the largest modulus of an eigenvalue other than the trivial one.

**Theorem 1 (every m).** For all alpha in [0,1), n >= 1 and m >= 1,

    d_inf(n) <= 2|G| exp( - (1-alpha) eta_m n / (1024 m (1+alpha m)) ).

**Theorem 2 (the belief after Proposition 1.3 of [1], with explicit constants).** Let Gamma^m be the set of products of m elements of Gamma and B_m = Gamma^(-m) Gamma^m = {u^-1 v : u,v in Gamma^m}. There is m0 <= log_2|G| such that B_m0 generates G. Let D be the diameter of G for the generating set B_m0 (D <= |G|-1). Then kappa_m0 >= mu_*/(2 m0 D^2) > 0, and for all alpha in [0,1), n >= 1

    d_inf(n) <= 2|G| exp( - c (1-alpha) n ),   c = mu_* / ( 2048 m0^2 (1+m0) (2+m0(m0-1)) D^2 ).

Here c depends on (G,mu) only. In particular (2) of [1] holds with rho independent of alpha, under their basic assumption alone.

**Theorem 3 (comparison with the walk without reinforcement).** There is an absolute constant C (C = 3*10^4 is enough) such that for all G, mu, alpha and 0 < eps < 1

    t_inf^(alpha)(eps) <= C tau (1 + alpha tau)^2 / (1-alpha) * log(2|G|/eps) + 1,   tau <= t_mix^(0)(1/4).

No symmetry, no class function and no atom at the identity is assumed.

**Theorem 4 (alpha < 1/2, total variation).** For alpha < 1/2 and 0 < eps < 1

    t_mix^(alpha)(eps) <= 1 + max( 12288 tau(1+alpha tau) log(4|G|^(1/2)/eps),  8 alpha^2 |Gamma| tau / ((1-2 alpha) eps) ).

*Comparison with [1].*
- Their Theorem 1.6 needs <Gamma Gamma^-1> = G. By their Lemma 4.6 this is equivalent to <Gamma^-1 Gamma> = G, that is, kappa_1 > 0. **If Gamma = {a,b} has two elements and G is not cyclic, the condition always fails**, because <Gamma^-1 Gamma> = <a^-1 b> is cyclic. Example: the transposition (12) and the cycle (1 2 ... d) in S_d, d >= 3 odd. Theorems 1 to 4 cover these walks.
- m = 1 in Theorem 1 gives t_inf <= C log(2|G|/eps)/((1-alpha) kappa_1). For symmetric mu, kappa_1 >= gamma_*, which is their Proposition 1.8 with a worse constant. This case is their method (singular values of single free steps) and is not new.
- For class functions their Proposition 1.7 is better: one factor t_mix^(0) instead of tau(1+alpha tau)^2 log|G|. If mu(e) >= mu_0 > 0, Proposition 1.9 (and [5], Proposition 6.2(iii)) contains Theorem 3 up to constants once alpha is bounded away from 0. Indeed, for 0 < |A| <= |G|/2 put u = |A|/|G|, f = 1_A - u, and let Phi(A) be the chance that the ordinary walk, uniform on A, leaves A in one step. Started from U it is in A at time 0 and outside A at time tau with probability at most tau Phi(A) u. So |A|(1-u-tau Phi(A)) <= <T^tau f, f> <= |A|(1-u)/2, hence Phi(A) >= 1/(4 tau), and Proposition 1.9 gives t_inf^(alpha)(eps) <= 16 C(mu_0) tau^2 log(2|G|/eps)/(1-alpha), while tau(1+alpha tau)^2 >= 4 alpha tau^2.
- Their Remark 4.1 gives, by singular values, d_inf(n) <= |G|(exp(-(1-s)(1-alpha)n/8) + 2exp(-(1-alpha)n/18)) with s = ||T||. If <Gamma Gamma^-1> = G, this is explicit, uniform in alpha, and has much better constants than our case m = 1.
- The proof of their Proposition 1.3 gives a rate that is already uniform for alpha <= alpha_0 < 1. So the new content of Theorem 2 is the range alpha -> 1 for supports with <Gamma Gamma^-1> not equal to G, and the explicit c there, in terms of mu_*, m0 and D.
- Their Propositions 1.7 and 1.8 bound the total variation distance, Theorems 1 to 3 bound d_inf. In the cases of these propositions Theorem 3 is weaker, by (1+alpha tau)^2 and, for class functions, also by log|G|. If P_mu is normal, their Remark 4.1 gives t_inf^(alpha)(eps) <= C tau log(2|G|/eps)/(1-alpha), which is better than Theorem 3: then ||T^m|| = s^m, and 1/(1-s) <= 3 tau (if s <= 1/2 it is at most 2; otherwise s^tau <= 1/2 and log(1/s) <= 2(1-s) give 1/(1-s) <= 2 tau/log 2). So Theorem 3 can gain only if P_mu is not normal. For alpha = 0 it is standard, as d_inf(n) <= |G| ||T^n||.
- For single graphs the truth can be far from Theorem 3. On cycles of odd length L, with steps +1 and -1 and alpha > 1/2, their Theorem 1.4 and Proposition 4.7 give mixing times of order at most L^(1/alpha) for fixed alpha, while Theorem 3 gives order L^6 log L.

## 2. General form

The proof uses only unitarity. Let G be a countable group, mu any law on G, pi a unitary representation on a Hilbert space H, T = sum_y mu(y) pi(y), kappa_m = 1 - ||T^m||^2, and eta_m as above. Allow a more general memory:

- (M) at time m >= 2 the step is a copy with probability alpha_m <= alpha; the copied index J has an arbitrary law q_m on {1,...,m-1} with q_m(i) <= A/(m-1) for all i, where A >= 1 is fixed; a copy gives X_m = Theta_m(X_J).
- The maps Theta_m : G -> G are random, possibly dependent on each other, and the whole sequence (Theta_m) is independent of the coins, indices and fresh samples. (Coins, indices and fresh samples are mutually independent.) Inverted copies as in elephant walks are included.

**Theorem 1'.** For all n, m >= 1

    || E[ pi(X_1) pi(X_2) ... pi(X_n) ] || <= 2 exp( - (1-alpha) eta_m n / (1024 m (1+A alpha m)) ).

*Theorem 1' implies Theorem 1.* Take A = 1, Theta_m = id, pi(g) = R_g on L^2_0(G) with the counting inner product. Then (R_X1 R_X2 ... R_Xn f)(x) = f(x X_1 X_2 ... X_n). For phi = delta_g - 1/|G|, P(S_n = g) - 1/|G| = (E[R_X1 ... R_Xn] phi)(e) = < E[R_X1 ... R_Xn] phi, delta_e - 1/|G| >. Both vectors have norm sqrt(1-1/|G|) <= 1. So | |G|P(S_n=g) - 1 | <= |G| ||E[R_X1 ... R_Xn]||. QED

Other cases: walks on Schreier graphs, and measure-preserving actions of a countable group on a probability space with ||T^m|| < 1 on L^2_0 for some m (for example finitely supported mu with a spectral gap on a compact group). There the theorem gives convergence in L^2 of the starting point, for functions averaged over the walk. Transformations of the copied step are the model of [2].

## 3. Block lemma

**Lemma 1.** Let nu_1,...,nu_m be laws on G with nu_j >= (1-alpha) mu pointwise, T_j = sum_y nu_j(y) pi(y), and A_m = T_1 T_2 ... T_m. Then ||A_m||^2 <= 1 - (1-alpha) eta_m.

*Proof.* Fix a unit vector f. Set f_m = f and f_(j-1) = T_j f_j, so f_0 = A_m f. Let delta_j = ||f_j||^2 - ||f_(j-1)||^2 and delta = sum_j delta_j = 1 - ||A_m f||^2. As the pi(y) are unitary,

    delta_j = sum_y nu_j(y) || pi(y) f_j - T_j f_j ||^2 >= 0.                                   (1)

*Replacing nu_j by mu.* Since mu - nu_j has total mass zero, (T - T_j) f_j = sum_y (mu - nu_j)(y) (pi(y) f_j - T_j f_j). By Cauchy-Schwarz and (1),

    ||(T - T_j) f_j||^2 <= K_j delta_j,   K_j = sum_y (mu-nu_j)(y)^2/nu_j(y) = sum_y mu(y)^2/nu_j(y) - 1.    (2)

The sums run over the support of nu_j, which contains Gamma. From mu <= nu_j/(1-alpha) we get K_j <= K := 1/(1-alpha) - 1 = alpha/(1-alpha).

Let h_j = T^(m-j) f, the path of f under T itself. Then h_m = f and, by telescoping, h_j - f_j = sum_{i=j+1..m} T^(i-j-1) (T - T_i) f_i. As ||T|| <= 1, (2) and Cauchy-Schwarz give

    || h_j - f_j || <= sum_{i>j} sqrt(K delta_i) <= sqrt( K (m-j) delta ),   0 <= j <= m.        (3)

*First bound.* Let kappa_m > 0; otherwise there is nothing to prove. (3) with j = 0 gives ||f_0|| <= ||T^m|| + sqrt(K m delta). Here ||f_0|| = sqrt(1-delta) >= 1-delta and ||T^m|| = sqrt(1-kappa_m) <= 1 - kappa_m/2. Hence kappa_m/2 <= delta + sqrt(K m delta). Either delta >= kappa_m/4, or K m delta >= kappa_m^2/16. In the second case alpha > 0 and delta >= (1-alpha) kappa_m^2/(16 alpha m). In both cases delta >= (1-alpha) kappa_m^2/(16(1+alpha m)).

*Second bound.* Put V(v) = ( sum_y mu(y) ||pi(y) v - T v||^2 )^(1/2). This is the norm of a linear image of v in l^2(mu;H), so it is a seminorm, and V(v)^2 = ||v||^2 - ||Tv||^2 <= ||v||^2. Since h_(j-1) = T h_j,

    sum_{j=1..m} V(h_j)^2 = ||f||^2 - ||T^m f||^2 >= kappa_m.

The mean T f_j minimises c -> sum_y mu(y) ||pi(y) f_j - c||^2. So V(f_j)^2 <= sum_y mu(y) ||pi(y) f_j - T_j f_j||^2 <= delta_j/(1-alpha). With (3), V(h_j)^2 <= 2 V(f_j)^2 + 2 ||h_j - f_j||^2 <= 2 delta_j/(1-alpha) + 2K(m-j) delta. Summing over j,

    kappa_m <= 2 delta/(1-alpha) + K m(m-1) delta = (delta/(1-alpha)) (2 + alpha m(m-1)).

Both bounds hold for every unit f. QED

The group structure, Gamma and mu_* do not enter.

## 4. Structure lemma

Fix 0 <= w < n, N = n-w, and W = {N+1,...,n}. Let b = floor(w/m) and cut the last bm times into blocks B_1,...,B_b of m consecutive times.

A time k in W is *recent* if its step is a copy and its index J_k is > N. Let R be the number of recent times. A block is *free* if it contains no recent time and no index J_k of a recent time k. So later steps in W do not copy from a free block. Freeness depends on coins and indices only, never on the values of steps.

**Lemma 2.** (a) The number of free blocks is at least b - 2R.
(b) Let F be the sigma-field generated by X_1,...,X_N, all maps (Theta_k), the set of recent times, the indices J_k of the recent times, and the steps X_k at all non-recent k in W outside the free blocks. Then every X_k with k outside the free blocks is F-measurable. Given F, the steps in the free blocks are independent, and the one at time k has law

    nu_k = (1-a_k) mu + a_k * law( Theta_k(X_I) ),   I ~ q_k conditioned on {1,...,N},
    a_k = alpha_k q_k([1,N]) / (1 - alpha_k + alpha_k q_k([1,N])) <= alpha_k <= alpha.

In particular nu_k >= (1-alpha) mu.

*Proof.* (a) A recent time spoils at most two blocks, its own and the one containing its index.

(b) *Measurability.* The free blocks are determined by the recent times and their indices. Take k in W outside the free blocks. If k is not recent, X_k is in F by definition. If k is recent, X_k = Theta_k(X_J) with J = J_k; J < k, and J is not in a free block by definition. Induction on k gives the claim.

*Law.* For k in W let Z_k = (coin, index, fresh sample) at time k. Given X_1,...,X_N and (Theta_k), the variables Z_k, k in W, are independent with their original laws: X_1,...,X_N is a function of the variables at times <= N and of the maps. Now reveal for each k separately whether k is recent, and its index if it is. This is a function of Z_k alone, so the Z_k stay independent, and for non-recent k the law of Z_k is the original law conditioned on "fresh, or copy with index <= N". For a non-recent k, X_k is a function of Z_k, of X_1,...,X_N and of Theta_k: it is g_k, or Theta_k(X_J) with J <= N. So, given what is revealed so far, the steps at non-recent times are independent with the laws nu_k. Revealing those outside the free blocks (a set that is already determined) does not change the law of the others. Finally P(k is non-recent) = 1 - alpha_k + alpha_k q_k([1,N]), which gives a_k. And a_k <= alpha_k, since q/(1-alpha_k+alpha_k q) is increasing in q and equals 1 at q = 1. QED

**Lemma 3.** Let w = floor( n/(2 + 64 A alpha m) ) and suppose w >= m. Then P(R >= b/4) <= exp(-b/7), and b >= n/(256 m (1 + A alpha m)).

*Proof.* R is a sum of independent indicators. As N >= n/2 (w <= n/2), time k in W is recent with probability at most alpha A (k-1-N)/(k-1) <= alpha A w/N <= 2 alpha A w/n. So E R <= 2 alpha A w^2/n <= w/(32 m) <= b/16, using w <= n/(64 A alpha m) (if alpha > 0) and b >= w/(2m). For a sum of independent indicators with mean at most M, P(R >= 4M) <= (e^3/4^4)^M. With M = b/16 this is exp(-(4 log 4 - 3) b/16) <= exp(-b/7). Next, floor(x) >= x/2 for x >= 1 gives w >= n/(4 + 128 A alpha m) >= n/(128(1 + A alpha m)), and b >= w/(2m). QED

## 5. Proof of Theorem 1'

Let eta = eta_m and w as in Lemma 3. Note eta <= 1/2, as kappa_m <= 1.

*Case w < m.* Then n/(2+64 A alpha m) < m, so n/(m(1+A alpha m)) < 64. The right side of the theorem is at least 2 exp(-(1/2)(64/1024)) > 1, and the left side is at most 1.

*Case w >= m.* Here N = n-w >= 1. Given F of Lemma 2, pi(X_1)...pi(X_n) is a product of fixed unitaries and of the products over the free blocks, in the order of time. The free blocks are independent given F, with independent steps inside. So the conditional expectation is the product of these fixed unitaries and of one operator T_1...T_m as in Lemma 1 per free block. Its norm is at most (1-(1-alpha)eta)^(r/2), with r the number of free blocks. If R < b/4, then r > b/2 and this is at most exp(-(1-alpha) eta b/4). In general the norm is at most 1. Since P(R >= b/4) <= exp(-b/7) and (1-alpha)eta/4 <= 1/8 < 1/7,

    ||E[pi(X_1)...pi(X_n)]|| <= 2 exp(-(1-alpha) eta b/4) <= 2 exp( -(1-alpha) eta n/(1024 m(1+A alpha m)) ). QED

*Remark (from any past).* The proof conditions on all of X_1,...,X_N. So the bound of Theorem 1 also holds, for every s >= 0, for the conditional law of S_(s+n) given X_1,...,X_s: use the last w times before s+n, with the same w = w(n). Then N = s+n-w >= s and N >= n/2. Bounds conditional on any past, also with transformed copies, are already in [5], Proposition 6.2, for class functions, symmetric mu and mu with an atom at the identity.

## 6. Proofs of Theorems 2, 3, 4

**Lemma 4 (group lemma).** Let H_m = <B_m>. Then H_m is contained in H_(m+1), and H_m = G for some m = m0 <= log_2|G|.

*Proof.* u^-1 v = (yu)^-1 (yv) for y in Gamma gives the inclusion. Suppose H_m = H_(m+1) =: H. For y in Gamma and u,v in Gamma^m, y^-1 (u^-1 v) y = (uy)^-1 (vy) is in H_(m+1) = H. So y^-1 H y is contained in H, and equality holds because G is finite. Gamma generates G by irreducibility, so H is normal. Also y^-1 y' is in H_1, hence in H, for y,y' in Gamma: Gamma lies in one coset cH. So G/H is cyclic, generated by cH, and after k steps the walk from e is in c^k H. A return to e needs |G/H| to divide k, so aperiodicity gives H = G.
So the chain H_1, H_2, ... increases strictly until it reaches G, and each strict step at least doubles the order. H_1 is not trivial: otherwise |Gamma| = 1, all H_m are trivial, H_1 = H_2, and the argument above gives G trivial. So |H_m| >= 2^m as long as H_(m-1) is not G. QED

**Lemma 5.** With m = m0 and D the diameter for B_m: kappa_m >= mu_*/(2 m D^2).

*Proof.* Let f in L^2_0 be a unit vector, g_0 = f, g_(i+1) = T g_i, delta_i = ||g_i||^2 - ||g_(i+1)||^2, delta = sum_{i<m} delta_i = 1 - ||T^m f||^2. As in (1), delta_i = sum_y mu(y) ||R_y g_i - g_(i+1)||^2, so ||R_y g_i - g_(i+1)|| <= sqrt(delta_i/mu_*) for each y in Gamma. For u = y_m ... y_1 in Gamma^m, R_u = R_(y_m) ... R_(y_1), and replacing the steps one by one gives ||R_u f - g_m|| <= sum_i sqrt(delta_i/mu_*) <= sqrt(m delta/mu_*). So ||R_u f - R_v f|| <= 2 sqrt(m delta/mu_*) for u,v in Gamma^m, that is, ||R_s f - f|| <= 2 sqrt(m delta/mu_*) for s in B_m. Every g in G is a product of at most D elements of B_m, so ||R_g f - f|| <= 2D sqrt(m delta/mu_*). Since sum_g R_g f = 0, the mean of ||R_g f - f||^2 over g in G is 2. Hence 2 <= 4 D^2 m delta/mu_*. Take the infimum over f. QED

*Theorem 2.* Put m = m0 in Theorem 1, use eta_m >= kappa_m/(2+alpha m(m-1)), Lemma 5 and alpha <= 1. Lemma 4 gives m0 <= log_2|G|. QED

*Theorem 3.* Put m = tau. This is finite: T^k -> 0 on L^2_0 by irreducibility and aperiodicity. kappa_tau >= 3/4, so eta_tau >= (9/256)/(1+alpha tau), and Theorem 1 gives d_inf(n) <= 2|G| exp(-(1-alpha) n/(C tau (1+alpha tau)^2)) with C = 1024*256/9 < 3*10^4. The bound decreases in n. QED

*Theorem 4.* Uniform memory, Theta_k = id, m = tau, n at least the stated maximum. Then w >= m, as n/(2+64 alpha tau) >= 12288 tau/64 > tau. Let mu^ be the empirical law of X_1,...,X_N, so nu_k = (1-a_k) mu + a_k mu^. As Theta_k = id, mu^ is supported in Gamma. In (2), (mu-nu_k)^2 = a_k^2 (mu-mu^)^2 and nu_k >= (1-alpha) mu, so

    K_k <= alpha^2 chi/(1-alpha),   chi = sum_y (mu^(y)-mu(y))^2/mu(y).

By the cluster representation ([1], Proposition 2.1: join each copy to the time it copies; C_j is the component whose first time is j, empty if there is none, and all steps in C_j equal the fresh sample g_j), mu^ = N^-1 sum_j |C_j| delta_(g_j), with g_j independent of law mu and independent of the clusters C_j. So E chi = (|Gamma|-1) E Q_N/N^2 with Q_k = sum_j |C_j|^2 at time k. A cluster grows with probability alpha|C_j|/k, and a new one starts with probability 1-alpha, so E Q_(k+1) = (1 + 2 alpha/k) E Q_k + 1, Q_1 = 1. By induction E Q_k <= k/(1-2 alpha). With N >= n/2, E chi <= 2|Gamma|/((1-2 alpha) n). By Markov, chi <= 4|Gamma|/((1-2 alpha) n eps) outside an event of probability at most eps/2. On the good event, as 1-alpha >= 1/2 and by the choice of n, K_k <= 8 alpha^2 |Gamma|/((1-2 alpha) n eps) <= 1/tau.
Then the first bound in Lemma 1 reads 3/8 <= kappa_tau/2 <= delta + sqrt(K tau delta) <= delta + sqrt(delta), so delta >= 1/12. Given F, the l^2 argument gives total variation at most (1/2) sqrt|G| (11/12)^(r/2), and r > b/2 outside an event of probability at most e^(-b/7). Altogether

    TV <= eps/2 + (1/2) sqrt|G| e^(-b/48) + e^(-b/7) <= eps/2 + 2 sqrt|G| e^(-b/48) <= eps,

because b >= n/(256 tau(1+alpha tau)) >= 48 log(4 sqrt|G|/eps). QED

## 7. What is sharp, what is open

- The factor 1/(1-alpha) is necessary in general ([1], Remark 1.4, two-element group).
- A factor of order tau is necessary for alpha = 0 (tau <= t_mix^(0)(1/4)); there Theorem 3 is sharp up to log(|G|/eps).
- OPEN: whether tau(1+alpha tau)^2 can be replaced by tau for general mu (if P_mu is normal it can, see Section 1). One factor (1+alpha tau) comes from the blocks that are lost to recent copies, the other from Lemma 1. No example is known to us where the walk really needs more than C log(|G|/eps) tau/(1-alpha). Theorem 4 removes one of the two factors for alpha < 1/2, at the cost of a term that is small only if the support is small, eps is not small and alpha is not close to 1/2.
- OPEN: a bound like Theorem 4 with good constants for alpha >= 1/2.
- COMPUTED (`sim/check.py`):
  - Lemma 2 and the laws nu_k, in exact rational arithmetic by full enumeration for n = 6 (also non-uniform memory with inverted copies).
  - Law of S_n for the S_3 pair of Remark 1.3 (a transposition and a 3-cycle, weights 1/2), alpha = 0 to 0.997, by exact recursion in floating point: d_inf decays like exp(-rate (1-alpha)n) with rate between 0.34 and 0.69.
  - Lemma 1 on 600 random cases in floating point.
  - Lemma 4 on all supports of size 2 and 3 in S_3 and S_4 (1464 irreducible aperiodic ones, 582 outside Theorem 1.6 of [1]). Lemma 5 on a sample of them.
- The constant c of Theorem 2 is far from the true rate; no attempt was made to optimise.

## 8. Credit

From [1]: the model, the forest picture, conditioning on revealed steps so that the walk is a product of fixed translations and free kernels, counting of consecutive free steps (their Lemma 4.1, where free means fresh and never copied; the chance (1-alpha)^m is why their rate depends on alpha), the use of singular values for m = 1 (after [4]), and a group argument close to Lemma 4 (their Lemma 4.6 for <Gamma Gamma^-1> = <Gamma^-1 Gamma>).
New here: copies from the distant past are kept random instead of being revealed, which gives runs of independent steps of length m with probability bounded below uniformly in alpha; and Lemma 1, which carries the m-step contraction of mu over to any laws nu_j >= (1-alpha) mu with a loss linear in 1-alpha.

## References

- [1] Mixing times of step-reinforced random walks. arXiv 2604.07207v3 (2026).
- [2] Transition probabilities of step-reinforced random walks. arXiv 2604.07227 (2026).
- [3] GitHub, repository OpenRSI-Foundation/physics-commons, issue 17992, 1 January 2027.
- [4] Convergence of some time inhomogeneous Markov chains via spectral techniques. Stochastic Process. Appl. 117(8), 961–979 (2007). Seen only as cited in [1].
- [5] Cover times and ranges of elephant random walks. arXiv 2609.17264 (2026).
