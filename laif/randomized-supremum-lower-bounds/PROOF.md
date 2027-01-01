# Randomized computation of a supremum: lower bounds of order n^(-1/2)

Status: Theorems A to D, Proposition 0 and the consequences in Section 7 have complete proofs here; facts taken from [K] and standard theorems are
named where they are used. The conjecture for adaptive algorithms at index n^(1+o(1)) stays open.
[K] = arXiv 2611.37642v1. Other references are at the end. Notation of [K]: F in B(D) nonempty, convex, symmetric; S(f) = sup f; N(f) = ||f||_inf;
b_k Bernstein width; rho_n radius of information; e^det, e^ran minimal errors; all lower bounds below hold for arbitrary linear
measurements. |.| is the Euclidean norm, xi a standard Gaussian vector.

## 0. What [K] covers

Lower bounds for e^ran: only Theorem 1.3, e_n^ran(S) >= (1/(700 n)) b_{4n-1}, n >= 50 (adaptive, linear measurements), through
Lemmas 4.2 and 4.5 (uniform prior on the ball with a random scale). Remark 4.4: this prior gives no more than 1/n.
Side statements: Remark 4.6 (uniform approximation, a linear problem: no loss), Remark 5.7(2) (what Conjecture 1.4 *would* give for the
classes of Theorem 1.2), Remark 5.8 (upper bounds: max norm log n / n, 1-norm 10 n^(-1/2)), Prop. 6.3 (upper bound for OPT),
Prop. 6.4 and Theorem 6.5 (gaps for OPT). No case of the n^(-1/2) lower bound is stated as proved in [K], also not for nonadaptive
algorithms. Gain of randomization in [K]: e^det_{8n-1}(S) <= 22400 n^2 e_n^ran(S) for n >= 50, and for every m, n a class with
e^det_m >= c n^(3/2)/log(n+1) e_n^ran.

## 1. Results

**Theorem A (nonadaptive, all classes).** For all F and n >= 1, for nonadaptive randomized algorithms,
  e_n(N,F) >= 5*10^-6 n^(-1/2) b_{2n-1}(F),   e_n(S,F) >= 1.7*10^-6 n^(-1/2) b_{4n-1}(F).
So Conjecture 1.4 holds for nonadaptive algorithms (C = 4), and e^det_{8n-1}(S,F) <= 2*10^7 n^(3/2) e_n^{ran,nonadaptive}(S,F).

**Theorem B (adaptive, all classes, larger index).** For all F, n >= 1 and L = ceil(5*10^5 n^(5/3)),
  e_n^ran(N,F) >= 3*10^-6 n^(-1/2) b_{L-1}(F).
Hence e_n^ran(S,F) >= 10^-6 n^(-1/2) b_{m}(F) for every m >= 1.6*10^6 n^(5/3).
This is the conjectured factor, but with m(n) = C n^(5/3) in place of n^(1+o(1)). It does not prove Conjecture 1.4.
A weaker index C n^2 has a short proof from standard tools (Proposition 0 in Section 6), with a prior that does not depend on the algorithm. So the
content of Theorem B is the step from n^2 to n^(5/3).

**Theorem C (gain of randomization, adaptive, all classes).** For all F, n >= 1 and every integer m >= 1.6*10^6 n^(5/3),
  e^det_m(S,F) <= rho_m(F) <= 1.5*10^11 n^(11/6) e_n^ran(S,F).
Since the lower bound of [K, Theorem 1.2] holds for every m, the best exponent of the gain under such oversampling lies, up to the logarithm there,
in [3/2, 11/6]; [K] has [3/2, 2]. For m between 8n and C n^(5/3) the exponent 2 of [K] is not improved here.
Theorem C is not a corollary of Theorem B: B together with [K, Prop. 3.1] would give only the exponent 5/3 + 1/2 = 13/6. It needs its own argument (Section 6).

**Theorem D (adaptive, special classes).** Let V be a finite-dimensional space of bounded functions, lambda(B_{B(D)} cap V) in F,
and X a centred Gaussian vector in V with E||X|| > 0 and Var||X|| <= (E||X||)^2/(1600 n). Then e_n^ran(N,F) >= lambda/(500 sqrt n). With 3200 n in place of 1600 n also
e_n^ran(S,F) >= e_2n^ran(N,F)/2 >= lambda/(1000 sqrt(2n)) >= lambda/(1500 sqrt n).
This holds if (V,||.||) has Banach-Mazur distance <= d to a Euclidean space and dim V >= 1600 d^2 n + 1 (for S: 3200 d^2 n + 1).

This is a routine scaling argument; it is stated because it covers many classes at index C n, with adaptive algorithms.

All statements are about orders of growth. The constants are not optimised: for n >= 50 (the range of [K]) the factor in A (for S) is larger than 1/(700 n) only for n > 7*10^5, that in B (for S, at a larger index)
only for n > 2*10^6, and the factor in C is smaller than 22400 n^2 only for n > 9*10^40.

## 2. Common tools

**(T1) Reduction.** Let V have basis g_1..g_L, p(x) = ||sum x_i g_i||, a norm on R^L. A randomized algorithm for N on F with worst-case
expected error e gives, for c > 0, the rule x -> c A(x/c) for p(x), with error <= c e for every x with sum (x_i/c) g_i in F.
From S to N: e_2n(N) <= 2 e_n(S) [K, Lemma 2.5]; the construction keeps nonadaptivity.

**(T2) Form of a rule** [K, Section 4.1]. For fixed randomness omega we may take raw directions r_1, r_2(y_1),..., r_n(y_1..y_{n-1}),
orthonormal along each path, as the rows of R = R^omega(y). As a function of (omega,y), R belongs to the rule and does not depend on Q below. Let x = u xi with u = Q^(1/2) invertible. Gram-Schmidt applied to u r_1, u r_2, ...
gives q_1, ..., q_n orthonormal, q_j a function of the earlier data, and the same information is z_j = <q_j, xi>. Let P = P_{omega,y}
be the projection onto span(q_j), a = P xi, h = xi - a. Given the data, h is standard Gaussian on the range of I-P.

**(T3) Two changes of the input that are hard to see.** TV = total variation of the law of (omega, data, output).
 (i) x -> (1+eta)x: given the past, z_j is N(0,(1+eta)^2) instead of N(0,1), relative entropy
 eta + eta^2/2 - log(1+eta) <= eta^2 each, so TV <= eta sqrt(n/2).
 (ii) x -> x + s u v, v fixed unit vector: given the past, N(s<q_j,v>,1) instead of N(0,1), total relative entropy (s^2/2) E|P v|^2,
 so TV <= (s/2) (E|Pv|^2)^(1/2), where E is over omega and over the run on the unchanged x.

**(T4) Gaussian norms.** Let m = median of p(X), X centred Gaussian, sigma = sup of the standard deviations of <a,X>, p*(a) <= 1; sigma is the
Lipschitz constant of xi -> p(u xi). Then sigma <= m/0.6744 (1/2 = P(p <= m) <= P(sigma|N(0,1)| <= m)); P(p > m + t sigma) <= 1 - Phi(t);
E p <= m + 0.4 sigma <= 1.6 m; sigma <= sqrt(pi/2) E p (as E|<a,X>| <= E p); Var p <= sigma^2 (Poincare);
P(p > E p + t sigma) <= exp(-t^2/2).

## 3. Proof of Theorem A

*Position* (the classical ell-position; the short argument is included). V of dimension M = 2n with lambda B cap V in F, p the norm on R^M. u -> E p(u xi) is a norm on M x M matrices, so |det u| has a
maximum on {E p(u xi) <= 1}; there det u != 0 and E p(u xi) = 1. Change the basis so that u = I. p is differentiable almost everywhere; put
f = grad p(xi). For every matrix v, phi(t) = E p((I+tv)xi) has phi'(0) = E<f, v xi> (dominated convergence), and det(I+tv) <= phi(t)^M
for small t of both signs, by maximality and homogeneity. So
  (3.1)  E<f, v xi> = tr(v)/M for every fixed v.
No smoothness of the norm is needed, and the position does not depend on the algorithm.

*Setting.* Use the rule of T1 with c = 6/lambda, and let eps = 6e/lambda bound its expected error for each x with p(x) <= 6. Fix omega; the
algorithm is nonadaptive, so P is fixed, of rank n (add measurements if needed). By (3.1) with v = I-P: E<f,h> = 1/2.
Put alpha = P(p(xi) > 6). By T4, sigma <= 1.2534 and alpha <= exp(-(5/1.2534)^2/2) < 3.6*10^-4.
Let t = 0.04405, eta = t/sqrt n, w > 0, xi' = a + (1+eta)h.
The law of xi' given a has distance <= eta sqrt(n/2) = 0.7072 t from that of xi (relative entropy <= n eta^2, dimension n).
Let Bad be the event |p(xi)-phi(a)| > w or |p(xi')-phi(a)| > w. Since the first event is a function of xi and the second is the same function
of xi' (a is fixed by both), averaging over omega gives P(Bad) <= 2(alpha + eps/w) + 0.7072 t.

*Convexity.* Off Bad, eta<f,h> <= p(a+(1+eta)h) - p(xi) <= 2w. On Bad, |<f,h>| <= p(h), since p*(f) <= 1. By Jensen and T4,
E p(h)^2 <= E p(xi)^2 <= 1 + pi/2 < 1.6034^2. So
  1/2 <= 2w/eta + 1.6034 P(Bad)^(1/2).
Take w = 0.0498 eta. Then P(Bad)^(1/2) >= 0.2497, P(Bad) >= 0.0623, so eps/w >= (0.0623-0.0312-0.0008)/2 > 0.0151 and
eps >= 0.0151*0.0498*0.04405/sqrt n > 3.3*10^-5/sqrt n, e = eps lambda/6 > 5*10^-6 lambda/sqrt n. Let lambda -> b_{2n-1}.
For S: e_n(S) >= e_2n(N)/2 >= (5/(2 sqrt 2)) 10^-6 n^(-1/2) b_{4n-1}. The bound for e^det follows from [K, (1.1)],
e^det_{8n-1} <= 32 n b_{4n-1}. All steps hold for n = 1. QED

*Remark (exact identity, L2 form).* For a Gaussian input and any rule, also adaptive, integration by parts on the fibres gives
E<f,h> = E (p(xi)-phi)(|h|^2 - dim), so (E(p-phi)^2)^(1/2) >= E<f,h>/sqrt(2(M-n)). For adaptive rules E<f,h> can be small, see Section 7.

## 4. Two lemmas for adaptive algorithms

Fix a norm p on R^L, L > 2n, theta = 2n/L, and a randomized rule A with n measurements. For 0 < delta < 1 let
K_delta = {Q symmetric: delta I <= Q <= I}, and let c: K_delta -> (0,inf) be continuous. For Q in K_delta run A on x/c(Q), x = Q^(1/2) xi, and put
Pi(Q) = E P_{omega,y}, P from T2. Then Pi(Q) is symmetric, 0 <= Pi <= I, tr Pi = n. ("revealment matrix")

**Lemma 5 (position adapted to the algorithm).** There is Q in K_delta that commutes with Pi = Pi(Q), and a splitting of R^L into
common invariant subspaces V_+, V_0, V_- with
 Q = I and Pi < theta on V_+;  Pi = theta on V_0;  Q = delta I and Pi > theta on V_-;  dim V_+ >= L/2.
In particular <v, Pi v> <= theta |v|^2 for v in E := V_+ + V_0, and x = x_E + x_Z (Z = V_-) with independent parts.

*Proof.* Continuity of Pi: P = B^T(BB^T)^(-1)B with B = R Q^(1/2), R = R^omega(y), y the raw data. Here R does not depend on Q; only B and the density of y do. By [K, Lemma 4.1], for fixed omega y has the
density of N(0, R(y)Q'R(y)^T) at the point y, Q' = Q/c(Q)^2. This is continuous in Q for fixed y. Q' stays between two positive
multiples of I, so the density is dominated by C exp(-c'|y|^2). P is continuous in Q for fixed R. Dominated convergence applies.
Let Psi(Q) = Q^(-1/2)(theta I - Pi(Q))Q^(-1/2), continuous on the convex compact set K_delta. By the Hartman-Stampacchia theorem (Brouwer for
Q -> proj(Q + Psi(Q))) there is Q with tr(Psi(Q)Q) = max over Q' in K_delta of tr(Psi(Q)Q'). Write Q = delta I + (1-delta)T, 0 <= T <= I.
T maximizes tr(Psi T), so T = I on the positive eigenspace V_+ of Psi, T = 0 on the negative one V_-, and T maps V_0 = ker Psi to itself.
So Q and Psi commute, and Pi = theta I - Q Psi has the stated properties. Finally n = tr Pi >= theta(dim V_0 + dim V_-), so
dim V_0 + dim V_- <= n/theta = L/2. QED

**Lemma 6 (low degrees are invisible at small revealment).** A Gaussian form, with adaptive linear queries, of the revealment theorem for Boolean functions [R]; the proof is the same. Let Q, E be as
in Lemma 5, k >= 1, H = I_k(T) the Hermite polynomial of xi of degree k with symmetric tensor T in E^(tensor k), ||H||_2 = ||T||.
Then E (E[H | omega, data])^2 <= k theta ||H||_2^2.

*Proof.* Given (omega,data), xi = a + h, h standard Gaussian on the range of I-P. As a function of h, H is a polynomial of degree <= k whose
component of Hermite degree k is I_k((I-P)^(tensor k) T). Since k >= 1, orthogonality gives
E[H^2|.] >= (E[H|.])^2 + ||(I-P)^(tensor k) T||^2. Take expectations and use I - (I-P)^(tensor k) <= sum_{i<=k} P_(i) (commuting
projections; P_(i) = P in slot i):  E(E[H|.])^2 <= sum_i <T, Pi_(i) T> <= k theta ||T||^2, since T is in E^(tensor k). QED

## 5. Main proposition

**Proposition 7.** Let L >= 5*10^5 n^(5/3), theta = 2n/L, s_0 = 1/(2 sqrt theta), p a norm on R^L. Let Q, E, Z be as in Lemma 5 with delta
small (chosen below), m = median of p(x_E), sigma = max{p(Q^(1/2)v): v in E, |v| = 1}. Let phi be the output of the rule and G_0 a set of
inputs such that E_omega|p(x)-phi(x)| <= eps for every x in G_0, and that x, (1+0.2/sqrt n)x, x + s Q^(1/2)v lie outside G_0 with probability
<= 1/1000 each (v a maximizer for sigma, s as used in (a)). Then
 (a) if 0 < s <= s_0 and s sigma >= 20 m, then eps >= 0.07 s sigma;
 (b) if s_0 sigma <= 20 m, that is sigma <= 40 sqrt(theta) m, then eps >= m/(3000 sqrt n).

*Choice of delta.* Let c_p|x| <= p(x) <= C_p|x|. On V_+ we have Q = I and dim V_+ >= 1, so by Anderson's inequality m >= 0.67 c_p for every delta.
And E p(x_Z) <= C_p sqrt(delta L). So we can fix delta, depending on p, n, L only, with E p(x_Z) <= 10^-6 m/sqrt n.

*(a)* By T3(ii), Lemma 5: TV <= (s/2) sqrt theta <= 1/4. By T4, P(p(x_E) > 4m) <= 1 - Phi(3*0.6744) < 0.022. So, except with probability 0.0221,
p(x) <= 5m <= s sigma/4 and p(x + sQ^(1/2)v) >= s sigma - 5m >= 3 s sigma/4. Put mu = s sigma/5. Except with probability
g <= 0.0231 + eps/mu each, the output is <= 0.45 s sigma for x and >= 0.55 s sigma for the shifted input. So 1 - 2g <= TV <= 1/4,
eps/mu >= 0.35.

*(b) Step 1: p(x_E) is concentrated at scale m/sqrt n.* Put w = m/(20 sqrt n), psi(r) = max(-w, min(w, r-m)), G = psi(p(x_E)), Phi = psi(phi),
beta = P(|p(x_E)-m| >= w), e_2^2 = E(G-Phi)^2. Then
 (5.1) e_2^2 <= 2w E|G-Phi| <= 2w( E p(x_Z) + eps + 2w/1000 ).
 One of P(G = w), P(G = -w) is >= beta/2, and G has the other sign (or 0) with probability >= 1/2, so Var G >= beta w^2/4.
 Let G_k be the part of G of Hermite degree k in xi; G depends on xi_E only, so Lemma 6 applies. Let J = floor(1/(4 sqrt theta)) >= 1 and
 G_low = sum_{1<=k<=J} G_k. Phi is a function of (omega,data), so with mu_G = E G
 ||G_low||^2 = E (Phi-mu_G) E[G_low|omega,data] + E (G-Phi)G_low
   <= ||Phi-mu_G|| sum_{k<=J} sqrt(k theta)||G_k|| + e_2||G_low|| <= ( J sqrt theta ||Phi-mu_G|| + e_2 ) ||G_low||,
 by Cauchy-Schwarz and 1+...+J <= J^2. Hence ||G_low|| <= sd(G)/4 + 1.25 e_2. Since xi_E -> G is sigma-Lipschitz,
 sum k||G_k||^2 = E|grad G|^2 <= sigma^2, so the degrees > J contribute <= sigma^2/(J+1) <= 4 sqrt(theta) sigma^2. Therefore
 Var G <= (sd(G)/4 + 1.25 e_2)^2 + 4 sqrt(theta) sigma^2, hence Var G <= 3.6 e_2^2 + 4.6 sqrt(theta) sigma^2, and
 (5.2) beta <= 28.8 (eps + E p(x_Z))/w + 57.6/1000 + 18.4 sqrt(theta) sigma^2/w^2.
 The last term is <= 18.4*1600*400 n theta^(3/2) <= 0.1, because n theta^(3/2) = n(2n/L)^(3/2) <= (4*10^-6)^(3/2) = 8*10^-9.
 Suppose eps < w/150. Then beta <= 0.192 + 0.001 + 0.058 + 0.1 < 0.352.
 *Step 2: scaling.* eta = 0.2/sqrt n, so eta m = 4w, and TV <= 0.1415 by T3(i). Except with probability
 g <= beta + 0.001 + 0.0002 + eps/(0.75 w) < 0.3625 each (the third term is P(p(x_Z) > w/10)):
 the output is < m + 1.85w for x, and > (1+eta)m - 1.1(1+eta)w - 0.75w >= m + 1.93w for (1+eta)x. So TV >= 1 - 2g > 0.27, a contradiction.
 So eps >= w/150 = m/(3000 sqrt n). QED

## 6. Proofs of Theorems B, C, D

**Proposition 0 (index C n^2, standard tools).** There are absolute c > 0, C with e_n^ran(N,F) >= c n^(-1/2) b_{L-1}(F) for L >= C n^2.
*Proof.* Let p be the norm on R^L as in B, in John position: the Euclidean unit ball is the ellipsoid of largest volume in {p <= 1}. Then p <= |.|, so xi -> p(xi) is
1-Lipschitz and sd p(xi) <= 1. By the Dvoretzky-Rogers lemma there are orthonormal e_1,..,e_k, k >= L/2, with p(e_i) >= 0.7: for contact points u_j with sum c_j u_j u_j^T = I, sum c_j = L, and W the
orthogonal complement of e_1,..,e_{i-1}, some u_j has |P_W u_j|^2 >= (L-i+1)/L, and e_i = P_W u_j/|P_W u_j| has p(e_i) >= <u_j,e_i> >= ((L-i+1)/L)^(1/2) >= 2^(-1/2) for i <= L/2 + 1. Let m be the median of p(xi),
s = (1/2)(L/(2n))^(1/2). For every adaptive rule the average over i of E|P e_i|^2 is <= 2n/L. If 0.7 s >= 20 m, take the spikes s_i e_i with s_i p(e_i) = 20 m, so
s_i <= s. By T3(ii) the average of their TV is <= 1/4, and the argument of Proposition 7(a), averaged over i, gives an error >= 1.4 m for the rule run on {p <= 27 m}. Otherwise
m >= 0.03 s, E p >= m/2, and for L >= C n^2 we get Var p <= 1 <= (E p)^2/(1600 n), so Theorem D applies. QED

**B.** dim V = L, lambda B cap V in F, p the norm on R^L. Let l(Q) = E p(Q^(1/2)xi), continuous and positive on K_delta, and run the rule of T1 on x with
c(Q) = 54 l(Q)/lambda; it has error <= eps = 54 l(Q) e/lambda on {p <= 54 l(Q)}. For the Q of Lemma 5: m <= 2E p(x_E) <= 2 l(Q) (Markov, Jensen), so this set
contains G_0 = {p <= 27m}. By T4, P(p(x) > 6m) <= 1 - Phi(4.9*0.6744) + 10^-5 < 1/1000; so x, (1+eta)x, and x + sQ^(1/2)v with
s sigma = 20m are in G_0 as required. If s_0 sigma >= 20m, take s = 20m/sigma <= s_0 in (a): eps >= 1.4m. Otherwise (b).
In both cases eps >= m/(3000 sqrt n), and l(Q) <= 1.6m + 10^-6 m, so 54 l(Q) < 87 m and e >= lambda/(3000*87 sqrt n) > 3*10^-6 lambda/sqrt n.
For S use 2n measurements: 5*10^5 (2n)^(5/3) + 1 < 1.6*10^6 n^(5/3). QED

**C.** First N instead of S, and F bounded. Let k = ceil(5*10^5 n^(5/3)/4), L = 4k, rho = rho_{L-1}(F) > 0. Then F has L linearly independent functions, and we choose
g_1..g_L in F and points t_1..t_L with |det M| >= Gamma_L(F)/2, M = (g_j(t_i)). By [K, Lemma 3.2(b)] with (N,k) = (3k,k) and
binom(4k,k)^(1/k) <= 4e, the singular values satisfy s_{3k+1}(M) >= rho/22. Let p(x) = ||sum x_j g_j||_inf >= max_i |(Mx)_i|. By convexity and symmetry
sum x_j g_j is in F if |x|_1 <= 1. Use T1 with the constant c = 3L: eps = 3L e on G_0 = {|x|_1 <= 3L}.
*G_0.* |x|_1 <= sqrt L |x| and Q <= I. P(|xi| > 2 sqrt L) < 1/1000, and s_0 = sqrt(L/(8n)) <= sqrt L. So x, (1+eta)x, x + sQ^(1/2)v (s <= s_0) qualify.
*sigma >= rho/44.* Let P_+ be the projection on V_+, dim V_+ >= 2k, Q = I there. tr(P_+ M^T M) is at least the sum of the dim V_+ smallest
eigenvalues of M^T M, which include those with index 2k+1..3k+1, so >= k(rho/22)^2 = L(rho/44)^2. Hence some row i has
|P_+ M^T e_i| >= rho/44, and v = P_+M^T e_i/|.| in V_+ has p(Q^(1/2)v) = p(v) >= |(Mv)_i| >= rho/44.
*Conclusion.* If s_0 sigma >= 20m, (a) with s = s_0: eps >= 0.07 s_0 sigma. Otherwise m >= s_0 sigma/20 and (b) gives
eps >= s_0 sigma/(60000 sqrt n). The second is smaller, so always
  e = eps/(3L) >= sqrt(L/(8n)) rho /(44*60000*3 L sqrt n) = rho/(7.92*10^6 sqrt 8 n sqrt L) >= rho/(2*10^10 n^(11/6)).
(sqrt L <= 710 n^(5/6).)
*F unbounded:* apply this to F_R = {f in F: ||f|| <= R}: e_n^ran(F_R) <= e_n^ran(F), rho_{L-1}(F_R) = min(rho_{L-1}(F),R) [K, proof of Prop. 3.1]; R -> inf.
*S:* e_n^ran(S) >= e_2n^ran(N)/2 and 2*2*10^10*2^(11/6) < 1.5*10^11; L-1 <= 5*10^5(2n)^(5/3)+3 < 1.6*10^6 n^(5/3); rho_m is nonincreasing;
e^det_m <= rho_m [K, Prop. 2.2]. QED

**D.** Replace V by the support of X, of dimension r >= 1, so that X = u xi with u invertible. If r <= n, at most r measurements are independent and T3(i) holds with r in place of n, so the argument below still applies. (A rule could then read all of X, so in fact the hypothesis cannot hold for r <= n.) Write p the norm, l = E p(X). Repeat Step 2 of (b) with Z = 0 and m replaced by l, w = l/(20 sqrt n): Chebyshev gives beta <= 1/4 and
P(p > 2l) <= 1/1600. With the rule on {p <= 2.4 l}: if eps < w/10 then g < 0.25 + 0.001 + 0.134, 1-2g > 0.1415 >= TV, contradiction.
So eps = 2.4 l e/lambda >= l/(200 sqrt n). For the last statement let |x| <= p(x) <= d|x| on R^k, X = xi: sd(p) <= d, E p >= E|xi| >= sqrt(k-1). QED

## 7. Consequences and limits

**Finding a maximizer (OPT), from C.** By [K, Prop. 6.1], e^det_m(OPT) <= 2 rho_m and e_{n+1}^ran(S) <= e_n^ran(OPT). So for
m >= 1.6*10^6 n^(5/3): e^det_m(OPT,F) <= 3*10^11 n^(11/6) e_{n-1}^ran(OPT,F) (n >= 2), and also
e_m^ran(OPT,F) <= 3*10^11 n^(11/6) e_n^ran(S,F). This lowers the exponent 2 in Open Problems 7.4 and 7.5 of [K] to 11/6 under the larger oversampling.
Theorem A does not transfer to OPT for nonadaptive algorithms in this way: the additional value at the returned point is an adaptive measurement.

**Examples for the full Conjecture 1.4 (adaptive, index Cn).** By D with 2n measurements and [K, Lemma 2.5]: every class whose Bernstein ball at index Cn contains a d-Euclidean section of
proportional dimension, with C large enough in terms of d and the proportion, for example the norm with unit ball B_2^k x B_inf^k of [K, Remark 4.4] (put z = 0), and the block norm
max_j (|x_j|/sqrt s + c||z_j||_inf) (put all z_j = 0, sd <= 1/sqrt s, blocks of size s >= C n). By the theorem on Euclidean sections of spaces with bounded cotype 2
constant [E] it covers all spaces with bounded cotype 2
constant, with C depending on that constant (this includes the 1-norm example of [K]).

**Max norm.** This case is covered only with a logarithm in the index. On R^L T3(ii) with v = e_i, i uniformly random,
gives average relative entropy (s^2/2)(n/L); so for L >= C n log(n+1) the error on the unit ball is even bounded below by a constant.

**Why the Gaussian prior alone is not enough (the obstacle).** Take p = max_{j<=K} (|x_j|/sqrt s + c||z_j||_inf) with few z-coordinates. The z_j are cheap hints on
which block is largest, and an adaptive rule reads them first. Then the unseen share E<f,h> is small, sd(p) is much larger than 1/sqrt n, and T3(i) is useless.
For this norm one can take z = 0. Lemma 5 does this automatically: directions that the algorithm reads too often get variance delta.

**What was tried for index n^(1+o(1)), and where it stops.**
1. Density exp(-|x|^2/2 - kappa p(x)). Its scaling fluctuations stay of order sqrt n for kappa <= sqrt n, and it makes the blocks tie at scale 1/kappa. Heuristic
   computation: with block size s = n/T, T = n^(4d), and any kappa <= n^(1/2+d), the hints still decide. So this prior, on a fixed position, fails.
2. Conditioning on a thin shell |p - p_0| <= c/sqrt n: same failure, the location of the maximum stays readable.
3. Lemma 5 removes the systematic hints. What is missing is a better use of small revealment. The proof needs sd(p) <= c m/sqrt n and has
   sigma <= C m theta^(1/2) (hidden spike) and sd <= C sigma theta^(1/4) (Lemma 6 up to degree theta^(-1/2)), together theta^(3/4) <= c n^(-1/2).
   If Lemma 6 held for the sum of all degrees up to c/theta, the index would be n^(3/2) and the exponent in C would be 7/4. That alone does not reach n^(1+o(1)).
4. An entropy inequality (information gained <= revealment x total information) holds for random nonadaptive projections. For adaptive rules it
   probably fails: in pointer chasing on M cells all paths merge after about sqrt M steps, so a rule with revealment n/M can find a planted cell. This is a
   heuristic warning, not a counterexample to the conjecture; no convex p that encodes it is known to us.

## 8. Numerical checks (support only, no part of a proof)

sim/check.py: arithmetic of the constants of A and of Proposition 7; the quadratic inequality before (5.2); Lemma 6 by Monte Carlo for an adaptive rule in
dimension 5, degree 3; Lemma 5 for a toy nonadaptive random rule; the unseen share 1/2 in Theorem A for the max norm.
sim/check_lemmas.py: the largest ratio of the two sides of Lemma 6 over all tensors T for adaptive, discontinuous rules (degree 1: equality up to Monte Carlo error;
degree 2: about 0.5), and Lemma 5 for a mixture of adaptive rules with jumps. Theorems B and C were not tested directly.

## References

- [K] Randomized versus deterministic optimization for convex and symmetric input classes. arXiv 2611.37642v1 (2026).
- [R] Quantitative noise sensitivity and exceptional times for percolation. Annals of Mathematics 171 (2010). (Revealment theorem.) Title and source checked, text not read again; the theorem is standard.
- [E] The dimension of almost spherical sections of convex bodies. Acta Mathematica 139 (1977). Title and source checked, text not read again; the theorem is standard.
