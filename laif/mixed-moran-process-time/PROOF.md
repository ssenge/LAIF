# The mixed birth-death / death-birth Moran process: exponential absorption time and a degree dichotomy

Theorems 1 to 6 have complete written proofs. No proof uses a computation. [C] in Section 8 marks a conjecture. Not peer reviewed.

## 0. Model

G = (V,E) is a finite connected simple undirected graph with n >= 2 vertices; d_v is the degree of v. Fix lambda in [0,1], mu := 1 - lambda, r > 0.
This is the process of [1, Section 2.1]. Every vertex holds a mutant (fitness r) or a resident (fitness 1); S_t is the set of mutants after t steps.
Each step is independently
- with probability lambda a Bd step: a vertex u is chosen with probability proportional to its fitness, then a uniform neighbour v of u, and v takes the type of u;
- with probability mu a dB step: a uniform vertex v is chosen, then a neighbour u of v with probability proportional to its fitness, and v takes the type of u.

tau := min{t : S_t is empty or V}. "Absorption time from S" is E_S[tau]. Only fitness ratios matter, so exchanging the names of the types turns r into 1/r.  (0.1)

For a mutant set M put F(M) := n + (r-1)|M| and w_v(M) := d_v + (r-1)|N(v) cap M|. For an edge uv, the next step copies u onto v with probability
  Q_M(u->v) = lambda fit(u)/(F(M) d_u) + mu fit(u)/(n w_v(M)).                                                     (0.2)
At r = 1 this equals k(v,u)/n with
  k(v,u) := lambda/d_u + mu/d_v      (v receives from u).                                                          (0.3)
Let Delta be the maximum degree. Facts used often:
  k(v,u) + k(u,v) = 1/d_u + 1/d_v,  and  k(v,u) >= 1/Delta (convex combination).                                     (0.4)
  sum_{u~v} k(v,u) = mu + lambda sum_{u~v} 1/d_u <= mu + lambda d_v <= d_v.                                          (0.5)

**Dual walk.** P is the Markov chain on V with P(v,u) = k(v,u)/n for u ~ v and P(v,v) = 1 - sum_u k(v,u)/n. This is >= 0, since the k(v,u)/n over all ordered
neighbour pairs are the probabilities of the possible steps and add up to 1.

**Edge ratio.** For a,b > 0 let f(a,b) := (lambda a + mu b)/(lambda b + mu a). Then f(b,a) = 1/f(a,b), f(a,a) = 1. For lambda in (0,1) put rho := max(lambda/mu, mu/lambda).
f(a,b) is a mediant of (lambda a)/(mu a) and (mu b)/(lambda b), so
  1/rho <= f(a,b) <= rho.                                                                                           (0.6)
Multiplying numerator and denominator by d_u d_v: k(v,u)/k(u,v) = f(d_v,d_u).                                       (0.7)

G is **balanced** (for lambda) if there is pi : V -> (0,infinity) with pi(v)k(v,u) = pi(u)k(u,v) on every edge, that is pi(u)/pi(v) = f(d_v,d_u).
Then P is reversible with respect to pi. Every tree is balanced for every lambda in (0,1): fix pi at one vertex and extend along the unique paths.

## 1. Results

lambda in (0,1), lambda != 1/2, unless said otherwise.

**Theorem 1 (exponential time, r = 1).** Let a,b,c >= 2 be three distinct integers. There are g = g(lambda;a,b,c) > 1 and, for every m >= 2, a caterpillar T_m with
n = 2m(a+b+c-3)+2 vertices whose non-leaf degrees lie in {a,b,c}, and a set S, with
  P_S(tau > t) >= 1 - 2t g^{-(m-1)} for all t >= 0,   E_S[tau] >= g^{m-1}/4.
For {a,b,c} = {2,3,4} (maximum degree 4, n = 12m+2):  max_S E_S[tau] >= (1/4) exp( lambda(1-lambda)|1-2lambda| (n-14)/162 ).
For one uniformly random mutant E[tau] >= (c_0^2/n) g^{m-1}, with c_0 = c_0(lambda,a,b,c) > 0 from (3.6).

**Theorem 2 (degree dichotomy).** For a set D of integers >= 2 let C_D be the class of connected graphs in which every vertex of degree >= 2 has its degree in D.
(i) If |D| <= 2, then for all r > 0, all G in C_D and all S: E_S[tau] <= C n^4 with C = rho^8/8 for r = 1, C = r rho^4/(lambda(r-1)) for r > 1,
    C = rho^4/(lambda(1-r)) for r < 1. C does not depend on D.
(ii) If |D| >= 3, then C_D contains trees with n -> infinity and max_S E_S[tau] = exp(Omega(n)), at r = 1 and for all r in [1/(1+eps),1+eps] with some
    eps = eps(lambda,D) > 0.
In particular (D = {2,3} and {2,3,4}): maximum degree 3 forces time O(n^4) for every fixed r, maximum degree 4 allows exponential time.

**Theorem 3 (what controls the time at r = 1).** For every connected graph and every lambda in [0,1], at r = 1,
  t_mix/4 <= max_S E_S[tau] <= (4n ln n + 4n + 3) t_mix,
where t_mix is the total variation mixing time (threshold 1/4) of the continuous-time dual walk with generator P - I.

**Theorem 4 (exact exponent on trees, r = 1).** Let kappa(lambda) := sup of (sum_i ln f(d_i,d_{i+1}))/(sum_i (d_i - 1)) over finite cyclic sequences of integers d_i >= 2. Then
  lim_{n->infinity} (1/n) ln max_{T tree, |T| = n} max_S E_S[tau] = kappa(lambda)/2,
  lambda(1-lambda)|1-2lambda|/81 <= kappa(lambda) <= (64/3) lambda(1-lambda)|1-2lambda|.

**Theorem 5 (selection near neutral).** For the trees T_m of Theorem 1 there are eps, c > 0 depending only on lambda,a,b,c such that for all large m:
(i) for all r in [1/(1+eps),1+eps]: max_S E_S[tau] >= exp(cn), and also E[tau] >= exp(cn) for one uniformly random mutant;
(ii) for all r in (0,1+eps] some vertex z has fixation probability at most exp(-cn) from the single mutant z.

**Theorem 6 (upper bound for all graphs, r = 1).** For every connected graph on n vertices and every lambda in (0,1), max_S E_S[tau] <= n^2/(8 mu_*^2) <= (n^4/8) rho^{2(n-1)}, where mu_* is the smallest
stationary probability of the dual walk P. With Theorem 1: for every fixed lambda outside {0,1/2,1} the worst case over connected n-vertex graphs at r = 1 is exp(Theta_lambda(n)).

So for every fixed lambda outside {0,1/2,1} the question in [1, Section 7, item 1], whether bounds "as in the pure Bd and dB cases" hold for general graphs, has a negative answer at r = 1 and for r in a
neighbourhood of 1 that depends on lambda and the degrees: neither a polynomial absorption time nor an inverse polynomial fixation probability holds there, already at maximum degree 4. For fixed r outside this
neighbourhood the question stays open (Section 8).
**Transition in r.** On graphs of maximum degree Delta, [1, Theorem 4.3] gives time O_r(n^4) for r >= Delta^2 (and by (0.1) for r <= 1/Delta^2). With Theorem 5 the class of maximum
degree 4 has exponential worst-case time for r near 1 and polynomial time for r >= 16. The proved neighbourhood of 1 is extremely small (see Remark 7.8); nothing is claimed about where the transition lies.
**Size.** For degrees 2,3,4 the exponent in Theorem 1 is at most about 6*10^-4 n, so the bound passes n^3 only for n above about 5.8*10^4 (at the best lambda). Theorem 1 is an asymptotic statement.

## 2. Duality at r = 1

At r = 1, (0.2) does not depend on M: the steps are i.i.d. ordered pairs (u_s -> v_s) with probability k(v,u)/n = P(v,u) for u -> v.
Fix t and x. Trace the origin of the type at x backwards: A_0 = x; for j = 0,...,t-1 look at step s = t-j; if v_s = A_j put A_{j+1} = u_s, otherwise A_{j+1} = A_j.
Step s changes only the type of v_s and gives it the type u_s had before the step (u_s != v_s). So by induction the type of x at time t is the type of A_j at time t-j, and
  type_t(x) = type_0(A_t(x)).                                                                                       (2.1)
Since the steps are i.i.d., (A_j) is a Markov chain with transition matrix P started at x.                             (2.2)
**Two walks.** For x != y both walks read the same steps. On different vertices at most one of them moves in a step, because a step has one receiving vertex. If they sit on neighbours p, q,
the step (q -> p) moves the walk at p onto q; from then on both are on the same vertex and move together for ever. They cannot swap places. Theorem 1 and the lower bounds in Theorems 3 and 4
use only one-walk laws and union bounds, no independence. The pair is needed for upper bounds only, see Section 5. Theorem 5 does not use duality (which needs r = 1), only the reversibility of the rates k.
  If type_t(x) != type_t(y) then tau > t.                                                                           (2.3)

## 3. Proof of Theorem 1

**Lemma 3.1.** f(a,b)f(b,c)f(c,a) = X/Y with X = (lambda a+mu b)(lambda b+mu c)(lambda c+mu a), Y = (lambda b+mu a)(lambda c+mu b)(lambda a+mu c), and
  X - Y = lambda mu (2lambda-1)(a-b)(b-c)(a-c).
Proof. X = (lambda^3+mu^3)abc + lambda^2 mu A + lambda mu^2 B with A = a^2b+b^2c+c^2a, B = ab^2+bc^2+ca^2. Y is X with lambda and mu exchanged. So
X - Y = lambda mu (lambda-mu)(A-B), and A - B = (a-b)(b-c)(a-c), lambda - mu = 2lambda - 1. QED

For distinct a,b,c and lambda outside {0,1/2,1} the product is not 1, and reversing the cyclic order inverts it. So there is an order (d_1,d_2,d_3) of {a,b,c} with
  g := f(d_1,d_2)f(d_2,d_3)f(d_3,d_1) > 1.                                                                           (3.1)

**The tree T_m.** Spine vertices v_1,...,v_{3m} and v_{-1},...,v_{-3m}; the prescribed degree of v_i and v_{-i} is d_i := d_{((i-1) mod 3)+1}. Edges v_iv_{i+1} and v_{-i}v_{-i-1} for
1 <= i < 3m, and v_{-1}v_1. Attach d_i - 2 leaves at v_{+-i} for i < 3m and d_{3m} - 1 leaves at v_{+-3m}; all numbers are >= 0. There are 2(sum_{i<=3m}(d_i-1) + 1) = 2m(a+b+c-3)+2 vertices.
**Every n.** For n between two such sizes attach the missing vertices, fewer than 2(a+b+c-3), as a path at a leaf of v_{3m}. This changes no degree on the spine and adds degree 2 only. The crossing and worst-case arguments below use only the
weights of v_1, v_{-1}, x, x', so P_S(tau > t) >= 1 - 2t/G and E_S[tau] >= G/4 hold for these trees too. For degrees 2,3,4 and every n >= 26 (m >= (n-13)/12) this gives trees of maximum degree 4 with
max_S E_S[tau] >= (1/4) exp(lambda mu|1-2lambda|(n-25)/162).
Let R be the component of T_m minus the edge v_{-1}v_1 that contains v_1, and L the other one.

**Weights.** Put pi(v_1) = 1. Since v_1 and v_{-1} have the same degree, pi is symmetric under the reflection. By (3.1) pi(v_{3k+1}) = g^k for 0 <= k <= m-1.
Put x := v_{3m-2}, x' := v_{-(3m-2)}, G := g^{m-1} = pi(x) = pi(x').

**Crossing.** By reversibility P^s(x,v_1) = P^s(v_1,x)pi(v_1)/pi(x) <= 1/G for every s. The only edge between R and L is v_1v_{-1}, so a walk from x that is in L at time t was at v_1 at some time in
{0,...,t-1}. Hence P_x(A_t in L) <= t/G, and by symmetry P_{x'}(A_t in R) <= t/G.                                      (3.2)

**Worst case.** Let S = R. By (2.1) x is a mutant at time t unless A_t(x) is in L, and x' is a resident unless A_t(x') is in R. By (2.3) P_S(tau > t) >= 1 - 2t/G. So
E_S[tau] = sum_{t>=0} P_S(tau > t) >= sum_{0<=t<=G/2}(1-2t/G) >= integral_0^{G/2}(1-2t/G)dt = G/4.                      (3.3)

**Degrees 2,3,4.** Let lambda < 1/2, order (2,3,4). Then X = (3-lambda)(4-lambda)(2+2lambda), Y = (2+lambda)(3+lambda)(4-2lambda), g - 1 = 2 lambda mu(1-2lambda)/Y.
On [0,1/2], (ln Y)' = 1/(2+lambda)+1/(3+lambda)-1/(2-lambda) is decreasing and equals 2/5+2/7-2/3 > 0 at 1/2, so 24 <= Y <= 26.25. As lambda mu(1-2lambda) <= 1/(6 sqrt 3) < 0.0963,
g <= 1 + 0.1926/24 < 1.0081, and ln g >= (g-1)/g >= 2 lambda mu(1-2lambda)/(26.25*1.0081) >= (2/27) lambda mu(1-2lambda).
For lambda > 1/2 use f_{1-lambda} = 1/f_lambda and the reversed order: the same bound with |1-2lambda|. With m-1 = (n-14)/12 the claim follows from (3.3). (Exact check of the bound 2/27 for all lambda in (0,1/2): sim/constant_234.py.)      (3.4)

**One random mutant.** S = {x}. For m >= 2, n = 2m(a+b+c-3)+2 >= 2Delta, so by (0.5) every holding probability of P is at least 1/2 and P has no negative eigenvalue. The spectral formula gives
  P^t(x,x) >= pi(x)/pi(V) for all t >= 0.                                                                           (3.5)
By (0.6) a spine vertex v_i with 3k+1 <= i <= 3k+3 has pi <= rho^2 g^k and its leaves have pi <= rho^3 g^k. Each period has a+b+c-3 vertices, and each end has one more leaf. So
pi(V) <= 2rho^3((a+b+c-3)sum_{k<m}g^k + g^{m-1}) <= 2rho^3(a+b+c-2)g^m/(g-1), and
  P^t(x,x) >= c_0 := (g-1)/(2rho^3(a+b+c-2)g).                                                                       (3.6)
So x is a mutant at time t with probability at least c_0, and x' is one with probability P^t(x',x) <= t/G. By (2.3) P(tau > t) >= c_0 - t/G, and as in (3.3) E_{x}[tau] >= c_0^2 G/2.
The same holds for {x'}. A uniform vertex is x or x' with probability 2/n. QED

Remark. The bound for a random mutant uses only the starting vertices x and x'. From a vertex v, the mutants ever reach x or x' with probability at most pi(v)/G, because the sum of pi over the mutants is a nonnegative
martingale (Section 4, r = 1). From a v with pi(v) much smaller than G the argument above therefore applies only to a rare event. Nothing is claimed about the time or its mean from such v.

## 4. Proof of Theorem 2 (i)

**Lemma 4.1.** If the non-leaf degrees of a connected graph G take at most two values d, d', then G is balanced, with R := max pi/min pi <= rho^4.
Proof. For n = 2 take pi = 1. Otherwise every leaf has a non-leaf neighbour. Put pi = 1 on non-leaf vertices of degree d, pi = f(d,d') on non-leaf vertices of degree d', and pi(l) = pi(v)f(d_v,1) for a leaf l
at v. The ratio condition holds on edges between non-leaf vertices, because f(d,d) = 1 and f(d',d) = 1/f(d,d'), and on leaf edges. All values lie in [rho^-2,rho^2]. QED

**Lemma 4.2.** Let r >= 1, G balanced, phi(M) := sum_{v in M} pi(v). For neighbours u in M, v not in M: pi(v)Q_M(u->v) - pi(u)Q_M(v->u) >= pi(v) lambda (r-1)/(r n^2 d_u).
Proof. Let c := pi(v)k(v,u) = pi(u)k(u,v). Since |M| <= n-1 and F <= rn, rn/F - 1 = (r-1)(n-|M|)/F >= (r-1)/(rn). Since w_v <= r d_v, r/w_v >= 1/d_v. So
n pi(v)Q_M(u->v) = pi(v)(lambda rn/(F d_u) + mu r/w_v) >= c + pi(v) lambda (r-1)/(rn d_u). Since F >= n and w_u >= d_u, n pi(u)Q_M(v->u) = pi(u)(lambda n/(F d_v) + mu/w_u) <= c. QED

**r > 1.** Before absorption there is a boundary edge, so phi has drift at least delta := lambda(r-1) min pi/(r n^3). phi is at most pi(V). So phi(S_{min(t,tau)}) - delta min(t,tau) is a submartingale,
E[min(t,tau)] <= pi(V)/delta, and t -> infinity gives E[tau] <= n max pi/delta = r n^4 R/(lambda(r-1)).
**r < 1.** Exchange the types and insert 1/r: E[tau] <= n^4 R/(lambda(1-r)).
**r = 1.** Both terms in Lemma 4.2 equal c/n, so phi is a martingale. With Phi := pi(V), psi := phi(Phi-phi) lies in [0,Phi^2/4] and has drift -E[(change of phi)^2]. A boundary edge {u,v} is used in one of its directions
with probability (1/d_u+1/d_v)/n >= 2/n^2, and then phi changes by at least min pi. So E[tau] <= (Phi^2/4) n^2/(2 min pi^2) <= n^4R^2/8.
Insert R <= rho^4. QED
**What is known in part (i).** For r = 1 a bound of this kind follows from [3, Theorem 2]: a boundary edge gives E|pi_*(S_1)-pi_*(S_0)| >= 2 mu_*/n^2 with mu_* := min pi_*, hence Psi >= 4 mu_*^2/n^2 and E[tau] <= 16 n^2/mu_*^2, which is at most 16 n^4R^2
for balanced graphs. New at r = 1 is only the observation R <= rho^4. The case r != 1 uses Lemma 4.2.

Remark 4.3. With exactly two degrees R <= rho. So for fixed lambda in (0,1) the time is O_{r,lambda}(n^4) with no dependence on the degree ratio alpha; [1, Theorem 5.3] has O_r(n^4 alpha^2) for r != 1 and
O(n^4 alpha^4) for r = 1, with constants uniform in lambda.
Remark 4.4. By Lemma 4.2 every balanced graph, in particular every tree, has fixation probability at least pi(S)/pi(V) for r >= 1, with equality at r = 1. The case r = 1 is [3, Theorem 1].
Theorem 2 (ii) is Theorem 1 at r = 1 and Theorem 5 (i) near 1.

## 5. Proof of Theorem 3

Perform the steps at the points of a rate-1 Poisson process, independent of the steps. The absorption time tau_c is a sum of tau mean-1 waiting times, and E[tau_c] = E[tau]. The dual walk has semigroup P_t = e^{t(P-I)} and is
irreducible, as k > 0 on every edge; let pi_* be its stationary law, d(t) := max_x |P_t(x,.)-pi_*|_TV, dbar(t) := max_{x,y}|P_t(x,.)-P_t(y,.)|_TV, so d <= dbar <= 2d, and t_mix := min{t : d(t) <= 1/4}.

**Lower bound.** For all A, x, y: P_A(tau_c > t) >= P(x is mutant and y is resident at time t) >= P_t(x,A) - P_t(y,A). So max_A P_A(tau_c > t) >= dbar(t) > 1/4 for t < t_mix, and
max_A E_A[tau_c] >= t/4 for every t < t_mix.

**Upper bound.** The pairs u -> v now occur as independent Poisson processes of rates k(v,u)/n, and a walk at p uses only those with receiving vertex p. While two dual walks sit on different vertices they use disjoint
independent processes, so up to their meeting time M_{xy} the pair has the law of two independent walks X, Y. At t = t_mix we have dbar(t) <= 1/2, so
P(M_{xy} <= t) >= P(X_t = Y_t) = sum_z P_t(x,z)P_t(y,z) >= sum_z min(P_t(x,z),P_t(y,z))^2 >= (1-dbar(t))^2/n >= 1/(4n).
By the Markov property P(M_{xy} > j t_mix) <= (1-1/(4n))^j <= e^{-j/(4n)}. If all dual walks started at time t have coalesced when they reach time 0, all types at time t agree. Fixing x and summing over y:
P(tau_c > j t_mix) <= min(1, n e^{-j/(4n)}). Hence E[tau_c] <= t_mix(4n ln n + 1 + 1/(1-e^{-1/(4n)})) <= t_mix(4n ln n + 4n + 2). QED

So at r = 1 the time is polynomial on a graph family exactly if the mixing time of one dual walk is.
**Relation to known results.** At r = 1 the process is a linear voting model in the sense of [3], with mean matrix P. [3, Theorem 1] gives the fixation probability pi_*(S), and [3, Theorem 2] the upper bound 64/Psi with
Psi = min pi_* times the minimum over S of E|pi_*(S_1)-pi_*(S_0)|/min(pi_*(S),1-pi_*(S)). Upper bounds by meeting and mixing times for coalescing walks are a standard theme, see [3, Section 1] and [4]. Theorem 3 is a tool of this kind, included with proof
because it holds without reversibility; no novelty is claimed for it. [3] gives no lower bound and no slow example.
**Relation of Theorem 1 to known slow examples.** Exponential consensus time from two halves that are pushed apart is known for voters with individual preferences [5, Theorem 3 and Section 4]: there each vertex prefers one of the two opinions as part of
the input. In Theorem 1 no vertex has a preference; the push comes from the update rule and the degrees alone.

## 6. Proof of Theorem 4

**Lemma 6.0.** Let T be a tree with a chain that is reversible for pi, ww' an edge, T_w the component of T - ww' containing w. Then E_w[time to reach w'] = pi(T_w)/(pi(w)P(w,w')).
Proof. u(v) := E_v[time to reach w'] satisfies (I-P)u = 1 on T_w and u(w') = 0. Multiply by pi(v) and sum over v in T_w: the right side is pi(T_w). On the left pi(v)P(v,v') = pi(v')P(v',v) makes the
terms of every edge inside T_w cancel, and the edge ww' leaves pi(w)P(w,w')(u(w)-u(w')) = pi(w)P(w,w')u(w). QED (With rates in place of P the same holds in continuous time.)

For a tree T with n >= 3 vertices let B(T) := max of 1 and of min(pi(x),pi(y))/pi(z) over all x, y and inner vertices z of the path from x to y.

**6.1. max_S E_S[tau] >= B/4.** Trivial for B = 1. Otherwise let x,y,z attain B and let S be the component of T - z that contains x. A walk from x is outside S at time t only if it is at z at a time in {1,...,t}, which has probability at
most t/B as in (3.2); a walk from y is in S at time t only if it was at z before. So P_S(tau > t) >= 1 - 2t/B, and (3.3) gives B/4.

**6.2. max_S E_S[tau] <= C n^5(1+ln n)B/min(lambda,mu), C absolute.** Let z* maximise pi. For neighbours w,w' with w' closer to z*, the expected number of steps from w to w' is pi(T_w)/(pi(w)P(w,w'))
(Lemma 6.0). For y in T_w, y != w, w is inner on the path from y to z* and pi(y) <= pi(z*), so pi(y) <= B pi(w). Hence pi(T_w) <= nB pi(w). Also P(w,w') >= min(lambda,mu)/(n d_w). Degrees along a path add up to at
most 2n. So H := max_x E_x[T_{z*}] <= 2n^3B/min(lambda,mu); the same holds in continuous time. For t = 4H, P_x(T_{z*} <= t) >= 3/4. In continuous time P_s(z*,z*) decreases in s to pi(z*)/pi(V) >= 1/n. So P_t(x,z*) >= 3/(4n) for all x, two independent
walks are both at z* at time t with probability at least 9/(16n^2), and the summation of Section 5 gives the claim.

**6.3. ln B <= kappa n/2 + 3 ln rho.** Let z be inner on the path from x to y, and u_1,...,u_j the non-leaf vertices of the path strictly after z towards x. Then ln(pi(x)/pi(z)) <= ln rho + sum_{i<j} ln f(d_{u_i},d_{u_{i+1}}) + ln rho (first edge; possible last edge into a
leaf). Closing d_{u_1},...,d_{u_j} to a cycle adds a term >= -ln rho, so the sum is at most kappa sum_i(d_{u_i}-1) + ln rho. The same holds towards y with vertices disjoint from the u_i. The non-leaf vertices q of the whole path have a closed neighbourhood of exactly
sum_q(d_q-1)+2 <= n vertices. So the smaller of the two sums of (d-1) is at most n/2.

**6.4. Matching trees.** Take a cyclic sequence with ratio q > 0 and length l, and build the mirrored caterpillar of Section 3 with this period and m repetitions. It has n = 2m sum(d_i-1)+2 vertices and, as in Section 3, B >= exp((m-1) q sum(d_i-1)), so ln B >= qn/2 - O(1). For
other n add fewer than 2 sum(d_i-1) vertices as a path at an end leaf; no degree between x and x' changes. Let q -> kappa. With 6.1 to 6.3 the limit is kappa/2.

**6.5. Size of kappa.** Lower bound: the cycle (2,3,4) or its reverse has ratio |ln g|/6 >= lambda mu|1-2lambda|/81 by (3.4). Upper bound: kappa <= ln rho, as d_i - 1 >= 1. Let lambda < 1/2 (otherwise use f_{1-lambda} = 1/f_lambda and reversal) and q := lambda/mu. Then
ln f(a,b) = ln(b/a) + ln(1+qa/b) - ln(1+qb/a). Along a cycle the first terms cancel and the last are negative, so the sum is at most q sum d_i/d_{i+1} <= q sum d_i/2 <= q sum(d_i-1), using d >= 2 twice. So kappa <= lambda/mu. For lambda <= 1/4 this is at most (16/9)lambda mu
<= (32/9)lambda mu(1-2lambda). For 1/4 <= lambda < 1/2: kappa <= ln(mu/lambda) <= (1-2lambda)/lambda = lambda mu(1-2lambda)/(lambda^2 mu) with lambda^2 mu >= 3/64 there. QED

## 7. Proof of Theorem 5

Notation of Section 3. Time unit: n steps. (Ah)(u) := sum_{v~u}k(u,v)(h(v)-h(u)). K_R := {v_{3m-2},v_{3m-1},v_{3m}} with their leaves, U_R := R minus K_R; K_L, U_L are the reflections. "Constant" means depending on lambda,a,b,c only, never on m.

**7.1 Hitting times.** On U_R let H(u) be the expected hitting time of v_{3m-2} for the walk with rates k(u,v) on R (edge v_1v_{-1} deleted, degrees in k unchanged). Put H = 0 on K_R, and extend H to L by reflection. On the whole tree AH = -1 on U_R and U_L, because H(v_{-1}) = H(v_1).
For 1 <= i <= 3m-3, H(v_i)-H(v_{i+1}) = pi(W_i)/(pi(v_i)k(v_i,v_{i+1})) by Lemma 6.0, W_i := {v_1,...,v_i} with leaves. For 3k+1 <= i <= 3k+3, rho^-2g^k <= pi(v_i) <= rho^2g^k; so pi(W_i)/pi(v_i) <= 3rho^4(1+Delta rho)g/(g-1), and with k >= 1/Delta the increment is bounded by a constant. For a leaf l at v_i,
H(l)-H(v_i) = 1/k(l,v_i) <= Delta. Let C >= 1 be a constant bounding all these increments.

**7.2 The weight.** Let s := min(1/(3C^2 Delta), ln g/(6C)), h := e^{sH}, w := pi h, G := g^{m-1}. For u in U := U_R cup U_L, by e^x-1 <= x + x^2e^{|x|}/2, sC <= 1/3 and (0.5),
  Ah(u) <= h(u)(-s + s^2C^2 Delta e^{1/3}/2) <= h(u)(-s + (s/3)(0.7)) <= -(s/2)h(u).                                 (7.1)
Also w(v_{3m-2}) = G and w(v_1) = e^{sH(v_1)} <= e^{3mCs} <= g^{m/2}.                                                  (7.2)
By reversibility, for u in U: sum_{v~u}(w(v)k(v,u) - w(u)k(u,v)) = pi(u) Ah(u) <= -(s/2)w(u).                          (7.3)

**7.3 Drift.** eps := min(1, s/(6 Delta)). Let r in [1,1+eps], M the mutant set, contained in U. For a boundary edge (u in M, v not in M), F in [n,rn] and w_v in [d_v,r d_v] give n Q_M(u->v) <= r k(v,u) and n Q_M(v->u) >= k(u,v)/r. With phi(M) := sum over M of w and 1-1/r <= r-1,
n times the drift of phi is at most  sum_bd[w(v)k(v,u)-w(u)k(u,v)] + (r-1)sum_bd[w(v)k(v,u)+w(u)k(u,v)].
In the first sum one may sum over all neighbours v of all u in M, since pairs inside M cancel; by (7.3) it is at most -(s/2)phi(M). In the second, w(v)k(v,u) = pi(u)k(u,v)h(v) <= e^{1/3}w(u)k(u,v), so with (0.5) it is at most 3 Delta(r-1)phi(M) <= (s/2)phi(M). So the drift is <= 0.        (7.4)
For the residents N (still r >= 1, N contained in U, u in N, v not in N): n Q(u->v) = lambda n/(F d_u)+mu/w_v <= k(v,u) and n Q(v->u) = lambda rn/(F d_v)+mu r/w_u >= k(u,v). So the drift of the sum over N of w is <= 0 as well.                                                      (7.5)
Exchanging types: for r in [1/(1+eps),1+eps] both types have this property, and for all r <= 1+eps the mutants have it.

**7.4 Proof of (ii).** Start from the single mutant z = v_1. Let sigma be the first time a mutant is in K_L or K_R; the first such vertex is v_{3m-2} or its reflection. phi stopped at sigma is a nonnegative supermartingale with phi_0 = w(v_1) <= g^{m/2} and phi_sigma >= G. Fixation needs sigma < infinity, so
fp(z) <= g^{m/2}/G = g^{-(m/2-1)}.

**7.5 One side only.** Let r in [1/(1+eps),1+eps] and phi_R := sum of w over the mutants in R, whatever happens in L. While the mutants in R lie in U_R, the drift computation is the same except for the edge v_{-1}v_1: in (7.3) it contributes 0 since h(v_{-1}) = h(v_1); a copy of a mutant from v_{-1} to v_1 adds at most
w(v_1) Q <= w(v_1) max(r,1/r) k(v_1,v_{-1})/n <= 2 w(v_1)/n per step (k(v_1,v_{-1}) = 1/d_1 <= 1); a copy from v_{-1} that removes a mutant only lowers phi_R. So with sigma_R the first time a mutant is in K_R,
  P(sigma_R <= t) <= (phi_R(0) + 2t g^{m/2}/n)/G.                                                                    (7.6)
The same holds for residents, and for L.

**7.6 Proof of (i), worst case.** Start with M = L. Absorption needs a mutant in K_R or a resident in K_L. Both potentials start at 0, so P(tau <= t) <= 4t g^{-(m/2-1)}/n, and summing over t gives E[tau] >= (n/8)g^{m/2-1}.

**7.7 Proof of (i), one random mutant.** Let S = {x}, x = v_{3m-2}. For j >= 1 let U^j be the vertices v_i of U_R with i < 3m-2-3j, with their leaves, and Z := R minus U^j. For i <= 3m-2-3q we have pi(v_i) <= rho^2 g^{m-1-q}; for 3m-2-3(q+1) < i we have H(v_i) <= 3C(q+1), so h(v_i) <= g^{(q+1)/2}. Hence for these i
w(v_i)/G <= rho^2 g^{(1-q)/2}, leaves cost a constant factor, and the sum of w over U^j is at most C'g^{-j/2}G. Fix j, a constant, with C'g^{-j/2} <= 1/4. Then |Z| is bounded by a constant.
Order Z \ {x} so that every vertex has x or an earlier vertex as a neighbour. Let E be the event that the first |Z|-1 steps with receiving vertex in Z are the copies along this order, each from the earlier neighbour. All Q lie between k/(2n) and 2k/n, so a step has receiving vertex in Z with probability at most 2 Delta|Z|/n and is a prescribed
copy with probability at least 1/(2 Delta n). So P(E) >= p_1 := (4 Delta^2|Z|)^{-(|Z|-1)}, a constant. Let sigma' be the time of the last of these steps. On E, x stays a mutant up to sigma', and at sigma' all of Z is mutant, so the residents in R lie in U^j and have potential at most G/4.
By the strong Markov property and (7.6) for residents, they reach K_R within t further steps with probability at most 1/4 + 2t g^{-(m/2-1)}/n. By (7.6) from time 0, a mutant is in K_L by time t with probability at most 2t g^{-(m/2-1)}/n. If E holds and neither happens, neither type has taken over by time t. So
P(tau > t) >= (3/4)p_1 - 4t g^{-(m/2-1)}/n >= p_1/2 for t <= p_1 n g^{m/2-1}/16. The same holds for x'. A uniform vertex is x or x' with probability 2/n, so E[tau] >= (2/n)(p_1/2) floor(p_1 n g^{m/2-1}/16) >= exp(cn) for large m. QED

**Remark 7.8 (size of eps).** For the constants above, C may be as large as 3 rho^4(1+Delta rho)Delta g/(g-1), which is several million for degrees 2,3,4, and eps is of order 10^-16. With the actual increments of H in place of this bound eps is larger: for degrees 2,3,4
and m = 6 a computation (Section 9) found C between 60 and 211 and eps between 5*10^-8 and 8*10^-7 for six values of lambda; C still grows with m there, so an eps valid for all m is smaller. No attempt was made to optimise it.

## 7b. Proof of Theorem 6

Let pi_* be the stationary law of P (irreducible, as k > 0 on every edge) and mu_* its smallest value; mu alone is 1-lambda as everywhere. By (2.1) with t = 1 the expected type of v after one step is sum_u P(v,u)type(u), so phi(M) := pi_*(M) is a martingale (this is [3, Lemma 6]). A step changes the type of at most one vertex.
A boundary edge exists before absorption and is used in one of its directions with probability at least 2/n^2 by (0.4), and then phi changes by at least mu_*. As in Section 4, r = 1, with total mass 1: E[tau] <= (1/4) n^2/(2 mu_*^2) = n^2/(8 mu_*^2).
Up to the constant this first inequality is [3, Theorem 2] (Section 4 has the comparison: 16 there in place of 1/8). New here is the bound on mu_*.
**Lower bound on mu_*.** By the Markov chain tree theorem pi_*(v) is proportional to the sum over all spanning trees T of W_v(T), the product of P(x,y) over the edges xy of T, each directed towards v. For two vertices v, w and the same T only the directions on the path of T
between v and w differ. Each reversal changes the product by a factor P(x,y)/P(y,x) = k(x,y)/k(y,x), which lies in [1/rho,rho] by (0.6), (0.7). The path has at most n-1 edges, so W_v(T) >= rho^{-(n-1)}W_w(T), and summing over T gives pi_*(v) >= rho^{-(n-1)}pi_*(w).
As max pi_* >= 1/n, mu_* >= rho^{-(n-1)}/n. Insert this. The matching lower bound exp(Omega(n)) for every n is Theorem 1 with "Every n" in Section 3. QED

## 8. Open

- [C] For every lambda there is r_c(lambda), independent of the degrees, with polynomial time on all graphs for r > r_c. Known: r >= Delta^2 suffices [1, Theorem 4.3].
- The exact exponent at r = 1 over all connected graphs: at least kappa(lambda)/2 (Theorem 4), at most 2 ln rho (Theorem 6). Is it attained by trees?
- In Theorem 3 a factor of order n between the two sides is needed (complete graph: time of order n^2, t_mix of order n). The logarithm is probably not needed.
- Which cyclic degree sequences attain kappa(lambda)?

## 9. Checks by computation

These support the text; no proof depends on them. All programs are in the folder sim.
- theorems_small.py (floating point): all 995 connected graphs with 2 <= n <= 7, six values of lambda, full 2^n-state chain built from the definition of the process. Theorem 3 (both sides), 6.1 on all trees, and Theorem 2(i) for
  r in {1, 3, 1/3, 1.05}: no violation.
- exact_small.py (fractions): all trees with 3 <= n <= 6, five values of lambda. The process and its dual agree exactly, and the fixation probability at r = 1 is pi(S)/pi(V).
- general_graph_bound.py (fractions), 255 cases, and tree_bound.py: the two steps of Theorem 6 on small graphs. ratio_check.py: Lemma 3.1 symbolically. constant_234.py (exact): the constant 2/27 in (3.4).
- section7.py (60 digits): weight, drift and one-sided bound of Section 7 for degrees (2,3,4), (2,5,12), (3,4,7), six values of lambda, on 60 sets per case, not on all sets.
- kappa_check.py (floating point): both bounds on kappa in Theorem 4, with degrees up to 40. part1_one.py: single cases of the full process on trees with 14 and 16 vertices against the dual bounds.
- grow.py with caterpillar.py: the linear system for the two dual walks on trees of the type T_m with degrees (2,20,200), lambda = 0.2113, S = one half of the tree. It gives 2.06*10^7 <= E[tau] <= 1.02*10^8 at n = 878 and
  3.98*10^14 <= E[tau] <= 2.30*10^15 at n = 8762; the lower bound divided by n^3 rises from 0.03 to 592. The controls lambda = 1/2 and a two-degree pattern stay below a constant times n^3. For lambda = 0.45 and 0.55 these sizes are too small to decide.
For degrees 2,3,4 the growth is too slow to be seen at such sizes (paragraph "Size" in Section 1).

## References
[1] arXiv 2511.18252v3 (ITCS 2026). Section 2.1, Theorems 2.4, 3.3, 4.1, 4.3, 4.7, 5.3 and Section 7 read in full text.
[2] arXiv 2512.11164v3. Theorems 3.7, 3.9, 3.12, 3.13, 3.14 read in full text.
[3] The Linear Voting Model. ICALP 2016, LIPIcs 55, 144. Theorems 1 and 2 and Lemma 6 read in full text.
[4] On coalescence time in graphs: when is coalescing as fast as meeting? arXiv 1611.02460 (SODA 2019). Abstract only.
[5] Biased voting and the democratic primary problem. WINE 2008, LNCS 5385, 639-652. Definitions 1, 2, Theorem 3 and the outline of Section 4 seen in full text; its proof was not checked.
