# Cop against an unknown gambler: proofs

## 0. Definitions (as in arXiv 1308.4715, sections 1 and 4)
G is a connected graph with n vertices. The gambler fixes a probability law p on V(G); his positions Y_1, Y_2, ... are independent
with law p. The cop has positions x_1, x_2, ... with x_{t+1} equal or adjacent to x_t. Both move at once and see nothing before capture.
Capture time T = min{t >= 1 : x_t = Y_t} (number of moves up to and including the capture). The cop may randomise and does not know p.

    v(G) = inf over cop strategies  sup over laws p  of  E T.

Here the cop chooses x_1. This is the version that is best for the cop, so all lower bounds below also hold for a prescribed start.
Since the law may depend on the strategy, sup over p is at least the average over any prior on laws; for a prior, some deterministic
path is a best reply. So for every prior P on laws:  v(G) >= min over fixed paths x of E_{p~P} E T.   (Yao)
The published guess (last line of section 4 of the arXiv version; journal version: Discrete Mathematics 339 (2016) 1677-1681, not read):
"Our guess? The right bound is 3n/2, the star being the worst case." A family of graphs with liminf v/n > 3/2 shows that it does not hold, also if it is meant only asymptotically.

## 1. Theorem 1 (star, lower bound). PROVED
Let w = W(1-1/e) = 0.41670..., the solution of w e^w = 1 - 1/e. For n >= 3,   v(K_{1,n-1}) >= (1+w) n - 3.   (1+w = 1.41670...)

Proof. Let N = n-1 be the number of leaves and q = 1-1/N. Prior: with probability a the law is concentrated on one uniformly random leaf
("sitter"); with probability 1-a it is uniform on all leaves. Fix a path x. If some leaf is never visited, E T is infinite.
Number the steps spent on leaves 1, 2, ... ; the j-th leaf step happens at time j + c_j, where c_j is the number of centre steps before it.
Let the k-th new leaf be visited first at leaf step u_k, so 1 = u_1 < u_2 < ... < u_N. Between two different leaves there is a centre step, so
c_j >= k-1 for j >= u_k. No assumption is made on returns to old leaves, waiting on leaves or waiting at the centre.
Sitter:   E T = (1/N) sum_k (u_k + c_{u_k}) >= (1/N) sum_k (u_k + k - 1).
Uniform:  E T = sum_j (1/N) q^{j-1} (j + c_j) >= N + (1/N) sum_j q^{j-1} #{k >= 2 : u_k <= j} = N + sum_{k>=2} q^{u_k - 1}.
(If there are only finitely many leaf steps, E T is infinite.) With g(u) = (a/N) u + (1-a) q^{u-1} the two lines give

    E T >= (1-a) N + a (N-1)/2 - (1-a) + sum_{k=1}^N g(u_k).                                                                  (1)

Write u_k = k + w_k; then 0 <= w_1 <= w_2 <= ... <= w_N. Let G(L) = sum_k g(k+L) and let L >= 0 minimise G on [0, infinity).
g is convex, hence g(k+w_k) >= g(k+L) + g'(k+L)(w_k - L). Both g'(k+L) and w_k - L are nondecreasing in k, so by Chebyshev's sum inequality
sum_k g'(k+L)(w_k-L) >= (1/N) G'(L) sum_k (w_k - L) >= 0: for L > 0 we have G'(L) = 0, for L = 0 we have G'(0) >= 0 and w_k >= 0.
So sum_k g(u_k) >= min_{L>=0} G(L), where G(L) = a(N+1)/2 + a L + (1-a) N (1-q^N) q^L. Inserting this in (1),

    E T >= N - (1-a) + min_{L>=0} [ a L + (1-a) N (1-q^N) q^L ].                                                              (2)

Put h = -ln q, so 1/N <= h <= 1/(N-1), and b = (1-a)(1-1/e). Since q^N <= 1/e, the bracket is at least a L + b N e^{-hL}, whose minimum over
all real L is (a/h)(1 + ln(bNh/a)) >= (N-1) a (1 + ln(b/a)) if b >= a. Take a = w/(1+w). Then b/a = (1-1/e)/w = e^w >= 1 and
a (1 + ln(b/a)) = a (1+w) = w. So E T >= N + (N-1) w - 1 = (1+w) n - 2 - 2w >= (1+w) n - 3.  QED

Remark. For this prior the bound is sharp up to O(1): stay w N steps at one leaf, then visit all leaves once, then stay.
(Against other laws, for example uniform on two leaves, that path is bad; see section 2.)

## 2. Reduction to one gadget
Let H be a rooted tree with b vertices ("gadget"). T_m(H) is a centre vertex c joined to the roots of m copies of H; n = mb + 1.
Prior: a uniformly random copy, then a law from a fixed prior Pi on laws on V(H), placed on that copy.
For a walk in one copy let F = E_{p~Pi} prod over its steps y in H of (1 - p(y)), the probability that the gambler in this copy is not yet caught.

One-gadget programme: a sequence of visits i = 1, 2, ... to one copy with real start times 0 <= th_1 <= th_2 <= ... A visit is a walk that begins
at c, goes to the root, stays in H and ends at the root (the next step is at c); p_i is its number of steps (steps at c included, the way back to the root too), F_i is the value of F after visit i, F_0 = 1.
Price: a function Q on [0,oo), nonincreasing, Lipschitz, with Q = 0 on [tau, oo). Cost of a programme:
    sum_i [ p_i Q(th_i) + th_i (F_{i-1} - F_i) ],   and infinite if F_i does not tend to 0.      C(Q) = infimum of the cost.

### Lemma 2. PROVED     liminf_{m -> oo} v(T_m(H)) / n  >=  ( C(Q) - int_0^oo Q ) / b.
Proof. Let La be a Lipschitz constant of Q, let eta > 0 and 0 < eps <= La*eta. Put P = Q + eps on [0,tau] and P = 0 beyond; P is nonincreasing.
Take a fixed path x with finite E T under the prior. Give each step t to copy h if x_t lies in copy h, or if x_t = c and the next vertex other than c
lies in copy h. Let F_h(t) be the probability of no capture up to t if the gambler is in copy h. Then
    E T = (1/m) sum_h sum_{t>=1} t (F_h(t-1) - F_h(t)),     (1/m) sum_{t>=1} P(t/m) <= int P <= int Q + eps*tau.
Adding both, every step being given to at most one copy,
    E T/m + int Q + eps*tau >= (1/m) sum_h c_h,   c_h = sum_t [ (t/m)(F_h(t-1)-F_h(t)) + P(t/m) 1{t given to h} ].              (3)
Claim: for m large and all h except the copy where the cop starts, c_h >= C(Q) - eta. For the start copy, c_h >= C(Q) - eta - b P(0),
because at most b extra steps (centre, then from the root to the start vertex) turn the first run into a visit.
Proof of the claim. The steps given to h form runs (a run is also split where the cop waits at c between two stays in the copy); run i starts at time m*th_i and has p_i steps. Call a run bad if p_i > eps*m/La or
th_i >= tau - eta. In a run that is not bad every step t has t/m <= th_i + eps/La <= tau and P(t/m) >= Q(th_i) - La p_i/m + eps >= Q(th_i),
and all captures happen at time at least m*th_i. So the runs before the first bad run cost at least their cost as visits of a programme; each of them is followed by a step at c, so it ends at the root.
 (i) No bad run: the runs form a programme, c_h >= C(Q).
 (ii) The first bad run starts before tau - eta and is long: it contains at least eps*m/La steps before time tau*m, each with price at least eps;
      so c_h >= eps^2 m/La, which is larger than C(Q) for m large.
 (iii) The first bad run starts at th >= tau - eta: the weight F left at that moment is caught at time at least tau - eta. The programme that copies the
      earlier runs and then makes full tours of H at time tau (price 0) costs at most eta more. So c_h >= C(Q) - eta.
Inserting in (3): liminf E T/m >= C(Q) - eta - int Q - eps*tau uniformly over paths. Let eps -> 0, then eta -> 0. The prior average bounds v from below
(section 0), and n = mb+1.  QED

### Lemma 3 (finite check). PROVED
Let Q be linear between breakpoints 0 = t_0 < ... < t_M = tau. Then C(Q) is the infimum over programmes with all th_i in {t_0,...,t_M}.
Consequently, let V(z,i) be numbers for the states z = (what F depends on, position in {outside, vertices of H}) and i = 0..M with
 (a) V(outside,i) <= V(outside,i+1);  (b) V(z,i) <= Q(t_i) + t_i (F(z)-F(z')) + V(z',i) for every step z -> z' (entering from outside costs 2 Q(t_i):
 centre and root; leaving costs one step for each vertex passed on the way to the root);  (c) V(z,M) <= tau F(z), and V(z,i) <= t_i F(z) for a set of
 states where the search is cut off. Then C(Q) >= V(start,0).
Proof. A programme with F_i -> 0 can be cut after I visits and finished at time tau for at most tau F_I more, so finitely many visits plus a last
capture at tau suffice. For fixed walks the cost is linear in (th_i) on each cell {th_1 <= ... <= th_I, th_i in [t_{j_i}, t_{j_i + 1}]}, a polytope whose
vertices have all coordinates among the breakpoints. For the second part, add the inequalities along the programme; the cut-off rule (c) is a valid
lower bound since weight F(z) left at time t_i is caught at time t_i or later.  QED

## 3. The star costs at most 3n/2 + 3/2 against every law
Strategy D2: in each tour visit all leaves in a fresh uniformly random order, 2 steps on each leaf (3 steps per leaf with the centre step).
(The source paper states "about 3n/2" for two laws only: one leaf, and uniform on the leaves.)

### Lemma 4. PROVED. Let p_1, p_2, ... >= 0 and q >= 0 with q + sum p_i = 1, c_i = p_i (2-p_i), J(s) = e^{-2qs} prod_i (1 - c_i s).
Then 2 int_0^1 J ds + J(1) <= 1, with equality only if some p_i = 1 or q = 1.
Proof. Reduction to uniform laws: J(s) = exp( sum_i p_i * [(1/p_i) ln(1-c_i s)] + q*(-2s) ), so by convexity of exp
    J(s) <= sum_i p_i (1-c_i s)^{1/p_i} + q e^{-2s}.
So the claim follows if Psi(p) = 2 int_0^1 (1-p(2-p)s)^{1/p} ds + (1-p)^{2/p} <= 1 for 0 < p <= 1; for the limit p = 0 we have
Psi(0) = (1-e^{-2}) + e^{-2} = 1, and Psi(1) = 1. Let 0 < p < 1 and z = (1-p)^{2/p}. Integration gives
    Psi(p) = 2 (1-(1-p)^2 z) / ((2-p)(1+p)) + z,
and Psi(p) < 1 is equivalent to z p (5-3p) < p (1-p), that is (1-p)^{2/p-1} < 1/(5-3p). Now
    (2/p-1) ln(1-p) = -2 - sum_{k>=2} p^k (2/(k+1) - 1/k) < -2,   since 2/(k+1) > 1/k for k >= 2,
so the left side is below e^{-2} < 1/5 < 1/(5-3p).  Equality in the claim needs all p_i in {0,1}.  QED

### Theorem 2. PROVED. For n >= 6, v(K_{1,n-1}) <= 3n/2 + 3/2, by D2.
Proof. N = n-1 >= 5 leaves with masses p_i, centre mass q. Give the leaves independent uniform labels in [0,1] and visit them by increasing label.
Given label s of leaf i, the visit to i is begun without earlier capture in this tour with probability
  R_i(s) = prod_{j != i} [1-s+s(1-q)x_j],  x_j = (1-p_j)^2,   while   1 - c_j s = 1-s+s x_j.
The quotient of the factors is 1 - q s x_j/(1-s+s x_j) <= exp(-q s x_j), and sum_{j != i} x_j >= N-1-2 >= 2, so R_i <= J/(1-c_i s) with J of Lemma 4.
In the same way the probability R of no capture in the whole tour is at most J(1). Expected number of visits begun in a tour:
  sum_i int R_i <= int sum_i J (1 + c_i s/(1-c_i s)) <= N int J + int (-J') s <= (N/2 + 1)(1-J(1)) <= (N/2+1)(1-R).
Tours are independent, so the expected number of visits until capture is at most N/2+1, and each has 3 steps: E T <= 3N/2 + 3 = 3n/2 + 3/2.  QED

### Theorem 3. PROVED. There is a constant d0 > 0 with limsup v(K_{1,n-1})/n <= 3/2 - d0. So 3n/2 is not the value of the star.
Proof. Types: Th = {(p_1 >= p_2 >= ... >= 0; q >= 0), q + sum p_i = 1} with coordinatewise convergence of the p_i; compact (q is the rest, so it also takes
up mass that escapes into ever smaller atoms). For d >= 1 let J_d(s) = e^{-dqs} prod (1 - (1-(1-p_i)^d) s).
(i) Limits. Let a tour with d steps per leaf run in fresh uniform random order on N leaves, laws p^N -> th in Th (atoms = leaf masses; mass on the centre is
 counted in q). Then the probability of no capture during the first sN leaves has limsup at most J_d(s), locally uniformly in s: with labels as in
 Theorem 2 it is at most e^{-d q_N s} prod_j(1-(1-(1-p_j)^d)s) for N large, because sum_j (1-p_j)^d >= N-d-1 >= 2d for the centre factor; and
 |ln(1-(1-(1-p)^d)s) + dps| <= C_d p^2 for p <= 1/(2d), while sum_{j>M} p_j^2 <= 1/M, so the products converge uniformly on Th, for s <= 1.
 (Fixed number of leaves instead of labels: monotone in the number, and Binomial(N,s)/N concentrates at s.) The same estimate shows that
 J_d(s) is continuous on Th. Also J_d(1) = e^{-dq} prod (1-p_i)^d <= e^{-d}.
(ii) Strategy D2 has limit cost (per N) at most A(th) = 3 int_0^1 J_2 / (1-J_2(1)); by Lemma 4 A <= 3/2 with equality only for the sitter (p_1 = 1) and
 for the diffuse type (q = 1).
(iii) Strategy E, with l = 0.4 and D = 100: stay D steps at each of lN/D random leaves; then a tour with 1 step per leaf; then repeated tours with D steps
 per leaf; all orders fresh. Limit cost at most
   B(th) = (D+1) int_0^{l/D} J_D + J_D(l/D) [ 2 int_0^1 J_1 + J_1(1) (D+1) int_0^1 J_D / (1-J_D(1)) ],
 continuous and bounded on Th. Sitter: B <= l(1+1/D) + 1 = 1.404. Diffuse type:
   B <= (1+1/D) [ (1-e^{-l}) + 2 e^{-l}(1-1/e) + e^{-l-1} ] = (1+1/D)(1 + e^{-l}(1-1/e)) < 1.439.
(iv) Mix: E with probability eps, D2 otherwise. Let U be a neighbourhood of the two special types with B < 1.45 on U. On U the cost is at most
 3/2 - 0.05 eps. On the compact set Th \ U we have A <= 3/2 - g with g > 0, so the cost is at most 3/2 - g + eps*sup B, below 3/2 - g/2 for eps small.
 If laws p^N had cost above max of these two bounds + o(1), a convergent subsequence would contradict (i)-(iii).  QED
Remark. Together with Theorem 1 the star constant lies in [1.41670, 3/2 - d0]; numerical values see section 5.

## 4. Upper bounds for all connected graphs
The cop uses a spanning tree T of G (n >= 3) with L leaves and I = n - L inner vertices; la = L/n.
Plan: a law nu on schedules (d_1,...,d_R) in {0,1,2,...}^R with finite support, switches w_1,...,w_R in {0,1}, and a tail (phi,d,w), 0 < phi <= 1, d >= 1.
Every leaf draws its own schedule from nu, independently. Round j: take T without the leaves with d_j = 0 ("pruned"), walk once around it (closed
depth-first walk from an inner root r, each edge twice), start with one more step at r, stay d_j steps in all on each other leaf; if w_j = 1, wait one more step at each
inner vertex that has leaf neighbours in T, all of them pruned. A round is then a sequence r, ..., r, so it can also be walked backwards and joined to the next round. A fair coin decides whether the round is walked forwards or backwards. After round R come tail
rounds for ever: each leaf is kept with probability phi (fresh draws) and gets d steps, switch w. A plan may itself be drawn at random from a finite list.
Notation: D_j = d_1+...+d_j; mu(la) = min(la,1-la);
  t_j = 2(1-la) + la E[(d_j+1) 1{d_j>0}] + w_j mu(la) P(d_j=0),     t = 2(1-la) + la phi (d+1) + w mu(la)(1-phi);
  leaf laws, 0 < p <= 1:  s_j(p) = ( E (1-p)^{D_j} )^{1/p},  rho(p) = (1-phi+phi(1-p)^d)^{1/p};
  inner law:  s_j = e^{-M_j}, rho = e^{-M}, where a round counts 2 if w_j = 1 or P(d_j=0) = 0 and 1 otherwise, M_j is the sum of the counts of rounds
  1..j and M the count of a tail round;      s_0 = 1;
  C = sum_{j=1}^R t_j (s_{j-1}+s_j)/2 + s_R t (1+rho) / (2(1-rho)).

### Theorem 4. PROVED. With this plan E T <= n * max( sup_{0<p<=1} C(p), C(inner) ) + O(1) for every law of the gambler; O(1) depends on the plan only.
For a plan drawn at random the same holds with the average of C over the draw.
Proof. (0) Visits. A closed walk around a tree T' enters each vertex u != r exactly deg_{T'}(u) times and r deg_{T'}(r) times, plus the waiting step at r.
In every round every inner vertex is visited at least once. It is visited at least twice if the round counts 2: let u be inner. If a leaf of u is kept or u has
two inner neighbours, its degree in T' is at least 2 (for u = r the waiting step also helps). Otherwise all leaves of u are pruned (so w_j = 1) and the
extra step is the second visit. The vertices with leaf neighbours number at most min(I,L) = mu(la) n, and each loses all its leaves with probability at most
P(d_j=0). So the length tau_j of round j has E tau_j <= t_j n + 1.
(i) One round. Fix the schedules. A round is a sequence y_1..y_tau of vertices, caught at step i with probability p(y_i) independently. For one
and the same pattern of successes the forward and the backward number of steps used add up to at most tau+1 if there is a success and to 2 tau if not.
So the expected number of steps used is at most tau (1+S)/2 + 1/2, S = prod (1-p(y_i)).
(ii) Let S_j be the probability of no capture in rounds 1..j given the schedules. Then S_j <= X_j := prod_{leaves}(1-p_i)^{D_{i,j}} prod_{inner}(1-p_u)^{M_j},
and round j costs at most tau_j (X_{j-1}+X_j)/2 + X_{j-1}/2, because it is played only if nothing was caught before. (The terms X_{j-1}/2, and the 1 in E tau_j <= t_j n + 1, add up to O(1): E X_j decreases geometrically in the tail, see (iii).) Here tau_j = const + sum_{leaves} Y_i + w_j sum_u N_u with Y_i = (d_{i,j}+1)1{d_{i,j}>0} <= K and
N_u = product over the leaves i at u of 1{d_{i,j}=0}.
(iii) Averages. Let X = prod_i x_i, 0 <= x_i <= 1, x_i depending on the schedule of leaf i only. Then
 E[Y_i X] - E Y_i E X <= K (1-E x_i)   and   E[N_u X] - E N_u E X <= 1 - prod_{i at u} E x_i <= sum_{i at u} (1-E x_i).
Both sums over all leaves are at most (K+1) sum_i (1-E(1-p_i)^{D_i}) <= (K+1) D_max sum p_i <= (K+1) D_max. So up to O(1) the averages of tau and X may be
taken separately. In the tail the draws of a round are independent of the earlier ones, so the error of round j is at most (K+1) d E X_{j-1}, and these errors form a
geometric series, because E X shrinks per round by a factor at most exp(-phi): sum_leaves phi(1-(1-p_i)^d) + sum_inner p_u >= phi.
(iv) Reduction to uniform laws. E X_j = exp( sum_leaves p_i kap_j(p_i) + sum_inner p_u kap'_j(p_u) ), kap_j(p) = ln s_j(p),
kap'_j(p) = (M_j/p) ln(1-p) <= -M_j. The total cost is a sum with nonnegative coefficients of products of such exponentials (expand 1/(1-rho)), hence a
convex function of the probability vector that puts weight p_i on the point (p_i, leaf or inner); so it is at most the average, with weights p_i, of
the costs at single points, which are n C(p_i) and at most n C(inner).  QED

Remarks. (a) For fixed p and a fixed plan C is linear in la on [0,1/2] and on [1/2,1]: a plan is checked on an interval of la at its two end points.
(b) For the star (I = 1, la = 1-1/n) take la = 1: for a fixed plan C is linear in la near 1 with a slope that is bounded uniformly in the law (s_j <= 1, rho <= e^{-phi}),
so n*C changes by O(1) only. Many thin rounds are then free of charge.
(c) The published 1.95328 n is the plan "one tail, d = 1 or 2 drawn at random" in this family.

### Corollary 5. For every connected graph v(G) <= 1.6684 n + O(1).   PROVED, computer-assisted (interval arithmetic).
Proof. The range of la = L/n is divided into seven intervals, none with 1/2 in its interior, and each has its own plan, drawn at random from 3 to 5 plans with 5 to 10 rounds. In every file the shares and the weights sum to exactly 1. The plans are given with
exact decimal shares in the files sim/certs/plan_<la1>_<la2>.json. By remark (a) and Theorem 4 it is enough to bound the average of C at the two end points, for all p in (0,1] and for the inner law.
sim/ub_check.py does this in interval arithmetic on adaptive cells [p1,p2], with the two bounds
  ln s_j <= -E D_j + p2 E D_j(D_j-1)/2   and   ln s_j <= ln( E(1-p1)^{D_j} ) / p2,   and the same two for rho.
| interval of la | certified upper bound for the average of C |
|---|---|
| [0, 0.5] | 1.63290 |
| [0.5, 0.7] | 1.66780 |
| [0.7, 0.8] | 1.66840 |
| [0.8, 0.85] | 1.65820 |
| [0.85, 0.9] | 1.64080 |
| [0.9, 0.95] | 1.61240 |
| [0.95, 1] | 1.57270 |
The largest value is 1.66839964 < 1.6684. For a given graph the cop knows la and takes the plan of its interval; the O(1) terms are bounded by the largest one of the seven plans.  QED
(sim/ub_cross.py evaluates the same plans in floating point on a grid of p; it is a cross-check only.)
Remark (NUMERICAL). One simple plan for all la gives about 1.853 n: with probability 0.3 one round with P(d_1 = 5) = 0.16, P(d_1 = 0) = 0.84, w_1 = 0, then the tail (1,2,0) for ever; with
probability 0.7 only the tail. At la = 0, 1/2, 1 the leaf laws cost at most 1.5549, 1.6966, 1.8529 and the inner law at most 1.7931 (floating point). The largest value is the limit p -> 0 at la = 1,
0.3 * 1.58068 + 0.7 * 1.9696 = 1.8529.

## 5. The star: reduction to one leaf (lower bounds by richer priors)
Prior on laws: weight la_K for K in a finite set KK of positive integers (uniform on a random set of K leaves), weight la_oo for "uniform on all N leaves"; the
weights add up to 1. Data: 0 = t_0 < ... < t_M = tau; step functions y_K : [0,tau) -> [0,1] and y_oo : [0,tau) -> [0,oo), constant on each
[t_j,t_{j+1}); a price P >= 0, nonincreasing, linear on each [t_j,t_{j+1}], zero from tau on, with
  (A)  P(th) >= la_oo int_th^tau e^{-y_oo} dt   for 0 <= th <= tau.
One-leaf programme: visits at times 0 <= th_1 <= th_2 <= ... with d_i >= 1 steps; n(t) = sum of the d_i with th_i <= t. Its cost is
  Gam = int_0^tau [ sum_K la_K K y_K^{K-1} (1-1/K)^{n(t)} - la_oo e^{-y_oo} n(t) ] dt + sum_i (d_i+1) P(th_i)          ((1-1/1)^0 = 1, 0^n = 0).

### Lemma 5. PROVED
liminf v(K_{1,N})/N >= inf Gam - int P - int_0^tau [ sum_K la_K (K-1) y_K^K - la_oo e^{-y_oo} (1+y_oo) ] dt,  and inf Gam is attained with all th_i in {t_j}.
Proof. Let x be a path, n_i(t) the number of the first floor(tN) steps that are spent on leaf i, m_K = (1/N) sum_i (1-1/K)^{n_i}, u = (1/N) sum_i n_i.
E T >= N int_0^tau P(T > floor(tN)) dt. Given "K leaves" the probability of no capture is the mean of prod_{i in A} (1-1/K)^{n_i} over K-sets A; drawing with
instead of without replacement changes it by at most K^2/N, and gives m_K^K. Given "all" it is (1-1/N)^{Nu} >= e^{-u} - O(1/N), as u <= tau.
Convexity: m^K >= K y^{K-1} m - (K-1) y^K for m,y >= 0, and e^{-u} >= e^{-y}(1+y-u). Both right sides are averages over the leaves, so
  E T/N >= (1/N) sum_i int_0^tau [ sum_K la_K K y_K^{K-1}(1-1/K)^{n_i} - la_oo e^{-y_oo} n_i ] dt - int[...] - O(1/N).
Price: (1/N) sum_{s>=1} P(s/N) <= int P. Give each centre step to the leaf visited next. So E T/N + int P + int[...] + O(1/N) >= (1/N) sum_i Gam_i, where
Gam_i is the cost of leaf i with its true step times. Fix D0. In a run on leaf i of d > D0 steps drop the steps after the first D0. A dropped step at time t'
pays P(t') and lowers the integral of the last type by at most la_oo int_{t'}^tau e^{-y_oo} <= P(t') by (A); on the other types all dropped steps of leaf i
have together an effect of at most del(D0) = tau sum_K la_K K (1-1/K)^{D0}, because n_i >= D0 already. In the shortened runs move all steps to the start of
the run: this increases n, hence lowers the integrand, and changes the price by at most Lip(P)(D0+1)/N per step, in total O(1/N) for the average over
the leaves. The result is a one-leaf programme. So (1/N) sum_i Gam_i >= inf Gam - del(D0) - O(1/N); N -> oo, then D0 -> oo.
Breakpoints: for fixed (d_i) Gam is linear in (th_i) on cells as in Lemma 3.  QED
Finite check: V(n,j) = value from time t_j on with n steps done, V(n,j) = min( w_j(n), min_{d>=1} (d+1)P(t_j) + w_j(n+d) ), w_j(n) = (t_{j+1}-t_j) *
[integrand on slot j at n] + V(n,j+1), V(n,M) = 0. The states n >= n* may be cut off: drop there the types K (terms >= 0) and count n as n*; by (A)
further steps do not lower the cost. Then inf Gam >= V(0,0).

### Theorem 8 (star constant). PROVED, computer-assisted (exact rational and interval arithmetic).
    1.44904 <= liminf v(K_{1,n-1})/n  and  limsup v(K_{1,n-1})/n <= 1.4654.
Proof. Lower bound: Lemma 5 with the certificate sim/certs/starcert_2_120.json (KK = {1,2,3,4,5,6,8,11,16,30}; the weights are about 0.244 on one leaf, 0.287 on 5 or 6
leaves, 0.469 on all leaves; tau = 6; 170 slots; states cut at n* = 120), evaluated by sim/star_check.py with integers rounded down (scale 10^24): 1.449047.
The number e^{-y_oo} is a decimal E_j, and E_j (1 - ln E_j) is bounded below by interval arithmetic.
Upper bound: Theorem 4, remark (b), with the plan sim/certs/plan_1.0_1.0.json (drawn at random from 3 plans with 18 rounds). sim/ub_check.py encloses its cost at la = 1 for all p in (0,1] and
for the inner law by interval arithmetic, as in Corollary 5: at most 1.46539981 < 1.4654.  QED
A second plan, with 170 thin rounds in which a leaf moves through its states by the transition probabilities in sim/certs/starcert_2_120.json, and tail (1,2,0), is enclosed in the same way by
sim/star_check.py: at most 1.46619.
What this second plan looks like (all counts per leaf): 3 steps on the first 4% of the leaves, then 2 steps on about 40%, then 1 step on about 23% (from time
1.4 n to 1.85 n), then again 2 steps on the rest, later returns to old leaves. No long stays: the laws on 4 to 6 leaves punish them. The rest of the gap comes
mainly from dropping all costs after tau = 6 on the lower side; the float value of the common programme is 1.4646 (NUMERICAL).

## 6. Trees that are worse than the star and worse than 3n/2
Tree S(m,l,k): a centre with m legs; each leg is a path of l vertices, and the last vertex of the leg ("hub") carries k leaves. n = 1 + m(l+k).
(l = 1: a rooted tree of depth 2.) Prior: with probability a the gambler sits for ever on one uniformly random leaf of the tree; with probability 1-a he
picks a random hub and is uniform on its k leaves.

### Theorem 6. PROVED, computer-assisted (exact rational arithmetic). For fixed l,k with a certificate from the table, liminf_{m -> oo} v(S(m,l,k))/n >= the certified value.
Proof. Gadget H = leg with its k leaves, b = l+k, in Lemmas 2 and 3. After s different leaves and u leaf steps in one gadget
F(s,u) = a (1-s/k) + (1-a)(1-1/k)^u, so the state is (s,u) with the position (outside, hub, leaf). A visit that uses no leaf can be left out (no weight, cost
>= 0), and so can detours inside a leg. Hence the moves are: outside -> hub, 1+l steps; hub -> new leaf (s+1,u+1), 1 step, if s < k; hub -> old leaf
(s,u+1), 1 step, if s >= 1; leaf -> same leaf (s,u+1), 1 step; leaf -> hub, 1 step; leaf -> outside, l steps. Cut-off: u = U, rule (c) of Lemma 3.
The programme sim/tree_check.py takes a, the breakpoints and the prices Q from the certificate as exact decimals, computes the largest V allowed by
(a)-(c) backwards in u with integers rounded down (scale 10^30), and returns (V(start,0) - int Q)/b, a rigorous lower bound.  QED
Table (certificates sim/certs/cert_6_2.json and sim/certs/cert_12_3.json, exact check by sim/tree_check.py):
| legs l | leaves k | a | certified liminf v/n >= |
|---|---|---|---|
| 2 | 6 | 0.2220 | 1.50992 |
| 3 | 12 | 0.2416 | 1.53608 |
Both exceed 3/2, while by Theorem 2 the star costs at most 3n/2 + 3/2. So the bound 3n/2 fails for some trees, and the star is not the worst graph:
the star is not the worst case, and the conjectured value 3n/2 does not hold.

### Lemma 7 (richer priors with the same state). PROVED. Not used for the numbers above
Let the gambler be uniform on a random set of K leaves of a random hub (1 <= K <= k). If the cop has spent u steps on s different leaves of this hub, then the
probability of no capture is at least
    F_K(s,u) = C(k,K)^{-1} sum_i C(k-s,K-i) C(s,i) (1-1/K)^{i u/s}      (F_K(0,0) = 1; exact for K = 1 and K = k).
Proof. With n_j steps on leaf j and x_j = (1-1/K)^{n_j} the probability is e_K(x)/C(k,K), e_K the elementary symmetric polynomial. Split the leaves into the k-s
unvisited ones (x_j = 1) and the s visited ones: e_K = sum_i C(k-s,K-i) e_i(visited), and by Maclaurin's inequality e_i >= C(s,i) (prod x_j)^{i/s}, where
prod x_j = (1-1/K)^u.  QED
In Lemmas 2 and 3 the cost of a programme is also sum_i p_i Q(th_i) + int_0^oo F dt, so F may be replaced by a lower bound that depends on (s,u):
with V'(z,i) = V(z,i) - t_i F(z) the rules read V'(outside,i) <= (t_{i+1}-t_i) F(z) + V'(outside,i+1); V'(z,i) <= (steps) Q(t_i) + V'(z',i) for moves;
V' = 0 at t_M and at the cut-off. For a prior with weights la_K take F = sum_K la_K F_K. Only lower bounds of F are needed.
