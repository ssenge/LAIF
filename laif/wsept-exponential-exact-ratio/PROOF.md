# Smith's rule (WSEPT) with exponential processing times: the exact worst-case ratio

Marks: PROVED, CONJECTURED, NUMERICAL.

## 0. Setting and results

m identical machines, jobs j = 1..n, independent p_j ~ exp with mean a_j > 0, weights w_j > 0. A policy decides at
each time from the history only. rho(m) = sup over instances of E[WSEPT cost] / inf over policies of E[sum w_j C_j],
where WSEPT = list scheduling by w_j / a_j, largest first, ties broken adversarially (tiny changes of the weights
enforce any tie-breaking, so the supremum does not depend on the tie rule).

For x_1..x_m >= 0 and s > 0 let tau = tau(x, s) be the water level: sum_i (tau - x_i)^+ = s, and
f(x, s) = (1/2) sum_i max(tau, x_i)^2  ( = min of (1/2) sum (x_i + y_i)^2 over y >= 0, sum y_i = s ); f(x, 0) = (1/2) sum x_i^2.

**Theorem 1 (every fixed m). PROVED.** With independent X_i ~ exp(mean a_i) (X_i = 0 if a_i = 0),
  rho(m) = sup over a in [0, inf)^m of  [ sum_i (1/2 + a_i + a_i^2) ] / E f(X, m).
The upper bound holds even against the best PREEMPTIVE non-anticipatory policy.

**Theorem 2 (all m). PROVED.** Let x > 0 be the root of 2 sinh x = 1 + x (x = 0.814096796...). Then
  sup_m rho(m) = lim rho(m) = rho* := 1 / (1 - e^(-2x)) = e^x / (1 + x) = 1.2442203207...
So WSEPT is a rho*-approximation for P | p_j ~ exp | E sum w_j C_j for every m, and no smaller constant is possible.
Before: upper bound 4/3, lower bound 1.243 (1.2436 in the text of the 2013 paper).

Further results in this file (all PROVED): Theorem 3 (lower bound for every policy, Section 3); Corollary 6 (two machines:
1.22043); Theorem 4 (rho* is the worst case over the whole class of laws with decreasing mean residual life and no mass at 0);
Theorem 5 (exact ratio for every such shape, a one-line formula); Theorem 6 (exact ratio 1 + (1+D)/(2+2 sqrt(2+2D)) for all laws
with squared coefficient of variation at most D, 0 <= D <= 1; the lower bound there is not claimed as new); Theorem 9 (D >= 1: upper bound, exact for
infinitely many D, asymptotically exact, 1 + sqrt(D)/2).

## 1. Reduction to equal ratios. PROVED

Lemma 1. It suffices to consider w_j = a_j for all j and an arbitrary list order.
Proof. Let r_j = w_j / a_j, r_1 >= ... >= r_n, r_{n+1} = 0. For every policy
  sum_j w_j E C_j = sum_k (r_k - r_{k+1}) * sum_{j <= k} a_j E C_j.
Under WSEPT the starting times of jobs 1..k do not depend on the later jobs, so sum_{j<=k} a_j E C_j is the cost of
list scheduling (order 1..k) for the instance {1..k} with weights a_j. Under any policy for all jobs, the same sum is
the cost for {1..k} of a policy that may also idle and use independent extra randomness. Hence if
list cost <= c * (cost of any such policy) for every equal-ratio instance, then it holds term by term. []

From now on w_j = a_j. For a set A of jobs write a(A) = sum of a_j, q(A) = sum of a_j^2 over A. If A_t is the set of
jobs not completed at time t, then sum_j a_j C_j = integral over t of a(A_t).

## 2. Exact cost of a list schedule. PROVED

Lemma 2. Let n > m, and let R be the random set of the m jobs that are running right after the last job of the list
has started, S = rest. Then the expected cost of the list schedule is E c(R) with
  c(R) = [ a(S)^2 + 2 a(S) a(R) + q(S) ] / (2m) + q(R).
Proof. Let T be the starting time of the last job, H(A) = (a(A)^2 + q(A)) / (2m). For t < T a job is waiting, so
exactly m jobs run, a set Q of size m, and job j in Q ends with rate 1/a_j. The drift of H(A_t) is
  sum_{j in Q} (1/a_j) [ (a(A) - a_j)^2 - a(A)^2 - a_j^2 ] / (2m) = sum_{j in Q} (-2 a(A)) / (2m) = - a(A).
So E integral_0^T a(A_t) dt = H(all jobs) - E H(R) (Dynkin; finitely many jumps, bounded H, E T finite). At time T
exactly the jobs of R are alive, all are running, by memorylessness each needs another a_j in expectation, so the cost
after T is E q(R). Sum: H(all) - H(R) + q(R) = c(R), since a(all) = a(S) + a(R). []
If n <= m every job starts at time 0 and the list schedule is optimal.

## 3. Lower bound for every policy, also preemptive ones. PROVED

For a set R of at most m jobs and s >= 0 put F(R, s) = E f(X, s), where machine i <= |R| has X_i ~ exp(mean a_i) of its
own job of R, and the other machines have X_i = 0. (F is the cost of: all of R first, "sand" s poured on free machines.)

Lemma 3 (calculus of f). For s > 0, with L_i = max(tau, x_i):
 (a) df/ds = tau;  (b) df/dx_j = L_j;  (c) f(x, s) - f(x, s-b) <= b tau(x, s) - b^2/(2m) for 0 <= b <= s;
 (d) sum_i L_i = s + sum_i x_i.
Proof. (d) is the definition of tau. (a), (b): f = (1/2) sum L_i^2, df = sum L_i dL_i. If s grows by ds, only the L_i
at level tau move and by (d) they move by ds in total, so df = tau ds. If x_j > tau grows, only L_j = x_j moves and
df = x_j dx_j; if x_j < tau, the levels tau move by dx_j in total, df = tau dx_j. f is C^1 in s and x (piecewise
smooth, derivatives continuous). (c): d tau/ds = 1/#{i : x_i < tau} >= 1/m, so tau(u) <= tau(s) - (s-u)/m; integrate
over u in [s-b, s]. []

Lemma 4. For j in R:  F(R, s) - F(R - j, s) = a_j E L_j, where L_j = max(tau(X, s), X_j).
Proof. Fix the other X_i. By Lemma 3(b), f(X_j) - f(0) = integral_0^{X_j} L_j(x) dx. For an exponential variable with
mean a, E integral_0^X g(x) dx = integral g(x) e^{-x/a} dx = a E g(X). (For s = 0 read L_j = X_j; same proof.) []

Theorem 3. Let J be a set of jobs with w_j = a_j, R a subset of J, |R| <= m, S = J - R. Then every non-anticipatory
policy, preemptive or not, idling or not, using extra independent randomness or not, has expected cost at least
  Phi(J) := F(R, a(S)) + q(S) / (2m).
Proof. For a set A of alive jobs put Phi(A) = F(R∩A, a(S∩A)) + q(S∩A)/(2m); Phi(empty) = 0.
Claim: for every A and every Q inside A with |Q| <= m,
  sum_{j in Q} (1/a_j) [ Phi(A) - Phi(A - j) ] <= a(A).                                                  (*)
Let s = a(S∩A), let X, tau, L_i belong to (R∩A, s). For j in Q∩R the term equals E L_j by Lemma 4. For j in Q∩S
(then s >= a_j > 0) it equals (1/a_j) E[f(X, s) - f(X, s - a_j)] + a_j/(2m) <= E tau by Lemma 3(c). The jobs of Q∩R
occupy |Q∩R| of the m machines of the picture; there are at most m - |Q∩R| jobs in Q∩S, and tau <= L_i for each of
the remaining machines i. So the sum is at most E sum_i L_i = s + a(R∩A) = a(A) by Lemma 3(d). This is (*).
Let a policy have alive set A_t and running set Q_t, |Q_t| <= m. Q_t is predictable (fixed by the past), and extra randomness is
independent of the processing times. So a running job j ends with rate 1/a_j whatever the
history is (memorylessness; a preempted job has a fresh exponential remainder). By Dynkin's formula and (*)
  Phi(J) - E Phi(A_t) = E integral_0^t sum_{j in Q_u} (1/a_j)[Phi(A_u) - Phi(A_u - j)] du <= E integral_0^t a(A_u) du.
If the cost is finite, A_t is empty for large t almost surely and E Phi(A_t) -> 0 (Phi bounded). []

## 4. Proof of Theorem 1. PROVED

Upper bound. By Lemma 1 take w_j = a_j, and n > m. Put c0(R, s) = s^2/(2m) + s a(R)/m + q(R) for |R| = m. Then
c0(R, s) = E (1/2) sum_i (X_i + s/m)^2 >= F(R, s), because y_i = s/m is admissible in the minimum defining f. For each
m-subset R, with s = a(S), D = q(S)/(2m), Lemma 2 and Theorem 3 give
  c(R) / OPT <= (c0(R,s) + D) / (F(R,s) + D) <= c0(R,s) / F(R,s).
Scale time so that s = m: c0 = sum_i (1/2 + a_i + a_i^2) and F = E f(X, m). Average over R (Lemma 2). []

Lower bound (instances). Fix a in [0, inf)^m, R = {i : a_i > 0}. Take N > m sand jobs with mean m/N and the jobs of R, all
weights equal to the means, list order: sand first, then R (a legal WSEPT order; by a tiny change of weights the only one).
(i) List cost -> c0 = sum_i (1/2 + a_i + a_i^2). All m machines are busy until the last start, so while more than m sand
jobs are unfinished, sand jobs end at rate m * (N/m) = N, and the k-th sand completion has mean k/N for k <= N-m. The
last m sand jobs end at most O(m^2/N) later in expectation. So the sand cost (m/N) * sum of completion times tends to
m/2. A job of R starts not before the (N-m+1)-th and not after the last sand completion (|R| <= m), so its start tends
to 1 in mean and its cost to a_i (1 + a_i).
(ii) The policy "R at time 0, sand whenever a machine is free" has cost at most F + o(1). Given X, the free machine time
up to t is sum_i (t - X_i)^+, and measured in this clock sand jobs end at rate N/m, independently of X; so for k <= N-m the k-th sand
completion is tau(X, Gamma_k), E Gamma_k = k m/N. u -> tau(X, u) is concave for u > 0 (slope 1/#{x_i < tau} is
non-increasing), so by Jensen E tau(X, Gamma_k) <= E tau(X, k m/N). After the (N-m)-th completion at least one machine
is free for sand, so the last m sand jobs end at most m^2/N later in expectation. Hence the cost is at most
  q(R) + (m/N) sum_{k<=N-m} E tau(X, km/N) + o(1) -> q(R) + E integral_0^m tau(X, u) du = E f(X, m),
by Lemma 3(a) and E f(X, 0) = q(R) (Riemann sums of a monotone function; tau(X,u) <= max X + u is integrable).
So the ratio of these instances has limit at least c0 / E f(X, m). []

## 5. Proof of Theorem 2. PROVED

Let x > 0 solve 2 sinh x = 1 + x, i.e. e^x = 1 + x + e^{-x} (unique: 2 sinh x - 1 - x increases from -1). Put
  rho = e^x/(1+x),   theta = (1+x)/(e^x - 1).
Since 1 + x = e^x - e^{-x}: rho = 1/(1 - e^{-2x}). Two identities:
 (I1) rho * theta * (2 - theta) = 1.   It says e^x (2 e^x - 3 - x) = (e^x - 1)^2, i.e. e^{2x} - (1+x) e^x - 1 = 0. True.
 (I2) rho - 1/theta = 1/(1+x).        Direct.
Step 1. For every y >= 0 with sum y_i = m and every X >= 0:
  (1/2)(X_i + y_i)^2 >= theta y_i + X_i^2/2 - (1/2)((theta - X_i)^+)^2
(if X_i >= theta, use X_i y_i >= theta y_i; if X_i < theta, minimise X_i y + y^2/2 - theta y over y). Sum over i, use
sum theta y_i = m theta, and take expectations; E ((theta-X)^+)^2 = theta^2 - 2 a theta + 2 a^2 (1 - e^{-theta/a}) gives
  E f(X, m) >= sum_i G(a_i),   G(a) = theta - theta^2/2 + a theta + a^2 e^{-theta/a}   (G(0) = theta - theta^2/2).
Step 2. Claim: 1/2 + a + a^2 <= rho G(a) for all a >= 0, with equality at a = 0 and at a* = theta/x.
At a = 0 this is (I1). For a > 0 put y = theta/a; by (I1) and (I2)
  rho G(a) - (1/2 + a + a^2) = a [ rho theta - 1 - a (1 - rho e^{-y}) ] = a theta [ 1/(1+x) - psi(y) ],
  psi(y) = (1 - rho e^{-y}) / y.
psi -> -inf for y -> 0 (rho > 1), psi -> 0 for y -> inf, and psi'(y) = 0 iff rho (1+y) e^{-y} = 1 iff y = x, because
(1+y) e^{-y} is strictly decreasing and rho = e^x/(1+x). psi(x) = (1 - 1/(1+x))/x = 1/(1+x) > 0 is the maximum. []
Steps 1 and 2 with Theorem 1 give rho(m) <= rho for every m.
Step 3 (tightness). Let kappa = (theta - 1) / (a* (1 - e^{-x})) = 0.44876..., in (0,1). Take k = floor(kappa m) jobs with
mean a* = 1.77256... and m - k zeros. The averages (1/m) sum (t - X_i)^+ converge almost surely, uniformly for t in
compact sets, to B(t) = t - kappa a* (1 - e^{-t/a*}), which is strictly increasing with B(theta) = 1. So tau(X, m) -> theta
almost surely, and tau <= m/(m-k) is bounded; hence E f(X, m)/m -> (1/2)(1-kappa) theta^2 + (kappa/2) E max(theta, X)^2.
Because B(theta) = 1 this equals (1-kappa) G(0) + kappa G(a*). By the equality cases of Step 2, rho times this is
(1-kappa)/2 + kappa (1/2 + a* + a*^2) = c0/m. So liminf rho(m) >= rho, and with the upper bound lim = sup = rho. []

Remarks. PROVED:
- rho(m) < rho* for every m: c0 - E f = O(max a_i) while E f >= max a_i^2, so the ratio tends to 1 when max a_i -> inf;
  the supremum in Theorem 1 is attained at some a (compactness, continuity). If a = 0 the ratio is 1. Otherwise
  Step 1 is strict with positive probability (equality needs tau(X, m) = theta), so the ratio is below rho*.
- rho(km) >= rho(m) for integers k: copy the vector a k times; pooling the sand of k groups can only lower the cost.
- rho(1) = 1 (m = 1: both sides are (1/2) E (X+1)^2).
- The benchmark may be the best preemptive policy: Theorem 3 covers it. The constant is the same for both benchmarks.

## 6. Fixed number of machines

**Proposition 5. PROVED.** In Theorem 1 it is enough to take vectors a with at least one zero (at most m-1 large jobs).
Proof. Write c0(B), F(B) for the numerator and denominator (s = m) of a set B of large jobs. Let |R| = m, all a_i > 0,
L = sum_R 1/a_j. No sand can start before the first job of R ends, so
  L F(R) = m + a(R) + sum_{j in R} F(R - j)/a_j.
Because c0(R) - c0(R - j) = a_j + a_j^2, also L c0(R) = m + a(R) + sum_{j in R} c0(R - j)/a_j. If c0(R - j) <= c F(R - j)
for all j, with c >= 1, then L c0(R) <= m + a(R) + c sum F(R - j)/a_j <= c L F(R). []

**Corollary 6 (two machines). PROVED.** rho(2) = 1 / (1 - e^{-u}/(1+u)) = 1.22043109..., where u = 1.01216... > 0 solves
(u^2 + 4u + 6) e^{-u} = 2u + 2. Worst case: tiny jobs, then one job of mean 2/u = 1.97597 times the sand per machine.
Proof. By Proposition 5 one large job with mean a. F solves F' = z + a + (z^2/4 - F)/a, F(0) = a^2, so
F(z) = z^2/4 + a z/2 + (a^2/2)(1 + e^{-z/a}), and with z = 2, u = 2/a, c0 = 1 + a + a^2:
  1 - F/c0 = (a^2/2)(1 - e^{-2/a})/(1 + a + a^2) = 2 (1 - e^{-u})/(u^2 + 2u + 4) =: h(u).
h'(u) = 0 iff (1-e^{-u})(2u+2) = e^{-u}(u^2+2u+4) iff (u^2+4u+6) e^{-u} = 2u+2; left side decreasing (derivative
-(u^2+2u+2) e^{-u}), right side increasing, 6 > 2 at u = 0, so one root, the maximum, with h = e^{-u}/(1+u). []

**Values for larger m. NUMERICAL** (sim/rho_m.py; k equal large jobs of mean a; these are lower bounds for rho(m)):
m = 3: 1.23093 (k=1), 4: 1.23124 (k=2), 5: 1.23650 (k=2), 6: 1.23528 (k=3), 10: 1.23991 (k=4), 20: 1.24214 (k=9),
40: 1.24318 (k=18). These lower bounds are not monotone in m (5 against 6); whether rho(m) is, is open. **CONJECTURED:** for every m the worst case has equal
large jobs, and rho* - rho(m) is of order 1/m. The evidence is thin: a local search with free sizes and 3 to 4 random starts
returned equal sizes, but for m = 3 only the local maximum k = 2 (1.20575) and not the better k = 1.

## 7. Checks. NUMERICAL
- sim/check_small.py: 1200 random instances, m = 2, 3, n <= 6: Lemma 2 exact to 7e-16; Theorem 3 holds for all subsets
  R against the exact best preemptive policy (smallest OPT/Phi 1.0000005); no ratio above rho*, also with general weights.
- sim/check_instance.py: exact cost of finite instances by dynamic programming, independent of the theory.
  Output: ratios 1.220408 (m=2), 1.231196 (m=4), 1.242913 (m=40), 1.243958 (m=200, 90 large, 10^6 small jobs), just below
  the predicted limits, and the last one above the old lower bound 1.2436.

## 8. Beyond exponential times: the same method for general distributions

Now p_j >= 0 independent, mean a_j > 0, variance v_j < inf; policies are non-preemptive and non-anticipatory (idling and
extra randomness allowed). For t with P(p_j > t) > 0 let r_j(t) = E[p_j - t | p_j > t]. DMRL (decreasing mean residual life)
means here: P(p_j = 0) = 0 (so r_j(0) = a_j) and r_j is non-increasing; increasing hazard rate without mass at 0 implies DMRL. The condition
at 0 is needed: "0 with probability 1/2, else exponential" has constant r_j(t) but a ratio of at least 1.36. Deterministic, exponential, uniform, Erlang are DMRL.

**Theorem 4. PROVED.** For independent DMRL processing times (no mass at 0) and arbitrary weights, on any number of machines, the
expected cost of WSEPT is at most rho* = 1.24422... times that of every non-anticipatory policy; rho* is best possible
(already for exponential times). Before: 1 + (1/2)(sqrt 2 - 1)(1 + Delta), and 4/3, for Delta <= 1.

**Theorem 5 (one shape). PROVED.** Let Z be DMRL (no mass at 0) with E Z = 1 and let all p_j be distributed as a_j Z, a_j > 0 arbitrary.
Then the exact worst-case ratio of WSEPT over all m is
  rho_Z = min over theta in (0,2) of sup over a >= 0 of (1/2 + a + a^2) / G_Z(theta, a),
  G_Z(theta, a) = theta + a^2 - (1/2) E ((theta - aZ)^+)^2     (positive for theta in (0,2)).
For Z = 1 this gives (1 + sqrt 2)/2 (Kawaguchi-Kyan) and for Z = Exp(1) it gives rho*. If Z <= Z' in convex order, then
rho_Z <= rho_Z'; so (1 + sqrt 2)/2 <= rho_Z <= rho* for all DMRL shapes.

### 8.1 Facts on DMRL. Lemma 7. PROVED
If p is DMRL with mean a and variance v, then for every t with P(p > t) > 0 and Y = (p - t | p > t):
 (a) E Y = L a with L <= 1, and E Y^2 <= L E p^2;  (b) v <= a^2;  (c) E h(p) <= E h(X), X ~ exp(mean a), h convex.
Proof. Let B be the survival function of p. integral_t^inf B = r(t) B(t), and
 E Y^2 = (2/B(t)) int_t^inf (u-t) B(u) du = (2/B(t)) int_t^inf r(v) B(v) dv,  E Y = (1/B(t)) int_t^inf B(v) dv.
So E Y^2 / (2 E Y) is the average of r on (t, inf) with weight B; r is non-increasing, so this average is non-increasing in
t, and at t = 0 it is E p^2/(2a). This is (a), with L = r(t)/r(0). The average is <= r(0) = a, so E p^2 <= 2a^2: (b).
The logarithm of int_t^inf B has derivative -1/r(t) <= -1/a, so int_t^inf B <= a e^{-t/a}, i.e. E(p-t)^+ <= E(X-t)^+ for
all t, with equal means: (c). []  (P(p = 0) = 0 is part of the definition of DMRL used here, so r(0) = a.)

### 8.2 Two bounds for equal ratios. PROVED
Let w_j = a_j (Lemma 1 holds for all distributions, its proof uses nothing else). For R inside J with |R| <= m, S = J - R,
s = a(S), p(R) = the vector of the p_j, j in R, filled up with zeros to length m, and
  K_A = (1/2) sum_{j in A} (a_j^2 - v_j) >= 0,   D = (1/(2m)) sum_{j in S} v_j.

(0) For every policy, E sum a_j C_j >= (1/2) E sum_i M_i^2 + K_J, M_i = load of machine i, with equality if no machine
idles before its last completion. Reason: p_j is independent of the start of job j, so a_j E C_j = E p_j C_j - v_j; on one
machine sum p_j C_j >= (1/2) M^2 + (1/2) sum p_j^2; and E p_j^2 = a_j^2 + v_j.

Lemma 8 (list schedules). If all p_j satisfy Lemma 7(a), every list schedule has expected cost at most the maximum over R of
  c0(R, s) + D + K_S,   c0(R, s) = s^2/(2m) + s a(R)/m + q(R).
Proof. If n <= m the cost is q(J) = c0(J, 0). Let n > m, T the start of the last job, Q the set of jobs running right after
T, |Q| <= m, Y_j their remaining times. No machine idles before T, so with P = sum p_j the loads T + Y_i give
  (1/2) sum_i M_i^2 = [P^2 - (sum Y)^2]/(2m) + (1/2) sum Y^2.
Given the history up to T the Y_j are independent, E Y_j = L_j a_j, L_j <= 1, E Y_j^2 <= L_j E p_j^2 (Lemma 7(a) at the age of
job j). So the conditional expectation of (1/2) sum Y^2 - (sum Y)^2/(2m) is at most
  (1/2)(1 - 1/m) sum_Q L_j E p_j^2 - (1/m) sum_{j<k in Q} L_j L_k a_j a_k = E g(R'),
where R' contains each j in Q independently with probability L_j and g(R) = E[(1/2) sum_R p_j^2 - (sum_R p_j)^2/(2m)]. Hence
(1/2) E sum M_i^2 <= max_R { E P^2/(2m) + g(R) }, and with P_S = sum_S p_j
  E P^2/(2m) + g(R) = E (1/2) sum_i (P_S/m + p(R)_i)^2 = s^2/(2m) + D + s a(R)/m + (1/2) sum_R E p_j^2.
Add K_J = K_R + K_S and use (1/2)(a_j^2 + v_j) + (1/2)(a_j^2 - v_j) = a_j^2. []

Lemma 9 (all policies, all distributions). For every R, |R| <= m, every policy has expected cost at least
  E f(p(R), s) + K_R + D + K_S.
Proof. Pathwise (1/2) sum M_i^2 >= f(p(R), P_S): let u_i be the work of R on machine i. The best split of the rest gives
min over y of (1/2) sum (u_i + y_i)^2 = max over theta of [theta P_S + sum_i phi(u_i)], phi(u) = u^2/2 - ((theta-u)^+)^2/2.
phi is convex (phi' = max(theta, u)), so phi(u+v) + phi(0) >= phi(u) + phi(v): moving a job of R from a machine with two
jobs of R to one without any does not increase the value; at the end all jobs of R are on different machines. Next,
f(x, u) - u^2/(2m) is convex in u (Lemma 3: f_u = tau, slope of tau >= 1/m), P_S is independent of p(R), so by Jensen
E f(p(R), P_S) >= E f(p(R), s) + Var(P_S)/(2m) = E f(p(R), s) + D. Now use (0). []
(For exponential times K = 0 and Lemma 9 is Theorem 3 for non-preemptive policies: a second, independent proof.)

### 8.3 Upper bounds in Theorems 4 and 5. PROVED
c0(R, s) - K_R = E (1/2) sum_i (s/m + p(R)_i)^2 >= E f(p(R), s), and D + K_S >= 0 by Lemma 7(b). So for DMRL times
  WSEPT / OPT <= max over R of c0(R, s) / [ E f(p(R), s) + K_R ],
where only R with s > 0 matter (n > m). Scale time so that s = m; then c0 = sum_i (1/2 + a_i + a_i^2) over the m machines
(a_i = 0 for machines without a job of R). Step 1 of Section 5 holds for every X >= 0, so for each theta >= 0
  E f(p(R), m) + K_R >= sum_i [ theta + a_i^2 - (1/2) E ((theta - p(R)_i)^+)^2 ].                           (**)
Theorem 5: the bracket is G_Z(theta, a_i), so the ratio is at most sup_a (1/2 + a + a^2)/G_Z(theta, a) for each theta.
Theorem 4: x -> ((theta - x)^+)^2 is convex, so by Lemma 7(c) the bracket is at least its value for the exponential law
with the same mean, which is G(a_i) of Section 5. With theta of Section 5, Step 2 there gives ratio <= rho*. Exponential
times are DMRL, so Theorem 2 shows that rho* is best possible. []
The same argument (convexity) gives G_Z >= G_Z' for Z <= Z' in convex order, hence rho_Z <= rho_Z'; Z = 1 is the smallest law
with mean 1, and Exp(1) is the largest DMRL law by Lemma 7(c). G_Z >= G_Exp > 0 for theta in (0,2). The function
theta -> sup_a (...) is lower semicontinuous and tends to infinity at theta = 0 and 2 (take a = 0), so the minimum exists.

### 8.4 Tightness in Theorem 5. PROVED
Let 1.2 < c < rho_Z (rho_Z >= rho_1 = 1.2071, see 8.5). For a probability measure nu with finite support in [0, inf) let
  Lam(nu, theta) = integral [ 1/2 + a + a^2 - c G_Z(theta, a) ] nu(da).
It is linear in nu and convex, continuous in theta. For every theta in [0, 8] some a has a positive bracket (for theta in (0,2)
because c < rho_Z; otherwise a = 0, G_Z(theta,0) = theta - theta^2/2 <= 0). By Sion's theorem on [0,8] (lower semicontinuity
gives a positive minimum over theta for the sup over nu, since sup_a of the bracket is lsc and positive on a compact set)
there is nu with Lam(nu, theta) > 0 for all theta in [0, 8]. This nu also works for theta > 8: the derivative of Lam in theta is
c (E(theta - aZ)^+ - 1), averaged over nu. If it were negative at theta = 8, then the mean of a under nu would be at least 7,
so y := (integral a^2 dnu)^{1/2} >= 7 and Lam(nu, 0) <= 1/2 + y - 0.2 y^2 < 0, a contradiction. So Lam increases on [8, inf).
Instances: m machines, about m nu({a}) jobs of mean a for each atom a > 0 (set R), and N small jobs of mean m/N, all of shape
Z, w_j = a_j; list order small jobs first. If N -> inf and then m -> inf: the small jobs keep all machines busy until time
1 + o(1) (law of large numbers), so the list cost is m * integral (1/2 + a + a^2) dnu + o(m). "R at time 0, small jobs on free
machines" costs E f(p(R), m) + K_R + o(1) as N -> inf (K of the small jobs and their overshoot vanish), and as m -> inf this
is m * max_theta integral G_Z(theta, a) dnu + o(m): the water level converges to the solution of
integral E(theta - aZ)^+ dnu = 1, which is the maximiser. Since Lam(nu, .) > 0, the ratio has a limit > c. []

### 8.5 Deterministic times: the Kawaguchi-Kyan bound again. PROVED
Z = 1, rho = (1 + sqrt 2)/2, theta = sqrt 2, G_1(theta, a) = theta + a^2 - ((theta - a)^+)^2/2; rho (theta - theta^2/2) = 1/2.
 a >= theta: rho G_1 - (1/2 + a + a^2) = (rho-1) a^2 - a + rho sqrt 2 - 1/2 has discriminant 1 - 4 (rho-1) rho = 0, so >= 0,
   with equality at a = 1 + sqrt 2 (the known worst case).
 a < theta:  the difference is a [ rho sqrt 2 - 1 - (1 - rho/2) a ] >= a (0.7071 - 0.3965 * 1.4143) > 0.
So rho_1 <= (1 + sqrt 2)/2. Equality: the two-point nu with mass kappa at a = 1 + sqrt 2 and 1 - kappa at 0, where
(1 - kappa) sqrt 2 = 1, has water level sqrt 2 and by the equality cases ratio (1 + sqrt 2)/2. []
This is a short proof of the known tight bound for sum w_j C_j, by the same lines as the exponential case.

## 10. Values of rho_Z. NUMERICAL (sim/check_general.py, grid in a, so slightly below the true values)
Z = 1: 1.20711; Erlang with 5, 3, 2 phases: 1.20963, 1.21409, 1.22097; uniform on (0, 2): 1.22495; exponential: 1.24422.
The same script checks Lemma 8 exactly for 400 random instances with Erlang jobs (m = 2, 3, n <= 6, 1-4 phases) and the
pathwise step of Lemma 9 for 20000 random schedules; no violation.

## 11. All distributions with bounded coefficient of variation

For Delta >= 0 let rho[Delta] be the worst-case ratio of WSEPT over all m, all weights and all independent processing times
with v_j <= Delta a_j^2. Put alpha = 1/(1+Delta) and
  L(Delta) = 1 + 1/(2 alpha + sqrt(8 alpha)) = 1 + (1+Delta) / (2 + 2 sqrt(2 (1+Delta))).

**Theorem 6. PROVED.** rho[Delta] >= L(Delta) for every Delta >= 0, and rho[Delta] = L(Delta) for 0 <= Delta <= 1.
In particular the ratio over all laws with variance <= mean^2 is exactly 4/3: the exponential constant 1.2442 is a property
of the exponential (and DMRL) law, not of the coefficient of variation.
The upper bound for Delta <= 1 is known (STACS 2018, Corollary 8); below is a short proof. The lower bound is
probably also in a repository record of December 2026 that is no longer available (README.md, [5]); it is not claimed as new.

Lower bound. Let s = 1/(2 + sqrt(2 alpha)) < 1/2, b = 1 + sqrt(2/alpha) (the worst case of the deterministic alpha-point
problem), and T = 1/(1-s); b >= T. Take N small deterministic jobs of length m/N and floor(s m/alpha) large jobs with
P(p = b) = alpha, P(p = 0) = 1 - alpha; mean alpha b, variance = Delta mean^2; w_j = a_j. (0 may be replaced by a tiny value.)
List: small jobs first; then all large jobs start at 1 + o(1), because those of length 0 leave at once and about s m < m have
length b. Cost/m -> 1/2 + (s/alpha) (alpha b)(1 + alpha b) = 1/2 + s b (1 + alpha b).
Policy: large jobs at time 0 (again about s m machines stay busy), small jobs on the other machines, which finish them at
T. Cost/m -> T/2 + (s/alpha)(alpha b)^2 = 1/(2(1-s)) + alpha s b^2. The quotient is L(Delta): with b as given,
  1/2 + s b + alpha s b^2 = L [ 1/(2(1-s)) + alpha s b^2 ].
(alpha = 1: s = 1 - 1/sqrt 2, b = 1 + sqrt 2; alpha = 1/2: s = 1/3, b = 3, (1/2 + 1 + 3/2)/(3/4 + 3/2) = 4/3.) []

Upper bound for Delta <= 1, so alpha in [1/2, 1]. By Lemma 1, w_j = a_j. Since (a^2 - v)/2 >= (alpha - 1/2)(a^2 + v) for
v <= Delta a^2, K_J = (alpha - 1/2) E sum p_j^2 + K' with K' >= 0. By (0) of 8.2 it is enough to show pathwise, for every
list schedule and every other schedule of the same p_j,  list value <= L * other value, for the value
  (1/2) sum M_i^2 + (alpha - 1/2) sum p_j^2.
Proof of Lemma 8 with fixed p_j: the remaining times satisfy Y_j = L_j p_j, Y_j^2 <= L_j p_j^2, so
(1/2) sum M_i^2 <= max_R (1/2) sum_i (P_S/m + p(R)_i)^2, and every other schedule has (1/2) sum M_i^2 >= f(p(R), P_S)
(Lemma 9, pathwise). Drop (alpha - 1/2) sum_S p_j^2 >= 0 on both sides, scale P_S = m, use Step 1 of Section 5 with
theta = 1 + sqrt(1 - 1/L). It remains to check, for all b >= 0,
  1/2 + b + alpha b^2 <= L [ theta + alpha b^2 - (1/2)((theta - b)^+)^2 ].
b = 0: L theta (2 - theta) = 1 holds. b >= theta: the difference is (L-1) alpha b^2 - b + L theta - 1/2 with
discriminant 1 - 4 (L-1) alpha (L theta - 1/2) = 0 (see below), so >= 0. b < theta: the difference is
b [ L theta - 1 - b (alpha - L (alpha - 1/2)) ]; the bracket is linear in b, L theta - 1 > 0 at b = 0 since L theta =
1/(2-theta) >= 1, and at b = theta it is >= 0 by the first case. []
Discriminant: L theta - 1/2 = L theta^2/2 by the case b = 0, and theta sqrt(L) = sqrt(L) + sqrt(L-1), so the claim is
2 alpha (sqrt(L(L-1)) + L - 1)^2 = 1, i.e. with A = 1/sqrt(2 alpha): sqrt(L(L-1)) = A + 1 - L, i.e. L = (1+A)^2/(1+2A);
and (1+A)^2/(1+2A) = 1 + A^2/(1+2A) = 1 + 1/(2 alpha + sqrt(8 alpha)), and A + 1 - L = A(1+A)/(1+2A) > 0. True.

### 11.1 Delta > 1: exact reduction to a deterministic problem

For fixed lengths p_j put val(schedule) = (1/2) sum_i M_i^2 + (alpha - 1/2) sum p_j^2 (= the sum of p_j times the alpha-points,
when no machine idles), and let r(alpha) be the worst ratio (list schedule in any order) / (any schedule), over all m and p.

**Theorem 7. PROVED.** rho[Delta] = r(1/(1+Delta)) for every Delta >= 0.
Upper bound: v <= Delta a^2 gives K_J >= (alpha - 1/2) E sum p_j^2 (also for alpha < 1/2); use (0) of 8.2 and the pathwise ratio
(values are >= alpha sum p_j^2 > 0 and the ratio is >= 1).
Lower bound: take a deterministic instance (m, p, list order). Use c m machines and, for every job j, round(c/alpha) jobs with
P(p = p_j) = alpha, P(p = 0) = 1 - alpha, w = mean = alpha p_j, SCV = Delta, listed group by group. The number of long jobs in
group j is c + O(sqrt c) in expectation of the deviation. With exactly c of them the list schedule is c copies of the given
one. One more job of length p changes the ordered vector of loads by at most p in l1, now and after every later job (the map
"add q to the smallest load" keeps the order of ordered load vectors and the difference of their sums). Loads are bounded in
expectation, so (1/2) E sum M_i^2 = c (1/2) sum M_i^2 + O(sqrt c). The good schedule is also copied c times: when a machine
should start job j, take jobs of group j until a long one appears (the others cost no time); surplus long jobs go to the end:
O(sqrt c). Finally K = sum (1/2)(alpha p_j)^2 (1 - Delta) c/alpha = c (alpha - 1/2) sum p_j^2. Let c -> inf. []

### 11.2 Delta > 1: a better explicit lower bound

**Theorem 8. PROVED.** Let alpha = 1/(1+Delta). For every integer k >= 1
  rho[Delta] >= 1 + max_{b>0} (b - e_k) / (1 + alpha (k + 1/k + b^2)),   e_k = (k+1)/(2k),
and for k = 2 this is  rho[Delta] >= 1 + 1 / ( (3/2) alpha + sqrt(4 alpha + (49/4) alpha^2) ).
For Delta = 1 it is 4/3 again. For Delta > 1 it is larger than L(Delta); for Delta -> inf it is 1 + (1/2) sqrt(Delta) (1 + o(1)),
while the known upper bound 1 + (1+Delta)/(3 + sqrt(7 + 2 Delta)) is 1 + (1/sqrt 2) sqrt(Delta) (1 + o(1)).
Proof. By Theorem 7 it suffices to give a deterministic instance. m = k+1 machines, k jobs of length 1, k jobs of length 1/k,
one job of length b, in this list order. The list schedule loads every machine to exactly 1 (one machine takes the k short
jobs) and then starts b. The other schedule puts b alone and pairs each unit job with a short one. With
val = sum over machines of the products p_i p_j of pairs on the same machine + alpha sum p_j^2, sum p_j^2 = k + 1/k + b^2, the other
schedule has val = 1 + alpha (k + 1/k + b^2), and list - other = (1/2)[k + (1+b)^2] - (1/2)[k (1+1/k)^2 + b^2] = b - e_k.
For k = 2: e = 3/4, k + 1/k = 5/2, the maximum of (b - e)/(1 + (5/2) alpha + alpha b^2) is 1/(2 alpha b*) at
b* = e + sqrt(e^2 + 5/2 + 1/alpha), which gives the formula. Comparison with L: (3/2) alpha + sqrt(4 alpha + (49/4) alpha^2) <
2 alpha + sqrt(8 alpha) iff 4 alpha + (49/4) alpha^2 < 8 alpha + alpha^2/4 + alpha sqrt(8 alpha) iff 12 alpha < 4 + sqrt(8 alpha),
true for alpha < 1/2 (equality at 1/2). []

### 11.3 Delta >= 1: upper bound, exact at infinitely many Delta and asymptotically exact

For Delta >= 1 let k = k(Delta) >= 2 be the root of  k^4 - 3k^2 - 2k + 2 = 1 + Delta  (the left side increases for k >= 2, value 2
at k = 2), and
  D = D(Delta) = (1 + Delta) / (2 (k^2 - 1)).

**Theorem 9. PROVED.** For every Delta >= 1:  rho[Delta] <= 1 + D(Delta). Equality holds if k(Delta) is an integer, i.e. for
Delta = 1, 49, 201, 541, ...  For all Delta >= 1, rho[Delta] lies between the maximum over integers j of the bound of Theorem 8 and
1 + D(Delta), which is the maximum of the same expression over real j >= 1. Moreover rho[Delta] = 1 + (1/2) sqrt(Delta) (1 + o(1)).

Proof of the upper bound. By Theorem 7 and Lemma 1 it is enough to compare schedules of fixed p_j with w_j = p_j. Put
alpha = 1/(1+Delta) <= 1/2, beta = 1/2 - alpha >= 0, g = (k^2 - 1)/2 >= 3/2, rho = 1 + D. Then
 (J1) alpha D = 1/(4g);   (J2) D = g - 1/2 - k/(2g)   (because 4 g D = 1 + Delta = (k^2-1)^2 - (k^2-1) - 2k = 4g^2 - 2g - 2k).
Prices: eta(p) = (1/2 + g) p for 0 <= p <= 1, eta(p) = p^2/2 + max(g, p) for p >= 1.

(B) List side. Scale the start of the last job to T = 1 (T = 0 means one job per machine, optimal). Let M_i be the list loads.
Claim: sum_j eta(p_j) >= sum_i M_i^2/2 + m g. Take one machine: finished jobs of total length 1 - t and a job p = t + Y with t
processed and Y = M_i - 1 remaining (0 <= t <= min(1, p); Y = 0, t = 0, p = 0 if there is none). Finished jobs have length <= 1,
so their eta sums to (1/2 + g)(1 - t). The difference
  (1/2 + g)(1 - t) + eta(p) - (1 + p - t)^2/2 - g
is concave in t, so it suffices to check the ends. t = 0: eta(p) - p - p^2/2 >= 0, true for p >= 1, and for p <= 1 since
g >= 1 >= (1+p)/2. t = p <= 1: equal to 0. t = 1 <= p: eta(p) - p^2/2 - g >= 0. []

(A) Side of any schedule. Claim: for every finite set of jobs with total length M,
  sum [ eta(p) + D beta p^2 ] <= rho M^2/2 + g.
(a) All lengths <= 1. Then sum p^2 <= n + y^2 where n = floor(M), y = M - n, so it is enough that
h(M) := rho M^2/2 + g - (1/2 + g) M - D beta (n + y^2) >= 0. On [0,1]: h(M) = g - (1/2+g) M + (1/2 + alpha D) M^2 is convex with
h(1) = alpha D > 0 and h'(1) = 1/2 + 1/(2g) - g <= 0 for g >= 1; so h > 0 there. On [1,2]:
  h(1+y) = alpha D - (g - 1/2 - D) y + (1/2 + alpha D) y^2 = 1/(4g) - (k/(2g)) y + (k^2/(4g)) y^2 = (1 - k y)^2/(4g) >= 0.
For M >= 1: h(M+1) - h(M) = rho M + alpha D - g >= 1 + D + alpha D - g = 1/2 - (2k-1)/(4g) >= 0, because this says
k^2 - 1 >= 2k - 1, i.e. k >= 2. So h >= 0 everywhere.
(b) General lengths. First replace a job with 1 < p <= g by a job of length 1: the left side drops by (1/2 + D beta)(p^2 - 1), the
right side by (rho/2)(M^2 - (M-p+1)^2) >= (rho/2)(p^2 - 1), which is at least as much because beta <= 1/2. So the claim for the new set gives it
for the old one. Now all lengths are <= 1 or > g. If none is > g use (a). Otherwise let p be the longest, x the total of the
jobs <= 1, p' the other jobs > g. By (J1)
  eta(p) + D beta p^2 = rho p^2/2 + p - alpha D p^2 = rho p^2/2 + g - (p - 2g)^2/(4g) <= rho p^2/2 + g,
  eta(p') + D beta p'^2 <= rho p'^2/2 + p' <= rho p'^2/2 + rho p p',
  sum over the jobs <= 1 of [...] <= (1/2 + g) x + D beta x^2 <= rho p x + rho x^2/2,
the last step since p >= g and D g = 1/(4 alpha) >= 1/2. The right sides add up to at most rho (p + sum p' + x)^2/2 + g. []

Conclusion. Sum (A) over the machines of an arbitrary schedule with loads M*_i, and use (B) for the list schedule:
  sum M_i^2/2 + m g <= sum_j eta(p_j) <= rho sum M*_i^2/2 + m g - D beta sum p_j^2.
Subtract beta sum p_j^2 (note beta + D beta = rho beta): list value <= rho * other value. [] (upper bound)

Lower bound. The bound of Theorem 8 with j in place of k is 1 + 1/(2 alpha phi(j)), where z = phi(j) is the positive root of
z^2 - 2 e_j z - (j + 1/j + 1/alpha) = 0, e_j = (1 + 1/j)/2. Insert z = 2g and y = 1/j, with 1/alpha = 4g^2 - 2g - 2k, k^2 = 2g + 1:
  4g^2 - 2g(1+y) - y - 1/y - 4g^2 + 2g + 2k = -(1 - k y)^2 / y <= 0.
So phi(j) >= 2g for all real j >= 1 with equality only for j = k, and 1/(4 alpha g) = D. Hence the maximum over real j is 1 + D, attained at
j = k, and for integer k the instance of Theorem 8 (k+1 machines) reaches 1 + D. Asymptotics: k^4 ~ Delta, so D ~ sqrt(Delta)/2, and
Theorem 8 with k = 2 has the same first-order term. []
Example: Delta = 49 (k = 3): exact ratio 1 + 50/16 = 4.125; the earlier upper bound is 1 + 50/(3 + sqrt(105)) = 4.774.
NUMERICAL: over Delta = 1.0, 1.1, ..., 1999.9 the quotient (1 + D)/(best integer bound of Theorem 8) is at most 1.00142 (at Delta = 14).
| Delta | lower (Thm 8) | upper (Thm 9) | earlier upper bound |
|---|---|---|---|
| 1 | 1.33333 | 1.33333 | 1.33333 |
| 2 | 1.46697 | 1.46701 | 1.47494 |
| 3 | 1.58693 | 1.58709 | 1.60555 |
| 9 | 2.14568 | 2.14749 | 2.25000 |
| 49 | 4.125 | 4.125 | 4.77445 |
| 99 | 5.60668 | 5.60804 | 6.77440 |

## 12. What is not done
- rho(m) for m >= 3 in closed form; the "equal large jobs" conjecture of Section 6.
- rho[Delta] for Delta > 1 between the exact points (remaining factor at most 1.0015 in the range computed).
- Lower bounds for DMRL laws other than single shapes; laws that are neither DMRL nor treated through Delta only.
- Section 3 (preemptive benchmark) is proved for exponential times only. All other sections compare with non-preemptive policies.
- Theorems 7 to 9 rest on the written proofs; the table in 11.3 evaluates the two formulas and does not test them.
