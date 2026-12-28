# Scheduling with unit tests on one machine, total completion time

All theorems have complete written proofs; no proof uses a computation. Not peer reviewed.
Theorem 2: deterministic ratio rho0 = (1 + sqrt(3 + 2 sqrt 5))/2 = 1.86676... for ARBITRARY upper limits, ABSOLUTE (every n): proved. (Best earlier bound: 2, also absolute.)
Theorem 3: exact ASYMPTOTIC randomised ratio R = (27 + 6 sqrt 3)/23 = 1.62575... for ARBITRARY upper limits, oblivious adversary: proved. The lower bound R is Theorem 11 of arXiv 1709.02592v3.
Comparison with the earlier randomised bound 1.7453 (Theorem 10 there): that bound is ABSOLUTE, it holds for every n. For the absolute randomised ratio with unknown laws the range
1.6257 to 1.7453 stays OPEN. Theorem 3 (A), known laws, holds for every n.
Theorem 1: matching deterministic lower bound rho0: proved, but NOT new as an asymptotic statement. arXiv 2608.30911 (Aug 2026, Theorems 4.1 and 5.1) gives the exact asymptotic ratios for one common upper limit u;
their maxima over u are rho0 (deterministic, at u = rho0) and R (randomised, at u = (3 + sqrt 3)/2). It does not treat different upper limits. (Of that paper the statements were read, not the proofs.)

## 1. Model
n jobs, one machine, all available at time 0. Job j has a known upper limit u_j and a hidden p_j in [0, u_j]. The algorithm runs j untested
(time u_j), or tests it (time 1, p_j is revealed at the end of the test) and runs it at any later time (time p_j). Cost: sum of completion times.
Offline, job j costs m_j = min(1 + p_j, u_j), and OPT schedules the jobs in non-decreasing order of m_j.
Notation: phi = (1 + sqrt 5)/2, so phi^2 = phi + 1. w > 0 is the root of w(w + 1) = phi, and rho0 = 1 + w = (1 + sqrt(3 + 2 sqrt 5))/2 = 1.866760...
A job is touched when it is tested or run untested for the first time.

## 2. Theorem 1 (lower bound)
For every deterministic algorithm and every n >= 1 there is an instance with n jobs, all upper limits equal to rho0 and all p_j in {0, rho0}, with
ALG/OPT >= rho0 - 12/n. So no deterministic algorithm has a competitive ratio or an asymptotic competitive ratio below rho0 = 1.86676.
(Compare 1.854628 in arXiv 1709.02592v3, Theorem 9, and the maximum rho0 of the curve in arXiv 2608.30911, Theorem 4.1; the proof here is self-contained.)

### 2.1 Adversary
Put u = rho0 = 1 + w and delta = 1/phi. The adversary keeps k = number of jobs run untested so far, b = number of jobs tested so far.
Phase 1: a tested job gets p = u ("long"), a job run untested gets p = 0. As soon as b >= delta (n - k) holds after a touch, phase 1 ends.
Phase 2: every job touched later has p = 0.
After all n jobs are touched in phase 1, b = n - k >= delta (n - k), so phase 1 always ends (for k = n the condition is 0 >= 0).
The algorithm is deterministic, so this defines one fixed instance. The algorithm may even know the adversary.
At the end of phase 1 put S = n - k, r = S - b (jobs not touched yet). If S > 0, then b = theta S with
   1/phi <= theta <= 1/phi + 1/S.                                                                          (1)
Reason: before the last touch b' < delta (n - k'). If the last touch was a test, b = b' + 1 and k = k'. Otherwise b = b' and k = k' + 1, so
b < delta (S + 1). If phase 1 ends with S = 0, then b = r = 0.

### 2.2 Cost of the algorithm
U = the k jobs run untested in phase 1, L = the b long jobs, Z = the r jobs of phase 2. E = the long jobs run before the first touch of a
job of Z (E = L if Z is empty), x = |E|. Idle time and preemption do not help, because no information arrives during a test or a run.
For two jobs i, j let d(i,j) = (time spent on i before C_j) + (time spent on j before C_i). Then ALG >= sum of d(i,j) over all pairs. Bounds:
 (UU) d >= u: the job completed first took u.
 (UL) i in U, j in L. If i is completed first, i contributes u to C_j. Otherwise j contributes 1 + u to C_i. So d >= u.
 (UZ) d >= u, since i in U is completed before j in Z is touched.
 (ZZ) d >= 1, since the job completed first took at least 1 (its test, or u >= 1).
 (LZ) i in L, j in Z. If i is in E, i contributes 1 + u to C_j. If not, the test of i contributes 1 to C_j; if j is completed first, j
      contributes at least 1 to C_i, otherwise i contributes 1 + u to C_j. So d >= 2.
 (LL) i tested before j. If i is run before j is tested, d >= 1 + u. Otherwise both tests lie before both completions, so the test of the job
      completed second contributes 1 to the first completion time, and the job completed first contributes 1 + u to the second: d >= 2 + u.
Number N of pairs of the first kind in (LL): there i is in E, because all long jobs are tested before Z is touched. When the m-th job of E is
run, at least m long jobs have been tested, so at most b - m are tested later. Hence N <= sum_{m=1}^{x} (b - m) = xb - x(x+1)/2.
Adding up and using k(k-1)/2 + kS = (n^2 - S^2 - k)/2:
 2 ALG >= u(n^2 - S^2) - uk + (2+u)b(b-1) - 2xb + x(x+1) + 2(1+u)xr + 4(b-x)r + r(r-1)
       >= u(n^2 - S^2) + (2+u)b^2 - 2xb + x^2 + 2(1+u)xr + 4(b-x)r + r^2 - (2+u)n,                          (2)
because uk + (2+u)b + r <= (2+u)(k+b+r) = (2+u)n.

### 2.3 Cost of the optimum
Test and run the n - b jobs with p = 0 (time 1 each), then run the b long jobs untested:
 2 OPT <= (n-b)(n-b+1) + 2(n-b)b + u b(b+1) <= n^2 + w b^2 + u n.                                            (3)
Also 2 OPT >= n(n+1), since m_j >= 1 for all j.

### 2.4 Comparison
Let Q = (right side of (2) without the last term) - u(n^2 + w b^2). By uw = phi,
 Q = -u S^2 + (2 + u - phi) b^2 + 4br + r^2 + x^2 - 2x(b - wr) >= -u S^2 + (2 + u - phi) b^2 + 4br + r^2 - (b - wr)^2.
For S = 0 this is 0. For S > 0 insert b = theta S, r = (1 - theta) S; note b - wr = (u theta - w) S:
 Q/S^2 >= -u + (2 + u - phi) theta^2 + 4 theta (1 - theta) + (1 - theta)^2 - (u theta - w)^2
        = (1 - u - w^2) + 2(1 + uw) theta + (u - 1 - phi - u^2) theta^2
        = -phi + 2 phi^2 theta - phi^3 theta^2 = -phi^3 (theta - 1/phi)^2,
where 1 - u - w^2 = -(w + w^2) = -phi, 1 + uw = 1 + phi = phi^2, and u - 1 - phi - u^2 = -(1 + w + w^2) - phi = -(1 + 2 phi) = -phi^3.
By (1), Q >= -phi^3. With (2) and (3):
 2 ALG >= u(n^2 + w b^2) - phi^3 - (2+u)n >= rho0 * 2 OPT - (u^2 + u + 2) n - phi^3.
Dividing by 2 OPT >= n^2 gives ALG/OPT >= rho0 - (7.36 + 4.24/n)/n >= rho0 - 12/n. QED

### 2.5 Difference to the construction with 1.8546
The adversary of arXiv 1709.02592v3, Section 3.2, fixes the length of phase 1 in advance as a share of all n jobs. An algorithm can use this by running the
whole of phase 1 untested, which forces an upper limit near 1.9896. Above, phase 1 is measured against n - k, the jobs that were not run untested.
Then all S give the same value, and the upper limit can be lowered to rho0.

### 2.6 Remark (extreme uniform instances)
On instances with one common upper limit u and all p_j in {0, u} the best deterministic ratio is exactly rho0.
Upper bound: algorithm UTE, arXiv 1709.02592v3, Theorem 18, ratio at most (1 + sqrt(3 + 2 sqrt 5))/2 (read in full text). Lower bound: Theorem 1.

## 3. Theorem 2 (matching upper bound, arbitrary upper limits)

Algorithm INC.
 (1) Run all jobs with u_j < rho0 untested, in non-decreasing order of u_j.
 (2) Let n be the number of the other jobs. Test them in non-decreasing order of u_j (ties arbitrary). After the test of j:
     if p_j <= w (= rho0 - 1), run j at once ("short"). Otherwise j is "long". If j is the i-th long job, then
     run j at once if i <= (1 - u_j/phi^2) n + 1/2, else delay j.
 (3) Run the delayed jobs in non-decreasing order of p_j.

Theorem 2. ALG <= rho0 OPT for every instance (every n, all upper limits, all p_j in [0, u_j]).
With Theorem 1: rho0 is the best possible deterministic ratio for arbitrary upper limits, also asymptotically.

Write rho = rho0. Identities used below (all follow from w^2 + w = phi, phi^2 = phi + 1):
 rho w = phi,  rho^2 = rho + phi,  phi^2 - rho = w^2,  phi^3 = 2 phi + 1 = rho^2 + w^2,  rho^2 - 1 = phi + w.
Constants: s0 = phi^-2 = 0.381966, beta0 = 1 - rho s0 = 0.286961, phi^2 beta0 = w^2 = 0.751274, w = 0.866760.

### 3.1 Jobs with u_j < rho can be removed
For two jobs let d(i,j) be as in 2.2; OPT has the pair cost min(m_i, m_j). ALG = sum of own times + sum of d over pairs, and the same for OPT.
Let u_i < rho. Own time u_i <= rho min(1, u_i) <= rho m_i. Pair (i,j) with u_j < rho: d = min(u_i, u_j) <= rho min(1, u_i, u_j) <= rho min(m_i, m_j).
Pair (i,j) with u_j >= rho: d = u_i <= rho min(1, u_i) <= rho min(m_i, m_j), since m_j >= 1. So these terms are fine, and it remains to prove the
claim for the other jobs alone. From now on all u_j >= rho, and there are n >= 1 jobs.

### 3.2 Notation and pair slacks
s = number of short jobs. The long jobs are 1, ..., b in the order of their tests, so u_1 <= ... <= u_b. V_i := phi^2 (1 - (i - 1/2)/n).
Long job i is run at once iff u_i <= V_i. V_i decreases strictly and u_i does not decrease, so the jobs run at once are a prefix I = {1..x};
D = {x+1..b} are the delayed ones, y = b - x, s + x + y = n. If x >= 1 then rho <= u_x <= V_x, that is x <= beta0 n + 1/2.
Slack: sigma(i,j) = rho min(m_i, m_j) - d(i,j), sigma(j) = rho m_j - 1 - p_j. Let X2 := 2 (rho OPT - ALG) = 2 sum sigma(j) + 2 sum_{pairs} sigma(i,j).
Goal: X2 >= 0. Short jobs have m_j = 1 + p_j (as 1 + p_j <= rho <= u_j), long jobs m_j = min(1 + p_j, u_j) >= rho.
Pairs, i tested before j: d = 1 + p_i if i is run at once; d = 2 + p_j if i is delayed and j is run at once (then j is short);
d = 2 + min(p_i, p_j) if both are delayed. Hence
 (SS) sigma >= w + rho min(p_i, p_j) - max(p_i, p_j).
 (IS) i in I, j short, any order: sigma >= w - p_i + rho p_j. (i first: equality. j first: sigma = w - p_j + rho p_j, larger as p_i > w >= p_j.)
 (DS) i in D, j short, any order: sigma >= -(1 - w) + w p_j. (i first: equality. j first: sigma = w + w p_j.)
 (I*) i in I, j long, j later: sigma = rho min(1 + p_i, 1 + p_j, u_i) - 1 - p_i (since u_i <= u_j).
 (DD) i < j in D, q = min(p_i, p_j): sigma = rho min(1 + q, u_i) - 2 - q.
Own slacks: short: w (1 + p_j). Long: rho min(1 + p_j, u_j) - 1 - p_j.
Below X2 is bounded from below by the sum of these bounds, which is then treated as a formula in the numbers p_j.

### 3.3 Short jobs
The formula is concave in each p_j of a short job on [0, w] (rho min - max is concave, the rest is linear). So it is minimal with every p_j in {0, w}.
Let e of them have p_j = w. Compared with all p_j = 0 the formula changes by
 w[(s-e)(s-e-1) - s(s-1)] + phi e(e-1) + 2 w^2 e + 2e(phi x + w^2 y) = (phi + w) e^2 - 2e(ws - phi x - w^2 y) + w^2 e
(pairs (w,w) have w + rho w - w = phi, pairs (w,0) have 0). With q := ws - phi x - w^2 y this is >= -G, G := max(q,0)^2/(phi + w). So
 X2 >= A - G,  A := the formula with p_j = 0 for all short jobs.

### 3.4 Long jobs that are run at once
Fix i in I. The terms of A/2 that contain p = p_i are, up to a constant,
 g(p) = -ps + sum_{j > i} [rho min(1+p, 1+p_j, u_i) - 1 - p] + sum_{k < i} rho min(1+p_k, 1+p, u_k) + rho min(1+p, u_i) - 1 - p.
On [w, u_i - 1] g is concave. On [u_i - 1, u_i] all minima are constant (u_k <= u_i), so g does not increase there. Hence min g over [w, u_i] is
g(w) or g(u_i). Moreover g(w) >= g(u_i):
 g(w) - g(u_i) >= s(u_i - w) + (b - i + 1)(phi^2 - w u_i) - rho (i - 1)(u_i - rho),
because at p = w each bracket is rho^2 - rho = phi, at p = u_i it is at most w u_i - 1, and for k < i the minimum grows by at most u_k - rho <= u_i - rho.
Now u_i - w >= 1 >= phi^2 - w u_i (as w u_i >= phi). Put xi = (i - 1/2)/n; u_i <= phi^2 (1 - xi), so 0 < xi <= beta0. As s + b = n,
the first two terms are >= (n - i + 1)(phi^2 - w u_i) >= n (1 - xi) phi^2 (1 - w) >= 0.2487 n, and the third is
<= n rho xi (phi^2 (1 - xi) - rho) = n rho xi (w^2 - phi^2 xi) <= n rho w^4/(4 phi^2) <= 0.1007 n.
So we may put p_i = u_i for all i in I, one after the other (the argument for i did not use the other p_k beyond p_k >= w). Then for i in I:
pair with a short job w - u_i, pair with a later job of I w u_i - 1, pair with j in D rho min(1 + p_j, u_i) - 1 - u_i, own slack w u_i - 1.

### 3.5 Delayed jobs
If y >= 1 let U := min(u_{x+1}, phi^2). Then rho <= U <= phi^2, u_i <= U for i in I (as u_i <= V_i <= phi^2), and u_j >= U for j in D.
Call j in D high if p_j >= U - 1, else low; y_h = number of high ones.
 I with high j: w u_i - 1. I with low j: >= w u_i - 1 - rho (u_i - rho), since 1 + p_j >= rho.
 (DD), at least one low: q < U - 1 <= u_i - 1, so sigma = w - 1 + w q >= w - 1 + w^2 = phi - 1.
 (DD), both high: U - 1 <= q <= u_i, sigma is concave in q, so sigma >= min(wU - 1, w u_i - 2) >= wU - 2.
 Own slack: concave in p_j on [w, u_j], so >= min(phi, w u_j - 1) >= wU - 1 (as w phi^2 - 1 < phi).
The resulting bound for A is a quadratic function of y_h with leading coefficient (wU - 2) - (phi - 1) = wU - phi^2 < 0, so its minimum
over [0, y] is at y_h = y (bound A_H) or at y_h = 0 (bound A_L). Write u_i = rho + eps_i, eps_i >= 0, and
 R := w s^2 + (phi - 1)(b^2 - y^2) - 2xs - 2(1 - w)ys + (phi - 2) y^2 = (phi s - b)^2/phi - (y - ws)^2.
With sum_{i <= x} (2(b - i) + 2) = b^2 - y^2 + x one gets
 A_H = R + ws + (phi - 1)x + wU y + w(U - rho) y^2 + 2 sum_{i in I} eps_i [w(b - i + 1) - s],
 A_L = R + ws + (phi - 1)x + y^2 + (2wU - 1 - phi) y + 2 sum_{i in I} eps_i [w(x - i + 1) - y - s].
If y = 0 only A_H (without the U terms) is needed. In A_L, 2wU - 1 - phi >= phi - 1. So X2 >= min(A_H, A_L) - G.

### 3.6 Coordinates
t := s/n - s0, eta := beta0 - x/n. Then y/n = w s0 + eta - t, phi s - b = phi^2 n t, y - ws = n (eta - rho t), so
 R/n^2 = phi^3 t^2 - (eta - rho t)^2 = w^2 t^2 + 2 rho eta t - eta^2,        q/n = -s0 + phi t + w eta.
Range: -s0 <= t <= w s0 + eta, eta <= beta0; and eta >= -1/(2n) if x >= 1, eta = beta0 if x = 0.
Also V_x - rho = phi^2 eta + phi^2/(2n) and V_{x+1} - rho = phi^2 eta - phi^2/(2n). Hence
 eps_i <= phi^2 eta + phi^2/(2n) for i in I,  and  U - rho >= max(0, phi^2 eta - phi^2/(2n)) (as phi^2 eta <= phi^2 beta0 = phi^2 - rho).
If q > 0 then s > wb, because q <= w(s - wb).

### 3.7 Case A_H, eta >= 0
Put J := integral_0^x max(0, s - w(b - z)) dz <= xs. Since w(b - i + 1) - s >= integral_{i-1}^{i} (w(b - z) - s) dz,
 A_H >= R + phi^2 eta (w y^2 - 2J) + [ws + (phi - 1)x + phi y - (w phi^2/(2n)) y^2 - (phi^2/n) J].
The bracket is >= 0: w phi^2/2 < 1.135 < phi and y <= n; and (phi^2/n) J <= phi^2 beta0 s = w^2 s <= ws. So it is enough to show
 F := w^2 t^2 + 2 rho eta t - eta^2 + phi^2 eta B - max(0, q/n)^2/(phi + w) >= 0,   B := (w y^2 - 2J)/n^2.
From here on s, x, y, b stand for the fractions s/n etc. Then J = integral_y^b max(0, s - wv) dv and
 (i) B >= s(2y - s/w) always (if y <= s/w then 2J <= (s - wy)^2/w; if y > s/w then J = 0 and w y^2 - 2sy + s^2/w >= 0);
 (ii) B = w b^2 - 2sx if s >= wb, that is t >= t2 := w/rho - s0 = 0.08234...;     (iii) B = w y^2 if s <= wy.
Region 1, -0.1 <= t <= t2. Here q <= 0. F = w^2 t^2 + eta h with, by (i), h = 2 rho t - eta + phi^2 B >= c1 + eta + c3 t + 2 phi^2 eta t - phi^2 c2 t^2,
 c1 = (2w - 1/w) s0 = 0.2214..., c2 = 2 + 1/w = 3.1537..., c3 = 2 rho - c2 + phi^2 c1 = 1.1595... This is concave in t; at t = -0.1 it is
 >= 0.022 + 0.47 eta and at t = t2 >= 0.25 + eta. So h > 0.
Region 2, t >= t2. By (ii), with b = 1/phi - t, x = beta0 - eta:
 h = (w - 2 beta0) + 2(rho - phi w - w^2) t + phi^2 w t^2 + eta (1 + 2 phi^2 t), numerically 0.2928 - 0.5739 t + 2.2692 t^2 + eta(1 + 5.236 t) > 0
 (discriminant 0.33 - 2.65 < 0). So F >= 0 if q <= 0. Let q > 0 and t3 := phi^-3 = 0.23607, so q/n = phi(t - t3) + w eta, and kappa := 1/(phi + w) = 0.4024.
 If t <= t3, then G/n^2 <= kappa w^2 eta^2 < 0.31 eta^2 <= eta h. If t > t3: kappa phi^2 (t - t3)^2 <= w^2 t^2, because 1.0265 (t - t3) <= w t at both ends of
 [t3, 1/phi] (and t <= w s0 + beta0 = 1/phi); and eta h - 2 kappa phi w (t - t3) eta - kappa w^2 eta^2 >= eta (0.5592 - 1.7028 t + 2.2692 t^2) >= 0
 (discriminant 2.90 - 5.07 < 0). So F >= 0.
Region 3, -s0 <= t <= -0.1. s <= wy holds, since it reads rho t <= -s0(1 - w^2) + w eta and rho t <= -0.186 < -0.0951. q < 0. By (iii)
 h = g0(t) + eta [2 phi^2 w (w s0 - t) - 1] + phi^2 w eta^2, g0(t) = 2 rho t + phi^2 w (w s0 - t)^2 = 0.2487 + 2.2309 t + 2.2692 t^2 (rounded),
 and the bracket is >= 0.95. So F >= w^2 t^2 + eta g0 + 0.95 eta^2, which is >= 0 if g0 >= -2 sqrt(0.95) w |t|. This holds:
 g0(t) - 2 sqrt(0.95) w t >= 0.2487 + 0.5413 t + 2.2692 t^2 - 0.0005 > 0 (discriminant 0.30 - 2.25 < 0).

### 3.8 Case A_H, eta < 0
Then x >= 1 and eta = -h/n with 0 < h <= 1/2, x = beta0 n + h, eps_i <= phi^2 (1 - 2h)/(2n), U >= rho. n = 1 is impossible, since x <= 0.787.
With phi^2 x/n = w^2 + phi^2 h/n and s <= n:
 A_H >= R + ws + (phi - 1)x + phi y - (1 - 2h)(phi^2 x/n) s >= R + [ws - (1 - 2h) w^2 s] + (phi - 1)x + phi y - phi^2 h(1 - 2h).     (4)
(a) q <= 0. R = w^2 (tn)^2 - 2 rho h (tn) - h^2 >= -h^2 (1 + rho^2/w^2) = -(phi^3/w^2) h^2. The bracket is >= 2hws. So it is enough that
 2hws + (phi - 1)x + phi y >= phi^2 h(1 - 2h) + (phi^3/w^2) h^2 = h(2.6180... + 0.4024... h); the right side is <= 2.82 h <= 1.41.
 If s = 0: x <= beta0 n + 1/2 < n, so y >= 1 and the left side is >= 2 phi - 1 > 2.2. If s >= 1: the left side is >= 1.73 h + 0.618, and 1.09 h <= 0.545 < 0.618.
(b) q > 0. Then t > t3 and t <= w s0 = 0.33107 (from y >= 0), so s > (s0 + t3) n = n/phi. R - G >= n^2 [w^2 t^2 - kappa phi^2 (t - t3)^2] - 2 rho h t n - h^2.
 The square bracket is concave in t (0.7513 < 1.0536) and at the ends t3, w s0 it is >= 0.0418. Also 2 rho t <= 2 rho w s0 = 2/phi = 1.2361. The linear terms in (4) are
 >= w(1 - w)s + 2h w^2 s + (phi - 1) beta0 n - phi^2/8 >= 0.0713 n + 0.928 h n + 0.1773 n - 0.3273. Sum >= 0.0418 n^2 + 0.2486 n - 0.3081 h n - 0.3273 - 0.25
 >= 0.0418 n^2 + 0.0945 n - 0.5773 > 0 for n >= 3. For n = 2: x = 1, s <= 1, so s <= n/2 < n/phi and q > 0 does not occur.

### 3.9 Case A_L (y >= 1)
Since w(x - i + 1) - y - s >= -(y + s) = -(n - x):  A_L >= R + y^2 + ws + (phi - 1)(x + y) - 2 max(eps_i) x (n - x).
(a) eta >= 0. The rounding part phi^2/(2n) of eps_i costs phi^2 (x/n)(1 - x/n) n <= (phi - 1) n, because z(1 - z) <= phi^-3 for z <= phi^-2 and x/n <= beta0 < phi^-2.
 This is covered by ws + (phi - 1)(x + y) >= (phi - 1) n. With fractions s = s0 + t, x = beta0 - eta it remains to show K - max(0, q/n)^2 kappa >= 0 for
 K := w^2 t^2 + 2 rho eta t - eta^2 + y^2 - 2 phi^2 eta x(1 - x) = w^2 t^2 + (w s0 - t)^2 + 2w eta (s0 + t) - 2 phi^2 eta (beta0 - eta)(rho s0 + eta).
 Rounded: K = 1.7513 t^2 - 0.6621 t + 0.1096 + eta (1.7335 t - 0.4092) + 2.2310 eta^2 + 5.2361 eta^3.
 Minimising over t gives K >= 0.0470 - 0.0816 eta + 1.80 eta^2 >= 0.0460. If q > 0 then t > 0 (as phi t > s0 - w beta0 > 0) and
 K - kappa (q/n)^2 >= 0.6977 t^2 - 0.1647 t + 0.0508 + eta (0.6047 t - 0.1428) + 1.928 eta^2 >= 0.0508 - 0.0098 - 0.0027 > 0.
(b) eta = -h/n < 0, 0 < h <= 1/2, x >= 1, so n >= 2. The cost of the eps_i is <= phi^2 (1 - 2h)(x/n)(1 - x/n) n.
 n = 2: x = y = 1, s = 0, h = 1 - 2 beta0 = 0.426; R + y^2 = 4/phi > 2, the cost is < 0.2, q < 0; fine. For n >= 3: x/n <= phi^-2. (n >= 6: beta0 + 1/12 < 0.3819.
 n = 3: x = 1. n = 4, 5: x <= 1, which gives eta > 0, so it does not occur here.) So the cost is <= (1 - 2h)(phi - 1) n and A_L >= R + y^2 + 2h(phi - 1) n.
 If q <= 0: A_L >= -(phi^3/w^2) h^2 + 1 + 6h(phi - 1), concave in h, positive at h = 0 and h = 1/2. If q > 0: as in 3.8 (b),
 R - G >= 0.0418 n^2 - (2/phi) h n - 1/4, and 2(phi - 1) = 2/phi, so A_L - G >= 0.0418 n^2 + 3/4 > 0.

In all cases X2 >= min(A_H, A_L) - G >= 0. QED

## 4. Theorem 3 (randomised algorithms, arbitrary upper limits)
Put R := max_{z >= 1} z^3/(z^2 + (z-1)^3) = (27 + 6 sqrt 3)/23 = 1.625752..., attained at z = (3 + sqrt 3)/2. (With z = 1/q the denominator divided by z^3 is
1 - 2q + 3q^2 - q^3, minimal at q = 1 - 1/sqrt 3.) This is the number in arXiv 1709.02592v3, Theorem 11: no randomised algorithm has a ratio below R.

Theorem 3. (A) Let the jobs be independent, with known upper limits u_j and known laws of p_j on [0, u_j] (all may differ). There is an order-by-key policy with
E ALG <= R E OPT for every n.
(B) For every eps > 0 there are a randomised algorithm and a constant C(eps) with E ALG <= (R + eps) OPT + C(eps) for every fixed instance (oblivious adversary,
arbitrary upper limits, laws not known). This is one algorithm for each eps.
(C) [4.6 and 4.7] There is ONE algorithm with asymptotic ratio exactly R, in the sense defined in 4.6. With the explicit algorithm of 4.7 and
n = number of jobs with u_j >= R, E ALG <= min(rho0, R + 50 (ln n / n)^(1/4)) OPT for every fixed instance with n >= 2.
(A) and Theorem 2 are absolute statements. (B) and (C) say nothing better than 1.7453 for the absolute ratio at small n.

### 4.1 Policy by keys
For a job with limit u and law F put h(z) = E max(0, z - p) = integral_0^z F, a continuous non-decreasing function with h(z) <= z.
If h(u) > 1, let alpha < u be the smallest z with h(z) = 1: the job is TESTED at key alpha; if p <= alpha it is run directly after its test, else it is run at key p.
If h(u) <= 1, the job is run UNTESTED at key alpha := u. The machine works through the keys in increasing order; ties between jobs are broken by any fixed order.
The key at which the job is completed is called Z: Z = u (untested), Z = alpha with probability F(alpha) and Z = p for p > alpha (tested).

Lemma 4. For independent jobs i, j: E d(i,j) = E min(Z_i, Z_j), and the expected own time is E Z_j. (Z_i, Z_j independent.)
Proof. The expected work on a tested job at key alpha is 1 + E[p; p <= alpha] = alpha F(alpha) + 1 - h(alpha) = alpha P(Z = alpha). At a key z > alpha, and for an untested job at
key u, the work is z on {Z = z}. So the expected work at each key z is z P(Z = z) (as measures), and the own time is E Z. Work on i at key z counts in d(i,j) iff j is
not completed before it; this depends on j alone. If Z_i, Z_j are both larger than the current key, min(Z_i, Z_j) is counted by the job that comes first. At a common key alpha
with i before j: the work on i counts always, the work on j only if Z_i > alpha; together alpha [P(Z_i = alpha) + P(Z_j = alpha) P(Z_i > alpha)] =
alpha P(min(Z_i, Z_j) = alpha). For alpha_i < alpha_j the same holds with j not completed at alpha_i. QED

### 4.2 Pair lemma
Lemma 5. For independent jobs i, j with any limits and laws: E min(Z_i, Z_j) <= R E min(m_i, m_j), and E Z_j <= R E m_j.
Proof. Write a_i(z) = P(Z_i > z), d_i(z) = P(m_i > z). The two sides are integral a_1 a_2 and R integral d_1 d_2. Let alpha_1 <= alpha_2.
Values: a_i = 1 on [0, alpha_i). For z >= alpha_i: a_i(z) = 1 - F_i(z) if tested, 0 if untested. d_i(z) = 1 for z < min(1, u_i), 1 - F_i(z - 1) for 1 <= z < u_i, 0 for z >= u_i.
Hence a_i(z) <= d_i(z) for z >= max(1, alpha_i).
If alpha_1 < 1, then job 1 is untested (h(z) <= z), u_1 = alpha_1 < 1, u_2 >= alpha_2 >= u_1, and both integrals equal u_1. Let alpha_1 >= 1 and x_i := 1 - 1/alpha_i, so x_1 <= x_2.
(1) h_i(alpha_i) <= 1 and F_i is non-decreasing, so the mean of F_i over [0, T] is <= 1/alpha_i for 0 < T <= alpha_i, and
    integral_1^{T+1} d_i >= T x_i for 0 <= T <= alpha_i - 1.
(2) Y := integral_{alpha_1}^{alpha_2} a_1 satisfies 0 <= Y <= x_1 (alpha_2 - alpha_1): if job 1 is untested, Y = 0; else alpha_1 F_1(alpha_1) >= h_1(alpha_1) = 1, so a_1 <= x_1 there.
    So integral a_1 a_2 = alpha_1 + Y + integral_{alpha_2}^inf a_1 a_2, and the last term is <= integral_{alpha_2}^inf d_1 d_2.
(3) d_1, d_2 are non-increasing on [1, alpha_2], so by Chebyshev's integral inequality and (1) for job 2 with T = alpha_2 - 1,
    integral_0^{alpha_2} d_1 d_2 >= 1 + x_2 integral_1^{alpha_2} d_1 >= 1 + x_2 [(alpha_1 - 1) x_1 + Y]        ((1) for job 1, and d_1 >= a_1 on [alpha_1, alpha_2]).
It remains to show alpha_1 + Y <= R (1 + x_2 [(alpha_1 - 1)x_1 + Y]). Both sides are linear in Y, so take Y at the ends of [0, x_1(alpha_2 - alpha_1)].
 Y = 0: R (1 + x_2 (alpha_1 - 1) x_1) >= R (1 + (alpha_1 - 1)^3/alpha_1^2) >= alpha_1 by the definition of R.
 Y = x_1 (alpha_2 - alpha_1): the left side is 1 + x_1 alpha_2 (as alpha_1 - x_1 alpha_1 = 1), the right side is R (1 + x_1 x_2 (alpha_2 - 1)). Both are linear in x_1 in [0, x_2].
  At x_1 = 0: 1 <= R. At x_1 = x_2: alpha_2 <= R (1 + (alpha_2 - 1)^3/alpha_2^2), the definition of R again.
Own time: E Z = alpha + integral_{alpha}^inf a <= alpha + integral_alpha^inf d and E m >= 1 + (alpha - 1)x + integral_alpha^inf d for alpha >= 1; and
alpha <= R (1 + (alpha - 1)x^2) <= R (1 + (alpha - 1)x). For alpha < 1 both are u. QED
Theorem 3 (A) follows by summing Lemma 4 and Lemma 5 over all jobs and pairs, since OPT = sum m_j + sum_{pairs} min(m_i, m_j).

### 4.3 Unknown laws: algorithm
Jobs with u_j < 1 are run first, untested, in non-decreasing order of u_j. There m_j = u_j, so their own times and all pairs that contain one of them cost the same as in OPT.
From now on all n jobs have u_j >= 1. Then OPT >= n^2/2.
Let 0 < eps < 1/10, M := 1/eps, M' := (1 + eps)M, delta := eps/M'. Classes: class c = 0, 1, ..., K: (1+eps)^c <= u_j < (1+eps)^{c+1}, u_j < M, with common limit
U_c := min((1+eps)^{c+1}, M'); class "inf": u_j >= M, limit U = infinity. Work with the limits U_c instead of u_j: the algorithm treats a run of an untested job of class c as if it took U_c
(it only gets faster), and m'_j := min(1 + p_j, U_c) satisfies m'_j <= (1 + eps) m_j. This is clear for the classes c <= K. For class inf m'_j = 1 + p_j: if 1 + p_j <= u_j, then m'_j = m_j;
otherwise m_j = u_j >= M and 1 + p_j <= 1 + u_j <= (1 + 1/M) m_j.
Let kappa be the number of classes and 0 < gamma < 1 a small constant, chosen in 4.5.
 1. Put the jobs in a uniformly random order. S := the first ceil(gamma n_c) jobs of each class with n_c >= gamma n jobs, and all jobs of smaller classes.
 2. Test all jobs of S (key 0). Let Fhat_c be the empirical law of p in the sample of class c, hhat_c(z) = integral_0^z Fhat_c.
 3. For every large class: if hhat_c(z) = 1 has a solution z < min(U_c, M'), let alpha_c be the smallest one and test the other jobs of the class at key alpha_c.
    Otherwise run them untested at key U_c, or, for class inf, test them at key alpha := M' ("capped").
 4. Work through the keys as in 4.1, jobs of S have key p_j for their run; ties by the random order. All keys of tests and of untested runs are in [1, M'] (or 0 for S).

### 4.4 Bounds
Lemma 6 (every order, every sample). d(i,j) <= 2M' + 2 + (1 + 2/M') min(m_i, m_j), and the own time of j is <= 1 + M' + (1 + 1/M') m_j.
Proof. If p_i, p_j > M', both jobs were tested, and both are run at keys p_i, p_j after all tests, so d = 2 + min(p_i, p_j) <= (1 + 2/M') min(p_i, p_j), and p <= m. (An untested job has p <= U_c <= M'.)
Otherwise one of them, say i, is completed at a key <= M'; its work is <= 1 + M', and the work on j at keys <= M' is <= 1 + M'. Own time: 1 + p_j <= 1 + M' or 1 + p_j <= (1 + 1/M')p_j. QED

Lemma 7. Let G be the event sup_z |Fhat_c - F_c| <= delta/M' for all large classes, F_c the law of p in the whole class c. P(not G) -> 0 as n -> infinity, uniformly over all instances.
Proof. Hoeffding's inequality holds for sampling without replacement. Apply it at the r = ceil(2M'/delta) - 1 quantiles of F_c of the orders l/(r+1) (F_c(z) and F_c(z-)), and use monotonicity in between:
P(not G) <= 4 r kappa exp(-2 gamma^2 n (delta/(2M'))^2). QED
On G we have |hhat_c - h_c| <= delta on [0, M']. So a tested class that is not capped has 1 <= alpha_c < U_c and |h_c(alpha_c) - 1| <= delta; an untested or capped class has h_c(alpha_c) <= 1 + delta.
(alpha_c >= 1 because hhat_c(z) <= z.)

Lemma 8 (perturbed pair lemma). On G let i, j be independent with the laws of two large classes (or twice the same class), handled with the keys of step 3. Then
 E d(i,j) <= (1 + 2/M')(R + 5 delta M') E min(m'_i, m'_j) + 2 delta.
Proof. Repeat Lemma 4: the expected work at the key alpha of a tested job is alpha P(Z = alpha) + e with e = 1 - h(alpha). Without a cap e <= delta. With a cap alpha_i = M', e <= 1, and this work counts
only if Z_j >= M', in which case min(Z_i, Z_j) >= M'; so it adds at most E min(Z_i, Z_j)/M'. Hence E d(i,j) <= (1 + 2/M') integral a_i a_j + 2 delta.
Now repeat Lemma 5 with alpha_1 <= alpha_2 in [1, M']. (1) holds with 1/alpha_i replaced by (1 + delta)/alpha_i, so with max(0, x_i - delta) in place of x_i. a_i <= d_i for z >= alpha_i holds as before (U = infinity included).
(2) holds with an extra delta M': if job 1 is tested and not capped, alpha_1 F_1(alpha_1) >= 1 - delta, so a_1 <= x_1 + delta; if it is untested or capped, Y = 0 (capped means alpha_1 = M' = alpha_2).
With Y0 := min(Y, x_1(alpha_2 - alpha_1)) and N := (alpha_1 - 1)x_1 + Y0 <= alpha_2 - 1 <= M', the lower bound in (3) is >= 1 + x_2 N - 2 delta M'. So
integral a_1 a_2 <= R integral d_1 d_2 + delta M' + 2R delta M' <= (R + 5 delta M') integral d_1 d_2, because integral d_1 d_2 >= 1. QED

### 4.5 Sum
On G. Pairs with a job of S: by Lemma 6 at most |S| n (2M' + 2) + (1 + 2/M') sum of min(m_i, m_j) over these pairs, and |S| <= 2 kappa gamma n + kappa.
Other pairs: d >= 0, so for two classes c, c' the sum over the jobs outside S is at most the sum over all jobs of the classes, evaluated with the keys of step 3. The tie order:
the random order and S do not depend on the hidden times. Given S as a set, the jobs of c outside S are exchangeable in the random order. So the probability that a job of c outside S comes before a job
of c' outside S is one number for all such pairs, the same for all hidden times, and the expected d is a mixture with fixed weights of the two tie orders. Lemmas 4 and 8 hold for either tie order, so
they hold for the mixture. Inside one class the weights are 1/2 and 1/2 by symmetry. (For two different classes they need not be 1/2, since class and sample sizes differ; this is not used.)
For c different from c' the full sum is n_c n_c' E d(i,j) with i, j independent from the laws of the classes. For c = c' it is (1/2)[n_c^2 E d(i,j) - sum_j d(j,j)], where d(j,j) is the
value for two copies of job j; d(j,j) >= p_j. With Lemma 8, put R' := (1 + 2/M')(R + 5 delta M')(1 + eps) = (1 + 2/M')(R + 5 eps)(1 + eps). Then
 sum over all other pairs <= R' sum_{pairs} min(m_i, m_j) + (1/2) sum_j max(0, R' m_j - p_j) + delta n^2.
Jobs with p_j <= M' have m_j <= M' + 1; so the middle term is at most n(M' + 1)R'/2 + (1/2)(R' - 1 + 1/M')(1 + 1/M') sum_j m_j (as m_j <= 1 + p_j). With the own times from Lemma 6 the coefficient of sum_j m_j is
at most 1 + 1/M' + (1/2)(R' - 1 + 1/M')(1 + 1/M'), which tends to 1.313 < R as eps -> 0. So for small eps, on G,
 E[ALG | S] <= R' OPT + [ (2 kappa gamma n + kappa)(2M' + 2) + 2(M' + 1)R' + 2 delta n ] n.
Outside G, Lemma 6 gives ALG <= (1 + 2/M') OPT + n^2 (2M' + 2) + 2n(M' + 1). Choose gamma with 2 kappa gamma (2M' + 2) <= eps, then n0(eps) so large that for n >= n0 the remaining terms, including
P(not G)(2M' + 4) n^2, are <= 4 eps n^2 <= 8 eps OPT. So E ALG <= (R' + 8 eps) OPT for n >= n0. For n < n0 use Lemma 6 for every outcome:
ALG <= (1 + 2/M') OPT + C(eps) with C(eps) = n0^2 (2M' + 2) + 2 n0 (M' + 1). As R' + 8 eps -> R for eps -> 0, Theorem 3 (B) is proved. QED

Size of the constants. With the choices above they are extreme: eps = 0.1 gives n0 about 1e16 and only the guarantee 3.56. The first eps with a guarantee below 1.7453 is about 0.0065, with n0 about 5e30
and C(eps) about 1e64. Section 4.7 has a simpler sampling argument with n about 2e11 in place of 5e30.

### 4.6 The asymptotic ratio, and one algorithm for all accuracies
Definition. The asymptotic ratio of an algorithm is the limit for t -> infinity of sup { E ALG(I)/OPT(I) : OPT(I) >= t }.
A second version uses n(I) = number of jobs with u_j >= 1 and the condition n(I) >= t. Since OPT >= n(I)^2/2, the second value is at most the first. The lower bound R of 1709.02592v3, Theorem 11, uses
n -> infinity with one common limit (3 + sqrt 3)/2 > 1, so both values are >= R for every algorithm. Hence it is enough to show that the first value is <= R; then both are equal to R.
The number N of ALL jobs must not be used here (limsup over N, as in 1709.02592v3, Section 5.1): take any fixed instance I and add N jobs with limit 0. They cost nothing in OPT and nothing in the
algorithms of this section, so the ratio stays that of I while N -> infinity. With this definition the value would be the absolute ratio, which an additive constant does not control.

One algorithm from (B). Let eps* < 1/10 be so small that 4.5 holds for all eps <= eps*, and eps_k := eps*/2^k. kappa, M', delta, gamma, the bound of Lemma 7 for given n, and so n0(eps), are explicit
functions of eps alone and do not depend on the instance. Choose integers n_1 < n_2 < ... with n_k >= n0(eps_k). The algorithm knows all limits, so it knows n = n(I) at the start. It runs the algorithm of
4.3 with eps_k for the largest k with n_k <= n, and with eps_1 if n < n_1.
Claim. For every eta > 0 there is a constant C with E ALG <= (R + eta) OPT + C for all instances. So the asymptotic ratio of this one algorithm is exactly R.
Proof. R'(eps_k) + 8 eps_k -> R, so there is a K with R'(eps_k) + 8 eps_k <= R + eta for all k >= K. If n >= n_K, the algorithm uses some k >= K with n >= n0(eps_k), and 4.5 gives E ALG <= (R + eta) OPT.
If n < n_K, it uses one of eps_1, ..., eps_K. Lemma 6, summed over all own times and pairs of the n jobs, gives for every outcome ALG <= (1 + 2/M') OPT + n^2 (2M' + 2) + 2n(M' + 1).
Here M' > 10, so 1 + 2/M' < 1.2 < R, and n < n_K and M' takes at most K values, so the rest is at most a constant C(eta). The jobs with u_j < 1 cost the same in ALG and in OPT. Dividing by OPT >= t and
letting t -> infinity gives a value <= R + eta for every eta > 0. QED

### 4.7 A simpler sampling argument with explicit constants
This section does not use 4.3 to 4.6, except the definition in 4.6. The changes: one fixed point per side in place of all quantiles, limits up to 8 only, additive classes, and the exact value of d for the
pairs with a sampled job is compared with the value these pairs would have without sampling.

Algorithm RATE(eps, k), 0 < eps, integer k >= 8.
 0. Run all jobs with u_j < R untested, in non-decreasing order of u_j. Let n be the number of the other jobs. For them m_j >= 1, so OPT >= n^2/2.
 1. Classes: class c = 0, 1, ... with lower limit l_c := R + c eps < 8 has the jobs with l_c <= u_j < min(l_c + eps, 8). Class "big" has the jobs with u_j >= 8, and l := 8.
    There are at most kappa := 1 + ceil((8 - R)/eps) classes. n_c = number of jobs of class c.
 2. In each class choose a set S_c of min(k, n_c) jobs uniformly at random; S is their union. Independently of this, draw a uniformly random order pi of all n jobs. All ties are broken by pi.
 3. Test all jobs of S (key 0, before everything else) and run each of them at key p_j. Let hhat_c(z) be the mean of max(0, z - p_j) over S_c.
 4. If hhat_c(l_c) > 1, let alpha_c < l_c be the smallest root of hhat_c(z) = 1 and test the other jobs of the class at key alpha_c. If hhat_c(l_c) <= 1, let alpha_c := l_c and run the other jobs of the
    class untested at key l_c; in class big test them at key 8 instead ("capped").
 5. Work through the keys as in 4.1: a job tested at key alpha is run directly if p <= alpha, else at key p.
As hhat_c(z) <= z, all alpha_c are in [1, 8]. Let h_c(z) be the mean of max(0, z - p_j) over the whole class.

Lemma 9 (keys). Let 0 < delta <= 1/16 and let G_c be the event: |h_c(alpha_c) - 1| <= delta if alpha_c is a root, and h_c(l_c) <= 1 + delta if alpha_c = l_c. Then P(not G_c) <= 2 exp(-k delta^2/17).
Proof. If n_c <= k then hhat_c = h_c and G_c holds. Let n_c > k. For fixed z in (0, 8] the numbers max(0, z - p_j)/z are in [0, 1] and have class mean h_c(z)/z. Chernoff's bounds hold for sampling
without replacement (Hoeffding 1963, Theorem 4): P(mean <= (1-t) mu) <= exp(-k mu t^2/2) and P(mean >= (1+t) mu) <= exp(-k mu t^2/(2+t)).
Too large: h_c(alpha_c) > 1 + delta needs h_c(l_c) > 1 + delta. Let z < l_c with h_c(z) = 1 + delta. Then alpha_c > z, so hhat_c(z) <= 1. Here mu = (1+delta)/z, t = delta/(1+delta), and the exponent is
k delta^2/(2z(1+delta)) >= k delta^2/17.
Too small: alpha_c is a root and h_c(alpha_c) < 1 - delta. Let z := the largest point of [0, l_c] with h_c(z) <= 1 - delta. Then alpha_c <= z, so hhat_c(z) >= 1. Let v := h_c(z) <= 1 - delta (for v = 0 all
samples are 0 at z, impossible). Here mu = v/z, t = (1-v)/v, and the exponent is k (1-v)^2/(z(1+v)) >= k delta^2/16. QED

Lemma 10 (pair lemma for classes). Let G_c, G_c' hold and delta <= 1/16. Let i, j be independent and uniform in the classes c, c' (c = c' allowed), both handled with the keys of step 4, with a fixed rule for
ties between the first and the second job. Then E d(i,j) <= R E min(m_i, m_j) + 5.3 delta + eps.
Proof. Call the jobs 1 and 2 so that alpha_1 < alpha_2, or alpha_1 = alpha_2 and job 1 comes first in ties. l_i, h_i, F_i: lower limit, h and law of p in the class of job i.
Z_i := the key at which job i is completed. A_i(z) := P(Z_i > z), D_i(z) := P(m_i > z).
(a) Work. As in Lemma 4, the expected work on a tested job at its key alpha is alpha P(Z = alpha) + e with e := 1 - h(alpha), and the work on an untested job at key l is u <= l + eps. All other work is
z on {Z = z}. Whether work on one job counts in d depends on the other job alone. So E d <= E min(Z_1, Z_2) + (extra of job 1) + (extra of job 2) with extra e <= delta (root), e <= 1 (capped), eps (untested).
The extra of job 2 counts only if job 1 is not completed before. So it is 0 if job 1 is untested, and otherwise at most P(Z_1 >= alpha_2) max(0, e_2) or P(Z_1 >= alpha_2) eps. Hence, if job 2 is not capped,
the extras are together at most 2 delta + eps. If job 1 is untested they are at most eps.
(b) A_i(z) <= D_i(z) for z >= alpha_i: for a tested job Z_i > z means p > z, and then m = min(1 + p, u) >= p > z. For an untested job A_i(z) = 0.
(c) For 0 <= T <= alpha_i - 1: integral_1^{T+1} D_i = T - h_i(T) >= T y_i with y_i := max(0, 1 - (1+delta)/alpha_i), because m_i > z means p > z - 1 for 1 <= z < l_i <= u, and h_i is convex with h_i(0) = 0,
h_i(alpha_i) <= 1 + delta. Put x_i := 1 - 1/alpha_i; so y_i >= x_i - delta/alpha_i, x_1 <= x_2, y_1 <= y_2.
(d) Y := integral_{alpha_1}^{alpha_2} A_1 is 0 if job 1 is untested or capped (capped: alpha_1 = alpha_2 = 8). If alpha_1 is a root, alpha_1 F_1(alpha_1) >= h_1(alpha_1) >= 1 - delta, so
A_1 <= g := x_1 + delta/alpha_1 <= 1 on this interval and 0 <= Y <= g (alpha_2 - alpha_1).
(e) E min(Z_1, Z_2) = alpha_1 + Y + W with W := integral_{alpha_2}^inf A_1 A_2 <= integral_{alpha_2}^inf D_1 D_2 by (b). By Chebyshev's integral inequality on [1, alpha_2], (c) for job 2 with T = alpha_2 - 1,
(c) for job 1 with T = alpha_1 - 1, and (b): E min(m_1, m_2) >= 1 + y_2 B + W with B := (alpha_1 - 1) y_1 + Y.
Claim: Delta := alpha_1 + Y - R(1 + y_2 B) <= 2R delta. Delta is linear in Y, so take the two ends.
 Y = 0: y_2 B >= (alpha_1 - 1) y_1^2 >= (alpha_1 - 1)(x_1^2 - 2 x_1 delta/alpha_1), and alpha_1 <= R(1 + (alpha_1 - 1) x_1^2) by the definition of R. So Delta <= 2R delta x_1^2 <= 2R delta.
 Y = g(alpha_2 - alpha_1), alpha_1 a root: alpha_1 + Y = 1 + x_1 alpha_2 + delta (alpha_2/alpha_1 - 1). With B0 := x_1(alpha_2 - 1) + (delta/alpha_1)(alpha_2 - 2 alpha_1 + 1) we have B >= B0, B >= 0 and
  B0 <= g(alpha_2 - 1) <= alpha_2 - 1, so y_2 B >= x_2 B0 - (delta/alpha_2) max(0, B0) >= x_2 B0 - delta. Hence
  Delta <= [1 + x_1 alpha_2 - R(1 + x_1 x_2 (alpha_2 - 1))] + delta [alpha_2/alpha_1 - 1 - R x_2 (alpha_2 - 2 alpha_1 + 1)/alpha_1 + R].
  The first bracket is <= 0 (end of the proof of Lemma 5). The second bracket without its last term R is linear in 1/alpha_1, so it is at most its larger value at alpha_1 = alpha_2 and alpha_1 = 1:
  R(1 - 1/alpha_2)^2 <= R, and 2R - 1 - (R-1) alpha_2 - R/alpha_2 <= (sqrt R - sqrt(R-1))^2 < 1. So Delta <= 2R delta.
Job 2 not capped, or job 1 untested: E d <= R E min(m_1, m_2) + 2R delta + 2 delta + eps, and 2R + 2 < 5.3. (W is counted with factor 1 <= R.)
Job 2 capped, alpha_1 < 8 a root: the extra of job 2 is at most q := P(Z_1 >= 8), with 0 <= q <= g and Y >= (8 - alpha_1) q. We need Delta + q <= 2R delta + delta. For fixed keys this is linear in (Y, q)
on the triangle (8 - alpha_1) q <= Y <= (8 - alpha_1) g, q >= 0; its corners are (0, 0), ((8 - alpha_1) g, 0) and ((8 - alpha_1) g, g). The first two are done. At the third, the estimate for the second end
has the additional term g = x_1 + delta/alpha_1. The first bracket becomes 1 + 9 x_1 - R(1 + (49/8) x_1) < 0, as (49/8) R = 9.95... > 9, and delta/alpha_1 <= delta. With the extra <= delta of job 1:
E d <= R E min(m_1, m_2) + (2R + 2) delta.
Both capped: alpha_1 = alpha_2 = 8, the extras are at most 2, E d <= 10 + W, and R E min(m_1, m_2) >= R(1 + 7 y^2) + W with y >= 1 - (17/16)/8, where R(1 + 7 y^2) >= 10.18. QED

Lemma 11 (every outcome). For two jobs with limits >= R, sampled or not, also for two copies of one job, and for all keys alpha_c in [1, l_c]:
 max(1, min(p_i, p_j)) <= d(i,j) <= max(10, 2 + min(p_i, p_j)) <= 10 + min(m_i, m_j).
Proof. Let i be completed first. The work on i is 1 + p_i or u_i >= max(1, p_i); this is the lower bound. Before that, j has received at most its test, so d <= 1 + (work on i). If i is untested, d < 1 + 8. If i is
tested and p_i <= 8, d <= 1 + 1 + 8. If p_i > 8, then i is run at key p_i > 8, after all tests and all untested runs; j is not completed, so p_j >= p_i and d = 2 + p_i. Finally p_j <= m_j. QED

Proposition 12. For 0 < delta <= 1/16, eps > 0, k >= 8 and every fixed instance with n >= 1 jobs of limit >= R, RATE(eps, k) has
 E ALG <= R OPT + (n^2/2) L <= (R + L) OPT,   L := 5.3 delta + eps + 40 exp(-k delta^2/17) + 20 kappa k/n.
Proof. Jobs with u_j < R: as in 3.1, own times and all pairs with such a job cost at most R times their share in OPT. (There u_i <= R min(1, u_i) is used in place of u_i <= rho min(1, u_i).) So look at the n other jobs.
Fix S; this fixes all keys alpha_c. For any two jobs (also two copies of one job) let d0(i,j) be the value of d if both are handled by step 4, as if they were not sampled. For i, j outside S, d = d0. For the at
most |S|(n-1) pairs with a job of S, Lemma 11 gives d - d0 <= max(10, 2 + q) - max(1, q) <= 9 with q = min(p_i, p_j). Hence sum_{pairs} d <= sum_{all pairs} d0 + 9 |S| (n-1), and |S| <= kappa k.
pi is independent of S, so for every pair the two tie orders have probability 1/2. For classes c != c' the expectation over pi of the sum of d0 is n_c n_c' times the mean of E d(i,j) over the two tie rules,
with i, j as in Lemma 10. For c = c' it is (1/2) sum over ordered pairs (i,j), i != j, of d0 with i first in ties = (1/2)[n_c^2 E d(i,j) - sum_j d0(j,j)].
By Lemma 10, or by Lemma 11 if G_c or G_c' fails, E d(i,j) <= R E min(m_i, m_j) + 5.3 delta + eps + 10 [G_c or G_c' fails]. The weights n_c n_c' and n_c^2/2 add up to n^2/2, and
sum_{pairs in c} min(m_i, m_j) = (1/2)[n_c^2 E min(m_i, m_j) - sum_j m_j]. With Lemma 9, taking the expectation over S,
 E sum_{all pairs} d0 <= R sum_{pairs} min(m_i, m_j) + (n^2/2)(5.3 delta + eps + 40 exp(-k delta^2/17)) + (1/2) sum_j (R m_j - p_j)          (d0(j,j) >= p_j).
Own times t_j: if j is tested, t_j + (R m_j - p_j)/2 - R m_j = 1 + (p_j - R m_j)/2 <= 1, as p_j <= m_j. If j is untested, t_j = u_j < 8 and the same expression is < 8.
So E ALG <= R OPT + (n^2/2)(5.3 delta + eps + 40 exp(-k delta^2/17)) + 9 kappa k n + 8n, and 9 kappa k n + 8n <= 10 kappa k n because kappa k >= 8. QED

Theorem 3 (C). Let n be the number of jobs with u_j >= R and tau := (ln n / n)^(1/4). Algorithm MIX: if n >= 2 and R + 50 tau <= rho0, run RATE(eps, k) with eps := 19 tau, k := ceil(17 ln n / delta^2),
delta := eps/6. Otherwise run INC (section 3). MIX has no parameter, and for every fixed instance
 (i) E ALG <= min(rho0, R + 50 tau) OPT if n >= 2, and ALG <= rho0 OPT if n <= 1;
 (ii) E ALG <= R OPT + 2 n^2.
For n < 8.5e11 statement (i) is weaker than the known absolute bound 1.7453 (Theorem 10 of 1709.02592v3); its value is the rate for large n.
So the asymptotic ratio of MIX (definition in 4.6) is exactly R.
Proof. RATE case. 50 tau <= rho0 - R < 0.2411 gives eps < 0.0917 and delta < 1/16. The terms of L: 5.3 delta + eps <= 35.8 tau. exp(-k delta^2/17) <= 1/n, and 40/n <= tau. As eps^2 < 1 < ln n,
k <= 17 * 36 ln n/eps^2 + 1 <= 613 ln n/(361 tau^2). kappa <= (8 - R)/eps + 2 <= (8 - R + 0.2)/(19 tau) <= 6.58/(19 tau). So 20 kappa k/n <= 20 * 6.58 * 613 ln n/(6859 tau^3 n) <= 11.8 tau, since ln n/n = tau^4.
Together L <= 48.6 tau <= 50 tau <= 0.2411. Proposition 12 gives (i), and (ii) with n^2/8.
INC case. (i) is Theorem 2, as here R + 50 tau > rho0 for n >= 2. (ii): own times and pairs with a job of limit < R cost at most R times their share in OPT. For two of the n other jobs d <= min(m_i, m_j) + 4:
if one of them has a limit < rho0, d < rho0. If both are tested, i first: i run at once has p_i <= w or p_i <= u_i < phi^2 (its index is >= 1), so d <= 1 + phi^2 < 3.62; i delayed and j run at once gives
d = 2 + p_j < 2 + phi^2 < 4.62 <= min(m_i, m_j) + 4; both delayed gives d = 2 + min(p_i, p_j). Own times are <= m_j + 1. The sum of the constants is 2n(n-1) + n <= 2n^2.
Asymptotic ratio: let eta > 0 and let n1 be such that 50 tau <= min(eta, rho0 - R) for all n >= n1. Instances with n >= n1 have ratio <= R + eta. For n < n1 the ratio is <= R + 2 n1^2/OPT, which tends to R as OPT -> infinity.
The lower bound is Theorem 11 of 1709.02592v3, see 4.6. QED

Numbers (sim/check_rate.py). R + 50 tau is below rho0 from n = 4.55e10, below 1.7453 from n = 8.5e11 and below 1.65 from n = 6.2e14. With parameters fitted in Proposition 12 (delta = 0.011, eps = 0.03,
k delta^2/17 = 9.5) the bound is below 1.7453 from n = 2.1e11. So the constants are much smaller than in 4.5, but still large. For smaller n nothing better than the absolute bound 1.7453 of 1709.02592v3,
Theorem 10, is proved here. In a simulation with n = 400000, eps = 0.1, k = 300 the ratio on six instances is at most 1.6254; the proved bound is useless at this n, so the simulation cannot confirm the error term.

## 5. Programs
The programs in the folder sim support the text; no proof step depends on them. check_lower.py and adv_dp.c: Theorem 1. check_inc.py, inc_exact.c, inc_search.c, check_upper.py and chain_check.py: Theorem 2.
check_random.py and pair_laws.c: 4.1, 4.2 and Lemma 8. sim_unknown.c: the algorithm of 4.3. check_rate.py, rate_check.c and mix_check.py: 4.7.
