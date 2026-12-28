# Theorem A: no deterministic kill-and-restart algorithm is better than 5-competitive (1 || sum C_j)

Status: Theorem A and Theorem A' (A.7) proved below. Model and notation as in PROOF.md, Section 0.

**Theorem A.** For every c < 5 there is an n such that every deterministic kill-and-restart algorithm has, on some instance with n unit-weight
jobs, ALG > c * OPT. This holds even if p_j > 1 is known in advance.

## A.1 Parameters
Fix eta in (0, 1/10], c = 5 - 4 eta. Let U_1 be an integer with U_1 >= max(1000, 18/eta). For U >= U_1 put
   a_U = 3/2 - eta/4 + eta * sum_{i=U_1+1}^{U} 1/i   (so a_U - a_{U-1} = eta/U),
   g_U = 2 a_U - 2 + 2 eta,  p_U = 1/g_U,  theta_U = c (1 - p_U).
Let n be the least integer with a_n >= 1 + c/2. Then a_n <= 1 + c/2 + eta/n < 3.51, and for U_1 <= U <= n:
1 + 3 eta/2 <= g_U < 5.3, so p_U lies in (0,1), p_U is non-increasing and theta_U non-decreasing in U.
   phi(N,F,U) = a_U N^2 - N U + 5 N - theta_U (U-N) F    for integers 0 <= N <= U, F >= 0.
Note phi(0,0,U) = 0.
The conditions eta <= 1/10 and U_1 >= 1000 are used only in A.4 (growth factor 1.23 and Lemma A4). Lemmas A1 to A3 hold for every eta in (0,1) with U_1 >= 18/eta.
Size of n: the sum of eta/i from U_1+1 to n must reach about 2 - 7 eta/4, so n is about U_1 exp((2 - 7 eta/4)/eta); c = 4.6 (eta = 1/10) needs about 10^11 jobs.

## A.2 State and potential
At a moment between two probes let U be the number of unfinished jobs, A = int (number of unfinished jobs) dt up to now, so that A is the
part of the final cost already paid. Every unfinished job has a level = max(1, its longest failed probe); every finished job has its length p_j.
N(u) = number of unfinished jobs with level > u, F(u) = number of finished jobs with length > u, G(m) = m(m+1)/2,
   O = int_0^inf G(N(u)+F(u)) du   (= OPT if every unfinished job had length equal to its level),
   Z = A - c O + int_0^inf phi(N(u),F(u),U) du.
Start: U = n, all levels 1, A = 0: Z_0 = a_n n^2 - n^2 + 5n - c(n^2+n)/2 >= (5 - c/2) n > 0.

A probe of length x <= level of the job fails, increases A and changes nothing else. A *useful* probe has x > level.
Consider a useful probe (j, z), y = level of j, y < z < infinity, at a state with U_1 < U <= n. The adversary has two options.
 FAIL: job j survives and gets level z. FINISH: p_j = y, job j completes after y time units. (Finishing at exactly y is not allowed when the last
 failed probe had length y; A.5 replaces y by y + delta.)

**Lemma A1.** (1 - p_U) * DeltaZ(FAIL) + p_U * DeltaZ(FINISH) >= 0.
Proof. Write N, F for the values before the probe; for u < y, N counts j; for u >= y it does not. FAIL: A grows by U z; for y <= u < z the count N grows by 1
and G(N+F+1) - G(N+F) = N+F+1. FINISH: A grows by U y; for u < y (N,F,U) -> (N-1,F+1,U-1), O is unchanged; for u >= y only U -> U-1. Hence the
left side is int_0^inf h(u) du with, p = p_U,
  u < y (1 <= N <= U):       h = U + p E_0,  E_0 = phi(N-1,F+1,U-1) - phi(N,F,U);
  y <= u < z (0 <= N <= U-1): h = (1-p) E_1 + p E_2,  E_1 = U - c(N+F+1) + phi(N+1,F,U) - phi(N,F,U),  E_2 = phi(N,F,U-1) - phi(N,F,U);
  u >= z (0 <= N <= U-1):    h = p E_2.
Write a, g, theta for the values at U.
 (E_2) E_2 = -(eta/U) N^2 + N + F [theta_U (U-N) - theta_{U-1}(U-1-N)] >= (1-eta) N + theta F >= 0, because N <= U, theta_{U-1} <= theta_U and U-1-N >= 0.
 (E_1) E_1 = U - c(N+F+1) + a(2N+1) - U + 5 + theta F = (2a-c) N + (theta-c) F + (a+5-c) >= (2a-c) N + (theta-c) F.
 So for y <= u < z: g h >= N [ (g-1)(2a-c) + 1 - eta ] + F [ (g-1)(theta-c) + theta ]. The F-bracket is g theta - (g-1) c = 0. With w = g-1 and
 2a = g + 2 - 2 eta the N-bracket is w^2 + (3 - 2 eta - c) w + 1 - eta = w^2 - (2 - 2 eta) w + 1 - eta = (w - (1-eta))^2 + eta - eta^2 > 0. So h >= 0.
 (E_0) E_0 = a_{U-1}(N-1)^2 - a_U N^2 + (N + U - 1) - 5 - theta_{U-1}(U-N)(F+1) + theta_U (U-N) F.
 Here a_{U-1}(N-1)^2 - a_U N^2 = a_{U-1}(1-2N) - (eta/U) N^2 >= -2 a N - eta N (as 1-2N < 0, a_{U-1} <= a_U, a_U > 0, N <= U), and the theta terms are >= -theta (U-N).
 With U/p = g U = (2a - 2 + 2 eta) U,
   h/p >= (2a-2+2eta) U - (2a+eta) N + N + U - 6 - theta (U-N) = (2a - 1 + 2 eta - theta)(U-N) + eta N - 6.
 Claim 2a - 1 + eta - theta >= 0. It equals g + 1 - eta - c(1 - 1/g), i.e. (1/g) [ g^2 - (c - 1 + eta) g + c ]; the discriminant of the bracket is
 (c-1+eta)^2 - 4c = (4 - 3 eta)^2 - 20 + 16 eta = -4 - 8 eta + 9 eta^2 < 0. So h/p >= eta (U-N) + eta N - 6 = eta U - 6 >= 0 since U > 18/eta.   QED

## A.3 The end of the game
**Lemma A2.** If at some moment A - cO + int G(N(u)) du > 0, the adversary wins: it lets every unfinished job have length = level (+ delta).
Then ALG >= A + (SPT cost of the remaining jobs) = A + int G(N) du, OPT = O.
**Lemma A3.** If U = U_1 and Z > 0 then the condition of Lemma A2 holds. Proof: a_{U_1} = 3/2 - eta/4 and theta >= 0, so for 0 <= N <= U_1
 phi(N,F,U_1) - G(N) <= (1 - eta/4) N^2 - N U_1 + 5N - N/2 = N [ (1-eta/4) N - U_1 + 9/2 ] <= N [ 9/2 - eta U_1/4 ] <= 0.
 So A - cO + int G(N) >= Z > 0.   QED

## A.4 The adversary
Keep Z > 0 while U > U_1. (i) If the condition of Lemma A2 holds, stop and win. (ii) At a useful probe with z < infinity: if FINISH leaves Z > 0, choose FINISH, else
choose FAIL. (iii) If the algorithm starts an infinite probe on job j (it runs j to completion): give j the length M and every other unfinished job length =
level + delta. Then ALG >= U M and OPT <= M + const, with U > U_1 > 5 > c, so ALG > c OPT for large M.
 Z stays positive: useless probes increase Z; FINISH is chosen only if Z stays positive; if FAIL is chosen then Z + DeltaZ(FINISH) <= 0, so by Lemma A1
   DeltaZ(FAIL) >= - p/(1-p) DeltaZ(FINISH) >= p/(1-p) Z,  i.e.  Z_new >= Z/(1-p) = Z * g/(g-1) >= 1.23 Z     (g < 5.3).                    (4)
 If n - U_1 FINISH steps happen, Lemma A3 gives the win. It remains to exclude that from some moment on there are only FAIL steps and (i) never occurs.
**Lemma A4.** Suppose from some moment on U > U_1 is constant, all useful probes fail, and A <= cO at all times. Then Z cannot satisfy (4) at every useful probe forever.
Proof. If only finitely many useful probes occur, O is bounded while A grows without bound (the machine never idles; idling increases A as well), so A > cO at some time.
 Otherwise number the useful probes k = 1, 2, ... (each takes more than one time unit, so there are infinitely many only in unbounded time). Let T_k be the time elapsed since the
 start of this phase after useful probe k. In the phase the finished jobs are fixed. A >= U T_k. Let l_j be the levels, f = int G(N) du = min over bijections pi : jobs -> {1..U} of
 sum pi(j) l_j. Then O <= f + C with a constant C of the phase: O <= f + sum_{finished} n p_j (each finished job adds at most n p_j to the cost of the schedule
 'finished jobs first').
 Let q = floor(U/(2c)) >= 1. For k > q give the (at most q) jobs probed usefully among the last q useful probes the ranks 1.. , the other jobs the remaining ranks. The levels of the
 former sum to at most T_k - T_{k-q}, the level of each other job is at most T_{k-q} + C' (C' = largest level at the start of the phase). So f <= q T_k + U^2 (T_{k-q} + C'), and
 U T_k <= A <= cO gives U T_k <= (U/2) T_k + c U^2 (T_{k-q} + C') + cC, i.e. T_k <= 2 c U T_{k-q} + C''. Hence T_k <= C''' (2cU)^{k/q}.
 On the other hand A <= cO gives Z <= int phi du <= (a_n + 5) n^2 max_j l_j <= const (T_k + C'), and by (4) Z grows at least like 1.23^k. So 1.23 <= (2cU)^{1/q}, i.e.
 q ln 1.23 <= ln(2cU) <= ln(10 U). But q >= U/10 - 1 and U > 1000, so q ln 1.23 >= 0.2 (U/10 - 1) = 0.02 U - 0.2, while ln(10U) < 0.02 U - 0.2 for U >= 1000 (19.8 > 9.3, and
 the difference grows). Contradiction.   QED
 As the condition of (i) is implied by A > cO, the game ends after finitely many useful probes, with ALG - c OPT > 0 (before the delta-correction).

## A.5 The delta-correction
At the r-th FINISH step the adversary uses p_j = y + delta_r with 0 < delta_r <= z - y. This equals: first raise the level of j from y to y + delta_r at no cost, then finish at the level.
Raising a level by delta changes Z by at most K delta, K = K(n) (the integrand of -cO + int phi changes only on an interval of length delta and is bounded in terms of n).
Decide FINISH/FAIL with the values for y (delta = 0); FINISH is chosen if Z > 0 results; then choose delta_r so small that Z is still positive. The same
applies to the last step (Lemma A2 with a strict inequality). In case FAIL nothing changes. So the argument goes through with true instances.   QED

## A.6 Remarks
- The best earlier lower bound is 3 (arXiv 2211.02044v3, Thm 3.1; again Thm 1 of arXiv 2612.06462v1 for gamma = 0, k = 1). Upper bound: 1 + 3 sqrt 3 = 6.196.
- Fluid picture: for c = 5 and equal weights the potential is int (2N^2 - NU) du; the lowest job with level y and mean excess R = int_y^inf N/U du over y has
  DeltaZ(FAIL) >= U(y - R) and DeltaZ(FINISH) = U(R - y).

## A.7 Extension: lossy preemption with recall factor gamma in [0, 2/5]
Model (arXiv 2612.06462v1, Section 2): an interrupted job with progress Y keeps gamma Y; a processing interval of length tau brings the progress to max(Y, gamma Y + tau).
So raising a job from level y to z > y costs at least z - gamma y, and finishing a job with level y costs at least (1-gamma) y. Equality holds once a probe has brought the job to its level; at the start the level is 1
(the known lower bound) but the progress is 0, so the first probe costs more (z instead of z - gamma, or 1 instead of 1 - gamma). Larger costs only increase A and Z, so the proof may use the lower values. gamma = 0 is kill-and-restart.

**Theorem A'.** For gamma in [0, 2/5] no deterministic non-clairvoyant algorithm for 1 || sum C_j is c-competitive with c < 3 - gamma + 2 sqrt(1-gamma) = 1 + (1 + sqrt(1-gamma))^2.
(Earlier bound: 3 - gamma, Theorem 1 there for k = 1. For gamma = 1 the formula gives 2, the known exact value, but the proof below does not cover gamma > 2/5.)

Proof. Put e = 1 - gamma in [3/5, 1]. The proof is that of Theorem A with these changes.
 *Parameters.* c = 2 + e - 2 eta + 2 sqrt(e(1-eta)), which tends to the claimed value as eta -> 0 (for e = 1 it is at least 5 - 4 eta for small eta; eta is small, depending on e);
 a_{U_1} = 1 + e/2 - eta/4, a_U - a_{U-1} = eta/U, g_U = (2 a_U - 2 + 2 eta)/e, p = 1/g, theta = c(1-p), n minimal with a_n >= 1 + c/2. Then g_{U_1} = 1 + 3 eta/(2e) > 1 and g_U <= (c + 3 eta)/e < 9.
 *Lemma A1.* The integrand for u < y is now e U + p E_0 (FAIL and FINISH both cost at least e U there, since z - gamma y = (z-y) + e y); the other two ranges are unchanged. E_0, E_1, E_2 are the same expressions.
  u < y: h/p >= e g U - (2a+eta)N + N + U - 6 - theta(U-N) = (2a-1+2 eta-theta)(U-N) + eta N - 6 >= eta U - 6 if theta <= 2a - 1 + eta = e g + 1 - eta, i.e. if
   e g^2 - (c-1+eta) g + c >= 0; this holds for all g if (c-1+eta)^2 <= 4 e c. For eta -> 0 with t = sqrt(e): (1+t)^4 <= 4 t^2 (1 + (1+t)^2); after dividing by t^2 it reads
   (t + 2 + 1/t)^2 <= 4(1 + (1+t)^2); for t in [sqrt(3/5), 1] the left side decreases and the right side increases in t, and at t^2 = 3/5 it is 16.53 < 16.60. So it holds strictly, and
   therefore also for all small eta > 0.
  y <= u < z: the F-bracket is 0 as before; the N-bracket is (g-1)(2a-c)+1-eta with 2a = e g + 2 - 2 eta, i.e. with w = g-1: e w^2 - (c - e - 2 + 2 eta) w + 1 - eta, whose
   discriminant (c-e-2+2 eta)^2 - 4e(1-eta) is 0. So it is >= 0. The bound E_1 >= (2a-c)N + (theta-c)F needs a + 5 - c >= 0, true as c <= 5, a > 0.
 *Lemmas A2, A3.* The remaining jobs need at least (1-gamma) p_j each, so the condition is A - cO + e int G(N) du > 0, and phi(N,F,U_1) - e G(N) <= N[(1-eta/4)N - U_1 + 5] <= 0 for U_1 >= 20/eta.
 *A.4.* (iii): ALG >= U(M - const). (4) holds with factor g/(g-1) >= 9/8. In Lemma A4 a probe that brings a job to level z lasts at least e z, so the levels of the recently probed jobs sum to
  at most (T_k - T_{k-q})/e and the others are at most T_{k-q}/e + C'. With q = floor(eU/(2c)) this gives T_k <= (2cU/e) T_{k-q} + const, hence (9/8) <= (2cU/e)^{1/q}, false for all U >= U_1
  if U_1 is large (q grows linearly in U).
 A.5 is unchanged.   QED
