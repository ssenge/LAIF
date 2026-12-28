# Theorem B: a deterministic 5.31-competitive kill-and-restart algorithm (1 || sum w_j C_j)

Status: proved below; the polynomial conditions (C1)-(C5) are checked in exact rational arithmetic (sim/check_upper.py with sim/upper_cert.json).
Model as in PROOF.md, Section 0, now with weights w_j > 0 and lengths p_j > 0 (a job of length 0 would have no completion time under infinitely many short probes); OPT = sum_j w_j p_j + sum_{j<k} w_j w_k min(p_j/w_j, p_k/w_k). As for the b-scaling algorithm of
arXiv 2211.02044, infinitely many short probes near time 0 are allowed. If p_j > delta w_j is known for some delta > 0, a finite start suffices: leave out the probes that are
certain to fail; the later probes stay the same and every completion time only decreases.

**Theorem B.** Algorithm S_L below with L = 33/20 is 5.31-competitive for every number of jobs and all weights. (Earlier best deterministic bound: 1 + 3 sqrt 3 = 6.196.)

## B.1 The algorithm S_L ("staggered scaling")
Idea: probe the job with the smallest lower bound next; the scale e^s of the probes grows by the factor e^{L w/W} for each failed probe of weight w, where W is the weight still
in the queue. So the lower bounds are always spread evenly on a logarithmic scale, and they are spread again when jobs leave.
 The algorithm keeps a number s and a queue of *blocks*. A block is a stretch of mass with a level (a length per unit weight) for each of its points; levels increase along the queue. Each unfinished job j
 is one block of mass w_j; there may also be *ghost* blocks left by completed jobs. W = total mass in the queue.
 Repeat with the front block:
 - Ghost block: remove it (no machine time).
 - Block of job j with levels y(mu), 0 <= mu < w = w_j: let z(mu) = e^{s + L mu/W}. Probe j for Z = int_0^w z(mu) dmu = (W/L) e^s (e^{Lw/W} - 1).
   * Not completed: move the block to the end with levels z(mu); s := s + L w/W.
   * Completed after p time units: all earlier probes of j had length at most Y = int_0^w y, so Y < p <= Z. Choose mu_0 in (0, w] with int_0^{mu_0} z + int_{mu_0}^w y = p (the left side
     is continuous and increasing in mu_0, because z >= e^s >= y). Put a ghost block of mass mu_0 with levels z(mu), mu < mu_0, at the end; s := s + L mu_0/W; W := W - (w - mu_0).
 Before the first completion the rule is just the cyclic order 1, ..., n with W = sum w_j, continued backwards to s = -infinity (probe lengths form a geometric series, total time finite).
 *S_L is a strategy in the sense of arXiv 2211.02044v3, Section 2* (a function of the time, the set of unfinished jobs and the learned lower bounds, which for a completed job are its exact length): S_L is deterministic, so
 s, the levels and the ghost blocks can be recomputed from this state by repeating the run with the known lengths of the completed jobs, where every probe of an unfinished job fails.
 *Every run ends.* A failed probe of a job of weight w raises s by L w/W >= L min_j w_j / sum_j w_j, and a probe that does not fail completes a job. A probe at scale s has length Z >= w e^s, so no probe fails once
 e^s >= max_j p_j/w_j. So from any scale on there are only finitely many probes, and at most n ghost blocks are removed.

## B.2 The virtual process
Read the run as a process on divisible mass, in virtual time: points of mass at the front either FAIL (cost: the new level e^s per unit mass, point goes to the end, ds = L dm/U) or FINISH (cost: its level
per unit mass, the point leaves), where U = mass in the queue. In a completion step first the points mu < mu_0 fail, then the points mu >= mu_0 finish; ghost points finish when they reach the front.
 Let A_v = int U d(virtual time), P(m) = level at which the point m finishes, OPT_v = (1/2) int int min(P(m), P(m')) dm dm'.
**Lemma B1.** ALG <= A_v + sum_j w_j p_j and OPT_v <= OPT - (1/2) sum_j w_j p_j. Hence A_v <= c OPT_v with c >= 2 implies ALG <= c OPT.
Proof. Each probe has the same length in both processes (int z dmu for a failed one, p for the last one); ghosts use only virtual time. At any real time the weight of the unfinished jobs is at most U,
 except during the last probe of a job j, where part of j may have left the queue already; there it is at most U + w_j. So ALG = int (unfinished weight) dt <= A_v + sum w_j p_j.
 For a job j the points mu < mu_0 finish as ghosts at level z(mu) and the others at y(mu), so int_{mass of j} P = p_j. By concavity of min (Jensen, both arguments averaged over the masses of j and k)
 int int min(P,P') over j x k is <= w_j w_k min(p_j/w_j, p_k/w_k) for j != k, and over j x j it is <= w_j p_j. Summing: OPT_v <= sum_{j<k} w_j w_k min(..) + (1/2) sum w_j p_j = OPT - (1/2) sum w_j p_j.
 Finally ALG <= c OPT_v + sum w_j p_j <= c OPT + (1 - c/2) sum w_j p_j.   QED

## B.3 The fluid inequality
Use s as the clock and let U(t) be the mass in the queue when the scale is e^t (U is non-increasing; at a fixed s it may drop, then U runs through all values in between). Mass U(t) dt/L failed while the scale was in
 [t, t+dt] and got level e^t. The queue is first-in first-out, so at any moment it consists of the mass that failed at scales t in (l, s], where l is given by int_l^s U(t) dt = L U (U = current mass). Put D = s - l. As U(t) >= U,
 0 < D <= L. Levels of finishing points are e^l and never decrease. So
   A_v = (1/L) int U^2 e^s ds + int U e^l (-dU),   OPT_v = int U e^l (-dU),
 and with C = L(c-1)/2:  L (A_v - c OPT_v) = int U^2 e^s ds - 2C int U e^l (-dU).                                                                    (5)
**Potential.** For functions k, pi on [0, L] let  Pi = e^s [ U^2 (pi(D) - 1) - U int_0^D k(r) U(s-r) dr ].
 With k, pi bounded, Pi -> 0 for s -> -infinity (U is constant there) and Pi -> 0 for U -> 0 at the end (|Pi| <= const e^s U^2). So the right side of (5) is <= 0 if Pi compensates every step:
 (T) while s grows at constant U: d Pi/ds + U^2 e^s <= 0;   (F) while U falls at constant s: d Pi/d(-U) - 2C U e^l <= 0.
Write h(r) = U(s-r)/U >= 1 for 0 < r < D (non-decreasing, int_0^D h = L) and nu = U/U(l) in (0, 1]. U(.) is a step function with finitely many jumps in the past of any moment, so the following derivatives exist except at isolated moments,
 and Pi is continuous.
 (T): dl/ds = U/U(l) = nu, so dD/ds = 1 - nu, and d/ds int_l^s k(s-t)U(t)dt = (k(0) - k(D))U + int_0^D k'(r)U(s-r)dr. Dividing by e^s U^2, (T) reads
    pi(D) + (1-nu) pi'(D) <= k(0) - k(D) + int_0^D (k+k')(r) h(r) dr.                                                                                 (T')
 (F): L dU = U(l) dD, so dD/d(-U) = -L nu/U. Dividing by e^s U, (F) reads
    2 - 2C e^{-D} - 2 pi(D) - L nu pi'(D) + int_0^D k h dr + L k(D) <= 0.                                                                               (F')
**Lemma B2.** Let k, pi be continuously differentiable on [0,L] (k twice) and suppose
 (C1) k' <= 0,  (C2) (k+k')' <= 0,  (C3) pi' <= 0,
 (C4) 2 pi(D) + D pi'(D) >= 2 - 2C e^{-D} + (L/D) int_0^D k + L k(D)  for 0 < D <= L,
 (C5) with W(r) = int_0^r (k+k'):  (L-x)[ k(0) - k(D) + W(x) + (L-x)(W(D)-W(x))/(D-x) - pi(D) ] - (L-D) pi'(D) >= 0  for 0 <= x < D <= L.
 Then (T') and (F') hold for all admissible (D, h, nu), so A_v <= c OPT_v.
Proof. (F'): h is non-decreasing with values <= 1/nu on (0,D), so L <= D/nu, nu <= D/L, and -L nu pi' <= -D pi' by (C3). k is non-increasing and h non-decreasing, so int_0^D k h <= (1/D) int_0^D k int_0^D h = (L/D) int_0^D k
 (Chebyshev). With (C4) this is (F').
 (T'): let H = 1/nu. If D = L then h = 1 and nu = 1 (int_0^D h = L, h >= 1; U(l) = U outside isolated moments), and (T') is pi(L) <= k(0) - k(L) + W(L), which is (C5) for D = L divided by L - x > 0. If D < L, then H > 1; let x = (HD - L)/(H - 1), which lies in [0, D) since HD >= L > D, and let
 h_x = 1 on (0,x), = H on (x,D). Then int h_x = L = int h, h >= h_x on (0,x), h <= h_x on (x,D). As k+k' is non-increasing, int (k+k')(h - h_x) >= (k+k')(x) int (h - h_x) = 0. So the right side of (T') is at least
 k(0) - k(D) + W(x) + H (W(D) - W(x)). Here H = (L-x)/(D-x) and 1 - nu = (L-D)/(L-x), and (T') follows from (C5) after division by L - x > 0.   QED

## B.4 The certificate
L = 33/20, c = 531/100, C = L(c-1)/2 = 3.55575, and
   k(r)  = 1.5 - 1.2162 r + 0.3954 r^2 - 0.0047 r^3 - 0.039 r^4,
   pi(D) = 5.3074 - 12.0359 D + 14.2728 D^2 - 8.6187 D^3 + 2.6624 D^4 - 0.3378 D^5.
All coefficients are exact decimals. In (C4) replace e^{-D} by its Taylor polynomial of degree 11, which is a lower bound for D >= 0 (alternating remainder); its factor 2C is positive.
In (C5) put x = tD, 0 <= t <= 1; (W(D)-W(x))/(D-x) is a polynomial. Then (C1)-(C5) say that five polynomials with rational coefficients are >= 0 on [0,L] or [0,L] x [0,1].
sim/check_upper.py proves this with exact fractions: on every box of a finite subdivision all Bernstein coefficients are >= 0. So Lemma B2 applies, A_v <= 5.31 OPT_v, and Lemma B1
gives ALG <= 5.31 OPT.   QED (Theorem B)

## B.5 Remarks
- Together with Theorem A (PROOF5.md) the best deterministic ratio lies in [5, 5.31]; before it was [3, 6.196]. Theorem A holds for unit weights, Theorem B for all weights. CLOSE.md improves both sides: larger than 5 (Theorem C) and at most 5.239 (Theorem D, S_L with L = 17/10).
- Why S_L beats b-scaling: b-scaling has a fixed set of probe lengths b^i, so the levels of the remaining jobs may all be equal; S_L uses the current mass W to spread them again.
- The proof loses little for this algorithm (computed, not proved): a linear program over all pairs (k, pi) on a grid stops near c = 5.27 to 5.28, and in the fluid limit an adversary that
  finishes the lower part of the queue in periodic bursts gives 5.17 (5.1715 in a second, separate computation).
  In actual runs the largest ratio found is 5.08 at L = 1.7 (5.0816 with n = 20000 jobs, 5.0429 with n = 4000; both replayed as fixed instances by a second program, floating point). So S_L with L = 1.7 is not 5-competitive (computed); for L = 33/20 the fluid value 5.17 suggests the same.
