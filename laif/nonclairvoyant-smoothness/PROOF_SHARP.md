# The smoothness constant of MRC_R is exactly K* = (R - c(R))/(R - 2)

Theorem 3. Let R > 2, c = c(R) = R(1-(1-(R+2)/R^2)^{R/(R+2)}), K* = (R-c)/(R-2).
(A) For every n, all sizes p in (0,inf)^n and every predicted order (the index order),
      cost(MRC_R) <= c OPT + K* eta,   eta = sum_{i<k} (p_i-p_k)^+.
(B) For every K < K* there are instances with cost(MRC_R) > c OPT + K eta (this is Theorem 1 of README.md; a short proof is given in Section 7).
So the best multiple is exactly K*, and (A) improves Theorem 2 (multiple 2K*). No limit n -> infinity and no lower-order term is used in (A).
With eta = 0, (A) is the c(R)-consistency theorem of [1], by a different proof.

Used from [1], all valid for an arbitrary predicted order: Lemma A.1 (layers of Phi), Lemmas B.1 to B.3 (structure of the run), Theorem C.1 (D <= 0).
The proof is on paper; the checks in `sim/` (exact rational runs) agree with every step.

## 1. Notation
theta := K*-1 = (2-c)/(R-2), xf := 1/(1+R), beta(x) := (R(1+x)-2(1-x))/2 = ((R-2)+(R+2)x)/2.
  V(x) := (1+theta)(1+(R+2)x/(R-2))^{-2/(R+2)} - 1  for 0 <= x <= xf,    V(x) := 1/R for x >= xf.
**Facts.** (V1) V(0) = theta. (V2) V' = -(1+V)/beta on [0,xf]. (V3) The two formulas agree at xf: V(xf) = 1/R.
(V4) V is nonincreasing and convex on [0,xf], and 1/R <= V <= theta everywhere.
Proof. (V2): beta = (R-2)s/2 with s = 1+(R+2)x/(R-2), and V' = -(2/(R-2))(1+theta)s^{-2/(R+2)-1} = -(1+V)·2/((R-2)s).
(V3): s_f := s(xf) = R^2/((R+1)(R-2)), and 1-(R+2)/R^2 = (R-2)(R+1)/R^2 = 1/s_f. So R-c = R s_f^{-R/(R+2)}, and
1+theta = (R-c)/(R-2) = R s_f^{-1+2/(R+2)}/(R-2). Hence (1+theta)s_f^{-2/(R+2)} = R/((R-2)s_f) = (R+1)/R. (V4) is clear from the formula. QED

n_s = #{i: p_i > s}; N = number of unfinished jobs; j = committed job; l = level (common elapsed time of the waiting jobs; l := 0 if n = 1), frozen at its last value once N = 1;
D = F - R Phi(e) <= 0. MRC_R raises l only in the mixing branch, where D = 0 and D' = 0.
State variable: x(t) := 1 - N(t)/(n_{l(t)}+1).

## 2. The multiplier v(t)
Let T0 be the last time in [0, C_max] with D = 0 (D(0) = 0, D continuous; C_max is the last completion time). Put v(t) := V(x(t)) for t < T0 and v(t) := 0 for t > T0.
**Lemma 1.** (i) If x(t) <= xf then D(t) = 0. In particular x(t) > xf for t > T0. (ii) int v dD = 0.
Proof. (i) The jobs counted in gamma_c besides the 1 are completed jobs with p_i > e_j >= l, so gamma_c <= 1+(n_l-N).
x <= xf means N >= (R/(R+1))(n_l+1), i.e. N >= R(n_l+1-N) >= R gamma_c. This excludes N = 1: then n_l >= 1 because p_j > l, and 1 >= R n_l fails.
So as long as x <= xf: if D = 0, either MRC_R commits with D' = N-R gamma_c >= 0, hence D stays 0 (D <= 0), or it mixes and D stays 0.
x is piecewise constant. N and n_l change only by: completion of j (N drops, n_l does not: x increases); waiting jobs completing at level l (N and n_l drop by the
same number, N <= n_l+1: x does not decrease); l passing sizes of completed jobs (n_l drops: x decreases). The last one happens only while l increases, i.e. at D = 0.
If several events happen at the same time they are applied one after the other in the order of the run; the argument below is unchanged. So whenever a period with x <= xf starts (at t = 0 or by a decrease of x), D = 0 at its start, and D = 0 persists during it.
(ii) v is piecewise constant with finitely many jumps, and D is continuous. A jump at t < T0 is a jump of V(x), so x <= xf just before or just after it (V is constant
on [xf,1]). By (i) and continuity D = 0 at the jump. At T0, D = 0. At the start D = 0, and at the end either D = 0 or v = 0. So on every
interval where v is constant and non-zero, D is 0 at both ends, and int v dD = 0. QED

## 3. Layer decomposition
Fix s that is not a job size and not one of the finitely many values of l or e_j at events or at T0, nor a value of l on a constancy interval (call s regular). a := n_s >= 1, A := a+1,
eta_s := #{(i,k): i<k, p_k <= s < p_i}. Then int eta_s ds = eta and OPT = int a(a+1)/2 ds. Exchanging the order of integration, int v dD = int (int v dD_s) ds, where D_s is the part of D coming from layer s.
Processing ds of a job through layer s while N jobs are unfinished costs N ds.
*Commit crossings.* A committed job crosses s when l < s. All other unfinished jobs are then below s, so the earlier crossers are completed. Let this be the r-th
crossing, let n = n_l at this time, and let gamma = number of completed jobs with p in (l,s]. The unfinished jobs are a-r+1 jobs of size > s and
  w := (n-a)-gamma >= 0 jobs of size in (l,s].                                       (1)
So N = a-r+1+w, Phi_s grows by r, and with Nn := n+1 the state is
  x = 1-N/(n+1) = (r+gamma)/Nn,   0 <= gamma <= Nn-A,   r <= a.                        (2)
The w unfinished jobs come later in the predicted order and are of size <= s, so summed over the commit crossings of s, sum w <= eta_s.
*Passing.* If l reaches s, then at that moment the N-1 =: u >= 1 waiting jobs cross together. The committed job has already crossed, because e_j-l is strictly increasing.
All N unfinished jobs have size > s. So e := a-u jobs crossed by commitment (e >= 1), the cost is u(u+1), Phi_s grows by (a(a+1)-e(e+1))/2, and the state is
  x = 1-N/(a+1) = e/A.                                                                 (3)
No job crosses s later. If l never reaches s, all a jobs cross by commitment (e = a, u = 0).

With v_r the value of v at the r-th commit crossing and v_* its value at the passing, define
  J_s := cost_s - c a(a+1)/2 - K* eta_s + int v dD_s.
By Lemma 1(ii), int_0^inf J_s ds = cost - c OPT - K* eta. **So it suffices to show J_s <= 0 for every regular s.**
The identity sum_{r<=e}(a-r+1) + u(u+1)/2 = a(a+1)/2 and K* = 1+theta give
  J_s <= sum_{r=1}^{e} E_r + Q,   E_r := v_r(A-(1+R)r+w_r) - theta w_r,                 (4)
  Q := u(u+1)/2 - (c-1)a(a+1)/2 + v_*[u(u+1) - R(a(a+1)-e(e+1))/2]                      (5)
(N(1+v)-Rvr = (a-r+1)+w+v(A-r+w-Rr)). In the unpassed case u = 0, e = a and Q = -(c-1)a(a+1)/2.

## 4. Lemma 2 (one crossing)
Let phi(x) := V(x)(1-(1+R)x) on [0,xf] and phi := 0 on [xf,1]. **Then E_r <= A phi(r/A).**
Proof. Let delta := theta-V on [0,xf]. By (V4) and (V1) it is nondecreasing and concave, with delta(0) = 0. Write v = v_r, x = (r+gamma)/Nn, and w = Nn-A-gamma >= 0 from (1).
*Case r/A >= xf.* Then A-(1+R)r <= 0, so E_r <= (v-theta)w <= 0 because 0 <= v <= theta.
*Case r/A < xf.* E_r = theta(A-(1+R)r) - (theta-v)(Nn-gamma-(1+R)r), so the claim is
  (theta-v)(Nn-gamma-(1+R)r) >= delta(r/A)(A-(1+R)r).                                  (6)
Here Nn-gamma >= A, so Nn-gamma-(1+R)r >= A-(1+R)r > 0.
 - If theta-v >= delta(r/A), (6) holds. This covers v = 0, x >= xf (then v <= 1/R <= V(r/A)), and r/A <= x < xf (V nonincreasing).
 - Otherwise v = V(x) with x < r/A < xf, i.e. 0 <= gamma < gamma_1 := r(Nn-A)/A. By concavity and delta(0) = 0, delta(x) >= (xA/r)delta(r/A). So (6) follows from
     q(gamma) := A(r+gamma)(Nn-gamma-(1+R)r) - rNn(A-(1+R)r) >= 0.
   q is concave in gamma, so it is enough to check the ends of [0,gamma_1]: q(0) = (1+R)r^2(Nn-A) >= 0. At gamma_1, A(r+gamma_1) = rNn, so
   q(gamma_1) = rNn(Nn-gamma_1-A) = rNn(Nn-A)(1-r/A) >= 0. QED

## 5. Lemma 3 (sum over one layer)
For integers 0 <= e <= A xf and x = e/A let S(e) := sum_{r=1}^e A phi(r/A), let Q(e) be (5) with u = a-e and v_* = V(e/A), and P(e) := S(e)+Q(e). Let e* := floor(A xf).
**(a) P(0) = 0 and P(e) <= P(e-1) for 1 <= e <= e*. (b) S(e*) <= (c-1)a(a+1)/2.**
Proof. Put h = 1/A. Inserting u+1 = (1-x)A, a = A-1, e = xA in (5):
  Q = A^2[(1-x)^2/2-(c-1)/2-V(1-x)beta] + A[V beta+(c-1)/2-(1-x)/2] =: A^2 G(x)+A H(x).
On [0,xf], by (V2) and ((1-x)beta)' = 2-(R+2)x:  G' = -(1-x)+(1+V)(1-x)-V(2-(R+2)x) = -V(1-(1+R)x) = -phi;
  H' = -(1+V)+V(R+2)/2+1/2 = (RV-1)/2.
At 0: beta(0) = (R-2)/2 and theta(R-2) = 2-c, so G(0) = (1-(c-1)-(2-c))/2 = 0 and H(0) = ((2-c)+(c-1)-1)/2 = 0. Hence P(0) = 0.
(a) For y = x-h+tau, 0 <= tau <= h, integrate by parts: phi(x)-(1/h)int_{x-h}^x phi = int_0^h (tau/h)phi'(y)dtau. So
  (P(e)-P(e-1))/A = int_0^h [ (tau/h)phi'(y) + (RV(y)-1)/2 ] dtau,   phi' = -((1+V)/beta)L-(1+R)V,   L(y) := 1-(1+R)y.
Another integration by parts gives int_0^h (1/2-tau/h)V dtau = int_0^h (tau(1-tau/h)/2)(-V') dtau = int_0^h (tau(1-tau/h)/2)((1+V)/beta) dtau. Therefore
  (P(e)-P(e-1))/A = int_0^h { ((1+V)/beta)[ (R/2)tau(1-tau/h) - (tau/h)L ] - (tau/h)V - 1/2 } dtau.
Since x <= xf, L(y) = (1+R)(xf-y) >= (1+R)(x-y) = (1+R)(h-tau), so (tau/h)L >= (1+R)tau(1-tau/h) >= (R/2)tau(1-tau/h). The integrand is negative.
(b) If e* = 0 then S = 0 and c > 1 (G(xf)-G(0) = -int phi < 0, and G(xf) = -(c-1)/2, see below). Let e* >= 1, x* = e*/A >= h. At xf: (1-xf) = R/(1+R) and
beta(xf) = R^2/(2(1+R)), so (1-xf)/2 = beta(xf)/R = V(xf)beta(xf). Hence G(xf) = -(c-1)/2, H(xf) = (c-1)/2, and A^2G(xf)+AH(xf) = -(c-1)a(a+1)/2.
By (a), S(e*) <= -A^2G(x*)-AH(x*), so (b) follows from
  A^2G(xf)+AH(xf) <= A^2G(x*)+AH(x*),  i.e.  int_{x*}^{xf} [ (RV-1)/2 - A phi ] dy <= 0.
Pointwise: V convex and V(xf) = 1/R give V(y)-1/R <= -V'(y)(xf-y) = ((1+V)/beta)(xf-y). Also phi = (1+R)V(xf-y). So it suffices that A(1+R)V >= (R/2)(1+V)/beta(y).
As y >= x* >= h = 1/A, beta(y) >= (R+2)/(2A), and it suffices that (1+R)(R+2)V >= R(1+V). Since V >= 1/R:
((1+R)(R+2)-R)V >= (R^2+2R+2)/R > R. QED

## 6. Proof of (A)
Let s be regular. By (4) and Lemma 2, J_s <= S(min(e,e*))+Q, because phi = 0 beyond xf.
 * l never reaches s: J_s <= S(e*)-(c-1)a(a+1)/2 <= 0 if a >= e*, which holds since A xf < A. (Lemma 3(b))
 * l reaches s with e <= A xf: a passing happens at D = 0, before or at T0, and the state is x = e/A by (3), so v_* = V(e/A) and J_s <= P(e) <= P(0) = 0. (Lemma 3(a))
 * l reaches s with e > A xf: v_* = 1/R. Then u(u+1)(1/2+1/R) <= (a(a+1)-e(e+1))/2, because the right side is u(a+e+1)/2 and
   (R+2)(u+1) <= R(a+e+1) is, with u+1 = A-e and a+e+1 = A+e, the inequality A <= (R+1)e. So Q <= -(c-1)a(a+1)/2, and Lemma 3(b) applies again.
So J_s <= 0 for all regular s, and cost - c OPT - K* eta = int J_s ds <= 0. QED

## 7. Proof of (B)
Let n > R be large and p = (L,1,...,1) with n-1 ones. While no job completes, N = n, gamma_c = 1 < n/R and gamma_r = n/2+1, so MRC_R mixes with
1-a = (n/R-1)/(n/2) = 2(n-R)/(Rn). The units complete together at T = (n-1)/(1-a) = Rn(n-1)/(2(n-R)). Choose L := aT = T-(n-1) (> 1 for large n): all jobs complete at T.
cost = nT = Rn^2/2+O(n), OPT = n(n-1)/2+(n-1)+L = n^2/2+O(n), eta = (n-1)(L-1) = (R-2)n^2/2+O(n). So (cost-c OPT)/eta -> (R-c)/(R-2) = K*. QED

## 8. Checks (not steps of the proof)
`sim/cert_layers.py` simulates Algorithm 1 in exact rational arithmetic and checks on each run Lemma 1, the identity int J_s ds = cost - c OPT - K* eta, J_s <= 0 for every layer, Lemma 2 for every crossing, and the cost against the float port `sim/mrcf.py`; about 18,000 random and structured instances (R from 2.01 to 15) show no violation (`python cert_layers.py 1 20`, 20 s). `sim/layer_sum_check.py` checks Lemma 3 for A up to 30000 and R in [2.0001, 1000].
