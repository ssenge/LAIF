# Evacuation of the line with faulty robots

Marks: PROVED (complete proof here), NUMERICAL (computed, not proved). n robots, at most f faulty, f+1 <= n <= 2f+1. lambda = competitive ratio, mu = (lambda-1)/2, a = 1/mu,
m = 2f+2-n >= 1, nu = n/m. For n = 2f+1: nu = n.
"The source" is arXiv 2605.08355 ([1] in README.md).

**Theorem A [PROVED].** Every deterministic strategy of n unit-speed robots on the line with wireless communication and at most f crash faults has
competitive ratio lambda for evacuation with
 (i)   lambda > 6.4128 if nu <= 3 (for instance n = 3, f = 1; also (4,2), (6,3), (7,4), ...);
 (ii)  lambda > 1+2mu if nu >= 4 and mu < 1+sqrt 2 satisfies F_nu(mu) < 1, where F_nu is the explicit function (8) of Section 6. This gives
       3+2 sqrt 2 = 5.8284 for (n,f) = (8,4) and the values in the table;
 (iii) lambda > 1+2 phi = 2+sqrt 5 = 4.2360... in all cases, phi = (1+sqrt 5)/2.
For n = 2f+1 the same bounds hold for search with at most f Byzantine faults.

| n, f | 3, 1 | 5, 2 | 7, 3 | 9, 4 | f -> infinity, n = 2f+1 |
|---|---|---|---|---|---|
| Theorem A | 6.4128 | 5.6232 | 5.3034 | 5.1148 | > 4.2360 |
| lower bound before (crash search) | 5.2331 | 4.4343 | 4.0763 | 3.8701 | -> 3 |
| best upper bound for evacuation (source) | 7.4370 | 7.2538 | 7.2538 | 7.1470 | -> 4+2 sqrt 2 = 6.8284 |

So crash search and evacuation are separated by a constant for every f (the search ratio for n = 2f+1 tends to 3).
All numbers are obtained by hand from concave functions of one variable (Sections 6 and 7).

## 0. Model and reduction
Strategy: default paths X_A, 1-Lipschitz, defined for all t >= 0, X_A(0)=0, followed as long as nothing is announced; after an announcement the robots
may react in any way. Targets have |x| >= 1. (The source allows schedules with infinitely many turns near 0 and takes the supremum over all x. Restricting the targets to
|x| >= 1 can only lower the ratio, so a lower bound proved here holds in that model too.) For a target y let T_{f+1}(y) be the time of the (f+1)-st first visit of y by default paths.
**Claim.** If A is not among the first f+1 visitors of y, the worst case time for y is at least T_{f+1}(y) + |X_A(T_{f+1}(y)) - y|.
*Crash faults.* The first f visitors are faulty and silent. Nothing is announced before T_{f+1}(y); A is reliable and must still reach y. (Equation (1.1)
of the source takes the most distant robot; it can be a faulty one, which need not come. Here only robots are used that have not been at y.)
*Byzantine faults, n = 2f+1.* World 1: target y, the first f visitors are faulty and behave like honest robots that see nothing at y. World 2: the target is at a
place no robot reaches in the time considered, the robots that report a target at y are faulty and behave as in World 1. As long as at most f robots have
reported y, both worlds are admissible and give the same observations. In World 1 exactly the visitors after the first f report y. As long as A has not been at y
at most n-f-1 = f robots have reported it, so the target is not certain before A has been at y.  End of claim.

From now on assume that the worst case time for y is at most lambda|y| for all |y| >= 1. If this holds for lambda it holds for every larger number;
so if it is refuted for one value lambda_0 = 1+2mu, every strategy has a ratio larger than lambda_0.

## 1. Clocks
Fix a robot. For a side s in {+,-} put R_s(t) = (t - sX(t))/2. Both clocks are continuous and nondecreasing, R_+ + R_- = t, and sX = R_{-s} - R_s.
Let tau_s(x) be the time of the first visit of sx (x > 0; infinity if there is none) and r_s(x) = R_s(tau_s(x)) = (tau_s(x)-x)/2, which is nondecreasing in x.
At time tau_s(x) the clocks are R_s = r_s(x), R_{-s} = r_s(x)+x. The robot is *in time* at sx if tau_s(x) <= lambda x, that is r_s(x) <= mu x; else *late*.
If it is late at sy let T_s(y) = sup{t : R_s(t) <= mu y}. (If T_s(y) is finite then R_s = mu y and R_{-s} = T_s(y) - mu y at that time.)

## 2. From n robots to one robot
**Definition.** N_A is the set of levels x >= 1 such that A is in time at +x and at -x, and for each side s and each level y >= x at which A is late on side s:
T_s^A(y) >= y + 2 mu x.
N_A is measurable: "in time" compares the monotone function tau_s with lambda x, and the second condition reads x <= inf{(T_s^A(y)-y)/(2 mu) : y >= x, A late at sy}, where
the right side is nondecreasing in x.
**Lemma 1 [PROVED].** Every x >= 1 lies in N_A for at least m = 2f+2-n robots A.
Proof. Let y >= 1, let A be late at sy and put T = T_{f+1}(sy). The worst case time for sy is at least T, so T <= lambda y < tau_s^A(y); hence A is not
among the first f+1 visitors, sX_A(T) < y, and the claim gives T + y - sX_A(T) <= lambda y, that is R_s^A(T) <= mu y. So T_{f+1}(sy) <= T_s^A(y). (*)
Call A excluded on side s at x if there is y >= x with A late at sy and T_s^A(y) < y+2 mu x. If A is late at sx itself it is excluded with y = x: at time lambda x
we have sX < x, so R_s > mu x and T_s(x) < lambda x = x+2 mu x. So A is in N_A at x unless it is excluded at x on one of the sides.
Suppose n-f robots are excluded on side s at x, with levels y_A. Let B be one with the largest level y = y_B. By (*) T_{f+1}(sy) < y+2 mu x, so f+1 robots
visit sy with clock r_s(y) < mu x. As (n-f)+(f+1) > n, one of these is an excluded robot A. It is in time at sy, so A is not B, and
r_s^A(y_A) <= r_s^A(y) < mu x <= mu y_A: A is in time at s y_A, a contradiction. So at most n-f-1 robots are excluded on each side, and at least
n-2(n-f-1) = m are excluded on no side. []

It remains to show that for ONE path the set N = N_A cannot have logarithmic density 1/nu. For a set N of levels write |N| for the integral of dx/x over N.

**Proposition 2 [PROVED, Sections 3 to 7].** Let nu = 3 and mu = 2.7064, or nu >= 4, phi < mu < 1+sqrt 2 and F_nu(mu) < 1. There are constants c, d > 0 (depending on
mu, nu) such that for every path and every Z >= 1:  |N ∩ [1,Z]| <= (1/nu - d) log Z + c.
Theorem A follows: sum over the robots; by Lemma 1 the sum is at least m log Z, and by the proposition at most n(1/nu - d) log Z + nc = m log Z - nd log Z + nc,
which is false for large Z. If the true nu is smaller than the one in the proposition the contradiction is only stronger; so nu < 3 is covered by 3, and
3 < nu < 4 by 4. For (iii) with nu >= 4 see the end of Section 6. []

## 3. Groups of levels of one path
Let x be in N. Exactly one side is visited first; let s = s(x) be this side, so tau_s(x) < tau_{-s}(x) =: t(x). Put
C(x) = r_{-s}(x) = max(r_+(x), r_-(x)) <= mu x  and  Y(x) = max{sX(t) : t <= t(x)} >= x.
At time t(x): R_{-s} = C(x), R_s = C(x)+x. At time tau_s(Y(x)) <= t(x): R_{-s} = r_s(Y(x)) + Y(x). Hence C(x) >= r_s(Y(x)) + Y(x) >= Y(x) >= x.  (1)
**Lemma 3 [PROVED].** For x in N: C(x) + x <= mu Y(x).
Proof. Write C, Y. For y > Y the place sy is not visited before t(x), so r_s(y) >= C+x. Suppose C+x > mu Y. For y > Y close to Y the robot is late at sy and
R_s(t(x)) = C+x > mu y, so T_s(y) < t(x) and R_{-s}(T_s(y)) <= C, T_s(y) <= mu y + C. As y >= x and x is in N, y+2 mu x <= mu y + C. Let y -> Y:
2 mu x <= (mu-1)Y + C <= (mu-1)Y + mu x, so mu x <= (mu-1)Y. But mu Y < C+x <= (mu+1)x, so mu^2 Y < (mu+1) mu x <= (mu^2-1) Y, a contradiction. []

Put two levels of N in the same *group* if they have the same s(x) and Y(x). If x < x'' < x' are in N and x, x' are in one group, so is x'': t(x) < t(x'') < t(x'),
the extent on side s is Y during this time, and s x'' was visited by time t(x) because x'' < Y. So the groups are ordered by their levels.
For a group i let s_i, Y_i be its data, x_i^- and x_i the infimum and supremum of its levels, C_i the infimum of C(x), rho_i = r_{s_i}(Y_i).
C(x) is nondecreasing in x, so C_i <= mu x_i^-. By (1) and Lemma 3
  C_i >= rho_i + Y_i,   x_i <= Y_i,   x_i <= mu Y_i - C_i.   (2)
**Lemma 4 [PROVED].** Let group j lie above group i (not necessarily next to it). Then rho_j >= C(x) for each x in group i; so rho_j >= C_i and C_j >= C_i + 1.
In particular [1,Z] meets finitely many groups.
Proof. If s_j = s_i = s then Y_j > Y_i, and s Y_j is visited after t(x), so rho_j >= R_s(t(x)) = C(x)+x. If s_j = -s then
Y_j >= x' > x for the levels x' of group j, and rho_j = r_{-s}(Y_j) >= r_{-s}(x) = C(x). By (2) and Y_j >= 1, C_j >= rho_j+Y_j >= C_i+1. For a group that meets [1,Z]
we have C_i <= mu Z, so there are finitely many. []
Hence the groups can be numbered i = 1, 2, ... by increasing levels, and group i+1 is the next one after group i.

## 4. Transitions between groups
Fix consecutive groups i, i+1 and write s = s_i, Y = Y_i, C = C_i, x for any level of group i, s' = s_{i+1}, Y' = Y_{i+1}, rho' = rho_{i+1},
X^ = mu Y - C (so x <= X^ by (2)). Let theta = inf{t : sX(t) > Y} (maybe infinity) and r^+ = R_s(theta) (infinity if theta is). Then t(x) <= theta,
r_s(y) >= r^+ for y > Y, r_s(y) -> r^+ for y -> Y, and at time theta: R_{-s} = r^+ + Y. For the clocks at -s: r_{-s}(y) >= C(x) >= C for y >= x.

**Lemma 5 [PROVED].** (i) Suppose r^+ > mu Y. Then T = sup{t : R_s(t) <= mu Y} is finite, t(x) <= T <= theta, and for P = R_{-s}(T):
  P >= 2 mu x - (mu-1)Y   and   2 mu x <= max(C, (mu-1)Y) + mu X^.
(ii) Suppose r^+ <= mu Y and (mu^2-mu-1)Y < mu C. Then 2 mu x <= C + mu X^.
Proof. (i) If theta is infinite then sX <= Y always and R_s >= (t-Y)/2 is unbounded; so T is finite, and T <= theta. t(x) <= T by Lemma 3. For y > Y close to Y the
robot is late at sy; as y >= x and x is in N, R_{-s}(T_s(y)) = T_s(y) - mu y >= 2 mu x - (mu-1)y. For y -> Y, T_s(y) -> T. This is the first inequality.
Let v >= x be the extent on side -s up to time T. At time tau_{-s}(v) <= T: C + v <= R_s <= mu Y, so v <= X^.
If P <= mu v: 2 mu x <= (mu-1)Y + mu v <= (mu-1)Y + mu X^. If P > mu v: levels y > v on side -s are visited after T, with clock >= P, so the robot is late at
-sy for y > v close to v, and T_{-s}(y) <= T. As y >= x and x is in N, mu Y >= R_s(T_{-s}(y)) >= 2 mu x - (mu-1)y; for y -> v:
2 mu x <= mu Y + (mu-1)v <= mu Y + (mu-1)X^ = C + mu X^.
(ii) theta is finite. Let w >= x be the extent on side -s up to theta. At time tau_{-s}(w) <= theta: C+w <= R_s <= r^+ <= mu Y, so w <= X^. Levels y > w on side -s
are visited after theta, with clock >= r^+ + Y >= C+w+Y. This is > mu w, because (mu-1)w <= (mu-1)(mu Y - C) < C+Y by assumption. So the robot is late at -sy
for y > w close to w, and T_{-s}(y) <= theta. As before mu Y >= r^+ >= R_s(T_{-s}(y)) >= 2 mu x - (mu-1)y, and y -> w gives 2 mu x <= mu Y + (mu-1)X^. []

**Lemma 6 [PROVED].** At least one of the following holds, the same one for all levels x of group i.
 (a0) mu > 2 and rho' >= C (mu-1)/(mu-2).
 (a1) rho' >= (1-a)C + 2x.
 (b1) rho' >= C + 2x.
 (b2) r^+ > mu Y and rho' >= 2 mu x - (mu-1)Y.
 (A)  Y < Y' <= mu Y - rho', and all levels of group i+1 are > Y.
Proof. *Case s' = s.* Then Y' > Y. Let tau = tau_s(Y') > t(x), and let w >= x be the extent on side -s up to time tau. Then
rho' >= R_s(tau_{-s}(w)) = r_{-s}(w) + w >= C+w. A level x' of group i+1 is first visited on side -s at time t(x') >= tau (the extent on s is then Y'), so
w <= x' <= Y'. Levels y > w on side -s have clock >= R_{-s}(tau) = rho'+Y'.
If rho'+Y' <= mu w, then C+2w <= mu w, so mu > 2, w >= C/(mu-2) and rho' >= C+w: (a0).
If rho'+Y' > mu w, the robot is late at -sy for y > w close to w, and T_{-s}(y) <= tau. As y >= x and x is in N, rho' = R_s(tau) >= R_s(T_{-s}(y)) >=
2 mu x - (mu-1)y; for y -> w: rho' >= 2 mu x - (mu-1)w. Take (1-a) times rho' >= C+w plus a times this: rho' >= (1-a)C + 2x: (a1).
*Case s' = -s.* For x' in group i+1, t(x') = tau_s(x') > t(x). By time t(x) all levels <= Y on side s are visited, so x' > Y, Y' >= x' > Y, and theta is finite.
Let sigma = tau_{-s}(Y'); then R_{-s}(sigma) = rho', R_s(sigma) = rho'+Y'. If sigma >= theta: rho' >= r^+ + Y >= C(x)+x+Y >= C+2x: (b1). If sigma < theta:
rho'+Y' <= r^+. Either rho'+Y' <= mu Y: (A). Or rho'+Y' > mu Y: then r^+ > mu Y and sigma > T, so rho' >= P, and Lemma 5 gives (b2). []

## 5. Weights
Put u_i = Y_i/C_i, zeta_i = rho_i/C_i, G_i = mu x_i/C_i, pi_i = rho_{i+1}/C_i, and for a number u: H(u) = mu(mu u - 1), A(u) = (mu-1)u. By (2) and Lemma 4
  u_i <= 1-zeta_i,   1 <= G_i <= min(mu u_i, H(u_i)),   pi_i >= 1,   x_i/x_i^- <= G_i.   (3)
Lemma 5 (at the supremum x_i) says for every transition i -> i+1, with u, G, H, A for group i:
  2G <= max(1,A) + H.   (4)
(If (mu^2-mu-1)u < mu this is Lemma 5. Otherwise use G <= mu u and A+H-2mu u = (mu^2-mu-1)u - mu >= 0.)
Lemma 6 says for a transition that is not of type (A):
  (a0) mu > 2, pi >= (mu-1)/(mu-2);  (a1) pi >= 1-a+2aG;  (b1) pi >= 1+2aG;  (b2) pi >= max(1, 2G-A).   (5)
**The function Psi.** Let Gamma(u) = (max(1,A)+H)/2 and G_m(u) = min(Gamma, mu u); so G_i <= G_m(u_i). (Gamma <= mu u holds if A <= 1, because then H <= mu u and
mu u > 1, and for A >= 1 exactly if (mu^2-mu-1)u <= mu.) Put
  Psi(u) = G_m^nu * max( 1/(1-a+2a G_m), 1/max(1, 2G_m-A), and for mu > 2 also (mu-2)/(mu-1) ).
For nu >= 3 and mu < 3, G^nu/(1-a+2aG) and G^nu/max(1,2G-A) increase with G (the second because where 2G-A >= 1 the derivative has the sign of
2(nu-1)G - nu A >= nu-1-A > 0). G_m(u) increases with u, and for fixed G the bound 2G-A in (5) decreases with u. Hence Psi increases with u, and
  G_i^nu/pi_i <= Psi(u_0) for every transition not of type (A) with u_i <= u_0.

**Lemma 7 (type (A)) [PROVED].** Let i -> i+1 be of type (A). Then mu >= 1+sqrt 2; and if mu <= 2.71, then i+1 -> i+2 is not of type (A). There is q in (1, mu] with
 u_{i+1} <= 1-1/q  and  [ (x_i/x_i^-) (x_{i+1}/x_{i+1}^-) ]^nu rho_i/rho_{i+2} <= (1-q/mu) q^(nu-1) G_{i+1}^nu / pi_{i+1}.
Proof. Let q_0 = C_{i+1}/C_i, q = min(q_0, mu u_i) <= mu(1-zeta_i), so zeta_i <= 1-q/mu. We have rho_i/rho_{i+2} = zeta_i/(q_0 pi_{i+1}).
If q_0 >= mu u_i: Y' <= mu Y - C gives u_{i+1} <= (mu u_i - 1)/q_0 <= 1-1/q. The product of the two fractions is at most (mu Y_i/C_i) G_{i+1} = q G_{i+1}, and
q^nu/q_0 <= q^(nu-1). If q_0 < mu u_i: Y' <= C_{i+1}-rho_{i+1} <= C_{i+1}-C_i gives u_{i+1} <= 1-1/q; as x_i <= Y_i <= x_{i+1}^-, the product is at most
x_{i+1}/x_i^- <= mu x_{i+1}/C_i = q G_{i+1}. This is the inequality.
By (3) H(u_{i+1}) >= 1, that is mu u_{i+1} >= 1+a. As u_{i+1} <= 1-1/mu this needs mu-1 >= 1+a, mu^2-2mu-1 >= 0. (In particular q > 1.) If i+1 -> i+2 is also of
type (A), the same argument gives mu u_{i+2} <= mu - mu/(mu u_{i+1}) <= mu - mu/(mu-1) <= 1.13 for mu <= 2.71, but it must be >= 1+a > 1.36. []

**Lemma 8 [PROVED].** Suppose mu <= 2.71 and there is Theta < 1 such that
 (S) zeta Psi(1-zeta) <= Theta for all zeta in [0,1) with H(1-zeta) >= 1;
 (P) if mu >= 1+sqrt 2:  (1-q/mu) q^(nu-1) Psi(1-1/q) <= Theta for all q in (1,mu] with H(1-1/q) >= 1.
Then the conclusion of Proposition 2 holds for this mu.
Proof. Let the groups that meet [1,Z] be 1..K (N contains no levels below 1). Go through the groups 2, 3, ... and form blocks: {i} if i -> i+1 is
not of type (A), else {i, i+1}. The complete blocks, with a transition inside 1..K after them, cover the groups 2..K' with K' >= K-2. For a block {i},
(x_i/x_i^-)^nu rho_i/rho_{i+1} <= G_i^nu zeta_i/pi_i <= zeta_i Psi(1-zeta_i) <= Theta; for a pair use Lemma 7 and (P). (H >= 1 by (3), as H increases with u.)
Multiply over the b >= (K-3)/2 blocks:
nu Sum_{i=2..K'} log(x_i/x_i^-) <= log(rho_{K'+1}/rho_2) - b log(1/Theta) <= log(mu Z) - b log(1/Theta),
because rho_{K'+1} <= C_{K'+1} <= mu Z and rho_2 >= C_1 >= 1. Each group has log(x_i/x_i^-) <= log mu, so |N ∩ [1,Z]| <= (1/nu) log Z - (K/(2 nu)) log(1/Theta) + c'.
Finally K >= |N ∩ [1,Z]|/log mu. So |N ∩ [1,Z]| (1 + log(1/Theta)/(2 nu log mu)) <= (1/nu) log Z + c'. []

**Explicit form of Psi where Gamma <= mu u and H >= 1.** Put e = mu+1-a.
  A <= 1:  Psi = ((1+H)/2)^nu / (1+H-A);     A >= 1:  Psi = Gamma^nu / (eu-a)  with  Gamma = mu(eu-1)/2.   (6)
Indeed aH = mu u-1 and A = (1-a)mu u. If A <= 1, then 1-a+2a Gamma = mu u and 2Gamma-A = 1+H-A = mu u-(1-a)(mu u-H) with H <= mu u, so 2Gamma-A is the smaller one (and it is
>= H >= 1). If A >= 1, then 1-a+2a Gamma = mu u+a(A-1) = eu-a and 2Gamma-A = H = mu u+mu(A-1), so the first is the smaller one. The term (a0) plays no role if
the denominator in (6) is at most (mu-1)/(mu-2).
**Concavity.** In both forms log Psi(1-zeta) + log zeta is a concave function of u = 1-zeta where H >= 1, if nu >= 4 (for A >= 1: if nu >= 1). (7)
For A >= 1: (log Gamma)' = e/(eu-1) > e/(eu-a) = (log(eu-a))' > 0, so the second derivative -1/(1-u)^2 - nu((log Gamma)')^2 + ((log(eu-a))')^2 is negative.
For A <= 1: 1+H-A >= H >= (1+H)/2 and its derivative mu^2-mu+1 is less than mu^2, so (log(1+H-A))' <= 2 (log(1+H))', and nu >= 4 suffices.

## 6. The case nu >= 4
For mu < 1+sqrt 2 we have mu^2-2mu-1 < 0. So there are no transitions of type (A) (Lemma 7), condition (P) is void, and Gamma <= mu u for all u <= 1. Put
  F_nu(mu) = sup { zeta Psi(1-zeta) : 0 <= zeta < 1, H(1-zeta) >= 1 }.   (8)
If F_nu(mu) < 1 then (S) holds with Theta = F_nu(mu), and Lemma 8 proves Proposition 2 for these mu, nu. For mu > 2 both denominators in (6) are below 2.6, and
(mu-1)/(mu-2) > 3.41; for mu <= 2 the term (a0) is absent. So Psi is given by (6).
**Part (iii).** H(1-zeta) >= 1 means zeta <= z(mu) := 1-(1+a)/mu, and z(phi) = 0 because phi^2 = phi+1. So F_nu(mu) <= z(mu) Psi(1) tends to 0 when mu decreases to phi
(Psi(1) stays bounded). Hence F_nu(mu) < 1 for some mu > phi, and lambda > 1+2mu > 1+2phi. []
**Part (ii), the numbers.** Let L(u) = log((1-u)Psi(u)). By (7) L is concave on the part A <= 1, that is u <= u_1 := 1/(mu-1), and on the part A >= 1. So on the part that contains u_0:
L(u) <= L(u_0) + L'(u_0)(u-u_0), and it is enough to know L and L' at one well chosen point. L is continuous at u_1.

| nu | mu | u_1 | u_0 | part | L(u_0) | L'(u_0) | L' at u_1 on the other part | 1+2mu |
|---|---|---|---|---|---|---|---|---|
| 4 | 1+sqrt 2 | 0.7071 | 0.8441 | A >= 1 | -0.1491 | 0.0006 | 2.61 | 5.8284 |
| 5 | 2.3116 | 0.7624 | 0.8762 | A >= 1 | -0.00025 | -0.0007 | 3.17 | 5.6232 |
| 7 | 2.1517 | 0.8683 | 0.9136 | A >= 1 | -0.00108 | 0.0044 | 1.85 | 5.3034 |
| 9 | 2.0574 | 0.9457 | 0.9153 | A <= 1 | -0.00073 | 0.0001 | -3.58 | 5.1148 |

In the first three rows L increases on the part A <= 1 (L' > 0 at its right end), in the last row L decreases on the part A >= 1; so the supremum is on the part of u_0. There
|L'(u_0)||u-u_0| < 0.0005 in the third row and < 0.0002 in the others, so L < 0 everywhere and F_nu(mu) < 1. This gives lambda > 1+2mu for n = 5, 7, 9.
For nu = 4 the value at mu = 1+sqrt 2 is only a limit: L < -0.148 there, and L depends continuously on mu, uniformly in u; so F_4(mu) < 1 for all mu < 1+sqrt 2 close to
1+sqrt 2, and lambda >= 3+2 sqrt 2. []
(The row nu = 5 has the smallest margin: L(u_0) = -0.00024950 and |L'(u_0)||u-u_0| < 0.0001. An independent check in rational arithmetic, `sim/verify_constants.py`, certifies
this row only with a fine grid: 80000 points give F_5(2.3116) < 0.99986; 20000 points give only mu = 2.3115, that is 5.6230. The proof is the concavity argument above.)
(Formulas for a check: for A >= 1, L = log(1-u)+nu log(mu(eu-1)/2)-log(eu-a), L' = -1/(1-u)+nu e/(eu-1)-e/(eu-a); for A <= 1,
L = log(1-u)+nu log((mu^2 u-mu+1)/2)-log((mu^2-mu+1)u-mu+1), L' = -1/(1-u)+nu mu^2/(mu^2 u-mu+1)-(mu^2-mu+1)/((mu^2-mu+1)u-mu+1).)

## 7. The case nu = 3
Let mu = 2.7064, so 1+2mu = 6.4128 and mu > 1+sqrt 2: both (S) and (P) are needed. Here
 a = 0.3694945, e = 3.3369055, u_1 = 1/(mu-1) = 0.5860291, u_2 := mu/(mu^2-mu-1) = 0.7479960, (mu-1)/(mu-2) = 2.4156,
and Gamma <= mu u exactly for u <= u_2. For u <= u_2 the denominators in (6) are at most eu_2-a = 2.127 < 2.4156, so Psi is given by (6) there; for u > u_2 we have G_m = mu u.
**(S), u >= u_2** (zeta <= 0.2520040). Since 2mu u-A = (mu+1)u > 1, zeta Psi is the largest of three terms:
 zeta mu^3 u^3/(1-a+2u): its logarithmic derivative in zeta is 1/zeta - 3/(1-zeta) + 2/(1-a+2u) > 3.96-4.02+0.76 > 0, so it is at most its value at zeta = 0.2520040, 0.9832;
 zeta mu^3 u^2/(mu+1) <= (4/27) mu^3/(mu+1) < 0.80;   zeta mu^3 u^3 (mu-2)/(mu-1) <= (27/256) mu^3 * 0.4140 < 0.87.
**(S), u_1 <= u <= u_2.** L = log(1-u)+3 log(mu(eu-1)/2)-log(eu-a) has L' = -1/(1-u)+3e/(eu-1)-e/(eu-a) >= -3.97+6.69-2.11 > 0 (each term at its smallest on the interval).
So zeta Psi is at most its value at u_2, again 0.9832 (Psi is continuous there).
**(S), u <= u_1.** Psi increases, Psi(u_1) = 1.2930^3/1.5860 < 1.37, and H >= 1 gives zeta < 0.494; the product is below 0.68.
So (S) holds with Theta = 0.984.
**(P).** Let p(q) = (1-q/mu)q^2 and u = 1-1/q <= 1-a < u_2. H >= 1 means q >= 2.0243, and u <= u_1 means q <= q_1 := (mu-1)/(mu-2) = 2.41563. p decreases for q > 2mu/3 = 1.81.
*q >= q_1.* By monotonicity p(q)Psi(1-1/q) <= p(q')Psi(1-1/q'') for q' <= q <= q''. With Psi = Gamma^3/(eu-a):
 [q_1, 2.5]: p(q_1) < 0.6270, Psi(0.6) < 1.5276, product < 0.958;    [2.5, mu]: p(2.5) < 0.4767, Psi(1-a) < 1.9221, product < 0.917.
*q <= q_1.* Now p Psi = E(q) with, from (6) and u = 1-1/q (multiply numerator and denominator by powers of q),
  E(q) = (1-aq) w^3 / d,   w = ((mu^2-mu+1)q - mu^2)/2 = 2.80910048 q - 3.66230048,   d = (mu^2-2mu+2)q - (mu^2-mu+1) = 3.91180096 q - 5.61820096.
Here (log E)'' = -a^2/(1-aq)^2 - 3(w'/w)^2 + (d'/d)^2 < 0, because (w'/w)/(d'/d) = (q-1.4362)/(q-1.3037) > 0.816 > 1/sqrt 3 for q >= 2.0243. So log E is concave and
lies below its tangent at q_0 = 2.21056. There
  1-aq_0 = 0.1832102,  w = 2.5473847,  d = 3.0290698,  E(q_0) = 0.183210 * 16.530409 / 3.029070 = 0.999825,
  (log E)'(q_0) = -2.016780 + 3.308217 - 1.291420 = 0.000017.
As |q-q_0| < 0.21, log E(q) <= -0.000175 + 0.000004 < 0. So (P) holds with Theta = 0.99984.
Therefore Proposition 2 holds for nu = 3, mu = 2.7064, and Theorem A is proved. []

*Where the bound comes from.* The only tight inequality is E(q) <= 1. The value mu* at which max E = 1 is 2.70645..., 1+2mu* = 6.4129...
*One path cannot give more for nu = 3* [NUMERICAL]. The path with turning points 1, 0.23177683, 12.67131371, -18.78075132, continued by the factor 16.53491966, has a set N of
logarithmic density 1/3 for mu = 2.70645528, that is 1+2mu = 6.41291056, the same number. In a search over nine families of periodic paths, which does not use the lemmas, this
was the best value. So one path can serve a third of all levels from 6.4129 on, and a better lower bound for three robots must use that the sets N_A of different robots have to
fit together.

## 8. Remarks on Theorem A
1. *Fewer robots.* nu = n/(2f+2-n) covers all n <= 2f+1. New values besides the table: (n,f) = (4,2) has nu = 2 and (7,4) has nu = 7/3, so the bound is 6.4128, where crash
search gives 6.1962 and 5.787; (8,4) has nu = 4: 5.8284, search 4.738. For (5,3), nu = 5/3, crash search gives 6.76, which is better than (i).
2. *Sanity check (known result).* If the exclusion by late levels is dropped from the definition of N_A, only "in time at +x and -x" remains. The best density 1/nu of this set for
one path belongs to mu = ((nu+1)^(nu+1)/nu^nu)^(1/nu), and Lemma 1 then returns the known optimal bound for crash search, 5.23307 for n = 3. All of the gain comes from the
single extra condition T_{f+1}(sy) <= T_s^A(y) for robots that are late.
3. *What the method can give.* Lemma 1 reduces the problem to one path. The best bound of this kind is 1+2 mu_1, where mu_1 is the smallest mu for which one path has
log-density 1/nu for N. For nu = 3 this is reached (Section 7). For nu = 5, 7 the best paths found have 5.6397 and 5.3072 [NUMERICAL], so little is left there as well.
4. *Strategies.* The theorem is for deterministic strategies. The count needs no assumption that every robot visits both sides infinitely often; levels never visited are late.

## 9. A slightly better strategy for three robots
**Theorem B [PROVED].** For n = 3, f = 1 (crash) there is an evacuation strategy with competitive ratio less than 7.43108 (published: 7.437011).
It also holds for all (n,f) = (3k, 2k-1), as remarked in the source: three groups of k robots move together, and at most one group can be entirely faulty, because 2k > 2k-1.
*The strategy.* k = 3.672526754, s = k^3 = 49.5330311. One path X runs with speed 1 through the turning points
 y_0..y_5 = -3.727116207, 2.354274914, -17.392573033, 29.189174073, 6.432239264, 112.148602820,  y_{i+6} = s y_i  (i in Z),
at times t_0 = (|y_1-y_0|+...+|y_6-y_5|)/(s-1), t_{i+1} = t_i + |y_{i+1}-y_i|; so t_{i+6} = s t_i and X(st) = sX(t). The three robots are X_j(t) = k^j X(t/k^j), j = 0,1,2.
(In the published schedule the three paths are mirror images, x -> -rho x; here they are only stretched. The robots make infinitely many turns near 0. For targets |x| >= 1
one lets each robot go straight to a turning point far below 1 and wait there for the scheduled time, which is possible because |X_j(t)| <= t; nothing changes for |x| >= 1.)
When a target is announced all robots go there.
*Reduction to five numbers.* For the target y let T_1 <= T_2 <= T_3 be the visit times of the default paths. If the first visitor is reliable, the time is at most
max_j (T_1+|X_j(T_1)-y|) <= T_2+|X_c(T_2)-y| =: E(y), c the third visitor, since paths are 1-Lipschitz. If it is faulty, the second visitor announces and the time is E(y).
So the ratio is sup E(y)/|y|. Stretching by k permutes the three paths (X_3 = X_0), so E(ky) = kE(y). Between two consecutive levels at which some robot has extended its
range on this side and turned, the clocks (T_i - |y|)/2 are constant, T_2 has slope 1 in |y| and |X_c(T_2)-y| = |y| - sX_c(T_2) has slope 0 or 2. So E has slope at most 3, and as long as
E/|y| > 3 it decreases. On an interval (u,v] between two such levels the clocks are constant, so the supremum of E/|y| there is
its right limit at u, or at most 3. Levels closer to 0 than 1 play no role, since E(ky) = kE(y) repeats all values further out. Hence the supremum is at most 3 or is a limit from above at such a level. Up to stretching by k these levels are five: y_1, y_3, y_5 on the right and
y_0, y_2 on the left (y_4 is not a new extreme; y_1 is one, because y_5/s = 2.2641 < y_1).
*The five numbers.* t_0..t_5 = 10.2537847, 16.3351758, 36.0820237, 82.6637708, 105.4207057, 211.1370692. X_{-1} (= X_2 up to the period) is X(kt)/k. Just beyond the level:

| level | clocks of X_{-1}, X_0, X_1 | T_2 | third robot, its position at T_2 | E | E/level |
|---|---|---|---|---|---|
| 2.3542749 | 7.28036, 26.73730, 3.66965 | 16.914985 | X_0, 1.774465 | 17.494794 | 7.431075 |
| 29.1891741 | 13.47689, 49.49423, 98.19344 | 128.177640 | X_1, -59.540133 | 216.906947 | 7.431075 |
| 112.1486028 | 360.62204, 346.25820, 181.76889 | 804.665001 | X_{-1}, 83.428903 | 833.384701 | 7.431075 |
| -3.7271162 | 2.54449, 9.34473, 11.98468 | 22.416566 | X_1, 1.552798 | 27.696481 | 7.431075 |
| -17.3925730 | 44.01406, 161.64282, 34.31875 | 105.420697 | X_0, 6.432248 | 129.245517 | 7.431075 |

All five are 7.4310752 up to 3*10^-7, the rounding errors of the table are below 2*10^-6 relative to the level, and the bound claimed is 7.43108. []
All five constraints are active and in the last row the third robot is just at its inner turning point y_4; so the schedule is a local optimum of its family up to
the digits given [NUMERICAL]. Exact rational evaluation: `sim/ub_exact.py`.
*Byzantine search.* The published transfer (proof of Theorem 4.1 in the source) uses the details of its own schedule. It was not redone here, so nothing is claimed.
