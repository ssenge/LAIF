# Risky stochastic knapsack: the exact constant between the adaptive optimum and the fractional bound

Numbers in brackets refer to the reference list in README.md. 2602.24042v2 is reference [2].

## 1. Model
n items, n finite. Item i has a value v_i >= 0 and a random size S_i >= 0, sizes independent, laws known (discrete, continuous or mixed).
Capacity 1. A policy inserts items one at a time, each at most once; the next action (insert a remaining item, or stop) may depend on all
sizes seen so far and on private randomness. If the total inserted size exceeds 1 the process ends with value 0. If the policy stops, or no
item is left, before that, it earns the sum of v_i over the inserted items. ADAPT is the best expected value.
p_i = Pr(S_i <= 1), w_i = v_i p_i, mu_i = E min(S_i, 1), Phi(t) = max { sum w_i x_i : sum mu_i x_i <= t, 0 <= x_i <= 1 }.
Items with p_i = 0 always overflow and have w_i = 0; removing such an insertion (stopping instead) never lowers the value, so assume p_i > 0.

## 2. Theorem 1. ADAPT <= Phi(1 + 1/e) <= (1 + 1/e) Phi(1).   Status: proved (below).

## 3. Proof
Potential. For m >= 0, s in [0,1], u = 1 - s:
  W(m,s) = m + u                       if m >= 1,
  W(m,s) = 1 + u exp(-(1-m)/u)         if m < 1 and u > 0,
  W(m,1) = 1                           if m < 1 (the limit u -> 0).
So W(m,1) = max(m,1) and W(0,0) = 1 + 1/e.

Lemma A (shape). For every s in [0,1):
 (A1) W >= max(m,1) for all s in [0,1]. From the formulas, since u >= 0.
 (A2) W(.,s) is continuously differentiable and convex on [0,oo), with 0 <= W_m <= 1. For m < 1, W_m = exp(-(1-m)/u) and
      W_mm = exp(-(1-m)/u)/u > 0; for m >= 1, W_m = 1. At m = 1 both formulas give W = 1 + u and W_m = 1.
 (A3) W(m,s) = W(m,1) + u W_m(m,s). Direct from the formulas in both ranges.
 (A4) W_m(m,s) is nonincreasing in s. For m < 1, exp(-(1-m)/u) is increasing in u; for m >= 1 it is constant.
Lemma B (one line above everything). Fix m >= 0 and s in [0,1), and put L(y) = W(m,s) - (y-s) W_m(m,s). Then L(y) >= W(m,y) for
s <= y <= 1.
 Proof. By (A3), L(y) = W(m,1) + (1-y) W_m(m,s). For y < 1 this is at least W(m,1) + (1-y) W_m(m,y) = W(m,y) by (A4) and (A3). For y = 1
 it equals W(m,1).
Lemma C (item that fits on its own). Let 0 <= X <= 1 have mean a. For all m >= 0 and s in [0,1]:
 E[ W(m+a, s+X) 1{s+X <= 1} ] <= W(m,s).
 Proof, s < 1. Let L be the line of Lemma B at (m+a, s). On {s+X <= 1}, W(m+a, s+X) <= L(s+X). On {s+X > 1} the left side is 0, and
 L(s+X) >= 0 is needed: L is linear, L(1) = W(m+a,1) > 0, and L(1+s) = W(m+a,1) - s W_m(m+a,s) >= 1 - s >= 0 by (A1) and (A2); since
 1 < s+X <= 1+s, L(s+X) >= 0. So the expectation is at most E L(s+X) = W(m+a,s) - a W_m(m+a,s) <= W(m,s), the last step because a convex
 differentiable function lies above its tangent at m+a, evaluated at m.
 Proof, s = 1. No overflow means X = 0. As X <= 1, a = E X <= Pr(X > 0), so Pr(X = 0) <= 1-a, and the expectation is at most
 (1-a) max(m+a, 1). If m+a <= 1 this is at most 1 <= W(m,1). If m+a > 1 it is (1-a)(m+a) = m + a(1-m-a) <= m <= W(m,1).
Lemma D (general item). Let S >= 0, p = Pr(S <= 1) > 0, mu = E min(S,1). For all m >= 0, s in [0,1]:
 E[ W(m + mu/p, s+S) 1{s+S <= 1} ] <= W(m,s).
 Proof. Let X have the law of S given S <= 1, a = E X, r = (1-p)/p. Then mu = (1-p) + p a, so mu/p = r + a, and no overflow needs S <= 1.
 The left side is p E[ W(m+r+a, s+X) 1{s+X <= 1} ] <= p W(m+r, s) by Lemma C at m+r. By (A2) (or W(m,1) = max(m,1) when s = 1),
 W(m+r,s) <= W(m,s) + r, and r <= r W(m,s) by (A1). So the left side is at most p (1+r) W(m,s) = W(m,s).

Conclusion. Fix a deterministic policy (private randomness is averaged out at the end). After k insertions let M_k be the sum of mu_i/p_i over
the inserted items, T_k their total size, and Z_k = W(M_k, T_k) if T_k <= 1, Z_k = 0 after an overflow; Z stays constant once the policy
stops. The next item is a function of the sizes seen so far, and its own size is independent of them, so Lemma D gives E[Z_{k+1} | past] <= Z_k.
There are at most n steps, hence E Z_n <= Z_0 = W(0,0) = 1 + 1/e, with no limit involved. Let G be the event that no overflow ever happens and
A the final inserted set. On G, Z_n >= M_n by (A1), so sum_i (mu_i/p_i) Pr(i in A, G) <= 1 + 1/e.
Put x_i = Pr(i in A, G)/p_i. Then x_i >= 0, and x_i <= 1: G and i in A need S_i <= 1, and S_i is independent of the event "the policy inserts
i", which depends only on earlier sizes, so Pr(i in A, G) <= Pr(i inserted) p_i. So x is feasible for Phi(1 + 1/e), and the value of the
policy is sum v_i Pr(i in A, G) = sum w_i x_i <= Phi(1 + 1/e). Phi is concave with Phi(0) >= 0, so Phi(t) <= t Phi(1) for t >= 1.  QED

Cases asked for: s = 0 is covered by s < 1 (then L(1+s) = L(1) and no fitting item can overflow); s = 1 (u = 0) is the second part of
Lemma C; m crossing 1 is covered by (A2), which joins the two formulas with equal slope; the size law enters only through E X = a and X <= 1,
so discrete, continuous and mixed laws are the same; early stopping keeps Z constant and uses W >= m.

## 4. The constant is best possible.   Status: proved.
Small items: N = K/eps items with v = eps, S = 1 with probability eps, else 0. One gamble item: S = 0 with probability q, S = 2 otherwise,
v = 1/q. Then w = eps, mu = eps for small items and w = 1, mu = 1-q for the gamble item.
Policy: insert small items until the first size 1 occurs or none is left; let T be eps times the number inserted. If T < 1 insert the
gamble item, otherwise stop. Value: T if T >= 1, and q (T + 1/q) >= 1 if T < 1 (a run without any size 1 has T = K >= 1). As eps -> 0,
T tends in law to min(Exp(1), K), so the value tends to at least E max(min(Exp(1),K), 1) -> 1 + 1/e as K -> oo.
Phi(1): every density w/mu is at most 1/(1-q), so Phi(1) <= 1/(1-q) -> 1 as q -> 0. Hence ADAPT/Phi(1) -> 1 + 1/e.

## 4b. Theorem 2 (raw values). Let Phi_raw(t) = max { sum v_i x_i : sum mu_i x_i <= t, 0 <= x_i <= 1 }. Then ADAPT <= Phi_raw(3/e) <= (3/e) Phi_raw(1),
and 3/e is best possible.   Status: proved.
Potential V, u = 1-s, d = 1-m, I(u) = int_0^d exp(-t(1/u - 1)) dt for u > 0, I(0) = 0:
  V(m,s) = m + u if m >= 1;   V(m,s) = e^(-d) (1 + u + u I(u)) if m < 1.   So V(m,1) = m or e^(m-1), and V(0,0) = 3/e.
(R1) V >= m, as e^(-d) >= 1-d. (R2) For u > 0, V(m,s) = V(m,1) + u V_m(m,s), with V_m = e^(-d) (1 + I(u)) for m < 1 and V_m = 1 for m >= 1; the two
formulas meet at m = 1 with value 1+u and slope 1. Check for m < 1: as a function of d, h = 1 + u + u I solves h' = u e^(-d(1/u-1)) = u + (u-1) I, so
V_m = -(d/dd)(e^(-d) h) = e^(-d) (h - h') = e^(-d) (1 + I). (R3) V(.,s) is convex: for m < 1, V_m decreases in d, because
(d/dd)(e^(-d)(1+I)) = e^(-d)(I' - 1 - I) = -e^(-d) I/u <= 0, using I' = 1 - (1/u - 1) I. (R4) V_m is nonincreasing in s, since I(u) increases in u.
One step: insert an item with X = min(S,1), mean mu, m' = m + mu. If S <= 1 the new used size is s+X; if S > 1 the true value is 0, which is at most what
the bound below gives to X = 1. So it is enough that E[V(m', s+X) 1{s+X <= 1}] <= V(m,s).
 s < 1: L(y) = V(m',s) - (y-s) V_m(m',s) >= V(m',y) on [s,1], by (R2) and (R4) as in Lemma B. On (1, 1+s], L >= 0: L is linear, L(1) = V(m',1) > 0, and
 L(1+s) = V(m',1) - s V_m(m',s) >= 0. For m' >= 1 the last is m' - s >= 0. For m' < 1 it says 1 >= (1-u)(1 + I(u)), i.e. u >= (1-u) I(u), true because
 I(u) <= int_0^oo exp(-t(1-u)/u) dt = u/(1-u) (for u = 1 it is 1 >= 0). So the expectation is at most E L(s+X) = V(m',s) - mu V_m(m',s) <= V(m,s) by (R3).
 s = 1: only X = 0 fits, with probability at most 1-mu. m' < 1: (1-mu) e^(m'-1) <= e^(-mu) e^(m+mu-1) = e^(m-1). m < 1 <= m': (1-mu)(m+mu) =
 m + mu(1-m-mu) <= m <= e^(m-1). m >= 1: the same product is at most m.
So V(sum of mu_i inserted, used size), 0 after overflow, is a supermartingale over at most n steps, and sum mu_i y_i <= 3/e for y_i = Pr(i in A, G) in
[0,1]. The value is sum v_i y_i <= Phi_raw(3/e) <= (3/e) Phi_raw(1) (concave, Phi_raw(0) >= 0). QED
Best possible: many items with v = eps, S = 1 with probability eps, else 0. Then Phi_raw(1) = 1, and the policy "insert until total value 1 is reached, and
beyond that only while the used size is 0" tends to 1/e + 2/e = 3/e (computation in Section 6).

## 5. Consequences (each derived here; inputs from arXiv 2602.24042v2, all statements read in full text)
ALG is the best non-adaptive value. The comparison in that paper is always "policy value >= c Phi(1)" with the Phi of Section 1 (effective
values), then Proposition 2, ADAPT <= 2 Phi(1). Only the second half is replaced here, by Theorem 1.

| quantity | value in 2602.24042v2 | factor c used | with Theorem 1 | status |
|---|---|---|---|---|
| adaptivity gap | 2 phi^3 = 8.47 (Thm 1) | phi^-3 | (1+1/e) phi^3 = 5.795 | proved, 5.1 |
| 1-n gap | 8.26 (Thm 2) | 0.24215 (Claim 2) | 1.36788/0.24215 = 5.649 | proved, given their Claim 2 |
| small items, no observation | 8 (Cor 2) | 1/4 | 12/e = 4.415 + O(eps) | proved, 5.2 |
| small items, one observation | 6.75 (Cor 2) | 8/27 | 81/(8e) = 3.725 + O(eps) | proved, 5.2 |
| small items, O(eps^-1/2) observations | 2e + O(sqrt eps) (Cor 2) | 1/e | 3 + O(sqrt eps), from Theorem 2 | proved, 5.2 |
| all items, O((1/eps) log(1/eps)) observations | 2e + 1 = 6.44 + O(sqrt eps) (Thm 4) | | 4 + O(sqrt eps) | proved, 5.3 |

### 5.1 Non-adaptive policy: ALG >= phi^-3 Phi(1), phi = (1+sqrt 5)/2   (own proof, same three candidates as their Algorithm 1)
Order the items by w_i/mu_i, largest first; items with mu_i = 0 fit surely and come first, so they belong to every nonempty prefix below and to B.
Fact 1 (their Lemma 2, reproved): for a prefix J, w(J) >= min(1, mu(J)) Phi(1). If mu(J) >= 1, J contains the greedy fractional optimum. If
mu(J) < 1, the optimum takes J and then density at most w(J)/mu(J) on the remaining capacity 1 - mu(J), so Phi(1) <= w(J)/mu(J).
Fact 2: a set J fits with probability at least 1 - mu(J). No fit implies sum_J min(S_i,1) >= 1; use Markov. Its value when it fits is
v(J) >= w(J). A single item earns v p = w.
If mu(all) <= 1/2, inserting everything earns at least Phi(1)/2. Otherwise let B be the longest prefix with a = mu(B) <= 1/2, l the next item,
b = a + mu_l > 1/2, g = w_l/Phi(1).
 If b > 1: w(B) + w_l >= Phi(1), and the better of B (at least w(B)/2) and l (w_l) earns at least Phi(1)/3 > phi^-3 Phi(1).
 If b <= 1 the candidates earn, over Phi(1), at least: B: a(1-a) and (b-g)(1-a); l: g; B+l: b(1-b).
 Let a* = phi^-2 = 0.382, so 1 - a* = phi^-1. If a >= a*, a(1-a) >= phi^-3 because x(1-x) increases on [0,1/2]. If a < a*, then the larger
 of (b-g)(1-a) and g is at least b (1-a)/(2-a) >= b phi^-1/(1+phi^-1) = b phi^-2, as (1-a)/(2-a) decreases in a. If b >= phi^-1 this is
 at least phi^-3. If 1/2 < b < phi^-1, b(1-b) >= phi^-1 phi^-2 = phi^-3, as x(1-x) decreases on [1/2,1].
So ADAPT/ALG <= (1+1/e) phi^3 = 5.795.
Scope: ADAPT is the RISKY adaptive optimum (Definition 3 of 2602.24042v2). Their 8.47 also holds against the larger non-risky adaptive optimum (Remark 1
there); 5.795 does not.

### 5.2 Small items: a policy with m observations earns at least ((m/(m+1))^(m+1) - m eps) Phi(1) when all mu_i <= eps
Why a separate proof: Lemma 5 in 2602.24042v2 bounds E[mu(B_i) | Y_m <= 1] through E[Y_i | Y_i <= 1]. The two conditions differ (later success may
favour some values of Y_i), and we did not find an argument for the step. The bound itself is right:
Policy (their Algorithm 3): c = 1/(m+1); in round j = 1..m add greedy items while their total mean stays at most c(1 - Y_{j-1}); observe the used
size Y_j. Let F_j be the event that rounds 1..j fit, J the final prefix, Q_j = sum_{i<=j} c (1 - Y_{i-1}) on F_{j-1}.
(i) Given the past on F_{j-1}, round j fits with probability at least 1-c (Markov at level 1 - Y_{j-1} <= 1), and
    E[(1-Y_j) 1_{F_j} | past] >= (1-Y_{j-1}) - c(1-Y_{j-1}), because (1-Y_j)^+ >= (1 - Y_{j-1}) - sum min(S_i,1). So R_j = E[(1-Y_j) 1_{F_j}] >= (1-c)^j.
(ii) Q_j is known before round j is drawn, so E[Q_j 1_{F_j}] >= (1-c) E[Q_j 1_{F_{j-1}}] = (1-c)(E[Q_{j-1} 1_{F_{j-1}}] + c R_{j-1}), hence
    E[Q_m 1_{F_m}] >= m c (1-c)^m = (m/(m+1))^(m+1).
(iii) On F_m, w(J) >= (Q_m - m eps) Phi(1): if items remain, each round has mean at least c(1-Y_{j-1}) - eps, mu(J) <= m c < 1, and Fact 1 applies;
    if no item remains, w(J) >= Phi(1) and Q_m <= m c < 1. As v(J) >= w(J), the claim follows.
(m/(m+1))^(m+1) increases to 1/e with error O(1/m); m of order eps^(-1/2) gives 1/e - O(sqrt eps). 
Ratio. Small items have Pr(S_i > 1) <= mu_i <= eps, so v_i <= w_i/(1-eps) and Phi_raw(1) <= Phi(1)/(1-eps). By Theorem 2, ADAPT <= (3/e) Phi(1)/(1-eps).
Dividing by (m/(m+1))^(m+1) - m eps: m = 1 gives 12/e + O(eps); m = 2 gives 81/(8e) + O(eps); m of order eps^(-1/2) gives 3 + O(sqrt eps). The size after the
last round need not be observed for a decision, so m rounds use m-1 observations.

### 5.3 All items: a policy with O((1/eps) log(1/eps)) observations within 4 + O(sqrt eps) of ADAPT
Large items (mu_i > eps): cut the optimal policy after k insertions. For inserted X_i = min(S_i,1), E exp(-X_i) <= 1 - (1-1/e) mu_i <=
exp(-(1-1/e) eps), so Pr(no overflow after k insertions) <= Pr(sum X_i <= 1) <= e exp(-(1-1/e) eps k) <= eps for k of order (1/eps) log(1/eps). The cut
policy keeps the value collected so far; what the uncut one adds later is at most ADAPT times that probability. So the cut one earns at least
(1-eps) ADAPT(large). A policy for all items splits into its small and its large insertions (skipping an item of the other kind by simulating its size
never hurts), so ADAPT <= ADAPT(small) + ADAPT(large), and the better of the two policies is within 3 + 1 + O(sqrt eps): if they earn at least ADAPT(small)/c1 and ADAPT(large)/c2, the better one earns ADAPT/(c1+c2).
NOT claimed as proved: polynomial running time for the large items. 2602.24042v2 refers to enumeration and to a lemma of [1]
(Appendix C.1). That lemma is for the non-risky variant, where the value already collected does not matter; in the risky one it does. So this is a
statement about the number of observations only.

## 6. Proposition 1(2) and Remark 2 of 2602.24042v2
Model check: same model. Their Section 2 says an overflow in the risky variant means "a total value of 0", capacity 1, and overflow means total size
above 1, so one item of size 1 fits. Values in Example 1 are v_i = eps.
Prop 1(2) states the value 1 + 1/e for Example 1. From the definition: with T ~ Exp(1) the scaled time of the first size 1, stopping at max(T,1) earns
T if T >= 1 and otherwise 1 times exp(-(1-T)), in total 1/e + 2/e = 3/e = 1.1036, and the overflow probability is 1 - 2/e = 0.264. The proof in
Appendix A.1 sets ADAPT = E[number of insertions], which is E max(T,1) = 1 + 1/e; it counts the value of insertions in runs that end in an overflow.
Remark 2 (ADAPT can reach (1 + 1/e) Phi(1)) is nevertheless TRUE: Section 4 above shows it with one extra item. Its conjecture ADAPT <= 1.5 Phi(1) is
proved by Theorem 1, with the exact constant 1 + 1/e.

## 7. Open, not proved
- Non-adaptive side: the best c with ALG >= c Phi(1). Proved: c >= 0.236 in 5.1 and c >= 0.27 in Section 10. Upper estimates by hand: small items 1/e; four items with w = mu = 1/4 and sizes 0+
  or 1-: 0.316; three such items of mean about 0.307 and small ones: about 0.307. So this route cannot give a gap below about 4.45 with
  Theorem 1, or about 3.7 with Theorem 4.
- Theorem 4 seems to be sharp: for small items together with floor(1/g)+2 large ones of w = mu = g the computed ADAPT is within 3e-5 of c(g) Phi(1) for g = 0.1, 0.2, 0.27, 1/3, 0.4, 0.5, 0.8. Computed, not proved.
- Lower bound on the gap: 2.211 by an explicit instance, Section 11. The exact value of the gap is open.

## 8. Numerical checks (no proof depends on them)
- Theorems 4 and 5 were tested on about 650 million instances with 3 to 9 items in floating point: no violation. The largest ADAPT/(c(g) Phi(1)) is 0.982, the smallest ALG/Phi(1) is 0.3096.
- sim/exact_gap.py tests 1500 random instances with extreme values and tiny fit probabilities in exact fractions: no violation of Theorem 1 or of 4.207. The largest ratio ADAPT/Phi(1) among
  them is 1.000, so this rules out a gross error but does not test the constant 1 + 1/e. That the constant is reached is shown in Section 4.

## 9. A family of potentials   Status: proved
### 9.1 Theorem 3 (from a function of one variable to a bound). Let F: [0,oo) -> R be convex and nondecreasing with F(m) >= m, F' <= 1 and F' <= F
(one-sided derivatives), and suppose F has at most linear growth. Put V(m,s) = int_0^oo e^(-t) F(m + u t) dt with u = 1-s (so V(m,1) = F(m)). Then for every
0 <= X <= 1 with mean a, all m >= 0 and s in [0,1]:  E[V(m+a, s+X) 1{s+X <= 1}] <= V(m,s), and V >= m.
Proof. V >= F(m) >= m as F is nondecreasing. V(.,s) is convex and, for u > 0, integration by parts gives V = F(m) + u V_m with V_m = int_0^oo e^(-t) F'(m+ut) dt.
V_m is nondecreasing in u because F' is nondecreasing. So for s < 1 and m' = m+a the line L(y) = V(m',s) - (y-s) V_m(m',s) = F(m') + (1-y) V_m(m',s) lies
on or above V(m',y) on [s,1], as in Lemma B. On (1,1+s] we need L >= 0; L(1) = F(m') >= 0 and L(1+s) = F(m') - (1-u) V_m(m',s). From F' <= F we get
F'(m'+ut) <= F(m') e^(ut), so V_m <= F(m') int e^(-(1-u)t) dt = F(m')/(1-u) for u < 1; for u = 1 the term is 0. So L(1+s) >= 0, and the expectation is at most
L(s+a) = V(m',s) - a V_m(m',s) <= V(m,s) by convexity. For s = 1 only X = 0 fits, with probability at most 1-a, and (1-a) F(m+a) <= (1-a) e^a F(m) <= F(m). QED
F = max(m,1) gives Theorem 1, F = e^(m-1) for m < 1 and m for m >= 1 gives Theorem 2.

### 9.2 Gamble function. For 0 < g <= 1 let F_g(m) = sup over finite lists q_1..q_k in [0,g], q_j < 1 (also the empty list), of prod(1-q_j) (m + sum q_j/(1-q_j)).
It satisfies the conditions of 9.1, F_g(m) = m for m >= 1, and for every p in (0,1] and gain b >= 0 with p b <= min(1-p, g): p F_g(m+b) <= F_g(m).
Proof. Convex, nondecreasing, slopes at most 1: it is a supremum of linear functions with slopes prod(1-q_j) in (0,1]. F_g >= m by the empty list. Adding
q to a list shows (1-q) F_g(m + q/(1-q)) <= F_g(m) for q <= g, q < 1 (*). For q -> 0 this gives F_g' <= F_g. For m >= 1, (1-q)m + q <= m, and repeated use
keeps the argument at least 1, so F_g(m) = m. Gain: if 1-p <= g, b <= (1-p)/p and (*) with q = 1-p gives the claim. If 1-p > g put p0 = 1-g > p. Then
b <= g/p, and p F_g(m+g/p) <= p F_g(m+g/p0) + g (1 - p/p0) <= (p/p0) F_g(m) + (1-p/p0) g <= F_g(m), since F_g(m) >= F_g(0) >= g (list q_1 = g; if g = 1 the
case 1-p > g does not occur). QED

### 9.3 Theorem 4. Let c(g) = int_0^oo e^(-t) F_g(t) dt for g <= 1 and c(g) = c(1) = 1 + 1/e for g > 1. If w_i <= g Phi(1) for all i, then
  ADAPT <= sup over 0 < l <= 1 of [1 + l (c(g/l) - 1)] Phi(1).
Proof. Scale Phi(1) = 1. By linear programming duality there is l >= 0 with 1 = l + sum_i (w_i - l mu_i)^+. If l = 0 then sum w_i = 1 and ADAPT <= sum w_i = 1.
Let l > 0 and m_i = min(w_i/l, mu_i) <= min(g/l, mu_i). For y_i = Pr(i in A, no overflow) <= p_i the value of a policy is
sum (w_i/p_i) y_i <= l sum (m_i/p_i) y_i + sum (w_i - l mu_i)^+ = l sum (m_i/p_i) y_i + 1 - l. It remains to see sum (m_i/p_i) y_i <= c(min(g/l,1)). With
F = F_(min(g/l,1)) and V from 9.1, one insertion changes (m,s) to (m + m_i/p_i, s + S_i). Write X for S_i given S_i <= 1, a = E X, so mu_i = 1-p_i + p_i a.
Let b = max(0, m_i/p_i - a). Then p_i b <= min(1-p_i, g/l), so by 9.1 at m+b and 9.2 under the integral (at each point m + ut),
p_i E[V(m + b + a, s+X) 1{s+X <= 1}] <= p_i V(m+b, s) <= V(m,s). So V is a supermartingale along the policy, as in Section 3, and it starts at c. QED

### 9.4 Corollary. Under the same hypothesis (g <= 1) ADAPT <= c(g) Phi(1), c(g)/g is nonincreasing, and with r = 1-g, K = floor(1/g)
  c(g) = K g r^(K-1) + r^K + g sum_{k=1..K} r^(k-1) exp(-(1-kg)/r)   (for g = 1: K = 1, the sum is g e^(-0/0) read as e^(-1), c = 1 + 1/e).
c rises from 3/e (g -> 0) to 1 + 1/e (g = 1).
Proof. Formula: the expression in 9.2 is affine in each q_j, so each q_j is 0 or g at the best list and F_g(m) = max_k [r^k m + k g r^(k-1)]. Lines k-1 and k meet at
m_k = (1-kg)/r, decreasing in k, m_1 = 1, m_K >= 0 > m_(K+1). So F_g(0) = K g r^(K-1) and the slope is r^k on (m_(k+1), m_k), 1 above 1. Insert this into
c = F_g(0) + int e^(-t) F_g'(t) dt and sum by parts.
Monotone: put H(x) = (c(x)-1)/x. As int t e^(-t) dt = 1 and F_x(t) = t for t >= 1, H(x) = int_0^1 e^(-t) max_k A_k(t,r) dt with r = 1-x and
A_k = [r^k t + k x r^(k-1) - t]/x = k r^(k-1) - t (1 + r + .. + r^(k-1)). For t < 1 a maximal k has t <= m_k and k >= 1, so kx <= 1. For fixed k with kx <= 1 the
derivative in r is k(k-1) r^(k-2) - t sum_{j=1..k-1} j r^(j-1). It is >= 0: with n = k-1 and 1/r <= k/(k-1) = 1 + 1/n <= e^(1/n), the sum divided by r^(k-2) is at most
sum_{i=0..n-1} (n-i) e^(i/n) <= n + n^2 int_0^1 (1-s) e^s ds = n + (e-2) n^2 <= n(n+1), since (1-s)e^s decreases. So for x' < x the line that is maximal at x is at least as
large at x', and H is nonincreasing on (0,1]; for x > 1 H = 1/(e x) continues to decrease. The supremum in 9.3 is 1 + g sup_{x >= g} H(x) = 1 + g H(g) = c(g), and
c(g)/g = 1/g + H(g). The limits follow from the formula. QED
Use: if max w_i = g Phi(1), the best single item earns g Phi(1). So if a class of policies contains all single items and always earns at least c0 Phi(1), then
ADAPT / (best of the class) <= c(c0)/c0   (for g <= c0 use 9.4 with c0, for g > c0 use c(g)/g <= c(c0)/c0).
With 5.1 alone (c0 = phi^-3) this gives 4.790 in place of 5.795.

## 10. A better non-adaptive policy: ALG >= 0.27 Phi(1), and adaptivity gap <= c(0.27)/0.27 = 4.207   Status: proved
### 10.1 Two groups (known type: [3] for two i.i.d. variables, [4] for unequal means; not new, proved here for completeness). X, Y >= 0 independent,
E min(X,1) <= a, E min(Y,1) <= b, a + b < 1. Then Pr(X+Y < 1) >= h(a,b) := min{ (1-a)(1-b), 1 - b/(1-a), 1 - a/(1-b) }.
Proof. h is nonincreasing in a and b, and X+Y >= 1 iff min(X,1)+min(Y,1) >= 1; so let X, Y be in [0,1] with means exactly a, b. For a fixed law of Y,
Pr(X+Y >= 1) = E g(X) with g(x) = Pr(Y >= 1-x) upper semicontinuous, so the maximum over laws of X with mean a is attained at a law with at most two atoms.
Replace X by it, then Y in the same way. So let X be s or x, s <= a <= x, Y be t or y, t <= b <= y, p = Pr(X=x) = (a-s)/(x-s), q = Pr(Y=y) = (b-t)/(y-t)
(p = 0 if X is constant). The pair (s,t) fits as s+t <= a+b < 1.
(i) (x,t) and (s,y) overflow. 1-p = (x-a)/(x-s) increases in x >= 1-t, 1-q likewise in y >= 1-s, so Pr(fit) >= Q(s,t) = (1-a-t)(1-b-s)/(1-s-t)^2. For fixed t put
 u = 1-s-t; Q is a constant times 1/u - (b-t)/u^2, which increases up to u = 2(b-t) and then decreases, so the minimum over s in [0,a] is at an end; the same for
 t in [0,b]. The corners give (1-a)(1-b), 1 - b/(1-a), 1 - a/(1-b) and 1.
(ii) Only one of them overflows, say (x,t). Pr(overflow) = p <= (a-s)/(1-t-s) <= a/(1-t) <= a/(1-b). Symmetric for (s,y).
(iii) Only (x,y) overflows. pq <= (a/x)(b/y), and xy with x >= a, y >= b, x+y >= 1 is at least min(a(1-a), b(1-b)). So pq <= max(b/(1-a), a/(1-b)). QED
Use: if a set S is split in two parts with means a, b, it fits with probability at least h(a,b) and earns at least w(S) h(a,b).

### 10.2 Prefixes. Scale Phi(1) = 1 and use the order of 5.1. For a prefix P with y = w(P) < 1 put t = mu(P) and rho(P) = (1-t)/(1-y). By Fact 1, t <= y, so rho(P) >= 1.
Let i be the item after P. Phi(1) <= w(P) + (w_i/mu_i)(1-t), so mu_i <= w_i rho(P) (also if mu_i = 0). Hence 1 - t - mu_i >= rho(P)(1 - y - w_i): rho does not decrease along
prefixes with w < 1.

### 10.3 Theorem 5. ALG >= 0.27 Phi(1).
Proof. Let c = 0.27 and suppose that all w_i < c (else a single item is enough). As sum w_i >= 1, let J be the first prefix with w(J) >= 1/2, l its last item, B = J - l,
y = w(B) < 1/2, z = w_l < c, so w(J) = y+z < 0.77.
(R) We may assume rho(P) < 1/(1-c) for each prefix P with w(P) < 1/2. If w(P) < c this holds as 1-t <= 1. If w(P) = u in [c,1/2), P alone earns at least u(1-t) = u(1-u) rho(P)
 >= c(1-c) rho(P), so otherwise P earns at least c. Consequence (*): for 0 <= z <= c and rho = rho(P), rho(1-z rho) - (1-z) = (rho-1)(1 - z(rho+1)) >= 0.
(S) A prefix P in {B, J} with y' = w(P) in [0.46, 0.56] earns at least c. Let t = mu(P) <= y' and m the largest mean in P.
 If m <= t/3, add items until the sum is at least t/3; the sum is at most 2t/3, so the two parts have means a1, a2 in [t/3, 2t/3] and a1 a2 >= 2t^2/9.
 If m > t/3, split off that item i: a1 = m, a2 = t-m < 2t/3. By 10.2 and (R), m <= w_i rho_i < c/(1-c) < 0.37, where rho_i = rho(prefix before i), whose w is < 1/2.
 In both cases a1, a2 < 0.374, so a1 + a2 + a2(1-a1) < 0.56 + 0.374 < 1, and the same with a1, a2 exchanged; this says that h(a1,a2) = (1-a1)(1-a2) = 1 - t + a1 a2.
 First case: y'(1 - t + 2t^2/9) decreases in t, so it is at least k(y') = y'(1 - y' + 2y'^2/9), which increases on [0.46,0.56], and k(0.46) = 0.27003 > c.
 Second case: y'(1-m)(1-t+m) is concave in m on [t/3, c rho_i]. At m = t/3 it is y'(1 - t + 2t^2/9) >= k(y'). At m = c rho_i, as 1-t >= rho_i (1-y') by 10.2, it is at least
 y' rho_i (1 - c rho_i)(1 - y' + c) >= y'(1-c)(1-y'+c) by (*); this is concave in y' and equals 0.27200 at 0.46 and 0.29025 at 0.56.
(T) If y >= 0.46 use (S) for B; if y+z <= 0.56 use (S) for J. Otherwise y < 0.46, z < 0.27 and s = y+z in (0.56, 0.73), so z > 0.10. Split J into B (mean a) and l (mean x). With
 rho = rho(B): 1-a = rho(1-y), x <= z rho < 1, 1-a-x >= rho(1-y-z) > 0. Hence (1-a)(1-x) >= (1-y) rho (1-z rho) >= (1-y)(1-z) by (*); 1 - x/(1-a) >= 1 - z/(1-y);
 1 - a/(1-x) >= rho(1-y-z)/(1-z rho) >= (1-y-z)/(1-z). So h(a,x) >= h(y,z), and J earns at least s h(y,z). The three terms:
 - (y+z)(1-y)(1-z) is concave in y, so it is at least its value at y = 0.46 or y = 0.56-z. These are 0.54(0.46+z)(1-z) and 0.56(0.44+z)(1-z), both concave in z on [0.10,0.27], with
   end values 0.27216, 0.28777 and 0.27216, 0.29025.
 - s(1-s)/(1-z) with z > s - 0.46 is at least s(1-s)/(1.46-s), which is >= 0.27 iff (s-0.54)(0.73-s) >= 0. True.
 - s(1-s)/(1-y) with y > s - 0.27 is at least s(1-s)/(1.27-s), which is >= 0.27 iff -s^2 + 1.27 s - 0.3429 >= 0. This is concave in s, 0.0547 at 0.56 and 0.0513 at 0.73. True. QED

### 10.4 Corollary. ADAPT <= (c(0.27)/0.27) ALG with c(0.27) = 1.135864, so the adaptivity gap is at most 4.2070 (2602.24042v2: 8.47; Section 5: 5.795).
The same number bounds the 1-n gap (one observation allowed), as non-adaptive policies are among those policies (2602.24042v2: 8.26; Section 5: 5.649).
What limits this route: (1) no instance is known here for which the two-group argument stops at a stated constant; 0.27 is what the simple case analysis of 10.3 gives, with
little room (k(0.46) = 0.27003). (2) By Section 7 c <= about 0.307 (hand estimate) for any non-adaptive policy against Phi, so a gap of about 3.7 is the most that Theorem 4 and Phi can give. Next step for (1): the
three-group inequality [4], or any number of groups by arXiv 2608.18392v2 (a preprint, known to us by its abstract only), which states the sharp bound
Pr(sum X_j < 1) >= min_i prod_{j >= i} (1 - mu_j/D_i), D_i = 1 - sum_{k<i} mu_k, means increasing. For n = 2 this is exactly h(a,b) of 10.1. Not used here.

## 11. Lower bound: the adaptivity gap is at least 2.211   Status: proved by explicit instances; 11.2 by hand, 11.3 and 11.4 in exact fractions by computer
In 11.1 to 11.3 sizes are in twelfths: the capacity is 12 and the set fits if its total is at most 12. sim/gap_instance.py recomputes these three parts, sim/gap8.py recomputes 11.4.

### 11.1 The policy (the same for both instances)
Insert item 1. If its size is 12, stop. If it is 0, insert item 3, and stop if the total exceeds 1. If item 1 had size 1, leave item 3 out. Then insert item 2. From now on
the used size u decides:
  u <= 2: insert item 6, if not yet inserted.   3 <= u <= 4: insert item 4, if not yet inserted.   5 <= u <= 7: insert item 5, if not yet inserted.
  u = 9 and item 3 left out: insert item 4 (only if item 4 is not yet inserted).   In all other cases stop.

### 11.2 An instance that can be checked by hand: ADAPT/ALG = 13041/6250 = 2.08656
| item | value | law of 12 S |
|---|---|---|
| 1 | 3/4 | 0: 6/20, 1: 6/20, 12: 8/20 |
| 2 | 1/2 | 1: 13/20, 3: 1/20, 11: 6/20 |
| 3 | 3/4 | 0: 1/20, 1: 11/20, 12: 8/20 |
| 4 | 1/2 | 3: 15/20, 8: 5/20 |
| 5 | 2/5 | 5: 1 |
| 6 | 1/2 | 2: 14/20, 10: 6/20 |

Under the policy no overflow can occur: a large size always just fits (12 on 0; 11 on at most 1; 10 on at most 2; 8 on at most 4; 5 on at most 7). Its value, backwards
(inserted set, used size: value; "next" is the item inserted there):
- 12346, u 6 or 7: 17/5 (next 5).   1246, u 7: 53/20 (next 5).   1234, u 6 or 7: 29/10 (next 5).   124, u 7: 43/20 (next 5).
- 1236, u 3 or 4: (3/4)(17/5) + (1/4)(3) = 33/10 (next 4).   126, u 4: (3/4)(53/20) + (1/4)(9/4) = 51/20 (next 4).
- 123, u 3 or 4: (3/4)(29/10) + (1/4)(5/2) = 14/5 (next 4).   12, u 4: (3/4)(43/20) + (1/4)(7/4) = 41/20 (next 4).
- 123, u 1 or 2: (7/10)(33/10) + (3/10)(5/2) = 153/50 (next 6).   12, u 2: (7/10)(51/20) + (3/10)(7/4) = 231/100 (next 6).
- 13, u 0 or 1: (13/20)(153/50) + (1/20)(14/5) + (6/20)(2) = 2729/1000 (next 2).   1, u 1: (13/20)(231/100) + (1/20)(41/20) + (6/20)(5/4) = 1979/1000 (next 2).
- 1, u 0: (12/20)(2729/1000) + (8/20)(3/2) = 11187/5000 (next 3).
- Start: (6/20)(11187/5000) + (6/20)(1979/1000) + (8/20)(3/4) = 39123/25000 = 1.56492.
So ADAPT >= 39123/25000; the dynamic program over all states (exact_gap.py) shows equality, which the lower bound does not need.
Fixed sets: ALG = 3/4. The value (sum of v) Pr(fit) of all 63 sets, 4 decimals (all exact values are at most 3/4):
 1 .7500; 2 .5000; 3 .7500; 4 .5000; 5 .4000; 6 .5000; 12 .7500; 13 .7500; 14 .7500; 15 .6900; 16 .7500; 23 .7500; 24 .7000; 25 .6300; 26 .6850; 34 .7500; 35 .6900; 36 .7500;
 45 .6750; 46 .7000; 56 .6300; 123 .6210; 124 .7350; 125 .6930; 126 .7193; 134 .7200; 135 .6840; 136 .7200; 145 .7425; 146 .7350; 156 .6930; 234 .7350; 235 .6930; 236 .7193;
 245 .7350; 246 .7219; 256 .6860; 345 .7425; 346 .7350; 356 .6930; 456 .7350; 1234 .6248; 1235 .6048; 1236 .5361; 1245 .6773; 1246 .6497; 1256 .6321; 1345 .6480; 1346 .6300;
 1356 .6048; 1456 .6773; 2345 .6773; 2346 .6497; 2356 .6321; 2456 .6484; 3456 .6773; 12345 .5302; 12346 .4634; 12356 .5116; 12456 .5426; 13456 .5481; 23456 .5426; 123456 .2262.
Hence the gap is at least (39123/25000)/(3/4) = 13041/6250 > 2.086.

### 11.3 The instance with 2.105
| item | value | law of 12 S (13 means larger than the capacity) |
|---|---|---|
| 1 | 73798/10^5 | (0: 30565, 1: 29248, 12: 40187)/100000 |
| 2 | 49598/10^5 | (1: 67995, 2: 64, 3: 2873, 6: 171, 8: 786, 11: 28101, 13: 9)/99999 |
| 3 | 73720/10^5 | (0: 4817, 1: 55035, 12: 40149)/100001 |
| 4 | 48764/10^5 | (2: 299, 3: 73936, 8: 25765)/100000 |
| 5 | 41792/10^5 | (4: 77, 5: 99923)/100000 |
| 6 | 49586/10^5 | (2: 70935, 10: 29065)/100000 |

ADAPT = 1471471242477632068566971/946969696875000000000000 = 1.553874 (the policy of 11.1 has this value, and the dynamic program over all states gives the same).
ALG = 93182965317/126262626250 = 0.738009, reached only by the set {2,3}: value 12331800/10^7 = 1.23318, fit probability 0.598460.
Ratio = 1471471242477632068566971/698872239877500000000000 = 2.105493... > 2.105. So the adaptivity gap is at least 2.105.
Policy values in the states where an item is inserted; in every other state the policy stops with the sum of the inserted values (each line follows from the lines above it):
| inserted | used: value | next |
|---|---|---|
| 12346 | 5, 6, 7: 3.372580 | 5 |
| 1246 | 6, 7: 2.635380 | 5 |
| 1234 | 5, 6, 7: 2.876720 | 5 |
| 124 | 5, 6, 7: 2.139520 | 5 |
| 1236 | 3, 4: 3.264903 | 4 |
| 126 | 4: 2.527703 | 4 |
| 123 | 6, 7: 2.389080 | 5 |
| 123 | 3, 4: 2.769043 | 4 |
| 123 | 1, 2: 3.032998 | 6 |
| 12 | 9: 1.278030 (overflow if item 4 has size 8) | 4 |
| 12 | 7: 1.651880 | 5 |
| 12 | 3, 4: 2.031843 | 4 |
| 12 | 2: 2.295798 | 6 |
| 13 | 0: 2.717304; 1: 2.717135 | 2 |
| 1 | 1: 1.980348 | 2 |
| 1 | 0: 2.218516 | 3 |
| none | 0: 1.553874 | 1 |

Best fixed sets: 23 .738009; 245 .738007; 246 .738005; 36 .738004; 12 .738002; 16 .737997; 1 .737980; 456 .737968; 234 .737878; 124 .737739; 13 .737680; 3 .737200. The other 51 sets are
at most .733084; the script prints all 63 and asserts the maximum.

### 11.4 The best instance: eight items, ratio above 2.211
Sizes are in 24ths (capacity 24, a total of 24 fits); all data are multiples of 1/1000.
| item | value | law of 24 S |
|---|---|---|
| 1 | 0.274 | 2: 0.711, 22: 0.289 |
| 2 and 3 | 0.409 each | 1: 0.609, 24: 0.391 |
| 4 | 0.416 | 0: 0.351, 1: 0.254, 24: 0.395 |
| 5 | 0.271 | 6: 0.716, 15: 0.284 |
| 6 | 0.274 | 1: 0.714, 23: 0.286 |
| 7 | 0.274 | 3: 0.713, 19: 0.287 |
| 8 | 0.271 | 10: 1 |

ALG = 8349/20000 = 0.417450, the maximum over all 255 sets, reached by {1,4}, {4,6} and {4,7}; for {1,4} the value is 0.690 and the set fits exactly if item 4 is not of size 24, so 0.690 * 0.605.
ADAPT = 115379263932529739231/125000000000000000000 = 0.923034, by the dynamic program over all pairs (inserted set, used size) in exact fractions.
Ratio = 115379263932529739231/52181250000000000000 = 2.211125 > 2.211. So the adaptivity gap is at least 2.211.
(With longer fractions the ratio 2.212911 is reached; this was computed exactly by two separate programs.)

### 11.5 Remarks (open, not proved)
- In 11.3 Phi(1) = 1.6665, ADAPT/Phi(1) = 0.932 and ALG/Phi(1) = 0.443, so the instance is far from the extremal cases of Theorem 1 and of Theorem 5.
- Structure: each large size fills the capacity almost exactly after the small sizes of the items before it. In a fixed set two large sizes, or a large one and the small offsets of
  other items, overflow. Item 3 is used only if item 1 left no offset. In the family behind the earlier bound 2 (2602.24042v2, Theorem 8) there is no such branch. Whether longer
  chains of this kind on finer grids give a larger ratio, and which supremum they reach, is open. The instance was found by a computer search and no optimality is claimed.
