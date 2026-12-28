# Small jobs first in the M/G/1 queue: the exact price of ignoring the remaining size

[proved] = complete proof below; [known] = quoted, with source.
Numbers in brackets refer to the list at the end. "Increasing" means nondecreasing.

## 0. Results in one place

Let L = ln(1/(1-rho)) and g(l) = (e^l - 1 + l) / (2 sinh l) for l > 0. Let l* = 1.45252 be the positive root of e^l - 1 = l cosh l.

- Theorem 1 [proved]. Among all policies that do not see future arrivals, never let a started job be overtaken except by later, smaller arrivals, and that never work on more remaining
  size than the original size of a waiting job, PSJF has the largest mean response time. This holds for every size law and every load. The whole class SMART
  of [1] is covered when the size law is continuous.
- Theorem 2 [proved]. For every load rho in (0,1), the supremum over all size laws of E[T_PSJF]/E[T_SRPT] is R(rho) = max over n = 1, 2, 3, ... of g(L/n).
  For rho <= 1 - e^-2 = 0.8647 it is g(L) = [rho/(1-rho) + L] / [2 rho + rho^2/(1-rho)].
- Theorem 3 [proved]. sup over all laws and loads = c* = g(l*) = (l*/2) coth(l*/2) = 1.169930298..., reached in the limit by nearly equal sizes at load
  1 - e^-l* = 0.76602. By Theorem 1 every SMART policy is within c* of SRPT under continuous laws (also with knowledge of the future, Corollary 7(d)), and no smaller constant holds for the whole class.
  Before: 3/2 for PSJF and 2 for SMART [1, Theorem 5.1]. See Section 1 for the sense in which 2 was called tight.
- Corollary 4 [proved]. PSJF with size estimates in [beta s, alpha s], equal estimates ordered by independent labels, is within c* alpha/beta of SRPT, for every law. The step from PSJF to PSJF with estimates is [2, Theorem 9.1(a)] for joint densities; a short proof for every law is given here. Before: 1.5 alpha/beta [2, Theorem 9.1(b)]. Upper bound only, not claimed to be tight.
- Theorem 5 [proved]. For Pareto sizes with index alpha in (1,2) the ratio PSJF/SRPT tends to alpha(3-alpha)/2 as rho -> 1. The largest value is 9/8, at alpha = 3/2.
  The SRPT part of this limit is known [6, Theorem 4]; the PSJF part and the ratio are new.
- Theorem 6 [proved]. On every arrival sequence and at every time, no policy with (A) and (B) has more jobs in the system than PSJF (sizes different, or the tie rule (A+)). Section 10.

## 1. Model

Jobs arrive in a Poisson process of rate lambda at one server of speed 1. Sizes S are independent copies of a positive random variable with finite mean, and
rho = lambda E[S] lies in (0,1). E[S^2] may be infinite. Service can be interrupted and resumed without loss. The size is known on arrival.

Labels. Each job also gets an independent label U, uniform on (0,1). Jobs are compared by (size, label) in lexicographic order; write a < b in this order as
"a before b". If the law of S is continuous, labels almost surely play no role. They give a clean treatment of ties; Remark 3.3 says what happens for other tie rules.

Notation for a job j: arrival time a_j, size s_j, label u_j, remaining size q_j(t).

Policies. A policy serves one job at a time and never idles when a job is present. What it does at time t may depend on everything that happened up to t and
on extra independent randomness, but not on future arrivals. Two conditions will be used:

(A) If job b is in service at time t, then every other job j in the system has s_j >= q_b(t).
(B) If job b is in service at time t and another job c in the system has received service before t, then b arrived no earlier than the end of the last
    period in which c was served, and b is before c.

By (B) a job in service can lose the server only at an arrival instant.

PSJF serves the job that is first in the order (size, label). SRPT serves a job with the smallest remaining size, ties broken in any way.

Lemma 1.1 [proved]. PSJF and SRPT satisfy (A) and (B), for every law. If the law of S is continuous, every policy of the class SMART of
[1, Definition 3.1] satisfies (A) and (B) almost surely.
Proof. PSJF. If b is served, then s_j >= s_b >= q_b(t) for each other j. If c has been served before and b is served at t while c is present, then b is before c, so b
was not present when c was last served.
SRPT. If b is served, then s_j >= q_j(t) >= q_b(t). Let c have been served before t, last up to time v, and let b be served at t while c is present. If b had been present
during a part of c's last service period, then q_c <= q_b there; q_c decreases strictly in that period while q_b is constant, so q_c(v) < q_b(v). As long as neither is
served this stays true, so SRPT cannot choose b before c. So b arrived at v or later. At the first moment t1 at which b is served, c is present, and s_b = q_b(t1) <= q_c(t1) < s_c.
So b is before c.
SMART. In [1], "a has priority over b" means that b is never served while a is in the system. The Bias Property says: if q_b > s_a then a has priority over b. That is
(A). The Consistency Property says: if a is ever served while b is in the system, then from then on a has priority over b. If c was served before t and b is served at t with
c present, then b was not present while c was served, so b arrived no earlier than the end of c's last service period. At the first moment t1 at which b is served, q_b(t1) = s_b,
and c is present; by the Bias Property s_b <= s_c. Equality has probability 0 for a continuous law, so b is before c. QED

Two remarks on the class SMART. First, [1, Definition 3.1] does not exclude knowledge of future arrivals; its text allows decisions based on "system state information, randomization, or even arbitrarily". That a policy does not see future arrivals is therefore an
additional assumption here; it is used in the first of the three facts after (2.5), so in (2.6), and in Steps 2 and 3 of the proof of Theorem 1(c). Second, [1, Section 1] assumes "a differentiable service distribution having finite variance", so its bound 2 is stated for laws without ties. The later texts [5, Remark 4.1] and [7, after Theorem 4.5]
call the factor 2 tight, and their example has exactly equal sizes with last-come-first-served ties. Theorem 3 shows that the factor 2 needs ties: for continuous laws the sharp constant is c* = 1.16993, however close the sizes are.

Mean response time. A busy period starts when a job arrives at an empty system, at time 0 say, and ends at the time beta at which the system is empty again. Because the server
never idles, beta and the number N of jobs served do not depend on the policy; beta is finite almost surely, and nu := E[N] = 1/(1-rho). For a policy P let N_P(t) be the number of jobs in the
system. The sum of the response times of the jobs of the busy period is the integral of N_P over [0, beta]. We put

  E[T_P] = (1/nu) E int_0^beta N_P(t) dt.

For a policy that treats all busy periods alike this is the usual mean response time (renewal reward theorem). If a policy changes its rule from one busy period to the next,
as SMART allows, all statements below hold for each busy period, conditionally on the past, and therefore for the expected sum of response times over any number of busy periods.

## 2. The three formulas

Load as the variable. For x > 0 let rho(x) = lambda E[S; S <= x]. For v in (0,rho) let x(v) = inf{y : rho(y) >= v}. The function x is positive and increasing, x(v) <= y holds exactly when
v <= rho(y), and for every h >= 0

  (2.1)  lambda E[S h(S)] = int_0^rho h(x(v)) dv.

For a job (s,u) let V(s,u) = lambda E[S; (S,U) before (s,u)], the load of the jobs before it. Then lambda E[S h(V(S,U))] = int_0^rho h(v) dv for h >= 0, since V is the distribution function
of the measure lambda s F(ds) du along a linear order without atoms. Also x(V(s,u)) = s for almost every (s,u) with respect to this measure.

For 0 < v < w < rho let k(v,w) = x(v)/x(w), which lies in (0,1]. Define

  (2.2)  A(x) = L + (1/2) iint_{v<w} k(v,w) (1-w)^-2 dv dw,
  (2.3)  B(x) = L + (1/2) iint_{v<w} k(v,w) [ (1-w)^-2 - (1-v)^-2 ] dv dw.

Both are finite since k <= 1 and rho < 1.

Theorem 1 [proved]. For every law of S and every load rho < 1:
(a) lambda E[T_SRPT] = B(x);
(b) lambda E[T_PSJF] = A(x);
(c) lambda E[T_P] <= A(x) for every policy P with (A) and (B).
So E[T_SRPT] <= E[T_P] <= E[T_PSJF] for each such P. (The left inequality is the known optimality of SRPT [3].)

Remark. For continuous laws (a) and (b) are the classical formulas [4], [1, Section 2], and the difference A - B, half the integral of k(v,w)(1-v)^-2, is
the quantity E[W_2] of [1, Theorem 5.6] in the variable v. New are the form (2.2), (2.3) with one common factor k, and part (c).

### Proof of (b)
Take a job with (size, label) = (s,u) and put v = V(s,u). Jobs that are not before it never delay it. The jobs before it form an M/G/1 queue of load v < 1 with bounded sizes that is
not affected by the others. By PASTA and the Pollaczek-Khinchine formula, the arriving job finds a mean amount lambda E[S^2; (S,U) before (s,u)] / (2(1-v)) of their work. It leaves when this work, its own
size s, and all work of jobs before it that arrive in the meantime are done. This is a busy period started by the amount "work found + s", so its mean length is the mean of that amount divided by 1-v.
By (2.1) in its version for V, lambda E[S^2; before (s,u)] = int_0^v x(z) dz. Hence, with lambda E[f(S,U)] = lambda E[S f(S,U)/S],

  lambda E[T_PSJF] = int_0^rho (1/x(w)) [ int_0^w x(v)dv / (2(1-w)^2) + x(w)/(1-w) ] dw = A(x).   QED

### Relevant work
For r > 0 let W_r(t) be the sum of q_j(t) over all jobs j in the system with q_j(t) <= r. A job with remaining size q contributes int_q^infinity q r^-2 dr = 1 to int_0^infinity W_r(t) r^-2 dr. So for each t

  (2.4)  N_P(t) = int_0^infinity W_r(t) r^-2 dr.

(This identity is known; see [2, Proposition 5.3] and the references there.) Everything below holds for almost every r, which is enough because of (2.4). Let D_r(t) = 1 if the job in service at t has remaining size
at most r, and 0 otherwise. For a job b with s_b > r let e_b be the time at which its remaining size reaches r. The function t -> W_r(t) starts at 0 and changes as follows: it jumps up by s_j when a job with s_j <= r arrives;
it jumps up by r at each time e_b; between jumps its slope is -D_r(t). Let W_r(t-) be the left limit. For almost every r, almost surely no arrival happens at a time e_b (each path has countably many
arrival times, and each arrival time equals e_b(r) for at most one r per job b). The square changes by s^2 + 2 s W_r(t-) at a jump of size s, so for tau_n = min(beta, n)

  (2.5)  (1/2) W_r(tau_n)^2 = sum_{j: a_j <= tau_n, s_j <= r} [ s_j^2/2 + s_j W_r(a_j-) ] + sum_{b: s_b > r, e_b <= tau_n} [ r^2/2 + r W_r(e_b-) ] - int_0^{tau_n} D_r W_r dt.

Take expectations. All terms are integrable, because W_r(t) <= r (1 + number of arrivals up to time n) for t <= n. Three facts:
- After time 0 arrivals are Poisson and independent of the past, and W_r(t-) and the event {t <= tau_n} are determined by the past. So E sum s_j W_r(a_j-) 1(s_j <= r) = rho(r) E int_0^{tau_n} W_r dt. (The job that arrives at time 0 finds W_r = 0.)
- N is a stopping time for the sequence of jobs, so by Wald's identity E sum_{j in busy period} f(s_j,u_j) = nu E f(S,U) for f >= 0. The sums in (2.5) that stop at tau_n are at most the full ones.
- int D_r W_r = int W_r - int (1-D_r) W_r.
Put J_r = E[ sum_{b: s_b > r} r W_r(e_b-) + int_0^beta (1-D_r) W_r dt ], a sum of nonnegative terms. Since the left side of (2.5) is nonnegative, after n -> infinity (monotone convergence)

  (2.6)  (1-rho(r)) E int_0^beta W_r dt <= (nu/2) ( E[S^2; S <= r] + r^2 P(S > r) ) + J_r.    (every policy)

### Proof of (a)
Under SRPT, if the job b in service has q_b > r, then all jobs have remaining size > r, so W_r = 0. So (1-D_r) W_r = 0, W_r(e_b-) = 0 and J_r = 0. We need equality in (2.6), that is, E[W_r(tau_n)^2] -> 0.
Let W_r(t) > 0 and let z be the last time up to t with W_r(z-) = 0. In (z,t] we have W_r > 0, so D_r = 1: no job enters at a time e_b, and W_r falls at rate 1 between arrivals of sizes <= r. At time z there is
one jump of at most r. So W_r(t) <= r + sup_{y<=t} [ X(y,t) - (t-y) ], where X(y,t) is the total size of the arrivals in (y,t] with size <= r. By time reversal the supremum is stochastically at most
sup_{y>=0} [ X(0,y) - y ]. That is the supremum of a compound Poisson process with bounded jumps and drift rho(r) - 1 < 0, so it has finite moments of all orders. So E[W_r(n)^4] <= C for all n. As W_r(tau_n) = 0 if beta <= n,
the Cauchy-Schwarz inequality gives E[W_r(tau_n)^2] <= (C P(beta > n))^{1/2} -> 0. The three facts above, now with n -> infinity in each term of (2.5), give

  (2.7)  E int_0^beta W_r dt = (nu/2) ( E[S^2; S <= r] + r^2 P(S > r) ) / (1-rho(r))    (SRPT).

By (2.4), lambda E[T_SRPT] = (1/2) int_0^infinity [ m(r)/r^2 + lambda P(S > r) ] / (1-rho(r)) dr with m(r) = lambda E[S^2; S <= r] = int_0^rho x(v) 1(x(v) <= r) dv. Two computations finish the proof. Both use

  (2.8)  1/(1-rho(r)) = 1 + int_0^rho 1(x(w) <= r) (1-w)^-2 dw

(as w <= rho(r) means x(w) <= r), Tonelli's theorem, and int_0^rho (rho-w)(1-w)^-2 dw = L - rho.
 I_1 := int_0^infinity m(r) r^-2 (1-rho(r))^-1 dr = int_0^rho x(v) (1/x(v)) dv + iint x(v) (1-w)^-2 / max(x(v),x(w)) dv dw. The first term is rho. In the double integral the part v > w is int (rho-w)(1-w)^-2 dw = L - rho, and in the part v < w
 the quotient is k(v,w). So I_1 = L + iint_{v<w} k(v,w) (1-w)^-2.
 I_2 := int_0^infinity lambda P(S > r) (1-rho(r))^-1 dr, with lambda P(S > r) = int_0^rho 1(x(w) > r) dw/x(w). So I_2 = int_0^rho dw + iint (1-v)^-2 (1/x(w)) |{r : x(v) <= r < x(w)}| dv dw (the names v and w are exchanged in (2.8))
 = rho + iint_{v<w} (1-v)^-2 (1 - k(v,w)) dv dw = rho + (L - rho) - iint_{v<w} k(v,w) (1-v)^-2.
Then (I_1 + I_2)/2 = B(x).   QED

### Proof of (c)
Let P satisfy (A) and (B). Fix r outside the null set mentioned before (2.5). For a job b with s_b > r let H_b be the sum of q_c(a_b) over all jobs c that are in the system when b arrives, have received service before a_b, have q_c(a_b) <= r, and are such that b is before c.
For such c we have s_c >= s_b > r.

Step 1: J_r <= E sum_{b: s_b > r} s_b H_b. Let b be in service at time t with q_b(t) > r, and let j be another job in the system with q_j(t) <= r. By (A), s_j >= q_b(t) > r >= q_j(t), so j has been served before t. By (B), b arrived no earlier than the end of
j's last service period, and b is before j. So j was in the system at a_b, q_j(a_b) = q_j(t), and j is counted in H_b. Therefore W_r(t) <= H_b. Letting t increase to e_b gives W_r(e_b-) <= H_b. While b is served with q_b > r it uses exactly s_b - r units of time. So the
contribution of b to the random variable in J_r is at most (s_b - r) H_b + r H_b = s_b H_b.

Step 2: exchange of the roles of b and c. For a job c with s_c > r let K_c be the integral of q_c(t) over all times t at which c is in the system with q_c(t) <= r. Such a c has been served before. An arrival b at time t sees the past, and its
(size, label) is independent of it. So by the Poisson property

  E sum_{b: s_b > r} s_b H_b = lambda E int_0^beta sum_c q_c(t) 1(c in the system, q_c(t) <= r < s_c) E'[ S; S > r, (S,U) before c ] dt = E sum_{c: s_c > r} K_c ( V(c) - rho(r) ),

where E' is the mean over the new job only and V(c) = V(s_c,u_c). (As s_c > r, all sizes <= r are before c.) The job that starts the busy period has H_b = 0.

Step 3: E[K_c | past up to e_c] <= r^2 / (2(1-V(c))). Let d_c be the completion time of c, let M > 0, and tau = min(d_c, e_c + M). While c is served in (e_c, d_c), q_c falls at rate 1 from r to 0; this gives the contribution r^2/2 to K_c. Let t in (e_c, d_c) be a time at which c is not
served. The server is busy, with b say. By (B), b is before c and arrived no earlier than the end of c's last service period, so a_b >= e_c and q_c(t) = q_c(a_b). By (B) again, b is not served at any time after c has resumed service while c is in the system. So all the time that b is
served while c waits belongs to one single waiting period of c, with q_c = q_c(a_b) throughout, and it is at most s_b. Hence

  int_{e_c}^tau q_c dt <= r^2/2 + sum over b before c with a_b in (e_c, tau) of s_b q_c(a_b)

(for almost every r no arrival happens exactly at e_c). The arrivals after e_c are Poisson and independent of the past up to e_c. So the conditional expectation Y of the left side, which is at most rM, satisfies Y <= r^2/2 + V(c) Y. As V(c) <= rho < 1, Y <= r^2/(2(1-V(c))).
Let M -> infinity.

Step 4. By Steps 1 to 3 and Wald's identity, J_r <= (nu r^2/2) E[ (V(S,U) - rho(r)) / (1 - V(S,U)); S > r ]. Now 1 + (V - rho(r))/(1-V) = (1-rho(r))/(1-V). So (2.6) gives

  E int_0^beta W_r dt <= (nu/2) { E[S^2; S <= r]/(1-rho(r)) + r^2 E[ 1/(1-V(S,U)); S > r ] }.

By (2.4), lambda E[T_P] <= (1/2) I_1 + (1/2) int_0^infinity lambda E[ 1/(1-V(S,U)); S > r ] dr = (1/2) I_1 + (1/2) lambda E[ S/(1-V(S,U)) ] = (1/2) I_1 + (1/2) int_0^rho dv/(1-v) = (1/2)(I_1 + L) = A(x).   QED

## 3. Remarks on Theorem 1

3.1 [proved]. The proof gives more: for almost every r the mean of the relevant work W_r under P is at most the bound in Step 4, not only its integral over r.
3.2. The Transitivity Property of [1] is not used, so the class in Theorem 1 is wider than SMART. For continuous laws it contains SRPT, PSJF, the rule "remaining size times original size" [1, Section 3], and rules that change over time or toss coins.
3.3 Ties [proved]. Condition (B) says how ties must be broken: a started job is not overtaken by a later job of the same size, unless the label says so. PSJF with ties served in order of arrival also satisfies (A) and (B): a job that overtakes a started one is strictly smaller. So Theorem 1(c)
and the upper bounds in Theorems 2 and 3 hold for it, for every law, and the suprema are the same, because continuous laws approach them. The equality in Theorem 1(b) is for ties broken by labels. Last-come-first-served ties are not covered. For equal sizes and preemptive last-come-first-served order the mean response time is E[S]/(1-rho), and SRPT has E[S] (1-rho/2)/(1-rho), so the ratio is 2/(2-rho), which tends to 2. This example is in [5, Remark 4.1]; it shows that
the factor 2 of [1, Theorem 5.1] cannot be improved for laws with atoms if ties are free. By Theorem 3 below, 2 is due to exact ties only: for continuous laws the constant is c*.

## 4. The variational lemma

Lemma 4.1 [proved]. Let rho < 1 and let G be a bounded measurable function on {0 < v < w < rho}. For an increasing x: (0,rho) -> (0,infinity) put Phi(x) = iint_{v<w} G(v,w) x(v)/x(w) dv dw. Then the infimum of Phi over all such x equals the infimum of

  sum_{i=1..m} iint_{p_{i-1} < v < w < p_i} G(v,w) dv dw    over all m >= 1 and all partitions 0 = p_0 < p_1 < ... < p_m = rho.

Proof. "<=": given a partition, let x = eps^-i on (p_{i-1}, p_i). Then x(v)/x(w) = 1 if v < w lie in the same cell, and it is at most eps otherwise. Let eps -> 0.
">=": let x be given. For n >= 1 divide (0,rho) into n cells of equal length and let x_n be constant on each cell, equal to the value of x at the midpoint of the cell. x_n is positive and increasing, and x_n(v) -> x(v) at every point of
continuity of x, so at all but countably many v. By dominated convergence (0 < x_n(v)/x_n(w) <= 1 and G is bounded) Phi(x_n) -> Phi(x). So it is enough to treat an x that is constant on cells C_1, ..., C_n, with values x_1 <= ... <= x_n. Put t_i = x_i/x_{i+1} in (0,1]. Then

  Phi(x) = sum_i G_ii + sum_{i<j} G_ij t_i t_{i+1} ... t_{j-1},    G_ij = integral of G over {v in C_i, w in C_j, v < w}.

Each t_i occurs in each product at most once, so this polynomial is affine in each variable t_i when the others are fixed. Replace t_1, ..., t_{n-1} one after the other by 0 or by 1, whichever does not increase the value. The result is the value at a point of {0,1}^{n-1}, and it is at most Phi(x). At
such a point the product t_i...t_{j-1} is 1 if there is no zero between cell i and cell j, and 0 otherwise. So the value is the sum in the lemma for the partition that is cut where t_i = 0. QED

## 5. The constant

Lemma 5.1 [proved]. For a block 0 <= p < q <= rho put l = ln((1-p)/(1-q)). Then
 l + (1/2) iint_{p<v<w<q} (1-w)^-2 = (e^l - 1 + l)/2 and l + (1/2) iint_{p<v<w<q} [(1-w)^-2 - (1-v)^-2] = sinh l.
Proof. int_p^q (w-p)(1-w)^-2 dw = int_p^q [(1-p)(1-w)^-2 - (1-w)^-1] dw = (1-p)/(1-q) - 1 - l = e^l - 1 - l, and
int_p^q (q-v)(1-v)^-2 dv = int_p^q [(1-v)^-1 - (1-q)(1-v)^-2] dv = l - 1 + (1-q)/(1-p) = l - 1 + e^-l. Insert both. QED

Lemma 5.2 [proved]. For every load rho, with L = ln(1/(1-rho)),

  sup over laws of E[T_PSJF]/E[T_SRPT] = sup { [sum_i (e^{l_i} - 1 + l_i)/2] / [sum_i sinh l_i] : m >= 1, l_i > 0, l_1 + ... + l_m = L }.

The supremum on the left does not change if only continuous laws are allowed.
Proof. For c > 0, c B(x) - A(x) = (c-1) L + iint_{v<w} G k with G(v,w) = [ (c-1)(1-w)^-2 - c (1-v)^-2 ]/2, bounded. A partition of (0,rho) gives l_i = ln((1-p_{i-1})/(1-p_i)) with sum L, and every such vector arises from a partition. By Lemmas 4.1 and 5.1 the infimum over x of c B - A is the
infimum over these vectors of sum_i [ c sinh l_i - (e^{l_i}-1+l_i)/2 ]. If c is an upper bound for all quotients on the right, this infimum is >= 0, so A(x) <= c B(x) for every x,
in particular for the x of every law; by Theorem 1 the left side is at most the right side. Conversely, for a given partition and small eps > 0 let the size be uniform on [eps^-i, eps^-i (1+eps)] with
probability proportional to the arrival rate (p_i - p_{i-1})/(eps^-i (1+eps/2)), i = 1..m. This is a law with a density (continuous), group i has load p_i - p_{i-1}, k >= 1/(1+eps) inside blocks and k <= eps(1+eps) between blocks. By (2.2), (2.3), Theorem 1 and Lemma 5.1 the ratio of the means tends to the quotient on
the right as eps -> 0. QED

Lemma 5.3 [proved]. g(l) = (e^l-1+l)/(2 sinh l) extends by g(0) = 1, is strictly increasing on [0,l*] and strictly decreasing on [l*,infinity), where l* is the only positive root of e^l - 1 = l cosh l. Its maximum is c* = (l*/2) coth(l*/2). Numerically l* = 1.452519152, c* = 1.169930298, 1 - e^-l* = 0.766019886.
Proof. Since e^l = cosh l + sinh l, g(l) = 1/2 + (cosh l - 1 + l)/(2 sinh l). The derivative of (cosh l - 1 + l)/sinh l has the sign of (sinh l + 1) sinh l - (cosh l - 1 + l) cosh l = e^l - 1 - l cosh l = cosh l * phi(l), with phi(l) = (e^l - 1)/cosh l - l. Here phi(0) = 0 and
phi'(l) = (1 + sinh l)/cosh^2 l - 1 = sinh l (1 - sinh l)/cosh^2 l, because e^l cosh l - (e^l - 1) sinh l = 1 + sinh l. So phi increases while sinh l < 1 and decreases afterwards, to -infinity. So phi has exactly one positive zero l*, it is positive before and negative after. At l*,
e^l - 1 + l = l (1 + cosh l), and (1 + cosh l)/sinh l = coth(l/2). QED

Theorem 3 [proved]. For every size law and every load, E[T_PSJF] <= c* E[T_SRPT], and c* cannot be replaced by a smaller number, not even for continuous laws. The upper bound E[T_P] <= c* E[T_SRPT] holds for every policy P with (A) and (B), in particular for every SMART policy under continuous laws, and c* is the smallest constant that is valid for all policies of this class.
Proof. Upper bound: every quotient in Lemma 5.2 is a weighted mean of the numbers g(l_i) with weights sinh l_i, so it is at most c*. For the other policies use Theorem 1(c). Lower bound: one block with L = l* in Lemma 5.2, that is, nearly equal sizes at load 1 - e^-l*; PSJF belongs to SMART. QED

## 6. The ratio as a function of the load

Theorem 2 [proved]. For every rho in (0,1) the supremum of E[T_PSJF]/E[T_SRPT] over all size laws is R(rho) = max_{n>=1} g(L/n), L = ln(1/(1-rho)). Moreover:
(i) the maximum is attained at n = floor(L/l*) or n = ceil(L/l*) (n >= 1);
(ii) R(rho) = g(L) if and only if L <= 2, that is rho <= 1 - e^-2; at L = 2 the value is e^2/(e^2-1) = 1.15652 = 1/rho;
(iii) e^2/(e^2-1) <= R(rho) <= c* for all rho >= 1 - 1/e = 0.632; R(rho) = c* if and only if L is a multiple of l*; R(rho) -> c* as rho -> 1.
For L <= 2 the supremum is attained by equal sizes with ties broken by random labels.
Proof. Let R be the supremum. By Lemma 5.2 with n blocks of length L/n, R >= g(L/n) for all n; in particular R >= g(L) > 1. Let 1 < c < R and f(l) = c sinh l - (e^l - 1 + l)/2, so f(0) = 0. By Lemma 5.2 there are n and l_1, ..., l_n > 0 with sum L and f(l_1) + ... + f(l_n) < 0.
Keep this n, and consider F = f(l_1) + ... + f(l_n) on the compact set {l_i >= 0, sum l_i = L}. Its minimum is negative. We show that F has a minimiser in which all positive entries are equal. We have f''(l) = c sinh l - e^l/2 = [(c-1) e^l - c e^-l]/2, which is negative for l < v0 := (1/2) ln(c/(c-1)), zero at v0 and positive for l > v0. For two entries a and m-a with fixed sum m,

  (6.1)  f''(a) + f''(m-a) = 2 cosh(a - m/2) f''(m/2).

Among the minimisers of F choose one with the largest number of zero entries. Let a, b > 0 be two of its entries, m = a + b. If m < 2 v0, then by (6.1) f(a) + f(m-a) is strictly concave in a on [0,m], so it is smaller at an end point than at an interior point: contradiction. If m = 2 v0 it is affine in a, and symmetric, so constant,
and the end point gives a minimiser with one more zero: contradiction. So m > 2 v0, the function is strictly convex and symmetric about m/2, so a = b = m/2. Hence all positive entries are equal, and min F = min_{1<=j<=n} j f(L/j) = min_j j sinh(L/j) (c - g(L/j)). This is negative, so
g(L/j) > c for some j. As c < R was arbitrary, R = sup_j g(L/j). As g(L/j) -> 1 < g(L) for j -> infinity, the supremum is a maximum.
(i) follows from the monotonicity in Lemma 5.3.
(ii) For h > 0: e^{2h} - 1 + 2h - 2 cosh h (e^h - 1 + h) = 2(h-1)(1 - cosh h), since 2 e^h cosh h = e^{2h} + 1. Division by 2 sinh 2h = 4 sinh h cosh h gives g(2h) - g(h) = 2(h-1)(1-cosh h)/(2 sinh 2h). So g(L) >= g(L/2) if and only if L <= 2, with equality only at L = 2. If L > 2, then R >= g(L/2) > g(L).
If L <= l*, g is increasing on [0,L], so R = g(L). If l* < L <= 2, then L/j <= L/2 <= 1 < l* for j >= 2, so g(L/j) <= g(L/2) <= g(L). The value: g(1) = e/(2 sinh 1) = e^2/(e^2-1), and g(2) = g(1).
(iii) Upper bound and equality: Lemma 5.3. The lower bound for 1 <= L <= 2: g(1) = g(2) and l* is in (1,2), so g >= g(1) on [1,2]. For L > 2 let n be the integer with n < L <= n+1, so n >= 2. Then L/n lies in (1, (n+1)/n], a part of [1,2],
so R(rho) >= g(L/n) >= g(1). Limit: choose n = ceil(L/l*); L/n -> l*.
Attainment for L <= 2: for equal sizes x is constant, k = 1, and Theorem 1(a),(b) with Lemma 5.1 gives the ratio g(L). QED

Values: R(0.5) = 1.1288, R(0.7) = 1.1661, R(0.76602) = 1.16993, R(0.8647) = 1.1565, R(0.9) = 1.1643.

## 7. Consequences

Corollary 4 [proved]. Let a job of size s come with an estimate z in [beta s, alpha s], where 0 < beta <= alpha; the pairs (size, estimate) of different jobs are independent copies of one pair (S,Z) with any joint law. PSJF-E is PSJF with the estimate in place of the size:
it serves the job that is first in the order (estimate, label). Then, for every law and every load, E[T_PSJF-E] <= (alpha/beta) E[T_PSJF]. So E[T_PSJF-E] <= R(rho) (alpha/beta) E[T_SRPT] <= 1.16994 (alpha/beta) E[T_SRPT]. This is an upper bound only; it is not claimed to be tight.
The first inequality is [2, Theorem 9.1(a)], there for a joint density of size and estimate. Some rule for equal estimates is needed: if all estimates are equal and ties are served last-come-first-served, sizes close to each other give a ratio close to 2/(2-rho).
Proof of the first inequality. Let c = alpha/beta, let V = V(Z,U) be the load of the jobs before the given one in the order (estimate, label), and m(r), I_1 as in the proof of Theorem 1(a). By (2.4) and Little's law lambda E[T_PSJF-E] = int_0^infinity E[W_r] r^-2 dr in the stationary system.
A job of size s and estimate z with remaining size q <= r has z q/s <= alpha r. Fix r and split the jobs that count in W_r into two groups.
(i) Jobs with z <= alpha r. They contribute at most the work of all jobs with z <= alpha r. These jobs come before all others, so they form an M/G/1 queue of their own, and all of them have s <= z/beta <= c r. So the mean of their work is at most m(cr) / (2(1-rho(cr))).
The integral over r with the weight r^-2 is c I_1/2 (put y = c r).
(ii) Jobs with z > alpha r. Such a job contributes only while q <= q_0 := alpha r s/z < s. From the time at which q reaches q_0, each piece dq of its service takes the mean time dq/(1-V), because the jobs before it that arrive meanwhile are served first. So it contributes in the mean at most int_0^{q_0} q dq/(1-V) = q_0^2/(2(1-V)) to the time integral of W_r,
and these jobs contribute at most lambda E[ (alpha r S/Z)^2 / (2(1-V)); Z > alpha r ] to E[W_r]. The integral over r with the weight r^-2 is lambda E[ alpha S^2 / (2Z(1-V)) ] <= (c/2) lambda E[ S/(1-V) ] = (c/2) int_0^rho dv/(1-v) = c L/2, since S/Z <= 1/beta and V is the distribution function of the measure of load along an order without atoms.
The sum is c (I_1 + L)/2 = c A(x) = c lambda E[T_PSJF], as I_1 = L + iint_{v<w} k(v,w) (1-w)^-2. QED

Theorem 5 [proved]. Let P(S > s) = s^-alpha for s >= 1 with 1 < alpha < 2. Then E[T_PSJF]/E[T_SRPT] -> alpha(3-alpha)/2 as rho -> 1.
Proof. Here rho(s) = rho (1 - s^{-(alpha-1)}), so x(v) = (1-v/rho)^-G with G = 1/(alpha-1) > 1 and k(v,w) = ((rho-w)/(rho-v))^G. First, int_v^rho k(v,w) dw = (rho-v)/(G+1), so iint k (1-v)^-2 = (L-rho)/(G+1). Second, int_0^w (rho-v)^-G dv = [ (rho-w)^{1-G} - rho^{1-G} ]/(G-1), so
iint k (1-w)^-2 = (1/(G-1)) int_0^rho [ (rho-w) - rho^{1-G} (rho-w)^G ] (1-w)^-2 dw. The first part is (L-rho)/(G-1). The second is at most rho^{1-G}/(G-1) times int_0^1 (1-w)^{G-2} dw = 1/(G-1), so it stays bounded as rho -> 1. Division by L in (2.2), (2.3) gives the limit
[ 1 + 1/(2(G-1)) ] / [ 1 + 1/(2(G-1)) - 1/(2(G+1)) ] = (2G-1)(G+1)/(2G^2). Insert G = 1/(alpha-1): 2G-1 = (3-alpha)/(alpha-1), G+1 = alpha/(alpha-1). QED
The value 1.125 at alpha = 1.5 was observed in [2, footnote 6] as the largest ratio known there.
The SRPT part is known: [6, Theorem 4] gives E[T_SRPT] ~ E[S] ln(1/(1-rho)) / (alpha(2-alpha)) for all regularly varying tails with index in (1,2), which agrees with the denominator above. New are the PSJF part, E[T_PSJF] ~ E[S] ln(1/(1-rho)) (3-alpha)/(2(2-alpha)), and the ratio.

Known bounds in this notation [known]: since 0 < k <= 1, (2.2) and (2.3) give at once L <= lambda E[T_SRPT] <= sinh L and L <= lambda E[T_PSJF] <= (e^L - 1 + L)/2; these are the case K = 1 of [1, Theorems 5.4, 5.7, 5.8].

## 8. What is open
- More than one server. The formulas (2.2), (2.3) are for one server only.
- Laws with extra structure, for example decreasing density. The extremal laws here are nearly atomic, so the constant for such classes may be smaller; it is not determined here.
- Policies with inexact size information (the class epsilon-SMART of [5, Section 4.2]).

## 9. Checks by computer
The proofs do not depend on these programs.
- sim/check_formulas.py: Lemma 5.1, (6.1), the identities in Lemma 5.3 and Theorem 2 symbolically; c* by interval arithmetic; (2.2), (2.3) against the classical formulas for three continuous laws; 20000 random step functions against R(rho); Theorem 5.
- sim/check_policies.py: event simulation of SRPT, PSJF, "remaining times original size" and a policy that takes random choices allowed by (A) and (B); asserts Steps 1 and 3 of the proof of (c) on every path and compares means with (2.7) and Step 4 (200000 jobs per law).

Both programs finished without a failed assert. The simulation has a sampling error of about 1 percent, so it supports the order of the means but does not prove it; the steps on each path are checked up to rounding.

## 10. PSJF is the slowest on every arrival sequence

This section does not use Sections 2 to 7. There is no Poisson process, no load condition and no law of sizes: the arrival times and sizes are arbitrary fixed numbers. The policy may know the future.

### 10.1 Statement

Setting. Jobs j arrive at times a_j with sizes s_j > 0, finitely many in every bounded time interval; several jobs may arrive at the same time. One server of speed 1 serves one job at a time, is never idle when a job is present, and may interrupt
service without loss. Each period of service is an interval of positive length. The jobs are ordered by a strict total order "before" (written i < j below) such that s_i < s_j implies i < j. Ties between equal sizes are ordered in any fixed way, for example by labels or by arrival. PSJF always serves the job that is
first in this order. A job is called untouched at t if it has received no service before t. As in Section 1, q_j(t) is the remaining size. N_P(t) is the number of jobs in the system under P.

Conditions (A) and (B) are those of Section 1. We add a tie rule to (A):

(A+) Condition (A) holds, and if a job b is untouched when its service starts, then b is before every other untouched job present.

If all sizes are different, (A+) is the same as (A): for an untouched b, (A) gives s_b <= s_j for all j present.

Theorem 6 [proved]. For every arrival sequence, every policy P with (A+) and (B), and every time t: N_P(t) <= N_PSJF(t).
Equivalently, for each k the k-th completion under P is never later than the k-th completion under PSJF.

The two forms are equivalent because the number of completions up to t is the number of arrivals up to t minus the number of jobs present. As for Lemma 1.1, SMART policies satisfy (A) and (B) on every sequence with different sizes; that proof uses no probability, and no assumption about knowledge of the future.

### 10.2 List policies

Let the jobs present be kept in a list, and let the server always serve the first job of the list. The list changes as follows.
- Arrival: a new job a is put directly behind the last job j of the list with j < a, and at the front if there is no such job.
- Completion: the job is removed.
- Jump: at certain times a job c of the list may be moved to the front. This is allowed only if

  (J)  every job d ahead of c satisfies d < c and q_d >= q_c.

Without jumps the list is always sorted by "before", so the policy is PSJF.

Lemma 10.1 [proved]. Let P satisfy (A+) and (B). Then P is a list policy: keep the list as above and, whenever P serves a job c that is not at the front (c starts, or c keeps the server although a new job was put ahead of it), move c to the front. All these jumps satisfy (J). In each bounded time interval there are finitely many jumps, at most one at each instant.
Proof. By (B), if c is served up to time v and another job b is served from v on while c is present, then b arrived no earlier than v, and it is present at v; so v is the arrival time of b. So P changes the job in service only at arrivals and completions, and only then does the front of the list change. This gives the last sentence.
(*) If a job k is present while another job d is served, then k is not served afterwards as long as d is present. This is (B): a job served while d is present, d having been served before, arrived no earlier than the end of the last service period of d. In particular k stays in the system at least as long as d.
Invariant: (I) if d is ahead of e in the list and e < d, then there is a present job k, different from d, with k = e or k < e, such that d has been served at a time when k was present.
(I) is kept. Arrival of a: let a be put behind the last job j0 with j0 < a. If d is ahead of a and a < d, then d is not j0, d is ahead of j0 and j0 < a < d; (I) for (d,j0) gives k with k = j0 or k < j0, so k < a. If e is behind a, then a < e and nothing is claimed.
Completion: the job k that belongs to a remaining pair (d,e) is not removed before d, by (*). Jump of c to the front at time t: c is served from t on, so for each e behind c take k = e.
Proof of (J). Let c jump at time t, so P serves c from t on, and let d be ahead of c. Suppose c < d. Take k from (I) for the pair (d,c). If k = c, then c was present while d was served, and (*) says that c is not served afterwards as long as d is present, a contradiction. So k < c < d. By (B), c arrived
no earlier than the end of the last service period of d. By (*), k has not been served since it was present at a service of d, and it is still present. Had k been served before that, (B), applied to the service of d with the started job k present, would give d < k, a contradiction. So k is untouched up to t.
Let t0 <= t be the time at which c is served for the first time. Then t0 >= a_c, which is at least the end of the last service period of d; k arrived before that end and is present at t, so k is present and untouched at t0. So the untouched job c is started at t0 although the untouched job k < c is present. This contradicts (A+). Hence d < c.
If d had been served before t, (B) would give c < d. So d is untouched, and q_d(t) = s_d >= q_c(t) by (A). QED

Lemma 10.2 (fixed order after the last jump) [proved]. Suppose that at time tau, after the arrivals at tau have been put in, the list is l_1, ..., l_n, and that there are no jumps after tau. Let m_i be the first job among l_i, ..., l_n in the order "before". Define an order << on the jobs l_1, ..., l_n and all later arrivals:
l_i << l_j if i < j; a << a' if a < a', for later arrivals a, a'; a << l_i if a < m_i, and l_i << a otherwise. Then << is a total order, and at every time after tau the list is sorted by <<. So the policy is a preemptive priority policy with the fixed order <<.
Proof. For i < j we have m_i = m_j or m_i < m_j. With this, transitivity is checked in each case: a << l_i << l_j: a < m_i, so a < m_j. l_j << l_i << a: not a < m_i, so m_i < a, and m_j = m_i or m_j < m_i, so m_j < a. a << a' << l_i: a < a' < m_i. l_i << a << a': m_i < a < a'. a << l_i << a': a < m_i < a'. l_i << a << l_j: m_i < a < m_j,
so i < j. Now follow the list. Completions keep it sorted. As the first job is served, the jobs l_i leave in the order of their index, so those present are always l_i, ..., l_n for some i. Let a arrive. It is put behind the last present job j with j < a. We must show for each present x: x << a if and only if x or some job behind x is before a.
Let x = l_i. If l_i << a, then m_i < a, and m_i is x or behind x. If a job l_j with j >= i is before a, then m_i < a. If a later arrival a' behind l_i is before a, then l_i << a', so m_i < a' < a. Let x = a' be a later arrival. If a' << a, then a' < a. If l_j is behind a' and l_j < a, then a' < m_j, so a' < a. If a later arrival a'' is behind a' and a'' < a,
then a' < a'' < a. QED

### 10.3 One jump

Lemma 10.3 [proved]. At time tau let two systems X and Y contain the same jobs with the same remaining sizes. The list of X is (d_1, ..., d_k, c, e_1, ..., e_l) with k >= 1, and it satisfies (J) for c. The list of Y is (c, d_1, ..., d_k, e_1, ..., e_l). Afterwards both have the same arrivals and no jumps. Then N_Y(t) <= N_X(t) for all t >= tau.
Proof. Let q = q_c(tau) > 0. Let mu be the first of all jobs present at tau in the order "before", and nu the first of c, e_1, ..., e_l. Every d_i is before c, by (J). So the first job among d_i, ..., d_k, c, e_1, ..., e_l is the same as that among d_i, ..., d_k, e_1, ..., e_l. Hence the orders << of X and Y (Lemma 10.2) treat pairs without c in the same way. Later arrivals a are of three types:
H: a < mu. M: mu < a < nu. E: nu < a. Let M also contain d_1, ..., d_k and let E also contain e_1, ..., e_l. By Lemma 10.2 the priority order of X is H, M, c, E, and that of Y is H, c, M, E, with the same order inside each group.
(Check for c: in X, a << c iff a < nu; in Y, a << c iff a < mu.)

Each job of M needs at least q units of service, counted from tau: q_{d_i}(tau) >= q by (J). If a later arrival a lies in M, then mu is not one of c, e_1, ..., e_l, as otherwise nu = mu or nu < mu, against mu < a < nu. So mu = d_i for some i, and s_a >= s_{d_i} >= q_{d_i}(tau) >= q.

In both systems the jobs of H are served at the same times. The total work of H, M and c together is the same in both systems at each time, as this group has priority over E and the server is never idle. So also the jobs of E are served at the same times, in the same order, and it is enough to compare the numbers of jobs of the group G consisting of M and c.
The total work of G is the same in both systems at each time, and G is served at the same times. Let C be the completion time of c in Y. In Y, c is the first job of G, so G has received exactly q units of service between tau and C.

Times tau <= t < C. G has received less than q units. In Y all of it went to c. So all jobs of M that have arrived are present in Y, and c is present. In X, c is served only when no job of M is present. As d_1 needs at least q units, d_1 is present, and no job of M is completed. So c and all jobs of M that have arrived are present in X too. The numbers are equal.

Times t >= C. For j in M that has arrived let x_j(t), y_j(t) be the remaining sizes in X and Y (0 after completion), and let z(t) be the remaining size of c in X; z <= q. Sums are over M.
(1) sum y_j = sum x_j + z, since the work of G is the same and c is gone in Y.
(2) y_j >= x_j for all j. At time C the jobs of M are untouched since tau in Y, so this holds. A new job has x_j = y_j. Between two consecutive events (arrivals, completions in X or Y) each system serves one job. The difference y_k - x_k can decrease only if Y serves k. Then y_i = 0 for all i in M ahead of k in the priority order, so x_i = 0 for them by (2) up to then, and no job of H is present.
So X serves k if x_k > 0, and the difference stays constant; and if x_k = 0, then y_k >= x_k is clear.
(3) If Y serves k in M at some time u >= C, then x_i(t) = y_i(t) for all t >= u and all i in M ahead of k in the priority order. At time u no such job is present in Y, so by (2) none is present in X. From then on, the jobs of M ahead of k have in both systems priority over everything except H, so they evolve in the same way.
(4) At each time t >= C there is at most one j in M with y_j(t) > 0 = x_j(t). Suppose there are two, i and k, with i ahead of k. As y_i(t) > x_i(t), (3) says that Y has not served k between C and t. It has not served k between tau and C either. So y_k(t) is the full amount that k needs from tau (or from its arrival) on, which is at least q. By (2) all terms y_j - x_j are nonnegative, so
sum (y_j - x_j) >= y_k + y_i > q >= z(t). This contradicts (1).
By (2) and (4) the number of jobs of M present in Y is at most the number present in X, plus 1. If z(t) > 0, then c is present in X, so the number of jobs of G in X is at least that in Y. If z(t) = 0, then by (1) and (2) y_j = x_j for all j, and the numbers are equal. QED

### 10.4 Proof of Theorem 6

Fix t. Only finitely many jobs arrive up to t. By Lemma 10.1, P is a list policy with finitely many jumps up to t, at times tau_1 < ... < tau_m. For 0 <= i <= m let P_i be the list policy that makes the first i of these jumps and no others. P_{i-1} and P_i coincide with P up to tau_i, where P moves a job c to the front, with (J). If c is at the front already, it is no jump. So Lemma 10.3 applies at tau_i with X = P_{i-1} and Y = P_i:
N_{P_i}(t) <= N_{P_{i-1}}(t). P_m coincides with P up to t, and P_0 is PSJF. So N_P(t) <= N_PSJF(t). QED

Remark 10.4 [proved]. The proof shows that Theorem 6 holds for all list policies with jumps that satisfy (J), and that an additional jump at the end of a schedule never increases the number of jobs at any time. The number of jumps up to t is finite: by (J) a jump puts c ahead of at least one job d < c, and this pair cannot be exchanged back.

### 10.5 Consequences

Corollary 7 [proved]. Let P satisfy (A+) and (B); for example P is SMART and the sizes are different.
(a) For every arrival sequence and every t, N_SRPT(t) <= N_P(t) <= N_PSJF(t). (Left: known [3], for every policy.)
(b) For every busy period, the sum of the response times under P is at most that under PSJF.
(c) If arrivals and sizes are random, with any joint law (dependent, not stationary, any load) that is the same under both policies (so no closed systems, where completions trigger arrivals), then N_P(t) is stochastically at most N_PSJF(t) for each t, and the same holds for each time average. So the worst policy of the class is PSJF for every arrival process and not only on average.
(d) For Poisson arrivals and a continuous size law this contains Theorem 1(c), with no use of its Steps 1 to 4, and it removes the assumption of Section 1 that P does not see future arrivals. So the upper bounds c* and R(rho) of Theorems 2 and 3 hold also for SMART policies with knowledge of the future.
Proof. (a) is Theorem 6. (b): the sum of the response times is the integral of the number of jobs, and the busy period does not depend on the policy. (c): the order holds on every path. (d): different sizes have probability 1; integrate (a) over a busy period and use Theorem 1(b). QED

### 10.6 Two limits of the statement

Ties [proved]. (A) cannot replace (A+). Take three jobs: job 1 of size 6 arrives at time 0, job 2 of size 4 at time 4, job 3 of size 4 at time 5, with order 2 < 3 < 1. Let P serve job 1 in [0,5), job 3 in [5,9), job 1 in [9,10), job 2 in [10,14). (A): in [4,5) job 1 has at most 2 units left and s_2 = 4; when job 3 is served, s_1 = 6 and s_2 = 4 are at least q_3; in [9,10) q_1 <= 1.
(B): job 3 arrives at the end of a service period of job 1, and 3 < 1. So P satisfies (A) and (B). PSJF serves job 1 in [0,4), job 2 in [4,8), job 3 in [8,12), job 1 in [12,14). The first completions are at 9 and 8, so at time 8.5 P has three jobs and PSJF has two. Here P starts the untouched job 3 before the untouched job 2 of the same size, which (A+) excludes.
Theorem 1(c) is not affected: it holds for the mean, with labels that are independent of everything else, under (A) and (B) alone.

No constant holds for all arrival sequences [proved]. Theorem 6 compares the class with PSJF for all arrival sequences, but the ratio of PSJF to SRPT is unbounded over arrival sequences. Let n >= 2 and u = 3n^2. For j = 1..n let job j have size u + n - j + 1 and arrive when job j-1 has received all but one unit of its size under PSJF (job 1 at time 0). Each new job is smaller, so PSJF
interrupts, and at the time T0 at which job n has one unit left, PSJF has n jobs with one unit each. From T0 on let one job of size 1 arrive in each unit of time, D times. PSJF serves these first, so it has at least n+1 jobs during D units of time. SRPT: when job j+1 arrives, one job is present, with j units left (by induction), and j < u, so SRPT finishes it first. So at T0 one job with n units is present. As n >= 2,
SRPT serves each new job of size 1 at once and has two jobs at each time from T0 to T0 + D. After T0 + D both need only n more units. As D -> infinity the ratio of the total response times tends to (n+1)/2.
Examples of this kind are common in worst-case scheduling; nothing new is claimed here.
So the constant c* belongs to the Poisson model, not to the pair of policies alone.

### 10.7 Computer checks for this section
sim/check_paths.py, integer arithmetic. All assertions passed.
- 24000 random instances with 3 to 8 jobs, half of them with different sizes and half with possible ties; 17817 have a real choice. All schedules allowed by (A+) and (B) were listed (at most 3000 per instance), 113356 in total. Each is a list policy whose jumps satisfy (J), and none of the 162962 single jumps increases the number of jobs at any time.
- 96000 random list policies with 4 to 14 jobs and random legal jumps: the same. The jump count printed for this part includes moves of a job that is already at the front, which change nothing.
- The tie example of 10.6, and the family with ratio about (n+1)/2 for n = 3, 6, 12.

## References
[1] Nearly insensitive bounds on SMART scheduling. ACM SIGMETRICS 2005, 205-216. doi 10.1145/1064212.1064236.
[2] Uniform bounds for scheduling with job size estimates. ITCS 2022, LIPIcs 215, 114. arXiv 2110.00633.
[3] A proof of the optimality of the shortest remaining processing time discipline. Operations Research 16, 687-690, 1968.
[4] The queue M/G/1 with the shortest remaining processing time discipline. Operations Research 14, 670-684, 1966.
[5] Scheduling for today's computer systems: bridging theory and practice. PhD thesis, Carnegie Mellon University, CMU-CS-07-126, 2007.
[6] The average response time in a heavy-traffic SRPT queue. ACM SIGMETRICS Performance Evaluation Review 38(2), 12-14, 2010. https://ir.cwi.nl/pub/19445/19445.pdf.
[7] Scheduling despite inexact job-size information. ACM SIGMETRICS 2008.
