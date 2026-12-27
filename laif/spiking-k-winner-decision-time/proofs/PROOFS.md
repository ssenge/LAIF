# Proofs

The model, equation (7) and Algorithm 1 are those of [1] (arXiv:1904.10399). Script: `sim/check.py`.

## Conventions

- Natural logarithms. T_R (eq. 7) times a logarithm does not depend on the base, so T_R = 1/J_* with J in nats.
- n >= 2, 1 <= k <= n-1, R finite in [c,C], 0<c<C<1, |R| >= 2 (otherwise no rate assignment is admissible).
- M_R(T) = minimax error (5) for spike trains of length T. T_delta = min{T : M_R(T) <= delta}. M_R is nonincreasing in T, since later slots can be ignored.
- "Counting rule": the k largest counts S_i = sum_{t<=T} S_t(u_i); ties at the boundary are broken uniformly at random. It needs neither R nor delta.
- For a > b in (0,1):
  rho = sqrt(ab)+sqrt((1-a)(1-b)), lambda(a,b) = -2 ln rho, J(a,b) = d(a||b)+d(b||a), g = sqrt(a(1-b)/(b(1-a))) > 1,
  q = sqrt(ab(1-a)(1-b))/rho^2, y* = sqrt(ab)/rho.
- lambda_* and J_* are the minima of lambda and J over pairs a > b in R (J_* = 1/T_R).
- e_T(a,b) = P(X<Y) + P(X=Y)/2 with X ~ Bin(T,a), Y ~ Bin(T,b) independent.

## Theorems

**Theorem 1 (all parameters, finite T).** For a > b and T >= 1 put
Pi_T(a,b) = max_{0<=m<=T} min(1, k P(Bin(T,a) <= m)) * min(1, (n-k) P(Bin(T,b) >= m)). Then

  (1/2)(1-1/e)^2 max_{a>b in R} Pi_T(a,b) <= M_R(T) <= (T+1) max_{a>b in R} Pi_T(a,b),

  max_{a>b in R} e_T(a,b) <= M_R(T) <= k(n-k) max_{a>b in R} e_T(a,b),

and rho^{2T}/(4 sqrt T) <= e_T(a,b) <= rho^{2T}. Both upper bounds hold for the counting rule.

**Theorem 2 (sharp asymptotics).** Fix n, k, R. As T -> infinity,

  M_R(T) = (1+o(1)) k(n-k) max_{a>b in R} e_T(a,b), and e_T(a,b) = (1+o(1)) (g+1)/(2(g-1)) * rho^{2T}/sqrt(4 pi q T).

The counting rule attains this, prefactor included. Hence, as delta -> 0,

  T_delta = [ ln(1/delta) + ln(k(n-k)) - (1/2) ln ln(1/delta) + O_R(1) ] / lambda_*,

where the limsup of |O_R(1)| is bounded by a constant depending on R only. In particular **lim T_delta/ln(1/delta) = 1/lambda_***.

**Theorem 3 (order, in the parameter T_R).** Let v = min(c(1-c), C(1-C)). For every n, k, R and 0 < delta <= 1/16,

  (1/4) [ln(1/delta) + ln k(n-k)] T_R <= T_delta <= ceil( [ln(1/delta) + ln k(n-k)] / lambda_* ), and v J_* <= lambda_* <= J_*/2.

So T_delta is of order (ln(1/delta)+ln k(n-k)) T_R, with constants depending only on c, C. For all delta < 1/4, T_delta >= T_R ln(1/(4 delta)).

**Theorem 4 (circuits).** (i) In the model, a circuit with n(n-1) hidden threshold neurons and memory m >= T outputs at time T+2 exactly the k largest counts of slots 1..T (ties by index). Its error is at most k(n-k) exp(-lambda_* T), so it attains the constant 1/lambda_*.
(ii) Take Algorithm 1 of [1] with deadline m, memory at least m and any integer thresholds B_m >= 2 (a non-integer threshold b acts as ceil(b)), and a pair a > b in R with lambda(a,b)=lambda_*. Let err(m) be the worst-case probability that "the first k simultaneously spiking outputs appear by time m and are W(p)" fails. Then
  limsup (1/m) ln(1/err(m)) <= max_{0<=beta<=y*} min( beta lambda_*/y*, d(beta||a) ) < lambda_*.
For the choice B_m = ceil(c m) the bound is (c/y*) lambda_*, and c < y*.
So within this range of memory and thresholds the exponent of Algorithm 1 stays below lambda_*. The two parts read the circuits differently: in (i) the output is read at the fixed time T+2, in (ii) the first k outputs that spike together decide, which is the rule of [1].

**Theorem 5 (random decision time).** Allow a stopping rule tau, and require error <= delta < 1/2 for every admissible p. Then max_p E_p[tau] >= T_R [(1-2 delta) ln((1-delta)/delta)]. If R = {a,b}, a rule stopping when the k-th and (k+1)-th largest counts differ by a fixed threshold has max_p E_p[tau] = (1+o(1)) T_R ln(1/delta), for fixed n, k. So T_R is the exact constant for the *mean* time when |R|=2, while 1/lambda_* >= 2 T_R is the exact constant for a *fixed deadline*, which is the criterion.

## Proofs

**Lemma 1 (one pair).** Let D = X-Y, a sum of T independent steps in {-1,0,1} with P(1)=a(1-b), P(-1)=b(1-a). Let Q make the steps 1, -1, 0 with probabilities q, q, 1-2q. Then P(D=d) = rho^{2T} g^d Q(D=d) for all d, and q <= 1/4.
*Proof.* rho^2 = ab+(1-a)(1-b)+2 sqrt(xx') with x=a(1-b), x'=b(1-a). Here rho^2 q = sqrt(xx') and g = sqrt(x/x'), so x = rho^2 q g, x' = rho^2 q/g, and P(0) = ab+(1-a)(1-b) = rho^2(1-2q). Multiply over the T steps. By AM-GM, ab+(1-a)(1-b) >= 2 sqrt(ab(1-a)(1-b)) = 2 sqrt(xx'), so rho^2 >= 4 sqrt(xx') = 4 rho^2 q. ∎

Therefore, using the symmetry of Q,
 (1) e_T(a,b) = rho^{2T} [ Q(D=0)/2 + sum_{d>=1} g^{-d} Q(D=d) ].
The bracket is at most Q(D=0)/2 + Q(D>=1) = 1/2, which gives the upper bound (even with a factor 1/2). For the lower bound, the characteristic function of Q is (1-2q(1-cos t))^T. Since q <= 1/4, it is at least ((1+cos t)/2)^T = cos^{2T}(t/2) >= 0, so Q(D=0) >= C(2T,T)/4^T >= 1/(2 sqrt T). Hence e_T >= rho^{2T}/(4 sqrt T). The same calculation gives P(Y>=X) <= rho^{2T}: P(D<=0) = rho^{2T} sum_{d>=0} g^{-d}Q(D=d) <= rho^{2T}. As the characteristic function is nonnegative, also Q(D=d) <= Q(D=0).

**Lemma 2 (R={a,b}).** For R={a,b}, M_R(T) equals the error of the counting rule, which is the same for every p.
*Proof.* Admissible p correspond to the k-subsets W. Under W the likelihood of the spike trains is a factor independent of W times g^{2 sum_{i in W} S_i}. Under the uniform prior every set of k largest counts is therefore a posterior mode, so the counting rule has minimal Bayes error. By permutation symmetry its error is the same under each W, so Bayes error = maximal error. Minimax error >= Bayes error for any (randomized) estimator. A circuit of any structure is a randomized estimator, so it cannot do better. ∎

**Lemma 3 (ties).** Given the counts, let N be the sum over winner-loser pairs (i,j) of 1{S_j>S_i} + (1/2) 1{S_j=S_i}. The conditional error probability of the counting rule is <= N, equals N if exactly one pair has S_j >= S_i, and is >= 1/2 if some pair has S_j >= S_i.
*Proof.* If S_j > S_i for some pair, the output is wrong with certainty (W output would need every winner count >= every loser count), and N >= 1. Otherwise suppose u>=1 winners and v>=1 losers share the lowest winner count. All other winners are above and all other losers below. The rule picks u of these u+v at random, so it errs with probability 1-1/C(u+v,u) >= 1/2, and N = uv/2. If u=v=1 both equal 1/2; if uv>=2, N >= 1. With no pair S_j >= S_i, both are 0. A single bad pair is either strict (1 and 1) or a tie (1/2 and 1/2). ∎

**Proof of Theorem 1.** *Upper bounds.* Let p be admissible, a = smallest winner rate, b = largest loser rate; a > b, both in R. By Lemma 3 the error is <= sum over pairs of e_T(p_i,p_j) <= k(n-k) max e_T. Also, an error requires a level m with some winner count <= m and some loser count >= m (take m = that loser's count). Winners and losers are independent, so
P(error) <= sum_{m=0}^T P(some winner <= m) P(some loser >= m) <= sum_m min(1,kP(Bin(T,a)<=m)) min(1,(n-k)P(Bin(T,b)>=m)) <= (T+1) Pi_T(a,b),
using the union bound and stochastic monotonicity of the binomial in its rate.
*Lower bounds.* For a > b in R, assignments with all winners at a and all losers at b are admissible, so M_R(T) >= M_{a,b}(T), which Lemma 2 evaluates. By Lemma 3 it is >= (1/2) P(min winner count <= m, max loser count >= m) for each m. With r = P(Bin(T,a)<=m), P(min winner <= m) = 1-(1-r)^k >= 1-e^{-kr} >= (1-1/e) min(1,kr); likewise for losers. Independence gives the first lower bound. For the second, tell the estimator all winners and losers except one of each: a two-point problem between (a,b) and (b,a). By Lemma 2 with n=2, k=1 its minimax error is e_T(a,b), and it is no harder than the original one. ∎

**Proof of Theorem 2.** *e_T.* By the local limit theorem for a lattice walk of span 1 (0<q<=1/4, variance 2q per step), sqrt(4 pi q T) Q(D=d) -> 1 for fixed d. Since Q(D=d) <= Q(D=0), dominated convergence in (1) gives bracket * sqrt(4 pi q T) -> 1/2 + 1/(g-1) = (g+1)/(2(g-1)).
*M_R.* The upper bound is Theorem 1. For the lower bound take R'={a,b}. By Lemma 3, the error is at least the sum over pairs of (e_T minus the probability that this pair and another one are both bad), where bad means S_j >= S_i. Two bad pairs without a common index have probability <= rho^{4T}. If they share the winner i, then for theta_1, theta_2 >= 0
 P(S_j>=S_i, S_j'>=S_i) <= f(theta_1,theta_2)^T, f = (1-b+b e^{theta_1})(1-b+b e^{theta_2})(1-a+a e^{-theta_1-theta_2}).
At (ln g, 0), f = rho^2, because E e^{-(ln g)D} per step is x/g + x'g + rho^2(1-2q) = rho^2. There the rate-b factor tilted by ln g and the rate-a factor tilted by -ln g both have mean y* (b g/(1-b+bg) = a/(a+(1-a)g) = sqrt(ab)/rho, by inserting g), so d ln f/d theta_2 = b - y*. This is negative, since y* is the mean of a strict upward tilt of rate b; likewise y* < a. So f < rho^2 for some small theta_2 > 0. If the pairs share the loser j, the extra factor is 1-a+a e^{-theta_2} and the loser factor has argument theta_1+theta_2; the derivative is -a + y* < 0. So each double event has probability <= r^T with r < rho^2, which is o(e_T) because e_T >= rho^{2T}/(4 sqrt T). Summing over finitely many pairs, M_{a,b}(T) >= (1-o(1)) k(n-k) e_T(a,b). Take the maximum over the finitely many pairs of R.
*T_delta.* So M_R(T) = k(n-k) e^{-lambda_* T} T^{-1/2} K_T with K_T between two positive constants depending on R, for T large (pairs with lambda > lambda_* are negligible). Solving M_R(T) <= delta gives lambda_* T + (1/2) ln T = ln(1/delta) + ln k(n-k) + O_R(1), and ln T = ln ln(1/delta) + O_R(1) for delta small depending on n, k, R. Rounding T to an integer changes the left side by O_R(1). ∎

**Proof of Theorem 3.** *lambda and J.* Let A(theta)=ln(1+e^theta), theta_a, theta_b the logits, Delta = theta_a-theta_b, mu the midpoint. Then lambda = A(theta_a)+A(theta_b)-2A(mu) = int_0^{Delta/2} [A'(mu+u)-A'(mu-u)] du and J = Delta (A'(theta_a)-A'(theta_b)). The integrand increases in u, so lambda <= J/2. On the segment, A'' = p(1-p) lies in [v,1/4], since p(1-p) is concave and so minimal at an end of [c,C]. Hence lambda >= v Delta^2/4 and J <= Delta^2/4, so lambda >= vJ. Minimizing over pairs gives v J_* <= lambda_* <= J_*/2.
*Upper bound.* M_R(T) <= k(n-k) e^{-lambda_* T}.
*Lower bound.* For the pair with J = J_*, swap one winner and one loser. The divergence of the two laws is T J_* (Lemma 2 of [1]). The Bretagnolle-Huber inequality P(E)+P'(E^c) >= (1/2)exp(-D(P||P')) gives M_R(T) >= (1/4) e^{-T J_*}, so T_delta >= T_R ln(1/(4 delta)). Let x = ln(1/delta) >= ln 16, y = ln k(n-k). Then ln(1/(4 delta)) = x - ln 4 >= x/2. If y <= x, x/2 >= (x+y)/4. If y > x, Theorem 4 of [1] in nats gives T_delta >= ((15/16) y - ln 2) T_R, and (15/16)y - ln 2 >= y/2 as y >= ln 16 > (16/7) ln 2; finally y/2 >= (x+y)/4. ∎

**Proof of Theorem 4(i).** Hidden neuron h_ij (i != j) has weights +1 from u_i and -1 from u_j, so its charge at time t is S_t(u_i)-S_t(u_j). It spikes at time t iff the sum of its last T charges is > 0, or = 0 and i < j. At time T+1 this window is slots 1..T, so h_ij spikes iff i precedes j in the order (count descending, index ascending). Output v_i has weight +1 from all h_ij and spikes iff its last charge is >= n-k. At time T+2 this holds iff i precedes at least n-k others, that is, i is among the first k. All activations have the form (2) of the paper. A wrong output requires a pair with S_j >= S_i, so the error is <= k(n-k) rho^{2T} <= k(n-k) e^{-lambda_* T} by the bound after Lemma 1 and the union bound. The delay 2 does not change the constant. (Outputs before T+2 are preliminary rankings; the decision is read at time T+2.) ∎

**Proof of Theorem 4(ii).** Use winners at rate a and losers at rate b. Along a subsequence realizing the limsup, B_m/m -> beta in [0,infinity].
*Bound A (deadline).* A neuron's first spike needs B_m input spikes in earlier slots. So if some winner has fewer than B_m spikes in slots 1..m, the event fails. For beta >= a this has probability bounded away from 0 (for beta > a it tends to 1; for beta = a it is at least P(Bin(m,a) < B_m), whose exponent is 0 by continuity of d). For beta < a its exponent is d(beta||a) (Chernoff/Cramér). So the limsup is <= d(beta||a) for beta <= a, and <= 0 for beta >= a.
*Bound B (overtaking), for beta < y*.* Fix i in W, j not in W, U = (W\{i}) ∪ {j}, s = ceil(B_m/y*) (< m for large m). Let F be the event that at slot s the neurons with at least B_m input spikes are exactly those of U. On F the output is wrong. Indeed, up to time s+1 an output neuron can only have spiked if it already had B_m input spikes, so only neurons of U have spiked. Hence no neuron saw k or more *other* spiking outputs unless it lies outside U and all of U spiked, in which case U is already the first set of k. Before that moment there is no inhibition, each charge is positive exactly when the input spikes, and a neuron that has spiked goes on spiking (the threshold drops to 1 and its positive charges stay within the memory m). So by time s+1 all of U spike together, and U is the first k-set. As U != W, the event fails.
P(F) = P(Bin(s,b) >= B_m) P(Bin(s,a) < B_m) P(Bin(s,a) >= B_m)^{k-1} P(Bin(s,b) < B_m)^{n-k-1}. As B_m/s -> y* (if s -> infinity) and b < y* < a, the last two factors tend to 1. By P(Bin(s,p)=l) >= e^{-s d(l/s||p)}/(s+1) with l = B_m and l = B_m - 1, the first two are at least exp(-s(h+o(1))), h = d(y*||a)+d(y*||b). And h = lambda(a,b): the tilt by g^{-D} that gives both factors mean y* has normalizer rho^2, so h = -ln rho^2 (the terms in y* cancel because both means are equal). If s stays bounded, P(F) is bounded below, as 2 <= B_m <= s for y* < 1. As s/m -> beta/y*, the limsup is <= beta lambda_*/y*.
*Combination.* For beta < y* both bounds hold. For y* <= beta <= a, d(beta||a) <= d(y*||a), which is the value of the stated maximand at beta = y* (there min(lambda_*, d(y*||a)) = d(y*||a), as d(y*||a) = lambda_* - d(y*||b) < lambda_*). The maximand is continuous on [0,y*] and < lambda_* at every point (for beta < y* through its first term), so its maximum is < lambda_*. For B_m = ceil(c m): beta = c <= b < y*, and Bound B gives (c/y*) lambda_*. ∎

**Proof of Theorem 5.** *Lower bound.* Let p, p' differ by swapping one winner and one loser with rates attaining J_*. If E_p[tau] is infinite there is nothing to show. Otherwise Wald's identity and data processing give E_p[tau] J_* >= kl(P_p(E), P_p'(E)) for E = {output W(p)}, and P_p(E) >= 1-delta, P_p'(E) <= delta, so the right side is >= kl(1-delta,delta) = (1-2delta) ln((1-delta)/delta).
*Upper bound.* Let G = ceil( ln(2k(n-k)/delta)/(2 ln g) ). Stop at the first t where some k-set A has S_i - S_j >= G for all i in A, j not in A, and output A. For A with |W\A| = l >= 1, the likelihood ratio of A against W at that time is g^{2(sum_{A\W} S_i - sum_{W\A} S_j)} >= g^{2lG}. So P_W(output A) <= g^{-2lG} (change of measure at a stopping time). With z = k(n-k) g^{-2G} <= delta/2, summing over the C(k,l)C(n-k,l) <= (k(n-k))^l sets, P_W(error) <= sum_{l>=1} z^l <= 2z <= delta.
For the time: tau is at most the first t at which all pairs (i in W, j not in W) lead by G. For eps>0 and t >= t_0 = (1+eps)G/(a-b), Hoeffding for steps in [-1,1] with mean a-b gives P(tau>t) <= k(n-k) exp(-t (a-b)^2 (eps/(1+eps))^2/2). The sum of this over t >= t_0 tends to 0 as delta -> 0, so E[tau] <= t_0+1+o(1). As J = 2(a-b) ln g, G/(a-b) = (1+o(1)) ln(1/delta)/J. Let eps -> 0. ∎

## Scope

- Theorem 4(ii) bounds the exponent of Algorithm 1 from above; its exact value is not determined.
- The matching upper bound in Theorem 5 is for |R| = 2.
- Theorem 2 is for fixed n, k, R and gives no rate of convergence.
- Spikes are independent Bernoulli variables, as in [1].
