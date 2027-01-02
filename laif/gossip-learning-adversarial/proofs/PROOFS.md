# Memoryless gossip learning with adversarial rewards: every horizon

[1] is arXiv:2306.08670. Notation: n agents, m actions (2 <= m <= n), X_j^t = number of agents on action j,
p_j^t = X_j^t/n, H_k = 1 + 1/2 + ... + 1/k, H_0 = 0. Rounds are t = 0, ..., T-1, starting from p^0 = (1/m,...,1/m).
Summing over t = 1, ..., T instead changes the regret by at most O(1); Theorem 2 then holds unchanged, if all rewards of round 0 are 0 and the chain in its proof restarts from the law of p^1. Partners are uniform over all n agents, the convention under
which Proposition 2.1 of [1] is exact. If the agent itself is excluded, see Remark 1.

## 0. Setting, and does the protocol satisfy Property 1?

**Setting of [1], Section 8.** g_j^t ~ nu_j^t with support [0, sigma], sigma >= 1, mean mu_j^t in [0,1]. The means may depend on p^t
(adaptive adversary). An agent sees the reward of its own action and the action and reward of one random partner.
Regret: R(T) = max_j sum_t E[g_j^t] - E<p^t, g^t>. The maximum is outside the expectation (pseudo-regret).

**Protocol explore-adopt(beta, gamma).** In each round, independently, each agent
- with probability gamma takes a uniformly random action in [m];
- otherwise does one step of beta-adopt: takes the partner's action k with probability beta g_k^t, else keeps its own.

**Property 1** asks that (i) the action at t+1 depends only on the own action and reward at t and those of the partner, and
(ii) the decision rule is identical in all rounds. Section 1.1 of [1] allows a "fixed local (possibly randomized) protocol".
- (ii) holds: beta and gamma are constants during the run.
- (i) holds in the same sense as for beta-adopt: the law of the next action is a function of (j, g_j, k, g_k) only.
- Parameters may depend on n, m, T: Theorem 2.10 of [1] uses beta = sqrt(log m / T). Theorem 1(b) below needs no T.

So the protocol is covered by Property 1 as written. Two differences: it is not in Families 1 and 2 of [1], where the next
action is always the own or the partner's one, and an agent must be able to name all m actions.

## 1. Upper bound

**Theorem 1.** Let 0 < beta <= 1/(2 sigma) and gamma = beta sigma m / n. For all n >= m >= 2 (m | n), all T and every adaptive
adversary as above,

    R(T) <= (log m)/beta + 2 sigma beta T + 2 sigma (m/n) T.

(a) With beta = min(1/(2 sigma), sqrt(log m/(2 sigma T))): **R(T) <= 2 sqrt(2 sigma T log m) + 2 sigma m T / n for every T.**
    So R(T) = O(sqrt(sigma T log m)) for all T <= (n/m)^2 log m / sigma.
(b) With beta = m/(2 sigma n), gamma = m^2/(2 n^2), fixed for all horizons:
    **R(T)/T <= (1 + 2 sigma) m/n + 2 sigma n log m/(m T) for every T.**

By (a), R(T)/T -> 0 along every sequence with m/n -> 0 and T/log m -> infinity (sigma fixed), with T of any growth, also exponential in n.
If m does not divide n, log m is replaced by H_n - H_{floor(n/m)}.

### Proof
Fix j and a round; write X = X_j, x = X/n, g = g_j, a = sum_{k != j} p_k g_k, d = g_j - <p,g> = (1-x) g - a.
Condition on the past F_t and on g^t. The agents then act independently (own partner, own coins). An agent on j leaves j with
probability q = (1-gamma) beta a + gamma (1 - 1/m); an agent not on j moves to j with probability
r = (1-gamma) beta x g + gamma/m. So X' = X - D + A with **independent** D ~ Bin(X, q), A ~ Bin(n-X, r). This is the exact law.

**Lemma 1 (departures).** E H_{X-D} >= H_X + log(1-q).
*Proof.* H_Y = int_0^1 [1-(1-u)^Y]/u du, and E(1-u)^{X-D} = (1-(1-q)u)^X. Substituting v = (1-q)u,
E H_{X-D} = int_0^{1-q} [1-(1-v)^X]/v dv >= H_X - int_{1-q}^1 dv/v. QED

**Lemma 2 (one step).** E[H_{X'} | F_t, g^t] - H_X >= beta d - gamma beta g - beta^2 (g^2 + a^2) - log(1/(1-gamma)).
*Proof.* *Departures.* 1-q >= (1-gamma)(1-beta a) and beta a <= beta sigma <= 1/2, so by Lemma 1 and
-log(1-y) <= y+y^2 on [0,1/2], the loss is at most log(1/(1-gamma)) + beta a + beta^2 a^2.
*Arrivals.* With Y = X-D <= X: H_{Y+A} - H_Y >= H_{X+A} - H_X >= A/(X+A) (0 if A = 0). For A ~ Bin(N, r), N = n-X >= 1 and R = Nr,
E[A f(A)] = R E f(1+A''), A'' ~ Bin(N-1, r), so by Jensen E[A/(X+A)] >= R/(X+1+R). If N = 0 then R = 0 and this is trivial. Now
R = (1-x)[(1-gamma) beta g X + n gamma/m] and **n gamma/m = beta sigma >= (1-gamma) beta g**, hence R >= rho (X+1) with
rho = (1-gamma)(1-x) beta g. The gain is at least rho/(1+rho) >= rho - rho^2 >= (1-x) beta g - gamma beta g - beta^2 g^2.
Add the two parts. QED

*End of proof.* E[g_j^2 | F_t] <= sigma mu_j <= sigma, and a^2 <= sum_k p_k g_k^2 has conditional mean <= sigma. Also E[d | F_t] = mu_j - <p, mu>.
Take expectations and sum over t. Since H_n - H_{n/m} <= log m (H_k - log k is decreasing),

    beta sum_t E[g_j^t - <p^t,g^t>] <= log m + T [2 sigma beta^2 + gamma beta + log(1/(1-gamma))].

Here beta <= 1/2 and gamma <= 1/2, so gamma beta <= gamma/2 and log(1/(1-gamma)) <= (2 log 2) gamma; together at most 2 gamma = 2 beta sigma m/n.
Divide by beta. For (a) with T < 2 sigma log m, use R(T) <= T <= sqrt(2 sigma T log m). QED

**Why population noise costs so little.** The arrival floor n gamma/m = beta sigma exactly pays for the gap between 1/X and 1/(X+1) in the
harmonic potential. It is a rate of beta sigma <= 1/2 newcomers per action and round.
No concentration bound, no "n large" and no coupling with a noise-free process is used.

**Remark 1.** If the partner is uniform over the other n-1 agents, all copy rates are multiplied by n/(n-1). The same proof holds
with beta' = beta n/(n-1) in place of beta throughout, also in gamma = beta' sigma m/n and in beta' <= 1/(2 sigma).

## 2. Lower bound for every protocol with Property 1

**Theorem 2.** Let m = 2, n >= 2 even. For every protocol with Property 1 (any decision rule, also chosen with knowledge of n and T) and
every T >= 1 there is an i.i.d., hence oblivious, reward law on {(1,0),(0,1)} with **R(T) >= T/(100 n)**.
For general m the same proof gives R(T) >= T/(100 (S-1)), S = C(n+m-1, m-1).

*Proof.* Let delta = 1/(4n). Law 1: g = (1,0) with probability (1+delta)/2, else (0,1), i.i.d.; law 2: exchanged.
The rewards of the two actions are dependent, which [1] does not exclude. All agents use one rule, independent coins and uniform partners, so X = X_1 is a Markov chain on n+1 states with matrix
P_i = w_i(1,0) K_{(1,0)} + w_i(0,1) K_{(0,1)}. Corresponding entries of P_1 and P_2 have ratio in [1/L, L], L = (1+delta)/(1-delta).
For lambda in (0,1] let P_i^lambda = (1-lambda) P_i + lambda 1{y = x0} with x0 = n/2; entry ratios stay in [1/L, L]. The discounted
occupation pi_i = lambda sum_t (1-lambda)^t P_i^t(x0, .) is stationary for P_i^lambda, and it is the only stationary law since every
state leads to x0. By the Markov chain tree theorem pi_i(x) is proportional to the sum over spanning trees directed to x of
products of n entries, so pi_1 >= L^{-2n} pi_2 pointwise. The expected regret per round is delta(1-x) under law 1 and delta x under law 2, so the sum of
the two discounted regrets is at least delta L^{-2n} E_{pi_2}[(1-x) + x] = delta L^{-2n} >= 0.36 delta.
*Finite T >= 3.* Take lambda = 3/T. Rounds t >= T contribute at most 2 delta (1-lambda)^T <= 2 e^{-3} delta < 0.1 delta. So the two regrets up to T add up to at least
0.26 delta/lambda, and the larger is at least 0.13 delta T/3 > T/(100n). For T <= 2, round 0 alone gives delta/2 = 1/(8n).
*General m (m | n).* Give actions 3..m reward 0. The chain has S states, trees have S-1 edges, delta = 1/(4(S-1)), start at p^0. The
per-round regret under law i is at least c_i = delta(1-p_i), i = 1, 2. Each c_i is at most delta, and c_1 + c_2 >= delta in every state. So the argument
above applies to c_1 and c_2 in place of the two regrets. QED

**Consequences.**
- For fixed n, regret o(T) as T -> infinity is impossible for every protocol with Property 1.
- For m = 2, n even, sigma = 1, Theorems 1 and 2 with the classical lower bound of order sqrt(T) for two experts (valid for any algorithm and for the regret used here) give the
  optimal worst-case regret over all Property 1 protocols for every T up to constants (trivially at most T for small T): **Theta(sqrt(T) + T/n)**.
  The sqrt(T log m) growth ends at T of order n^2.

## 3. Lower bound in m for copying protocols with exploration

**Class C.** With probability gamma >= 0 a uniform action; otherwise an agent with (j, g_j) and a partner with (k, g_k), k != j, takes k with
probability s(g_j, g_k), else keeps j; s: [0,1]^2 -> [0,1] arbitrary, with s(1,1) >= kappa s(0,1), 0 < kappa <= 1; where a rule leaves s(0,0) undefined, any value is allowed. This contains
all adoption protocols (kappa = 1), all comparison protocols with h(1) > 0 (kappa = 1/2), with or without exploration.

**Theorem 3.** For every fixed protocol in C and n >= m >= 2 (m | n) some adaptive adversary with rewards in {0,1} gives

    liminf_{T -> infinity} R(T)/T >= kappa m/(8020 n).

With gamma = 0 the value is at least 1/2: without exploration these protocols have linear regret.
So within C, for fixed kappa, the long-run rate m/n of Theorem 1(b) is optimal up to constants, for all m.

*Proof.* Let d = s(1,1), a = s(0,1), so d >= kappa a, and lam = 0.002. Let X be the number of agents on action 1 and p = X/n. The adversary uses two kinds of
rounds: "all ones" (every action pays 1) and "e_1" (action 1 pays 1, the others 0). Action 1 always pays 1, so the regret is at least the sum of
1-p over the e_1 rounds. In an all-ones round E p' = p - gamma(p - 1/m), since copying is symmetric. In an e_1 round
E p' - p <= gamma/m + (1-gamma) a p(1-p) <= gamma + a.

*Case 0: gamma = 0.* If d > 0, play all ones until X is 0 or n, which happens after an a.s. finite time, then e_1 for ever. As p is a martingale until then,
X = 0 is reached with probability 1 - 1/m >= 1/2, and then action 1 is lost and the regret is 1 per round. If d = 0, then a = 0, and with e_1
in all rounds E p never rises above 1/m. In both cases the value is at least 1/2.

*Case 1: gamma > 0 and gamma >= lam d m/n.* Play all ones if p > 3/4, else e_1. Let N_A, N_B be the expected numbers of these rounds up to T. The drift of p is at most
-gamma/4 in the first kind (1/m <= 1/2) and at most gamma + a in the second. As p stays in [0,1], (gamma/4) N_A <= 1 + (gamma+a) N_B. With
N_A + N_B = T this gives N_B >= (T - 4/gamma)/(5 + 4a/gamma). Every e_1 round costs at least 1/4, and a/gamma <= n/(lam kappa m). So the value is at least
1/(20 + 8000 n/(kappa m)) >= kappa m/(8020 n).

*Case 2: 0 < gamma < lam d m/n.* Play e_1 if X = 0, else all ones. Use the potential f = log(1+X) (natural logarithm).
- X = 0: E f(X') <= E X' = gamma n/m.
- X > 1.5 n/m: by Jensen E f(X') - f(X) <= gamma(n/m - X)/(1+X) <= -(gamma/3) X/(1+X) <= -gamma/6.
- 1 <= X <= 1.5 n/m: then p <= 3/4. X' is a sum of independent indicators. Let M = 1 + E X' = 1 + X + gamma(n/m - X), so
  0.9(1+X) <= M <= 1.1(1+X). Let V = Var X', Z = X' - E X', U = Z/M. Each of the n-X other agents arrives with probability q >= (1-gamma) d p, and 1-q >= (1-gamma)/4,
  so V >= 0.05 dX. Also V <= E X' <= X + 0.1. From log(1+u) <= u - u^2/(2(1+max(u,0))) for u > -1 and Cauchy-Schwarz,
  E log(1+U) <= -(1/2)(V/M^2)/(1 + E|Z|^3/(VM)). Here E|Z|^3 <= sqrt(V(3V^2+V)) = V sqrt(3V+1), and sqrt(3V+1)/M <= 1.6. So
  the loss is at least V/(5.2 M^2) >= 0.0079 dX/(1+X)^2 >= 0.0039 d/(1+X). The change of log M against log(1+X) is at most (gamma n/m)/(1+X) <= 0.002 d/(1+X).
  Together the drift is at most -0.0019 d/(1+X) <= -0.00076 d m/n <= -0.38 gamma, as 1+X <= 2.5 n/m.

So the drift of f is at most -gamma/6 in every all-ones round. Since 0 <= f <= log(1+n), N_A <= (6/gamma) log(1+n) + 6(n/m) N_B, hence
N_B >= (T - 6 log(1+n)/gamma)/(1 + 6n/m). Every e_1 round costs 1, and the value is at least m/(7n). QED

## 4. Numerical checks (check.py)
- Lemma 2 on 4000 random states with exact binomial laws, sigma up to 5.
- Exact worst adaptive adversary with rewards in {0,1}^2 by dynamic programming, n = 10 and 40, T up to 3000, below Theorem 1.
  For n = 10, T = 3000 the worst regret is 311 to 351, of order T/n.
- Theorem 2 on 400 rules (random, deterministic, explore-adopt), n <= 16, T <= 3000: smallest n R(T)/T is 0.11, above 0.01.
- The drift bound -gamma/6 in Case 2 of Theorem 3 with exact laws, n <= 240.
- Agent-level simulation, n = 1000, m = 4, T = 20000, best action switches at T/4, one run: regret -4786 with exploration (it follows
  the switch and beats the best fixed action; bound 2073), 10029 without.

## 5. Scope

Open:
- For m >= 3, a lower bound of order m/n for all Property 1 protocols (Theorem 2 gives only 1/(S-1)). Protocols outside C could use actions as memory.
- A version of Theorem 3 for finite T or parameters tuned to T, and the dependence on kappa.
- High-probability bounds, regret with the maximum inside the expectation, and graphs other than the complete one.
- The dependence on sigma is not claimed to be optimal. Nothing is formalized in Lean.
