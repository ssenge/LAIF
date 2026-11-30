# Winner-take-all with two inhibitors and short stability time in O(sqrt(log n)) steps

Date: 30 Nov 2026.

## Result

In the stochastic spiking network model of [1], a symmetric network with two auxiliary inhibitors solves
winner-take-all on n inputs with stability time ts = 1 in convergence time O(sqrt(log n)).

| Quantity | Previous best bound | Here |
|---|---|---|
| Convergence time tc of symmetric networks with two auxiliary inhibitors, stability time ts = 1, failure probability 1/2 | upper bound O(log n) [1]; the lower bound Omega(log n / log log n) of [1], Thm 4.14 is proved for ts >= 32 ln n ln 2tc and conjectured there to hold for ts = O(1) | upper bound O(sqrt(log n)) |

Status: Claim (written proof below, simulation of the ideal chain up to n = 2^62 and of the network for
n = 4096). To our knowledge this network has not been stated before.

Since sqrt(log n) is below log n / (30 log log n) for large n, this hints that the conjecture of [1] for
ts = O(1) needs a stability time that grows with n. Together with the lower bound Omega(log n) for long
stability times ([README.md](README.md)), the convergence time of this class depends on the stability time:
Theta(log n) for ts >= C ln n ln(2 tc + 2), and O(sqrt(log n)) for ts = 1.

The idea. With a long stability time one inhibitor is tied up: after it fires alone, a firing output must
survive with probability close to 1. With ts = 1 a survival probability of 1/2 is enough, so this inhibitor
can thin the firing outputs by itself, and the second inhibitor is free for a much stronger thinning by a
factor 2^s while many outputs fire. About log n / s strong steps bring the number of firing outputs below 8^s,
and about 3 s halving steps finish. With s = sqrt(log n) both phases take O(sqrt(log n)) steps.

## 1. The network

Model of [1], Section 2: discrete time; a non-input neuron u fires at time t+1 with probability
f(sum of w(v,u) over the neurons v that fire at time t, minus b(u)), independently given the configuration at
time t; here f(x) = 1/(1 + e^{-x}). Inputs are fixed over time.

Let n >= 2, s >= 2 an integer, q = 2^{-s}, Theta = 8^s and gamma > 0. The network E_{n,s,gamma} has inputs
x_1..x_n, outputs y_1..y_n and two inhibitory auxiliary neurons a_1, a_2.

| Edge or bias | Value |
|---|---|
| w(y_i, a_1), w(y_i, a_2), all i | gamma |
| b(a_1) | gamma / 2 |
| b(a_2) | (Theta - 1/2) gamma |
| w(x_i, y_i) | 3 gamma |
| w(y_i, y_i) | gamma |
| w(a_1, y_i), all i | - 2 gamma |
| w(a_2, y_i), all i | - ln(2^s - 1) |
| b(y_i) | 2 gamma |

All other weights are 0. The network is a symmetric network in the sense of [1], Definition 4.2, with two
inhibitors, the class of [1], Thm 4.14.

**Theorem.** Let n >= 2^13, L = ceil(log2 n), s the integer nearest to sqrt(L), X = 1 + ceil(L/(s - 1)),
D = 2 X + 3 s + 10, tc >= 3 + 15 D and gamma >= 2 ln(4 (n + 2)(tc + 1)). Then E_{n,s,gamma} solves
WTA(n, tc, 1, 1/2) ([1], Def. 2.7). Here D <= 5 s + 18, so tc = O(sqrt(log n)) suffices.

## 2. Proof

Fix an input with m firing inputs and an initial configuration; k_t is the number of firing outputs at time t.

**Transition rules**, from the table (each threshold rule holds with probability at least 1 - e^{-gamma/2} per
neuron and step):

1. a_1 fires at t+1 iff k_t >= 1; a_2 fires at t+1 iff k_t >= Theta.
2. An output with silent input is silent at t+1 (potential at most gamma - 2 gamma).

For an output with firing input:

3. if a_1 is silent at t, it fires at t+1 (potential at least 3 gamma - 2 gamma - ln(2^s - 1) when a_2 fires,
   which happens at time 0 only, and at least gamma otherwise; assume gamma >= 2 s);
4. if it is silent at t and a_1 fires at t, it is silent at t+1 (potential at most - gamma);
5. if it fires at t and a_1 alone fires at t, it fires at t+1 with probability exactly f(0) = 1/2;
6. if it fires at t and a_1, a_2 fire at t, it fires at t+1 with probability exactly
   f(- ln(2^s - 1)) = 2^{-s} = q;

in rules 5 and 6 independently of the other neurons. Couple the network with the ideal chain in which rules 1
to 4 hold with certainty: they agree up to time tc + 1 outside an event of probability at most
(n + 2)(tc + 1) e^{-gamma/2} <= 1/4. The rest is about the ideal chain. If m = 0, no output fires from time 1
on. Let m >= 1.

In the ideal chain, from time 1 on only outputs with firing input fire, and the pattern at a time t >= 1 is
P_t = ([k_{t-1} >= 1], [k_{t-1} >= Theta]). So for t >= 1: if k_{t-1} = 0 then k_{t+1} = m (rule 3); if
1 <= k_{t-1} < Theta then k_{t+1} is Bin(k_t, 1/2) (a *weak* step); if k_{t-1} >= Theta then k_{t+1} is
Bin(k_t, q) (a *strong* step); in the last two cases no output starts. A *success* at time t is
k_t = k_{t+1} = 1 with the same output firing; then the output configuration is valid and fixed at t and t+1.

For t >= 3 the state (k_{t-1}, k_t) is of one of three kinds: k_t = 0; or k_{t-1} = 0 < k_t = m (a start);
or k_{t-1} >= k_t >= 1 (a descent). After k_t = 0 the chain continues 0, then m, m: if k_t = 0 then
k_{t+3} = k_{t+2} = m at the latest (k_{t+1} = 0 if k_{t-1} >= 1, then m, m). Call a time v *fresh* if
k_{v-1} = k_v = m; then the step from v to v+1 is strong if m >= Theta and weak otherwise.

Tail bounds for Z ~ Bin(A, p) with mean mu = A p: P[Z <= mu/2] <= e^{-mu/8}, P[Z >= 2 mu] <= e^{-mu/3},
P[Z = 0] <= e^{-mu}.

**Lemma 1 (halving).** Let 1 <= k_u = K < Theta and 1 <= k_{u-1} < Theta. Then with probability at least
1/(4e) there is a success at time u + j, j = ceil(log2 K) <= 3 s.

*Proof.* As long as an output fires, all steps from u on are weak, so each of the K outputs survives each step
independently with probability 1/2. Exactly one survives j steps with probability
K 2^{-j} (1 - 2^{-j})^{K-1} >= (1/2)(1 - 1/K)^{K-1} >= 1/(2e) (for K = 1, j = 0 and the probability is 1), and
it survives one more step with probability 1/2. QED

**Lemma 2 (strong thinning).** Let s >= 4 and let v be fresh. With probability at least 0.99 there is a time
u <= v + X + 1 with 1 <= k_u < Theta and 1 <= k_{u-1} < Theta.

*Proof.* If m < Theta take u = v. Let m >= Theta and let i > v be the first time with k_i < Theta. For
v <= j <= i the step from j to j+1 is strong, since k_{j-1} >= Theta, and A := k_{j-1} >= Theta = q^{-3}.
For each such j: k_j equals A or is Bin(A, q), so k_j >= q A/2 >= q^{-2}/2 except with probability
e^{-q^{-2}/8}; given this, k_{j+1} >= 1 except with probability e^{-q^{-1}/2}; and if k_j >= Theta, then
k_{j+1} <= 2 q k_j except with probability e^{-q^{-2}/3}. If the last bound holds at every step, then
k_{v+1+x} <= m (2q)^x, which is below 1 for x = ceil(L/(s-1)), so i <= v + X and there are at most X + 1
strong steps. By a union bound all three bounds hold at all these steps except with probability
(X + 1)(e^{-4^s/8} + e^{-2^{s-1}} + e^{-4^s/3}) <= 0.01 (X + 1 <= s + 5 and s >= 4). Then u = i + 1 has
k_{u-1} = k_i in [1, Theta) and k_u in [1, k_i]. QED

**Lemma 3 (any state).** Let s >= 4 and t >= 3. With probability at least 0.09 there is a success at some
time in [t, t + D].

*Proof.* If k_t = 0 or (k_{t-1}, k_t) is a start, a fresh time v <= t + 3 follows; by Lemma 2 and Lemma 1 a
success occurs by time v + X + 1 + 3 s with probability at least 0.99/(4e) >= 0.09. Otherwise the state is a
descent. While two consecutive values k_j, k_{j+1} are at least Theta, the step from j+1 to j+2 is strong and
k_{j+2} <= 2 q k_{j+1} except with probability e^{-4^s/3}; so except with probability X e^{-4^s/3} <= 0.01
there is a time u <= t + X + 2 with k_{u-1}, k_u < Theta. If k_u >= 1, Lemma 1 gives a success by time u + 3 s
with probability at least 1/(4e). If k_u = 0, a fresh time v <= u + 3 follows and the first case applies. In
all cases the success occurs by time t + (X + 2) + 3 + (X + 1) + 3 s <= t + D, with probability at least
0.98/(4e) >= 0.09. QED

**Proof of the theorem.** s >= 4 since L >= 13. Apply Lemma 3 at the times 3, 3 + D, 3 + 2 D, ...: given the
past, each block of D steps contains a success with probability at least 0.09, so the first 15 blocks contain
none with probability at most 0.91^15 <= 1/4. With the coupling, the failure probability is at most 1/2, and a
success at a time t <= 3 + 15 D <= tc uses the times t and t + 1 <= tc + 1. With L <= (s + 1/2)^2 one gets
X <= s + 4 and D <= 5 s + 18. QED

## 3. Scope

- Stability time 1 (the output configuration is the same at two consecutive times). For a stability time ts
  the halving probability 1/2 would have to be replaced by a probability near 1 - 1/ts; this is not worked out
  here.
- The bound is asymptotic: the factor 2^s with s = sqrt(log2 n) pays off for large n (table below). No matching
  lower bound for ts = 1 is shown.
- Failure probability 1/2; for failure probability delta the time grows by a factor O(log(1/delta)).
- The constants are not optimized.

## 4. Simulation

`sim/sqrt_time.py`, part 1: the ideal chain for n = 2^L, started with no firing neuron, 300 runs for each of
six values of m between 2 and n; the largest mean time until the first success, against the same network with
s = 1 (halving only, the mechanism of the networks with time O(log n)):

| L = log2 n | s | two rates | halving only |
|---|---|---|---|
| 9 | 3 | 30.9 | 33.8 |
| 16 | 4 | 34.6 | 52.4 |
| 25 | 5 | 43.0 | 77.0 |
| 36 | 6 | 47.3 | 108.6 |
| 49 | 7 | 61.3 | 153.2 |
| 62 | 8 | 62.2 | 193.6 |

The times of the two-rate network stay below 12 sqrt(L), those of halving above 2.5 L (asserted). Part 2
simulates the network neuron by neuron for n = 4096, s = 3 and m = 0, 1, 2, 300, 511, 512, 2048, 4096 from
random initial configurations, 100 runs each: every run reaches a valid output configuration that is unchanged
at the next step, with mean times between 1 and 31 steps.

## Use of AI

The construction, the proof and the simulation were produced with Claude Fable 5.2 (Anthropic).

## References

[1] N. Lynch, C. Musco, M. Parter. Winner-Take-All Computation in Spiking Neural Networks. arXiv:1904.12591.
