# Winner-take-all in constant time without a history period

Date: 30 Nov 2026.

## Result

In the stochastic spiking network model of [1], Section 2 (no history period), there is a network with
ceil(log2 n) + 2 auxiliary inhibitors that solves the winner-take-all problem on n inputs in convergence time
O(log(1/delta)), independent of n.

| Quantity | Previous best bound | Here |
|---|---|---|
| Convergence time of winner-take-all networks without history period, for constant failure probability | O(log n) with two inhibitors [1]; O(1) with ceil(log2 n) + 1 inhibitors and a history period of two steps [1]; whether O(1) is possible without history is asked in [1], Section 6.1.1 | O(1) with ceil(log2 n) + 2 inhibitors and no history period |

Status: Claim (written proof below, with a simulation of the network). To our knowledge this network has not
been stated before.

The network uses edges from the input neurons to auxiliary neurons. The model of [1], Section 2.1 permits them
(the only restriction on incoming edges is that input neurons have none, and [1], Definition 4.1 notes that
auxiliary neurons may have incoming edges from the inputs); the networks constructed in [1] do not use them.

The idea: in [1] the inhibitors estimate the number of firing outputs, which changes from step to step, so the
estimate is one step old when it acts, and a history period repairs this. Here ceil(log2 n) inhibitors estimate
the number m of firing inputs, which is fixed. Silent outputs with firing input then start with probability
about 1/m, so exactly one starts with constant probability. Two more inhibitors keep a single winner and clear
the outputs after a collision.

## 1. The network

Model of [1], Section 2: discrete time; a non-input neuron u fires at time t+1 with probability
f(sum of w(v,u) over the neurons v that fire at time t, minus b(u)), independently given the configuration at
time t; here f(x) = 1/(1 + e^{-x}). Inputs are fixed over time.

Let n >= 2, L = ceil(log2 n) and gamma > 0. The network C_{n,gamma} has inputs x_1..x_n, outputs y_1..y_n and
L + 2 inhibitory auxiliary neurons c_1, ..., c_L (counters), a_s (stability) and a_c (collision). Put
B = 2 gamma + (L + 1) ln 2.

| Edge or bias | Value |
|---|---|
| w(x_i, c_j), all i, j | gamma |
| b(c_j) | (2^j - 1/2) gamma |
| w(y_i, a_s), w(y_i, a_c), all i | gamma |
| b(a_s) | gamma / 2 |
| b(a_c) | 3 gamma / 2 |
| w(x_i, y_i) | B + gamma - ln 2 |
| w(y_i, y_i) | B |
| w(a_s, y_i), all i | - gamma |
| w(a_c, y_i), all i | - (B + gamma) |
| w(c_j, y_i), all i, j | - ln 2 |
| b(y_i) | B + gamma |

All other weights are 0. Inputs and outputs are excitatory and the auxiliary neurons are inhibitory, as the
model requires. There are no edges between auxiliary neurons and no history period.

**Theorem.** Let n >= 2, ts >= 1, 0 < delta <= 1/2, tc >= 5 + 5 ceil(25 ln(2/delta)) and
gamma >= 2 ln(2 (n + L + 2)(tc + ts)/delta). Then C_{n,gamma} solves WTA(n, tc, ts, delta) ([1], Def. 2.7).
Outside an event of probability at most delta/2, the time until the valid configuration is reached is at most
5 + 5 G, where G is a geometric variable with success probability 1/25; so the convergence time does not grow
with n.

## 2. Proof

Fix an input X with m firing inputs and an initial configuration. Let k_t be the number of firing outputs at
time t, and for m >= 1 let J = floor(log2 m) and p = 1/(1 + 2^{J+1}).

**Transition rules.** Call a step *regular* if every neuron behaves as follows; the potentials are computed
from the table.

1. Counter c_j fires at t+1 iff m >= 2^j (potential (m - 2^j + 1/2) gamma, at least gamma/2 in absolute value).
   So from time 1 on exactly J counters fire (none if m = 0).
2. a_s fires at t+1 iff k_t >= 1, and a_c fires at t+1 iff k_t >= 2 (potentials (k_t - 1/2) gamma and
   (k_t - 3/2) gamma).
3. An output with silent input is silent at t+1 (potential at most B - (B + gamma) = - gamma).
For an output with firing input, at a time t >= 1 with J counters firing:
4. if it fires at t and a_c is silent at t, it fires at t+1 (potential at least
   B - ln 2 - gamma - J ln 2 >= gamma);
5. if it fires at t and a_c fires at t, it is silent at t+1 (potential at most - ln 2 - gamma);
6. if it is silent at t and a_s or a_c fires at t, it is silent at t+1 (potential at most - gamma);
7. if it is silent at t and a_s, a_c are silent at t, it fires at t+1 with probability exactly
   f(-(J + 1) ln 2) = p, independently of the other neurons.

In rules 1 to 6 the stated behaviour has probability at least 1 - e^{-gamma/2} per neuron and step. Let E be
the event that all steps up to time tc + ts are regular in the sense of rules 1 to 6. By a union bound over
n + L + 2 neurons and tc + ts steps, P[E^c] <= (n + L + 2)(tc + ts) e^{-gamma/2} <= delta/2.

If m = 0, on E no output fires from time 1 on, which is the valid configuration. Let m >= 1. On E, from time
1 on only outputs with firing input fire (rule 3), and the pair (a_s, a_c) at a time t >= 1 is one of (0,0),
(1,0), (1,1) (rule 2).

Two kinds of configurations at a time t >= 1:
- *stable*: k_t = 1 and (a_s, a_c) = (1,0). By rules 2, 4 and 6 the next configuration is stable with the same
  firing output. So on E the output configuration is valid and fixed from t on.
- *idle*: k_t = 0 and (a_s, a_c) = (0,0).

**Lemma 1 (reaching idle or stable).** On E, some time t <= 5 is idle or stable.

*Proof.* Consider time 1.
- (a_s, a_c) = (1,1): k_2 = 0 (rules 5, 6). If a_s is silent at time 2, time 2 is idle. Otherwise k_3 = 0 and
  both auxiliary neurons are silent at time 3 (rule 2), so time 3 is idle.
- (a_s, a_c) = (1,0): k_2 = k_1 (rules 4, 6). If k_1 = 0, time 2 is idle. If k_1 = 1, time 2 is stable. If
  k_1 >= 2, the pattern at time 2 is (1,1), so k_3 = 0 with pattern (1,1) and k_4 = 0 with pattern (0,0):
  time 4 is idle.
- (a_s, a_c) = (0,0): if k_1 = 0, time 1 is idle. If k_1 >= 2, then k_2 >= 2 with pattern (1,1), k_3 = 0 with
  pattern (1,1), and time 4 is idle. If k_1 = 1, the pattern at time 2 is (1,0); if k_2 = 1, time 2 is stable,
  and otherwise k_3 = k_2 >= 2 with pattern (1,1), k_4 = 0 with pattern (1,1), and time 5 is idle. QED

**Lemma 2 (one attempt).** Let time t >= 1 be idle. On E, one of the times t+1, ..., t+5 is idle or stable,
and with probability at least sigma := 1/25, over the random choices of rule 7 at the two steps after t, time
t+2 is stable and the output configuration is valid and fixed from t+1 on.

*Proof.* At t+1 each of the m outputs with firing input fires independently with probability p (rule 7), and
the pattern at t+1 is (0,0).
- k_{t+1} = 0: time t+1 is idle.
- k_{t+1} = 1: at t+2 the firing output fires again (rule 4), each of the other m - 1 outputs with firing input
  starts with probability p, and the pattern is (1,0). If none starts, time t+2 is stable. Otherwise
  k_{t+3} = k_{t+2} >= 2 with pattern (1,1), k_{t+4} = 0 with pattern (1,1), and time t+5 is idle.
- k_{t+1} >= 2: the pattern at t+2 is (1,1) and k_{t+2} >= 2, so k_{t+3} = 0 with pattern (1,1), and time t+4
  is idle.
The probability of the stable outcome is m p (1 - p)^{m-1} (1 - p)^{m-1}. With 2^J <= m < 2^{J+1}:
m p >= 2^J/(1 + 2^{J+1}) >= 1/3, and (m - 1) p/(1 - p) = (m - 1)/2^{J+1} < 1, so
(1 - p)^{2(m-1)} >= e^{-2(m-1)p/(1-p)} >= e^{-2}. Hence the probability is at least e^{-2}/3 > 1/25. QED

**Proof of the theorem.** On E, by Lemma 1 some time t_0 <= 5 is idle or stable, and by Lemma 2 the attempts
that start at idle times follow each other at distances of at most 5 steps, each ending stable with probability
at least sigma given the past. The probability that none of the first i = ceil(25 ln(2/delta)) attempts is
stable is at most (1 - 1/25)^i <= delta/2. Otherwise a valid output configuration is reached by time
5 + 5 i - 1 <= tc and, on E, kept up to time tc + ts. The failure probability is at most delta/2 + delta/2.
The number of attempts until the first stable one is dominated by a geometric variable with success
probability 1/25. QED

Content of the statement: with probability at least 1/25 an attempt from an idle time gives a valid
configuration two steps later, for every n and m, and the simulation below shows convergence times that do not
grow with n. The exact minimum of m p (1 - p)^{2(m-1)} over m <= 2^20 is 0.1353 (limit e^{-2}).

## 3. Scope

- The counters read the inputs. For networks whose auxiliary neurons have incoming edges from the outputs only,
  the question of [1] is not addressed here.
- The weights grow with gamma = O(log(n (tc + ts)/delta)), as in the networks of [1].
- The lower bounds of [1], Section 4 concern one or two auxiliary neurons and are not affected.
- The constants (25 attempts in expectation in the proof, about 7 in the limit) are not optimized.

## 4. Simulation

`sim/const_time.py` simulates C_{n,gamma} neuron by neuron for n = 16, 256, 4096, several numbers m of firing
inputs from 1 to n, and 200 runs each from random initial configurations (random outputs, auxiliary neurons
and counters), with ts = 300. Every run reaches a valid configuration that is kept for 300 steps. Mean
convergence times (file `sim/results/const_time.csv`):

| n | m = 1 | m = 2 | m = n - 1 | m = n |
|---|---|---|---|---|
| 16 | 4.8 | 7.3 | 18.7 | 10.0 |
| 256 | 4.7 | 6.9 | 22.7 | 11.8 |
| 4096 | 4.9 | 6.6 | 23.0 | 10.5 |

The largest mean over all tested m is 18.7, 22.7 and 23.0 steps for the three sizes. The script asserts that
all runs converge and that the mean does not grow with n.

## Use of AI

The construction, the proof and the simulation were produced with Claude Fable 5.2 (Anthropic).

## References

[1] N. Lynch, C. Musco, M. Parter. Winner-Take-All Computation in Spiking Neural Networks. arXiv:1904.12591.
