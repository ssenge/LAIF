# Constant-time winner-take-all without history, with floor(log2 n) + 1 inhibitors

Date: 23 Dec 2026.

## Result

In the stochastic spiking network model of [1] without history, where every neuron, also an inhibitor, reacts one step
after the neurons it listens to, floor(log2 n) + 1 inhibitors that read only the outputs and each other are enough to select a winner in O(1)
steps with constant probability. (In the model of [2] inhibitors react within the same round, and constant time with O(log n) inhibitors is shown there.)

Whether constant time is possible without history is asked in [1], Section 6.1.1. Two networks with O(log n) auxiliary neurons that achieve
it are given in [CONSTANT_TIME.md](CONSTANT_TIME.md). The network on this page needs fewer auxiliary neurons.

| Auxiliary neurons for constant time, no history | Number |
|---|---|
| Previous best bound (priority network, see [CONSTANT_TIME.md](CONSTANT_TIME.md)) | n - 1 |
| CONSTANT_TIME.md, network C (inhibitors read the inputs) | ceil(log2 n) + 2 |
| CONSTANT_TIME.md, network D (reads only the outputs) | 4 ceil(log2 n) + 3 |
| Here (reads only the outputs) | floor(log2 n) + 1 |
| For comparison, with a history period of 2 ([1], Thm 5.3) | ceil(log2 n) + 1 |

The network is simple in the sense of [1], Def. 4.1: an output has edges only from its input, itself and the auxiliary neurons.

Status: Claim (written proof below, not formalized). To our knowledge this network has not been stated before.

The idea. In [1] the number k of firing outputs is measured by inhibitors with the thresholds 2, 4, 8, ..., and these let
every output survive with a probability of about 1/k. The measurement is one step old. So when one winner is left, the
inhibitors still react to the k outputs before it, and they switch it off. In [1] the second step of the history brings
the winner back. Here the first counting inhibitor also inhibits all counting inhibitors, itself included. After every step in which
they fire they are silent for one step, and in that step the outputs only repeat themselves. So every measurement is used exactly once.

## 1. Model and network

Model of [1], Section 2. At time t + 1 every neuron u that is not an input fires with probability f(pot(u)),
f(x) = 1/(1 + e^{-x}), independently of the others given time t, where pot(u) is the sum of the weights w(v, u) over the
neurons v that fired at time t, minus the bias b(u). Inputs are fixed over time, and the state at time 0 is arbitrary. A
network solves WTA(n, tc, ts, delta) if for every input and every initial configuration, with probability at least
1 - delta, there is a time t <= tc at which the output configuration is valid (exactly one output fires, and it belongs to
a firing input, if some input fires; no output fires otherwise) and it stays unchanged during t, ..., t + ts.

Let n >= 2 and r = floor(log2 n). The network has the outputs y_1..y_n and the inhibitors s and g_1..g_r. Let gamma >= 1.

- w(x_i, y_i) = 4 gamma, w(y_i, y_i) = 2 gamma, w(s, y_i) = -2 gamma, b(y_i) = 3 gamma;
- w(g_1, y_i) = -gamma, and w(g_j, y_i) = -ln((2^j - 1)/(2^(j-1) - 1)) for j >= 2;
- w(y_i, s) = gamma, b(s) = gamma/2;
- w(y_i, g_j) = gamma, w(g_1, g_j) = -n gamma for all j including j = 1, b(g_j) = (2^j - 1/2) gamma.

All other weights are 0. The outputs have only outgoing weights >= 0 and the inhibitors only weights <= 0.

**Theorem 1.** Let n >= 2, ts >= 1, 0 < delta <= 1/2, tc >= 2 + 5 ceil(5 ln(2/delta)) and
gamma >= 2 ln(4 n (tc + ts)/delta). Then the network solves WTA(n, tc, ts, delta) with floor(log2 n) + 1 inhibitors.

**Theorem 2.** Let n >= 2, ts >= 1 and gamma >= 4 ln(4n (22 + ts)). Then the expected time until the network reaches a valid output
configuration that stays unchanged for ts further steps is at most 46, from every initial configuration. So the network solves
WTA-EXP(n, 46, ts) of [1], Def. 2.9.

## 2. The rules

Let k be the number of firing outputs at time t. We say that the state has *level* j if exactly g_1, ..., g_j fire among the
counting inhibitors, and level 0 if none of them fires. We call a state *ordered* if it has a level, and s fires if the level is not 0.

In an ordered state of level j the potentials at time t + 1 are as follows.

- An output with silent input has potential at most 2 gamma - 3 gamma = -gamma.
- A silent output with firing input has potential gamma if s is silent, and at most -gamma if s fires.
- A firing output with firing input has potential at least gamma at level 0. At level j >= 1 the inhibitor s fires, and the
  potential is 4 gamma + 2 gamma - 2 gamma - 3 gamma - gamma - ln(2^j - 1) = -ln(2^j - 1). So the output fires with
  probability exactly 2^-j.
- s has the potential k gamma - gamma/2, which is at least gamma/2 if k >= 1 and is -gamma/2 if k = 0.
- g_j has the potential (k - 2^j + 1/2) gamma if g_1 is silent. This is at least gamma/2 if k >= 2^j, and at most
  -gamma/2 otherwise. If g_1 fires, the potential is at most (1/2 - 2^j) gamma < -gamma/2.

The rules for s and g_j hold in every state, ordered or not. In both theorems gamma/2 > ln n, so |ln(2^j - 1)| < gamma/2 for every j <= r.
So in an ordered state every neuron has a potential of absolute value at least gamma/2, except the firing outputs with firing input at a
level j >= 1.

**The ideal chain.** In the *ideal chain* a neuron with a potential of at least gamma/2 fires, a neuron with a potential of at most -gamma/2 is
silent, and every other neuron fires with probability f(pot), independently. A neuron with |pot| >= gamma/2 behaves differently in the network with probability at
most e^{-gamma/2}. So the network and the ideal chain can be coupled such that they are equal until the first *error*, and each neuron makes an error in a
step with probability at most e^{-gamma/2}. In the rest of this section and in Lemmas 1 to 3 we look at the ideal chain.

**Lemma 1.** From time 1 on every state is ordered.

Proof. At time t + 1 either all g_j are silent, or g_1 was silent at time t and exactly the g_j with 2^j <= k fire. In the second
case the state has a level, and if the level is not 0, then k >= 2, so s fires. QED

Let m be the number of firing inputs. From time 2 on only outputs with firing input fire. For k >= 1 let
l(k) = floor(log2 k). In ordered states we have the following rules.

- (R1) Level 0, s silent: all m outputs with firing input fire next.
- (R2) Level 0, s fires: the outputs do not change (after time 2).
- (R3) Level j >= 1: every firing output survives independently with probability 2^-j, and no other output fires.

At the next time s fires if and only if k >= 1. The next level is 0 after a state of level j >= 1, and also if k = 0. Otherwise it is l(k).

**Stable states.** Let m >= 1, let k = 1, let s fire, and let the level be 0. By (R2) the same output fires next, s fires, and the level is
l(1) = 0. So the state repeats itself forever. If m = 0, then no output fires from time 2 on, which is valid.

**Lemma 2.** Let m >= 1. From every time t >= 2, after at most 4 steps the state is stable, or it is a *trial*: a state in which
s fires, k >= 2, and the level is l(k).

Proof. If s is silent at time t, then no output fired at time t - 1. The state at time t - 1 is ordered, so by (R1) k = m if s was silent
at time t - 1, and k = 0 if s fired at time t - 1. The level at time t is 0 then. So for t >= 2 only the following cases are possible.

1. s is silent, the level is 0, k = m. By (R1) the next state has m firing outputs, s fires, and the level is l(m). This is stable for
   m = 1 and a trial for m >= 2. One step.
2. s is silent, the level is 0, k = 0. By (R1) the next state is that of case 1. Two steps.
3. s fires, k = 0. The next state has no firing output, s is silent, and the level is 0, as in case 2. Three steps.
4. s fires, k >= 1, level 0. For k = 1 the state is stable. For k >= 2 the next state has the same outputs and level l(k), so it is a trial. One step.
5. s fires, k >= 1, level j >= 1. The next state has level 0, and s fires. It is that of case 4 or of case 3. At most four steps. QED

**Lemma 3.** After a trial the next state is stable with probability more than 1/5.

Proof. Let j = l(k) >= 1, p = 2^-j, and N = 1/p, so N <= k <= 2N - 1. The next state has level 0, and s fires, so it is stable if exactly one output
survives. This has the probability P(k) = k p (1 - p)^(k-1). The ratio P(k+1)/P(k) = (1 + 1/k)(1 - p) decreases in k, so on the interval
P is smallest at one of its ends. We have (1 - 1/N)^(N-1) >= 1/e. So P(N) = (1 - 1/N)^(N-1) >= 1/e, and
P(2N - 1) = (2 - 1/N) (1 - 1/N)^(2N-2) >= (3/2)/e^2 > 1/5. QED

*Proof of Theorem 1.* The network has n outputs and r + 1 <= n inhibitors. So the probability of an error in the first tc + ts steps
is at most 2n (tc + ts) e^{-gamma/2} <= delta/2. Consider the ideal chain. For m = 0 the output configuration is valid and fixed from time 2 on.
For m >= 1 we divide the time from 2 on into blocks of 5 steps. By Lemmas 2 and 3, and since stable states stay stable, each block that does not start in a
stable state ends in one with probability more than 1/5, whatever happened before. So with c = ceil(5 ln(2/delta)) the state is not stable at time 2 + 5c with
probability at most (4/5)^c <= e^{-c/5} <= delta/2. From the first stable state on the output configuration is valid and does not change. Both
probabilities together are at most delta. QED

*Proof of Theorem 2.* Let T = 22 = 2 + 5 * 4. An *attempt* starts in any configuration. It succeeds if the state is stable (for m = 0: no output fires, and this does
not change) after at most T steps and there is no error in the first T + ts steps. Otherwise it ends at the first error, or after T steps if no stable
state was reached by then, and the next attempt starts. The probability q of an error in T + ts steps is at most
2n (T + ts) e^{-gamma/2} <= 1/(8n (T + ts)) <= 1/16. So an attempt succeeds with probability at least 1 - (4/5)^4 - 1/16 > 1/2. An attempt that fails has at most T steps, or at
most T + ts steps if there is an error. So the expected number of its steps is at most T + q (T + ts) <= T + 1 = 23, whatever happened before. The attempt
with number i + 1 takes place with probability at most 2^-i. So the expected time until the wanted configuration is at most 23 (1 + 1/2 + 1/4 + ...) = 46. QED

## 4. Simulation

`sim/no_history.py` checks the potentials and rules of Section 2 for all inputs, outputs and ordered inhibitor states for n = 2, ..., 5, and runs the network with the
sigmoid from random initial states for n up to 65,536. All runs reached a valid configuration that stayed for 200 steps. If all inputs fire, the mean
time was between 4 and 8 steps.

## References

1. N. Lynch, C. Musco, M. Parter. Winner-take-all computation in spiking neural networks. arXiv:1904.12591, 2019.
2. N. Lynch, C. Musco, M. Parter. Computational tradeoffs in biological neural networks: self-stabilizing winner-take-all networks. arXiv:1610.02084, 2016.
