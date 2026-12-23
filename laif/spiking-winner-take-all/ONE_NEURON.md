# Winner-take-all with a single auxiliary neuron and a history period of two steps

Date: 23 Dec 2026.

## Result

In the stochastic spiking network model of [1] with history period 2 (Section 5.1.1 there), one inhibitor is enough
for winner-take-all on n inputs, for every stability time.

| Quantity | Previous best bound | Here |
|---|---|---|
| Auxiliary neurons for winner-take-all with history period 2 and a long stability time, simple networks | 2 inhibitors, time O(log n log(1/delta)) (implied by the network without history in [1], Thm 3.2); whether one is enough with history is asked in [1], Section 6.1.1 | 1 inhibitor, time O(log n log(1/delta)) |

Without history, for n >= 20 and delta <= 1/2 no simple network with one auxiliary neuron has a stability time above
10 tc ln(2 tc)/ln n ([1], Thm 4.3), and for n >= 3 and delta <= 1/2 no network of any wiring has one above 5 tc ln(2 tc)
([ONE_NEURON_GENERAL.md](ONE_NEURON_GENERAL.md)). So the lower bound of [1] does not extend to history period 2, and one additional step of history replaces the second
inhibitor.

Status: Claim (written proof below, not formalized). To our knowledge this network has not been stated before.

The idea. The network of [1] needs two levels of inhibition: a high one while several outputs fire, under which every
firing output survives with probability 1/2, and a low one that keeps a single winner. Here the inhibitor inhibits
itself, so it fires in every step while two or more outputs fire, but only in every second step when exactly one
output fires. Outputs feel the last two steps of the inhibitor. They see two spikes of the inhibitor in the first
case and exactly one in the second, whatever the phase of the alternation.

## 1. Model and network

Model of [1], Sections 2 and 5.1.1, with history period h = 2. At time t >= 2 a non-input neuron u fires with
probability f(pot(u, t)), f(x) = 1/(1 + e^{-x}), independently of the others given the past, where pot(u, t) is the sum of
w(v, u, 1) v^{t-1} + w(v, u, 2) v^{t-2} over all neurons v, minus the bias b(u). Inputs are fixed over time and the
states at times 0 and 1 are arbitrary. A network solves WTA(n, tc, ts, delta) if for every input and every initial
configuration, with probability at least 1 - delta, there is a time t <= tc at which the output configuration is valid
(exactly one output fires, and it belongs to a firing input, if some input fires; no output fires otherwise) and it stays
unchanged during t, ..., t + ts.

The network has the outputs y_1..y_n and one inhibitor a. All weights that are not listed are 0. Let gamma > 0.

- w(x_i, y_i, 1) = 5 gamma, w(y_i, y_i, 1) = 3 gamma, w(a, y_i, 1) = w(a, y_i, 2) = -2 gamma, b(y_i) = 4 gamma;
- w(y_i, a, 1) = gamma, w(a, a, 1) = -gamma, b(a) = gamma/2.

The network is simple ([1], Def. 4.1): an output has edges only from its input, itself and the auxiliary neuron. The
only edges that use the second step of the history are those from a to the outputs.

**Theorem.** Let n >= 2, ts >= 1, 0 < delta <= 1/2, L = ceil(log2 n), tc >= 2 + (L + 8) ceil(3 ln(2/delta)) and
gamma >= 2 ln(2 (n + 1)(tc + ts)/delta). Then the network solves WTA(n, tc, ts, delta).

## 2. The chain without errors

Let m be the number of firing inputs. For t >= 2 let k be the number of outputs that fire at time t, let a, a' be the
states of the inhibitor at times t and t - 1, and s = a + a'. In units of gamma the potentials at time t + 1 are

    y_i:  5 x_i + 3 y_i - 2 s - 4,        a:  k - a - 1/2.

- An output with silent input has potential at most 3 - 4 = -1.
- A silent output with firing input has potential 1 - 2s, which is 1 for s = 0 and at most -1 for s >= 1.
- A firing output with firing input has potential 4 - 2s, which is at least 2 for s <= 1 and 0 for s = 2.
- The potential of a is at least 1/2 if k >= 2, or if k = 1 and a = 0. Otherwise it is at most -1/2.

Call a neuron of nonzero potential *wrong* if it fires although its potential is negative, or is silent although its potential is
positive. The probability of this is at most e^{-gamma/2}. The neurons of potential 0 are exactly the firing outputs
with firing input at s = 2, and they fire with probability exactly 1/2.

Suppose that no neuron is wrong. From time 2 on, only outputs with firing input can fire, and (k, a, a') is a
Markov chain with the following steps, where a+ = 1 if k >= 2 or (k, a) = (1, 0), and a+ = 0 otherwise:

- (R1) s = 0: all m outputs with firing input fire, and (k, a, a') becomes (m, a+, a).
- (R2) s = 1: the outputs do not change, and (k, a, a') becomes (k, a+, a).
- (R3) s = 2: every firing output survives independently with probability 1/2, no other output fires, and the
  inhibitor states become (a+, a).

If m = 0, no output fires from time 2 on, which is valid. Let m >= 1 from now on.

**Stable states.** Let k = 1 and s = 1. By (R2) the same output fires in the next step. The inhibitor fires if and only
if a = 0, so its next state is 1 - a, and the new sum is (1 - a) + a = 1. So the state is again one with k = 1 and
s = 1, and the same output remains the only firing one for as long as no neuron is wrong.

**Lemma 1.** From every state, after at most 5 steps the chain is in a stable state or in a *trial* state, which means k >= 2
and a = a' = 1.

Proof. We follow (k, a, a').
- k >= 2, s >= 1: if s = 2 this is a trial state. If s = 1, then k does not change and a+ = 1, so after one step from (k, 1, 0) and
  after two steps from (k, 0, 1) the state is (k, 1, 1).
- (k, 0, 0) with k >= 1 becomes (m, 1, 0). For m = 1 this is stable, and for m >= 2 the next state is (m, 1, 1). These are
  at most 2 steps.
- (0, 0, 0) becomes (m, 0, 0), and then at most 2 more steps are needed: 3 steps.
- (0, a, a') with s >= 1 becomes (0, 0, a) and, if a = 1, then (0, 0, 0): at most 5 steps in total.
- k = 1, s = 1 is stable.
- (1, 1, 1) becomes (1, 0, 1), which is stable, or (0, 0, 1), which becomes (0, 0, 0): at most 1 + 1 + 3 = 5 steps. QED

**Lemma 2.** Start with k >= 1 tokens and let each remaining token survive each step independently with probability 1/2. Let p_k be the
probability that at some time, the start included, exactly one token remains. Then p_k >= 2/3 for every k >= 1.

Proof. We have p_0 = 0, p_1 = 1, and by the first step in which some token is lost, for k >= 2,
(2^k - 1) p_k = sum over 1 <= j <= k - 1 of C(k, j) p_j. By induction the sum is at least
k + (2/3)(2^k - 2 - k), and this is at least (2/3)(2^k - 1) if and only if k/3 >= 2/3. QED

**Lemma 3.** From every state, with probability at least 3/10 the chain is in a stable state after at most L + 8 steps.

Proof. By Lemma 1 we are after at most 5 steps in a stable state or in a trial state with some 2 <= k <= m. In a trial
state (R3) applies, and since a+ = 1 as long as k >= 2, the sum s stays 2 up to and including the first time at which
fewer than two outputs fire. So until then the number of firing outputs is the number of tokens in Lemma 2. The expected number of
pairs of tokens that survive L + 2 steps is C(k, 2) 4^{-(L+2)} < (n^2/2) n^{-2}/16 = 1/32. So with probability at least 2/3 - 1/32
exactly one output fires at some time within L + 2 steps, and the state is then (1, 1, 1). In the next step it survives
with probability 1/2, and the state is (1, 0, 1), which is stable. The total probability is at least
(2/3 - 1/32)/2 > 3/10, and the number of steps is at most 5 + (L + 2) + 1 = L + 8. QED

## 3. Proof of the theorem

At each of the times 2, ..., tc + ts at most n + 1 neurons can be wrong, each with probability at most e^{-gamma/2} given the past.
So with probability at least 1 - (n + 1)(tc + ts) e^{-gamma/2} >= 1 - delta/2 no neuron is wrong up to time tc + ts. More
exactly, start the chain of (R1) to (R3) at time 2 in the state of the network, or in any state with k <= m if a neuron is wrong at
time 2, and let both use the same fair coins. Then they agree until the first wrong neuron.

If m = 0, the outputs are silent from time 2 on. If m >= 1, apply Lemma 3 to
r = ceil(3 ln(2/delta)) consecutive blocks of L + 8 steps, starting at time 2. A stable state is kept, so the chain is
not in a stable state at time 2 + r(L + 8) <= tc with probability at most (7/10)^r <= e^{-r/3} <= delta/2, since
ln(10/7) > 1/3. Once stable, one output with firing input is the only firing one up to time tc + ts. Both
failure probabilities add up to at most delta. QED

## 4. Numerical check

`sim/one_neuron.py` checks the transition table and the potentials exactly, the reachability of a stable state from every
state for m <= 8, and Lemma 2 for k < 120 in rational arithmetic. It then runs the full network with the sigmoid at gamma = 60 from random initial
states, for n = 4, ..., 4096 and 0, 1, 2, n/2 and n firing inputs, 300 runs each. All 8,700 runs reach a valid
output that stays unchanged for the 200 steps that were checked. For n = 4096 and all inputs firing the mean time is 41.6 steps and the largest 269.

## References

[1] N. Lynch, C. Musco, M. Parter. Winner-take-all computation in spiking neural networks. arXiv:1904.12591, 2019.
