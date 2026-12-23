# Winner-take-all with two inhibitors in O(log log n) steps when outputs may be connected

Date: 23 Dec 2026.

## Result

In the basic stochastic spiking network model of [1] (no history period), two inhibitors and suitable excitatory edges between the outputs
solve winner-take-all on n inputs, for every stability time ts, in

- O(log log n · log(1/delta)) steps if one of the first n - O(log log n) inputs fires, or if no input fires,
- O((log log n)^2 · log(1/delta)) steps for every input.

| Quantity | Previous best bound | Here |
|---|---|---|
| Convergence time with two auxiliary neurons, no history period, any stability time | O(log n log(1/delta)) ([1], Thm 3.2). For symmetric networks, which have no edges between different outputs, at least ln n/(30 ln ln n) at long stability times ([1], Thm 4.14), and Omega(log n) ([README.md](README.md)). For the bound of [1] it is conjectured there (after Thm 4.14 and in Section 6.1.1) that it holds for every network with two auxiliary neurons | O((log log n)^2 log(1/delta)) with edges between outputs |

So a network with edges between outputs needs only O((log log n)^2) steps at constant delta, and the bound conjectured in [1] does not extend to this case.
The network also has an edge between the two inhibitors, and its outputs have different weights.
This is a statement about large n: the range tc <= ln n/(30 ln ln n) of [1] contains a positive integer only for ln n > 150, that is n > 10^65, and the
constants of the network here are not optimized. For one auxiliary neuron the
picture is different: there the lower bound extends to every wiring up to a factor in ts ([ONE_NEURON_GENERAL.md](ONE_NEURON_GENERAL.md)).

Status: Claim (written proof below, not formalized). To our knowledge this network has not been stated before.

The idea. A few outputs, O(log log n) of them, serve as a clock while the others compete. The clock tells the inhibitor which threshold to use, so that one
inhibitor can thin the firing outputs from about K 2^(2^(b+1)) to about K 2^(2^b) for b = B - 1, ..., 0, one level after the other. The number of levels is
log log n, and O(log log log n) halving steps finish. The outputs of the clock are outputs too, so they must be able to win if
no other input fires, and they must be silent at the end if they have not won.

## 1. Model and network

Model of [1], Section 2: a non-input neuron fires at time t + 1 with probability f(pot), f(v) = 1/(1 + e^{-v}), independently of the others given
the configuration at time t, where pot is the weighted sum of the neurons that fired at time t minus the bias. Biases are nonnegative, and
the outgoing weights of a neuron have one sign. Inputs are fixed over time and excitatory. Outputs are excitatory. WTA(n, tc, ts, delta) is as in [1], Def. 2.7: from
every initial configuration, with probability at least 1 - delta, there is a time t <= tc at which the outputs are valid and stay unchanged up to
t + ts.

**Levels.** Let B = ceil(log2 log2 n), K = 8 + 4 ceil(ln(B + 1)), and for b = B - 1, ..., 0 with K 2^(2^b) <= n let the level b have the threshold
theta = K 2^(2^b) and the survival probability q = 2^(-2^b)/2. After them come ceil(log2(2K)) + 2 levels with theta = 2 and q = 1/2. Number all
levels 1, ..., I in this order, so I = O(log log n).

**Outputs.** There are S = 8I + 9 *special* outputs in layers 0, ..., 2I + 2: four in each of the layers 0, ..., 2I + 1 and one, called U, in the layer 2I + 2. The
other N = n - S outputs are *ordinary*. We take n so large that N >= 1. Layer 1 is the *start*, layer 2i *evaluates* and layer
2i + 1 *applies* level i. The two inhibitors are a and s.

Let gamma >= ln n, L = ln(8S - 1), so that f(-L) = 1/(8S) =: p, and tau = 7 gamma. We write x for the state of the own input of an output, k for the number of firing ordinary
outputs, and a, s for the states of the inhibitors. The potentials are as follows.

*Ordinary output* with own state y:

    11 gamma x + 7 gamma y - 4 gamma a - 5 gamma s - 10 gamma + (sum of e over the firing special outputs).

Here e = gamma/2 in layer 1, e = (gamma + ln(q/(1 - q)))/4 in layer 2i + 1 for the q of level i, i = 1, ..., I, and e = 0 otherwise. Since theta <= n, every level has
q >= K/(2n) >= 6/n, so e >= 0.

*Special output* with own state z and c firing outputs in the layer before:

- layers r >= 2:  -(L + tau) + tau x + (L + tau + gamma) z + (L + tau - gamma) c - (tau + 2 gamma) s - tau a;
- layer 1: the same with the weight -(4(L + tau - gamma) + tau + 2 gamma) of s;
- layer 0:  -(L + tau - 3 gamma) + (tau - 3 gamma) x + (L + tau + gamma) z + A k - (n A + L + tau + 2 gamma) s - tau a, with A = L + tau - gamma.

*Inhibitor a*, with W = (2n + 16) gamma:  2 gamma k - W s - gamma + (sum of E over the firing special outputs), where E = (W + 2 gamma - 2 gamma theta)/4 in layer 2i for the
threshold of level i, E = W for U, and E = 2 gamma otherwise.

*Inhibitor s*:  2 gamma k + 2 n gamma Z + (2n - 1) gamma u - (2n + 1) gamma, where Z is the number of firing special outputs other than U, and u
is the state of U.

All thresholds are at most n, so E >= 2 gamma in every case, and all signs are as the model demands.

## 2. Rules without errors

The following rules are read off from the potentials. In the layers 2i and 2i + 1 the index i runs from 1 to I. "On" and "off" mean a potential of at least gamma and at most -gamma. A neuron makes an *error* if it does not follow a rule that
applies. This has probability at most e^{-gamma}.

*Ordinary outputs*, if at most one special output fires, or all firing special outputs lie in layers 0 and 1, or all lie in one layer:

- (Y0) x = 0: off.
- (Y1) x = 1, y = 0: on if (a, s) = (0, 0) and no special output of a layer 2i + 1 fires; off if a = 1 or s = 1.
- (Y2) x = y = 1: on if a = 0 or s = 0.
- (Y3) x = y = 1, a = s = 1: on if layer 1 fires completely; with probability exactly q if all outputs of the layer 2i + 1 and no other special ones fire; off if no special
  output of layer 1 or of a layer 2i + 1 fires.

For the proof: with E' the sum of the e, which is at most 2 gamma, the potentials are at most -10 gamma + 7 gamma + 2 gamma for x = 0; gamma - 4 gamma a - 5 gamma s + E' for (Y1); 8 gamma - 4 gamma a - 5 gamma s + E' for (Y2) and
(Y3), which is -gamma + E' for a = s = 1. In (Y3) E' is 2 gamma, or gamma + ln(q/(1 - q)), or 0.

*Special outputs* (S1 and S3 hold for every configuration):

- (S1) s = 1: layers 0 and 1 are off, and an output of a layer r >= 2 is off if no output of the layer before fires.
- (S2) A complete layer r - 1 >= 1 switches the complete layer r on, for all values of x, a, s. A complete layer 0 switches layer 1 on if s = 0.
- (S3) s = 1: an output of a layer r >= 2 that is off itself is off next if exactly one output of the layer before fires.
- (S4) (a, s) = (1, 0), k = 0, exactly one special output fires: it stays on if its x is 1 and is off if its x is 0. All other special outputs are off.
- (S5) (a, s) = (0, 0): an output with x = 0 of a layer r >= 1 that is off itself stays off if at most one output of the layer before fires. An output with x = 1 that is off itself
  and has no firing output in the layer before (and k = 0 for layer 0) fires with probability exactly p. With x = 0 and k = 0 a silent output of layer 0 stays off.
  An output that is on and has x = 1 stays on.
- (S6) s = 0: layer 0 is on if k >= 2, or if k = 1 and a = 0. If k <= 1 and a = 1, then a silent output of layer 0 is off.
  If (a, s) = (1, 0), a silent output of a layer r >= 1 with no or one firing output in the layer before is off.

*Inhibitors*:

- (A0) s = 0: a fires next if k >= 1 or some special output fires, and is off otherwise.
- (A1) s = 1: a fires next if layer 2i is the only firing layer and complete, and k >= theta_i, or if U fires and k >= 1. It is off if layer 2i is the only firing
  one and k < theta_i, if only special outputs of layers 0 and 1 fire, if only the layer 2i + 1 fires, if no special output fires, or if exactly one special output fires and k = 0.
- (I0) s is off next if no special output fires, or if exactly one fires and k = 0.
- (I1) s is on next if two special outputs fire, or if one other than U fires and k >= 1, or if U fires and k >= 2.
- (I2) If U is the only firing special output and k = 1, then s fires with probability exactly 1/2.

The checks are direct. For instance (S2) with x = 0, a = s = 1, r >= 2: 4(L + tau - gamma) - (L + tau) - (tau + 2 gamma) - tau = 3L + tau - 6 gamma >= gamma. (S1) with x = z = 1, r >= 2:
gamma + tau - (tau + 2 gamma) = -gamma. (S4) and (S6) with x = 1, z = 0 and one firing output before: -L + (L + tau - gamma) - tau = -gamma. (S5) with x = 0: -(L + tau) + (L + tau - gamma) = -gamma.
(S6) for k = 2, a = 1, x = 0: L + gamma; for k = 1, a = 0, x = 0: 2 gamma; for k = 1, a = 1, x = 1: -gamma.
(A1) with complete layers 0 and 1 and k <= n: 2 n gamma + 16 gamma - gamma - W = -gamma.

## 3. Behaviour without errors

Let M be the number of ordinary outputs with firing input. The rules (Y1) to (Y3) are used only for states in which their condition on the special outputs holds.

Call a state *fresh* if a = s = 0 and no special output fires, and at most outputs with firing input fire. Call it *stable* if (a, s) = (1, 0) and exactly one output fires, and it has a firing input. If no input
fires, call a state in which no output fires, s = 0, stable too.

**Lemma 1.** A stable state is followed by a stable state with the same firing outputs.

Proof. One ordinary output: it stays on by (Y2), the others are off by (Y0) and (Y1), the special ones by (S6), and a is on by (A0), s off by (I0). One special output: (S4), (Y0), (Y1),
(A0) and (I0). No input: all outputs stay off by (Y0), (S5) and (S6), and s by (I0). QED

**Lemma 2 (recovery).** From every state, with probability at least 1/2 there is a fresh or a stable state within 2I + 12 steps.

Proof. *(i) Leaving s = 1.* While s = 1, by (S1) the lowest layer with a firing output increases in every step. So after at most 2I + 3 such steps no
special output fires, and s is off in the next step by (I0). Hence, if s = 1 at some time, there is a first later time t with s = 0, at most 2I + 5 steps later, and s = 1 at time t - 1. By (I1), at time t - 1 at most one special
output fired, and k = 0 at time t - 1 or no special output fired or the only one was U and k = 1. By (S1) and (S3) no special output fires at time t: one that fired at time t - 1 has no firing output in the layer before. By (A1) a is off at time t, unless U fired and
k = 1 at time t - 1. If a is off, the state is fresh. Otherwise, if a = 0 at time t - 1 and the input of the firing ordinary output fires, this output stays on by (Y2), and the state at time t is stable. If its input is silent,
it is switched off by (Y0), and if its input fires and a = 1 at time t - 1, by (Y3). In both cases no output fires at time t, and (a, s) = (1, 0). By (S6), (Y1), (A0) and (I0) the state at time t + 1 is fresh.

*(ii) s = 0 at the start.* If s = 1 at time 1, then (i) applies from there. Let s = 0 at times 0 and 1. By (I1) at most one special output fires at time 0. By (Y0) only
ordinary outputs with firing input fire at time 1. If no output fires at time 0, then a = 0 at time 1 by (A0). If a = 0 at time 0, the state at time 0 is fresh. If a = 1 at time 0, no output is switched on by (Y1) and (S6), and
the state at time 1 is fresh. If some output fires at time 0, then (a, s) = (1, 0) at time 1 by (A0). If at time 1 two special outputs fire, or one other than U and
k >= 1, or U and k >= 2, then s = 1 at time 2 by (I1). The remaining cases at time 1 are:
- k = 0 and no special output: at time 2 no output fires and (a, s) = (0, 0), a fresh state.
- k = 0 and one special output: stable if its input fires. Otherwise by (S4) no output fires at time 2, (a, s) = (1, 0), and the state at time 3 is fresh.
- k = 1 and no special output: stable.
- k >= 2 and no special output: by (S6) layer 0 fires at time 2, so s = 1 at time 3.
- k = 1 and U: by (I2) s = 1 at time 2 with probability 1/2.

So with probability at least 1/2 there is a fresh or stable state up to time 3, or s = 1 at some time up to 3. In the second case (i) gives a fresh or stable state
after at most 2I + 6 more steps. QED

**Lemma 3 (thinning).** Let k >= 1 and apply the levels 1, ..., I in turn: at level i, if k >= theta_i, replace k by a binomial variable with parameters k and q_i. If
1 <= k <= n at the start, then k = 1 at the end with probability at least 1/2.

Proof. For k = 1 nothing happens, since theta_i >= 2. Let k >= 2. Before level b we have k < 2^(2^b) · 2^(2^b) K = K 2^(2^(b+1)): this is true for the first level, since either K 2^(2^(b+1)) > n, or b = B - 1 and 2^(2^B) >= n.
If k < theta = K 2^(2^b), then k does not change. Otherwise the new value k' has a mean mu = kq with K/2 <= mu < theta/2. By Chebyshev's inequality
P(k' >= theta) <= mu/(theta - mu)^2 <= 2/theta, and the sum over all levels b is at most (2/K)(1/2 + 1/4 + 1/16 + 1/256 + ...) < 1.64/12 < 0.14. If k' < theta, the next level
starts with the bound that it needs. Since q <= 1/4, P(k' <= 1) = (1 - q)^k + kq(1 - q)^(k-1) <= e^{-mu}(1 + 4 mu/3), which is decreasing in mu, so it is at most e^{-K/2}(1 + 2K/3). With
8 + 4 ln(B + 1) <= K <= 12 + 4 ln(B + 1) the sum over the at most B levels is at most e^{-4} B (B + 1)^{-2} (9 + (8/3) ln(B + 1)) < 0.06. So with probability at least 0.8 we have 2 <= k < 2K before the levels with
theta = 2.

There each firing output survives with probability 1/2 in every level as long as k >= 2, and k = 1 is kept. By Lemma 2 of [ONE_NEURON.md](ONE_NEURON.md) the value 1 occurs in an unbounded sequence of such steps with probability at least 2/3. The
expected number of pairs that survive r = ceil(log2(2K)) + 2 steps is less than (2K)^2/2 · 4^{-r} <= 1/32. So k = 1 after r levels with probability at least 2/3 - 1/32 > 0.63, and 0.8 · 0.63 > 1/2. QED

**Lemma 4 (one pass).** Let M >= 1. From a fresh state, with probability at least 1/6 there is a stable state after at most 2I + 5 steps.

Proof. If k = 0 in the fresh state, then in the next step all M ordinary outputs with firing input fire by (Y1), (a, s) = (0, 0), and by (S5) no special output fires with probability at least
(1 - p)^S >= 7/8. So after one step the state is fresh with k = M. Now start at time 0 in a fresh state with k >= 1.

- Time 1: all M ordinary outputs with firing input fire by (Y1) and (Y2), layer 0 is complete by (S6), (a, s) = (1, 0), and with probability at least 7/8 no other special output fires.
- Time 2: the ordinary outputs are unchanged by (Y2). Layer 1 is complete by (S2), some outputs of layer 0 may still fire, the layers from 2 on are silent by (S6), and a = s = 1 by (A0) and (I1).
- Time 3: the ordinary outputs are unchanged by (Y3). Layers 0 and 1 are silent by (S1), layer 2 is the only firing layer and complete by (S1) and (S2), a = 0 by (A1), and s = 1.
- For i = 1, ..., I, at time 2i + 1 layer 2i is the only firing layer and complete, and (a, s) = (0, 1). At time 2i + 2 the ordinary outputs are unchanged, layer 2i + 1 is the only firing layer and complete, s = 1, and
  a = 1 if and only if k >= theta_i. At time 2i + 3 by (Y2) and (Y3) the ordinary outputs are unchanged if a was 0, and each firing one has survived independently with probability q_i if a was 1. The next layer is the only firing one and complete, and
  (a, s) = (0, 1) by (A1) and (I1).
- At time 2I + 3 the only firing special output is U, and k is the result of Lemma 3 for the start value M. So k = 1 with probability at least 1/2. In this case at time 2I + 4 the firing ordinary output is unchanged, U is silent by (S1),
  a = 1 by (A1), and s = 0 with probability 1/2 by (I2). Then the state is stable.

The probability is at least (7/8)^2 · 1/2 · 1/2 > 1/6. QED

**Lemma 5 (only special outputs).** Let M = 0 and let some input of a special output fire. From a fresh state, the expected time until a stable state is O(I^2).

Proof. Here k = 0 in every fresh state. Let r\* be an output with firing input in the highest layer that has one. In a step from a fresh state, r\* is the only output that fires next with probability p(1 - p)^{S-1} >= 7p/8. Then (a, s) = (0, 0). In the next step r\* stays
on, the outputs of the layer after it are off by (S5), since their inputs are silent, and each other output with firing input fires with probability p, since no output in the layer before it fires. So with probability at least 7/8 only r\* fires, and (a, s) = (1, 0) by (A0) and (I0): a stable
state. With probability at least 7/8 no output starts, and the state is fresh again after one step. In all other cases, which have probability at most 1/8, Lemma 2 gives a fresh or stable state after an expected
number of at most 2(2I + 12) + 2 further steps. So each visit to a fresh state costs O(I) expected steps and leads to a stable state with probability at least (7/8)^2 p >= 3/(32 S), and S = 8I + 9. QED

## 4. Theorem

**Theorem.** There is an absolute constant C such that for all n with S < n, all ts >= 1 and 0 < delta <= 1/2, the network with gamma = ln(2(n + 2)(tc + ts)/delta) solves WTA(n, tc, ts, delta) for
tc = ceil(C (log log n)^2 log(1/delta)). For every input in which no input fires, or in which the input of some ordinary output fires, a time tc = ceil(C log log n · log(1/delta)) is enough.

Proof. In each of the at most tc + ts steps each of the n + 2 neurons makes an error with probability at most e^{-gamma}. So with probability at least 1 - delta/2 there is no error up to time tc + ts. More exactly,
couple the network with a process that follows the rules and uses the same random choices where the rules leave them open, until the first error.

If M >= 1, then by Lemmas 2 and 4 from every state there is a stable state within 4I + 17 steps with probability at least 1/12. So it takes O(I) steps with constant probability, and O(I log(1/delta)) steps with probability at least 1 - delta/2.
If no input fires, a fresh state is stable, and Lemma 2 is enough. If only inputs of special outputs fire, Lemmas 2 and 5 and Markov's inequality give a stable state within O(I^2) steps with probability at least 1/2 from every state, and
O(I^2 log(1/delta)) steps with probability at least 1 - delta/2. By Lemma 1 a stable state keeps its outputs as long as no error occurs. Since I = B + O(log K) = O(log log n), the bounds follow. QED

For large n the time is far below ln n/(30 ln ln n), also for ts >= 32 ln n ln(2 tc), the range of [1], Thm 4.14. The network differs from the class of that theorem in the edges between different outputs, the edge from s to a, and the
different weights of the outputs.

## 5. Numerical check

`sim/two_inhibitors_fast.py <runs>` simulates the network with all potentials of Section 1 and the sigmoid, for gamma = 60, from random initial states in which the ordinary and the special outputs fire
with probabilities between 0 and 1. A run ends when the outputs have been valid and unchanged for 300 steps. All 1,760 runs ended, 40 for each entry. The table shows the mean and the largest number of steps until the stable output.

| Firing inputs | n = 256 (S = 89) | n = 1,024 (S = 89) | n = 8,192 (S = 97) | n = 65,536 (S = 97) |
|---|---|---|---|---|
| no input | 15, 24 | 12, 24 | 15, 26 | 16, 26 |
| 1 ordinary | 65, 158 | 62, 204 | 63, 136 | 72, 220 |
| 2 ordinary | 90, 303 | 94, 255 | 86, 245 | 84, 250 |
| half of all | 86, 277 | 71, 231 | 86, 365 | 87, 250 |
| all | 91, 329 | 102, 226 | 106, 255 | 88, 275 |
| all ordinary | 80, 282 | 78, 407 | 102, 551 | 82, 441 |
| 1 ordinary, all special | 70, 153 | 67, 255 | 71, 164 | 64, 235 |
| 2 ordinary, all special | 91, 260 | 89, 328 | 82, 274 | 95, 302 |
| 1 special | 792, 6,165 | 747, 2,644 | 755, 3,261 | 1047, 3,923 |
| 2 special | 415, 1,564 | 401, 1,105 | 453, 1,775 | 429, 1,510 |
| all special | 1911, 8,545 | 2437, 12,079 | 2742, 10,334 | 2537, 10,731 |

For inputs in which an ordinary output has a firing input, or none fires, the mean time changes little from n = 256 to n = 65,536. The other rows contain the waiting time for a random start with probability 1/(8S) per step.

## References

[1] N. Lynch, C. Musco, M. Parter. Winner-take-all computation in spiking neural networks. arXiv:1904.12591, 2019.
