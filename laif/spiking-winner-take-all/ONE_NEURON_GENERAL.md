# Winner-take-all needs two auxiliary neurons in every network of the basic spiking model

Date: 23 Dec 2026.

## Result

In the basic stochastic spiking network model of [1] (no history period), no network with a single auxiliary neuron
solves winner-take-all on n >= 3 inputs with a long stability time. The network may be wired in any way that the
model allows: inputs may excite all outputs, outputs may excite each other, and all weights and biases may differ.

| Quantity | Previous best bound | Here |
|---|---|---|
| Networks with one auxiliary neuron, stability time ts, failure probability at most 1/2 | impossible for simple networks (no edges between different outputs, none from an input to the output of another input), n >= 20 and ts > 10 tc ln(2 tc)/ln n ([1], Thm 4.3); conjectured in [1], Sections 4.1 and 6.1.1, for networks without structural restrictions | impossible for every network of the model, n >= 3 and ts > 5 tc ln(2 tc) |

So this proves the conjecture up to the factor (ln n)/2 in the condition on ts, which is more restrictive here for n >= 20. For n = 2 one auxiliary neuron is enough (Section 4), so
n >= 3 is needed. Two inhibitors are enough for every n ([1], Thm 3.2), and with a history period of two steps one is enough
([ONE_NEURON.md](ONE_NEURON.md)). So with the sigmoid of [1] and no history, for every n >= 3
the smallest number of auxiliary neurons that allows a stability time of any length at tc = O(log n log(1/delta)) is two.
The model matters here: all edges that leave inputs and outputs are excitatory, and the edges that leave the auxiliary neuron have one
sign.

Status: the theorem of Section 1 is proved in Lean 4 with the standard axioms only (Section 6), with the written proof below. To our knowledge this has not been stated before.

The idea. All edges into an output are excitatory, except those from the auxiliary neuron. So for a fixed state of the
auxiliary neuron the outputs are monotone in the inputs and in each other. A stable winner has to be stable in at least one of
the two states of the auxiliary neuron. If it is stable in the adverse state, it is stable always, and two such winners
block each other. If it is stable in the favourable state, all other outputs are kept off there, and then none of them can start when it
is the only one with a firing input.

## 1. Model and statement

Model of [1], Section 2. Each neuron fires at time t + 1 with probability f(pot), independently of the others given the configuration at
time t, where pot is the weighted sum of the neurons that fired at time t minus a bias, and f is nondecreasing. Inputs have no
incoming edges and are fixed over time. All edges from inputs and outputs have weights >= 0. The auxiliary neuron has outgoing
weights of one sign. A network solves WTA(n, tc, ts, delta) if for every set X of firing inputs and every initial configuration, with
probability at least 1 - delta, there is a time t <= tc at which the output configuration is valid (exactly one output fires, and
it belongs to an input in X, if X is not empty) and it stays unchanged during t, ..., t + ts.

**Theorem.** Let n >= 3, tc >= 1, ts > 5 tc ln(2 tc) and delta <= 1/2. No network with exactly one auxiliary neuron solves
WTA(n, tc, ts, delta).

The proof does not use how the auxiliary neuron is updated. It may follow any causal
rule that gives one bit per step, also with a memory of its own. A network without auxiliary neurons is covered, since an idle one can be added.

## 2. Notation

Write T = tc and S = ts. Suppose that a network with one auxiliary neuron a solves WTA(n, T, S, 1/2). Let h (adverse) and l
(favourable) be the two states of a: h = 1 and l = 0 if the weights from a to the outputs are <= 0, and h = 0 and l = 1 if they are
>= 0. For a set X of firing inputs, a set Y of firing outputs and a state s of a let P_i(X, Y, s) be the probability that output i fires in the
next step. Since f is nondecreasing and the weights from inputs and outputs are nonnegative,

    (M)  P_i(X, Y, s) <= P_i(X', Y', s') whenever X is in X', Y is in Y', and s = s' or (s, s') = (h, l).

Given (X, Y, s) the outputs fire independently in the next step. Let phi_s(X, i) be the probability that from ({i}, s) under the input X the
set of firing outputs in the next step is not {i}. So 1 - P_i(X, {i}, s) <= phi_s(X, i), and the probability that some output
k != i fires is at most phi_s(X, i).

## 3. Proof

**Step 1: every X has a stable winner.** For every nonempty X there is i = i(X) in X with phi_h(X, i) < 1/(5T) or phi_l(X, i) < 1/(5T).

Start with no output firing. This is not valid. If the output configuration is valid at some t <= T and unchanged up to t + S, let t_0 <= t be the first
time since which it has not changed. Then 1 <= t_0 <= T, the configuration at time t_0 is some {i} with i in X, and it is unchanged during t_0, ..., t_0 + S.
Suppose that phi_s(X, i) >= 1/(5T) for all i in X and both states s. Then a set {i} with i in X that fires at a given time stays unchanged for S steps with
probability at most (1 - 1/(5T))^S, whatever the states of a are. By the union bound over the T possible values of t_0 the network succeeds with
probability at most T e^{-S/(5T)} < T/(2T) = 1/2, a contradiction.

Fix such an i(X) for every nonempty X. Call X *hard* if phi_h(X, i(X)) < 1/(5T), and *soft* otherwise. For soft X we have
phi_l(X, i(X)) < 1/(5T).

**Step 2: all hard sets have the same winner.** Let X and X' be hard with i = i(X) different from i' = i(X'). Take the input X'' = X ∪ X' and start with
both outputs i and i' firing. As long as both fire, (M) shows that in the next step output i fires with probability at
least P_i(X, {i}, h) > 1 - 1/(5T), in both states of a, and in the same way output i' with probability more than 1 - 1/(5T). So both fire at all times 0, ..., T with
probability at least 1 - T · 2/(5T) = 3/5. Then no output configuration up to time T is valid, so the network succeeds with probability at most
2/5, a contradiction.

**Step 3: conclusion.** By Step 2 and n >= 3 there are two different indices j, k such that no hard set has its winner in {j, k}. So the sets {j},
{k} and {j, k}, whose winners are in {j, k}, are soft. By symmetry let i({j, k}) = j. Then by (M), for both states s of a,

    P_k({k}, ∅, s) <= P_k({j, k}, {j}, l) <= phi_l({j, k}, j) < 1/(5T).

The set {k} is soft and its winner is k. So by (M), for both states s, the probability that from (∅, s) under the input {k} some output
other than k fires in the next step is at most the probability of this event from ({k}, l), which is at most phi_l({k}, k) < 1/(5T).
Here we use that the outputs fire independently, so the probability that at least one of them fires is nondecreasing in each of their
firing probabilities.

Now start under the input {k} with no output firing. In each step in which no output fires, some output fires in the next step with
probability less than 2/(5T). So with probability at least 1 - T · 2/(5T) = 3/5 no output fires up to time T, and the network succeeds with probability at
most 2/5, a contradiction. QED

## 4. Two inputs

For n = 2 one auxiliary neuron is enough. Let gamma > 0 and let all weights that are not listed be 0:

- y_1 has the weight 2 gamma from x_1 and the bias gamma;
- the inhibitor a has the weight 2 gamma from x_1 and the bias gamma;
- y_2 has the weight 2 gamma from x_2, the weight -2 gamma from a and the bias gamma.

All potentials are at least gamma in absolute value. Without errors y_1 and a copy x_1 from time 1 on, and y_2 fires from time 2 on if and only if
x_2 fires and x_1 does not. So the output is valid from time 2 on. With f(x) = 1/(1 + e^{-x}) each neuron errs in a step with probability at most e^{-gamma}, so the
network solves WTA(2, 2, ts, delta) for every ts if gamma >= ln(3 (ts + 2)/delta). It uses an edge from an input to the auxiliary neuron
only, so it is simple in the sense of [1], Def. 4.1.

## 5. Numerical check

`sim/one_neuron_general.py` computes the exact success probability of small networks by dynamic programming over all configurations. It confirms the
network for n = 2. For n = 3 it runs a local search over the weights and biases of general networks with one auxiliary neuron, for the smallest ts of the
theorem and tc = 2, 3, 4, and computes for each network the success probability for the worst input and initial configuration. In
about 58,000 networks the largest value is 0.0096, below the 1/2 of the theorem. The search covers only a small part of
the weights.

## 6. Lean

`lean/OneAuxiliary/` holds the proof in Lean 4 with Mathlib.

- `Main.lean`: the model (`Net`, `Net.step`, `Net.Solves`) and the theorem `OneAuxiliary.Net.not_solves`. For n >= 3, T >= 1, a natural number
  S > 5 T ln(2 T) and delta <= 1/2, no network with one auxiliary neuron solves WTA(n, T, S, delta). The function f is any nondecreasing function with
  values in [0, 1]. The auxiliary neuron may fire with any probability that depends on the inputs, the outputs and its own state, which
  is more general than the model of [1].
- `Markov.lean`: expected values over the runs of a finite Markov chain with a finite horizon.
- `Example.lean`: `pair_solves`, a network for n = 2 (with a step function f) that solves the problem for every stability time with T = 2 and
  delta = 0, so n >= 3 is needed; and `silent`, a network for every n.

`lean/axioms.txt` lists the axioms of these theorems: `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: the remark in Section 1 on an auxiliary neuron with a longer memory, the network for n = 2 with the sigmoid function
(Section 4), and the numerical check.

## References

[1] N. Lynch, C. Musco, M. Parter. Winner-take-all computation in spiking neural networks. arXiv:1904.12591, 2019.
