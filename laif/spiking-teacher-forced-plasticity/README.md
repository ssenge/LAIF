# Learning with a teacher but without error feedback: four synapses are enough to fail

28 December 2026

A neuron is trained by a teacher that forces the correct output during training. Each synapse sees its own input and the forced output, and changes its weight by some plasticity rule. In 2005 it was asked whether spike-timing-dependent plasticity can learn in this way everything that the neuron could implement in a stable manner, in analogy to the perceptron convergence theorem, and an example with two spike patterns showed that a standard rule cannot [1]. This page asks a related question, without the stability condition, for all rules of this kind at once.

## Setting

There are n inputs that are active or silent, and m examples, each labelled positive or negative. The neuron solves the task if the summed weights of the active inputs are above a threshold θ for every positive example and below θ for every negative one.

A **teacher-forced local rule** gives synapse i a final weight that is any function of the history of its own input together with the labels. The rule may have unlimited memory, its own starting weight, randomness (shared or private), and knowledge of the task. The threshold may be chosen with full information. The synapse does not see the other inputs, the membrane potential, or what the neuron would have answered without the teacher. Training may last any number of passes. Its length is fixed in advance, or independent of the examples shown and of the assignment of the inputs to the synapses. In particular, training does not stop because the neuron answers correctly, since that would be error feedback.

## Results

**1. The smallest case (Theorem 1).** Four inputs α, β, a, b and four examples:

| example | active inputs | label |
|---|---|---|
| 1 | α, β, b | positive |
| 2 | α, a | positive |
| 3 | α, b | negative |
| 4 | a | negative |

The weights 1, 1, 2, 1 with θ = 5/2 solve the task, and every solution has w_a > w_b (compare examples 2 and 3). If examples 1 and 2 are exchanged in the training order, in all passes, and examples 3 and 4 as well, then inputs a and b exchange their complete histories. So a deterministic rule that is the same for all synapses fails for at least one of the two orders, however long it trains. If the synapses follow different rules, there are an order and an assignment of the inputs to the synapses for which training fails.

**2. Randomness and more data do not help (Theorem 2).** For every K ≥ 1 there is a learnable task with n = 2K + 2 inputs and 4K examples for which every teacher-forced local rule, randomized or not, succeeds with probability at most

1 / C(2K, K),

for a random order of the examples and a random assignment of the inputs. This is 1/2 for four inputs, 1/6 for six inputs, and it decreases exponentially. It holds for one pass, for many passes in fixed or reshuffled order, and for independent samples. For one or more passes in random order the bound is attained. The expected share of misclassified examples is at least 1/8 for K = 1, and the bound tends to 1/4 for large K.

**3. What such rules can learn (Theorem 4).** Call two inputs similar if they are active in equally many positive and in equally many negative examples. Let every example be shown equally often. For a given task, a teacher-forced local rule that succeeds for all orders and all assignments exists if and only if the task has a solution in which similar inputs have equal weights. There is also a version for one rule that has to serve many tasks. Two tasks can be learnable one by one and not by the same rule.

**4. Four inputs are the minimum (Theorem 5).** Again let every example be shown equally often. Every task with at most three inputs or at most three examples that has a solution with weights ≥ 0 has a teacher-forced local rule that always learns it. If weights may have any sign, the smallest failing task has three inputs and four examples.

**5. Spiking neurons (Theorems 6 and 7).** The bound of result 2 holds for spike response and leaky integrate-and-fire neurons whose output spikes are set by the teacher during training, and for every plasticity rule driven by the presynaptic and the teacher spike times of the synapse. This includes pair and triplet spike-timing-dependent plasticity, eligibility traces and weight-dependent updates. Active inputs send one spike, and the teacher sets one spike in the positive trials. Result 3 has a counterpart for general spike patterns.

**6. One bit is enough (Theorem 9, classical).** If all synapses also receive one bit per example, namely whether the undriven answer would have been wrong, the perceptron rule with projection onto the allowed weights solves every task that has a solution within the allowed range of weights. The number of errors is finite for a small enough step size, and the final weights are correct if every example keeps recurring. The range may include sign constraints and upper bounds.

Proofs: [`proofs/PROOFS.md`](proofs/PROOFS.md).

## Relation to known results

- In [1] the targets are restricted to those that are stable under the rule, the starting weights are arbitrary, and the rule is pair-based spike-timing-dependent plasticity. The results here cover all rules and all starting weights but do not ask for stability, so they do not contain the statement of [1]. For additive pair plasticity, well-separated trials and a teacher spike after the input spikes, the task above has no stable solution. The two settings meet for a bistable synapse: there an attracting fixed point solves the task, and after training from equal weights of a and b the task is still unsolved at the end of every pass (Corollary 8). The example of [1] can be learned by some other teacher-forced rule. For Poisson inputs, [1] gives positive results on average.
- For the simple Hebb rule with the output clamped to the target, conditions for which tasks are learned are given in [2], and they are exact for input vectors of equal length. The statement there that local learning in one threshold unit can learn every linearly separable function uses the perceptron rule, in which the synapse sees its error.
- Spike-timing-dependent plasticity together with spike-frequency adaptation approximates the perceptron rule in [3]. There the neuron's own response enters the update.
- In [4] a rule that compares the total input of the neuron with three thresholds comes close to the maximal storage capacity without an explicit error signal, although strong external input sets the output during learning. As explained there, the total input still contains implicit information about the error. Synapses in the setting here do not see the total input, so the bounds do not apply to that rule.
- The learnability of a neuron with spike-timing-dependent plasticity for complex input signals is also the topic of [5].
- For networks with several output neurons, a limit for rules in which each output neuron sees all its inputs is on the page [spiking-classifier-limit-weights](../spiking-classifier-limit-weights/). Here the restriction is on the single synapse.

## Scope

- One output neuron, no hidden layer, and only signals listed in the setting. A signal that depends on all inputs, such as the number of active inputs or the potential, is not covered.
- The bounds are for a random or a worst order of the examples and assignment of the inputs. A rule that knows which example is shown at each time can store a solution.
- Result 2 is about solving the whole task. The bound on the share of errors is at most 1/4.
- The bound of result 2 is attained for one pass, and for many passes by a rule that uses only the first pass. Whether it is attained for independent samples is not settled.
- In result 5 all synapses have the same nonnegative response kernel, and success means a spike in every positive trial and silence in every negative one.
- To our knowledge results 1 to 5 are new. The proofs are written proofs. The case of three inputs in result 4 with weights ≥ 0 uses an exhaustive computation in exact arithmetic. The bound of result 2 and the two orders of result 1 are also proved in Lean, see below.

## Lean

`lean/TeacherForced/Main.lean` proves the bound of result 2 in Lean 4 with Mathlib. The inputs are α, β and the pairs a_k, b_k, and `Solves` says that weights and a threshold classify all 4K examples correctly. A rule is a family of arbitrary functions, one for each synapse, of the history of its own input and the labels. The threshold is an arbitrary function of the training sequence and the assignment.

- `solves_example`: the task has a solution with positive weights.
- `card_good_mul_choose_le`: for any 2K real numbers, at most a share 1/C(2K, K) of the permutations puts larger numbers on all places of type a than on all places of type b.
- `success_le`: for a training sequence of fixed length T whose law does not change when the positive and the negative examples are reordered, and a uniform assignment of the inputs that is independent of it, every rule solves the task with probability at most 1/C(2K, K).
- `success_randomized_le`: the same for rules and thresholds with a random seed that is independent of the sequence and the assignment.
- `success_random_order_le`, `success_random_order_all_le`: the bound for a fixed schedule whose examples are permuted uniformly at random, within the two classes or all together. The presentations can be split into blocks with independent permutations, so this covers one pass, many passes in the same random order and many passes that are reshuffled each time.
- `not_solves_both`: if all synapses follow one deterministic rule, training fails on one of two orders (result 1 for K = 1).
- `uniform_law`: independent uniform examples meet the hypotheses of `success_le`.

`lean/axioms.txt` lists the axioms: `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: that the bound is attained, the bound on the share of errors, a random training length, different rules per synapse in result 1, and results 3 to 6.

## Checks

Python, one core, each script under one minute; `lif.py` needs NumPy and `check_minimal.py` needs SciPy.

- `sim/check_main.py`: the tasks of results 1 and 2, the exchange of histories, the attained bound for K = 1 and 2, the error bound, the perceptron rule.
- `sim/check_minimal.py`: the exhaustive computation for up to three inputs, with exact certificates.
- `sim/lif.py`: a leaky integrate-and-fire neuron with teacher-forced pair plasticity on the task of result 1, for sampled parameters.
- `sim/bistable.py`: the bistable synapse.
- `sim/example5.py`: a task with five inputs that all have the same counts.

## References

1. R. Legenstein, C. Naeger, W. Maass. What can a neuron learn with spike-timing-dependent plasticity? Neural Computation 17, 2005. [doi:10.1162/0899766054796888](https://doi.org/10.1162/0899766054796888)
2. P. Baldi, P. Sadowski. A theory of local learning, the learning channel, and the optimality of backpropagation. Neural Networks, 2016. [arXiv:1506.06472](https://arxiv.org/abs/1506.06472)
3. P. D'Souza, S.-C. Liu, R. H. R. Hahnloser. Perceptron learning rule derived from spike-frequency adaptation and spike-time-dependent plasticity. PNAS, 2010. [doi:10.1073/pnas.0909394107](https://doi.org/10.1073/pnas.0909394107)
4. A. Alemi, C. Baldassi, N. Brunel, R. Zecchina. A three-threshold learning rule approaches the maximal capacity of recurrent neural networks. PLoS Computational Biology 11(8), 2015. [doi:10.1371/journal.pcbi.1004439](https://doi.org/10.1371/journal.pcbi.1004439)
5. A. Sboev, D. Vlasov, A. Serenko, R. Rybka, I. Moloshnikov. To the question of learnability of a spiking neuron with spike-timing-dependent plasticity in case of complex input signals. Advances in Intelligent Systems and Computing, 2016. [doi:10.1007/978-3-319-32554-5_26](https://doi.org/10.1007/978-3-319-32554-5_26)
