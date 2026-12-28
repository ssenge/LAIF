# Can a neuron with spike-timing-dependent plasticity follow changing inputs?

28 December 2026

A neuron receives several inputs and strengthens a synapse whenever that synapse causes an output spike. If the firing rates of the inputs are fixed, a known rule of this kind, started from equal weights and with a small learning rate, finds the input with the highest rate with high probability [1]. This page asks what happens when the rates change over time. The measure is the regret: the reward that the best single input would have given, minus the reward that the neuron gets.

## Setting

There are d inputs with rates λ_t ∈ [0, 1]^d in step t, and the neuron has normalized weights p_t (positive, with sum 1). Input j causes an output spike in step t with probability λ_t(j) p_t(j). The reward of a step is the probability of an output spike, r_t = Σ_j λ_t(j) p_t(j), and the regret after T steps is

R_T = max_i Σ_t λ_t(i) − Σ_t r_t.

The rules are compared in one family. When input B causes the output spike, the new weights are proportional to

p + α p_B^μ e_B + β (1, …, 1),

and in a step without output spike to p + β (1, …, 1). Here p = p_t, e_B is the vector with 1 at position B and 0 elsewhere, and α > 0 is the learning rate. The exponent μ says how the growth of a synapse depends on its own weight: μ = 1 is multiplicative growth, as in [1] without its noise term, and μ = 0 is additive growth, the same amount for each synapse. The small constant β ≥ 0 lets all weights relax toward equal values. Each synapse uses only its own weight and the information whether it caused the output spike; the normalization is common to all synapses.

Known before: for one output neuron, fixed rates and multiplicative growth with noise, convergence to the best input from equal weights is proved in [1], with high probability and for small learning rates. Rates that are piecewise constant in time are described there as an interesting case beyond the analysis. Regret bounds are known for spiking networks whose rule is an expert-aggregation algorithm [2], where bounds for other local rules, such as spike-timing-dependent plasticity, are named as a direction. A regret bound for reward-modulated plasticity under the assumption that the loss is controlled by a linear surrogate along each update is given in [4].

## Results

**1. The multiplicative rule does not follow (Theorems 1 and 2).** For the rule of [1] with uniform noise, whatever step sizes α_t ≤ 1/2 are fixed in advance, for every T there is a sequence of rates with at most one change for which the expected regret is at least T/80. The delay can be extremely long. If the old input keeps a positive rate, a neuron that has learned it well stays with it for ever with high probability. If the old input falls silent and the new one has rate 1, then for two inputs, with a constant learning rate α, without noise and from equal weights, the expected time until the weight of the new input has caught up is

s + (1 + α)((1 + α)^s − 1)/α

after s output spikes caused by the old input at rate 1.

**2. The additive rule with a small relaxation does (Theorems 3 and 4).** For μ = 0, 0 < α < 1, β = α²/(2(1 − α)) and equal initial weights,

expected regret against each input ≤ (ln d)/α + dαT/(2(1 − α)),

which is at most 1.5 √(2dT ln d) for a suitable α. This holds for all rates, even if they are chosen in reaction to the past spikes. For T ≥ d the order √(dT) is the best possible for any rule with this information, by the lower bound for bandit algorithms [3], so the bound is optimal up to the factor √(ln d). With the relaxation β = α²/(1 − 2α), α < 1/2, there is also a bound with high probability, and one against any sequence of inputs that is fixed in advance and changes S times, of order √((S + 1) dT ln(dT)).

**3. Only the additive rule does (Theorem 7).** For every μ ≠ 0, every d ≥ 2, every α ∈ (0, 1], every β ≥ 0 and every T ≥ 1 there are sequences of rates for which the expected regret is at least c(μ, d) T, with c(μ, d) > 0. So within this family with α ≤ 1, where α and β may be chosen for each T, regret that grows more slowly than T for all sequences is possible if and only if μ = 0. For μ > 0 strong synapses grow faster and the neuron gets stuck. For μ < 0 weak synapses grow faster, and the neuron either does not settle on the best input or, with very little relaxation, can get stuck as well.

**4. How much relaxation is needed (Theorems 5 and 6).** Without relaxation, the additive rule has worst-case regret of order T/log T for the best constant α and fixed d. The size α²/2 is sharp for small α: for every ε < 1, a relaxation of at most εα²/2 has expected regret proportional to T, for large T, in some environment that reacts to the past spikes.

Proofs: [`proofs/PROOFS.md`](proofs/PROOFS.md).

## Relation to known results

The additive rule without relaxation is the linear reward-inaction scheme of the theory of learning automata [5], and it is known there that this scheme can lock in on a wrong choice at a fixed learning rate. The order √(dT ln d) is that of the bandit algorithm Exp3 [3], and a constant relaxation is the usual way to follow a changing best choice. The point here is that a plain additive update with relaxation reaches this order, with no division by the own weight and no exponential weights, and that the exponent μ = 0 is the only one in the family with α ≤ 1 that does. For reward rates that are fixed over time, a related bandit rule, in which the probability of each option other than the currently most likely one changes in proportion to itself, has regret of order log T at a small constant learning rate [6].

## Scope

- One output neuron. Rates are at most 1 per step, and at most one input spike causes the output spike.
- The sequences in results 1, 3 and 4 may depend on the parameters of the rule and on T. All bounds are for the expected regret, and result 2 has a bound with high probability in addition.
- The constants c(μ, d) from the proof are extremely small. Result 3 is a statement about the order of growth: for some parameters the regret per step is small. For μ = 0.2, learning rate 0.02 and β = 0.0002 it is about 0.008 in simulations with constant rates (1, 1/2) and 16 000 steps.
- Results 2 to 4 assume equal initial weights and a constant α; in result 2 it is chosen from d, T and the number of changes. For sequences fixed in advance, how small the relaxation can be is not settled.
- In [1] time is counted in output spikes, here in steps. Theorem 1 holds for both ways of counting.
- In all results the relaxation acts in every time step, also when the neuron is silent.
- Result 1, except the formula for the delay, includes the noise term of [1] with the uniform distribution on [−1, 1]. With independent noise of mean 0, absolute value at most 1 and variance σ², and α ≤ 1/2, the first bound of result 2 grows by at most ασ²T. The other results are without noise.
- The additive rule here has potentiation and normalization only. Usual additive models also have depression and hard bounds.
- The additive rule without relaxation is a classical scheme with a large literature of its own, so the T/log T statement in result 4 may have relatives there. To our knowledge the other results are new, apart from the parts credited above. The proofs are written proofs; none of the statements is formalized in Lean.

## Checks

`python sim/check.py <mode>` (NumPy, one core, each mode under two minutes).

- `inequalities`: the constants of Theorem 1 on a grid of step sizes, the one-step inequalities behind Theorems 3 and 4 at two million random parameter points, and those behind Lemmas A and C at random states with up to 12 inputs.
- `switch`: Theorem 1 with noise for five learning rates, and the delay formula of Theorem 2 against simulated waiting times.
- `additive`: Theorem 3 with and without relaxation on three sequences, d = 2 and 5.
- `family`: d = 2, expected regret by backward recursion on a grid of weight ratios, for six exponents μ ≠ 0, four learning rates and six values of β/α with T = 1024, over a small set of sequences.
- `small`: the example μ = 0.2 of the scope section.

## References

1. N. Dexheimer, S. Gaudlitz, J. Schmidt-Hieber. Spike-timing-dependent Hebbian learning as noisy gradient descent. NeurIPS 2025. [arXiv:2505.10272](https://arxiv.org/abs/2505.10272)
2. S. Jaffard, S. Vaiter, P. Reynaud-Bouret. CHANI: Correlation-based Hawkes Aggregation of Neurons with bio-Inspiration. Journal of Machine Learning Research 27, 2026. [arXiv:2405.18828](https://arxiv.org/abs/2405.18828)
3. P. Auer, N. Cesa-Bianchi, Y. Freund, R. E. Schapire. The nonstochastic multiarmed bandit problem. SIAM Journal on Computing 32, 2002.
4. S. Lin, Y. Chen. Provably sub-linear two-timescale neuroevolution with online plasticity. IJCAI 2026. [Paper](https://www.ijcai.org/proceedings/2026/0703.pdf)
5. K. S. Narendra, M. A. L. Thathachar. Learning Automata: An Introduction. Prentice Hall, 1989.
6. D. Denisov, N. Walton. Regret analysis of a Markov policy gradient algorithm for multiarm bandits. Mathematics of Operations Research, 2022. [arXiv:2007.10229](https://arxiv.org/abs/2007.10229)
