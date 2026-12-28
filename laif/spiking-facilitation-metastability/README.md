# Memoryless extinction in a spiking network with synaptic facilitation

28 December 2026

In [1] short-term memory is modelled by a network of N spiking neurons whose synapses become stronger after use. The activity lasts for a long time and then stops suddenly. Simulations and exact computations for small N in [1] suggest that the time of extinction is memoryless: it does not depend on how long the activity has lasted. The survey [2] states the proof as an open problem (Section 4.5). For a related model without facilitation, exit times from regions of sustained activity are shown to be asymptotically memoryless in [3], through a general criterion for Markov processes. This page gives a proof for the model of [1] for large N, with the exact rate at which the lifetime grows.

## Model

- Every neuron has a potential in {0, ..., θ} and a synapse that is facilitated or not.
- A neuron at the threshold θ spikes at rate κ. Its potential returns to 0 and its synapse becomes facilitated.
- If the synapse was facilitated already, the spike also raises the potential of every other neuron below θ by 1.
- Facilitation is lost at rate λ.
- The extinction time τ is the hitting time of the absorbing region of [1], from which no lasting activity is possible.

θ, κ, λ are fixed and N → ∞. Let p = κ/(κ+λ) be the fraction of time a neuron that is always at the threshold is facilitated. An initial state is called *active* if at least cN neurons are at the threshold with a facilitated synapse, for a fixed c > 0, which may be small.

## Results

**1. Growth rate.** From every active state

    (1/N) log E τ  →  log 1/(1 − p²)  =  log (κ+λ)² / (λ(2κ+λ)).

The limit does not depend on θ or on the state. From every state, E τ ≤ C (log N) (1 − p²)^(−N) with an explicit constant C, for N ≥ max(3, 2/(1 − p²)).

**2. Memoryless extinction.** From every active state τ/E τ converges in law to an exponential variable with mean 1, uniformly over these states.

**3. Fast relaxation.** From every active state, the law of the surviving process is close to the quasi-stationary distribution after a time of order (log N)². This is the step that [1] names as the only missing piece of a rigorous argument, and that [2] states as open.

**4. The initial state matters.** For states with a bounded number of facilitated neurons at the threshold, extinction within bounded time has a probability that stays above a positive constant, while the mean lifetime can still tend to infinity. So 2 does not extend to every state outside the absorbing region, and a condition such as "active" is needed.

**Where 1 − p² comes from.** The cheapest way to extinction is that no facilitated neuron spikes any more. A neuron at the threshold avoids this if it is not facilitated (probability 1 − p), or if it is facilitated and loses the facilitation before its next spike (probability p(1 − p)). The sum is 1 − p². The proof shows that no other strategy of the network, such as first lowering the number of facilitated synapses, has a better exponential rate.

Proofs: [`proofs/PROOFS.md`](proofs/PROOFS.md).

## Checks

`python sim/exact.py` (NumPy, SciPy, one core, about a minute) solves the linear equations for E τ exactly. For θ = 1, κ = 3, λ = 1 the growth factor per neuron rises from 1.94 (N = 6 to 10) to 2.19 (N = 22 to 26); the limit is 16/7 = 2.286. `python sim/route.py` optimizes the extinction strategy numerically for θ = 1, 2, 3; the best one found is not above 1 − p².

## Scope

- The statements are limits for N → ∞. The proof gives no useful N0, and the exact values show that convergence of the growth rate is slow, in particular for θ = 2.
- θ stays fixed. The larger simulations in [1] let θ grow in proportion to N, which is not covered.
- The factor in front of (1 − p²)^(−N) is only known to be e^(−o(N)) from below and O(log N) from above.
- The order (log N)² of the relaxation time is an upper bound.
- All neurons are connected, with equal weights and no leakage, as in [1].
- The proofs are written proofs, not machine-checked.

## References

[1] M. André, C. Pouzat. A Quasi-Stationary Approach to Metastability in a System of Spiking Neurons with Synaptic Plasticity. Mathematical Neuroscience and Applications 4, article 2, 2024. arXiv:2403.09678.

[2] M. André, K. de S. Laxa. The Pathwise Approach to Metastability and its Applications to Galves-Löcherbach Models. arXiv:2607.05652.

[3] E. Löcherbach, P. Monmarché. Metastability for systems of interacting neurons. arXiv:2004.13353.

## Use of AI

The results, proofs and tests were produced with Claude Opus 5.6.
