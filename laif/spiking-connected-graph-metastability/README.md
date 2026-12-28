# Memoryless extinction of a spiking network on every connected graph of bounded degree

28 December 2026

In a network of N spiking neurons that excite their neighbours, activity can last very long and then stop suddenly. For the binary model with leakage the extinction time is known to be memoryless on a line for small leakage [2] and on the complete graph [3]. The survey [1] (Section 5) names lattices of dimension two and more, and trees, as open. This page proves the memoryless law for all connected graphs whose degrees are bounded by a constant, if the leakage is small enough. For the contact process, in which an active site activates its neighbours one at a time, results of this kind are known on the same graphs [4], and the memoryless law on all connected graphs [5].

## Model

- A neuron is active or inactive. An active neuron spikes at rate 1: it becomes inactive and all its neighbours in the graph become active.
- An active neuron also loses its activity at rate γ > 0 (leakage).
- Extinction is the state with no active neuron. τ is the time at which it is reached.

## Results

For every Δ ≥ 2 there is γ₀(Δ) > 0 such that the following holds for all γ ≤ γ₀(Δ) and all connected graphs with N neurons and degrees at most Δ. Result 1 holds for every N > 2Δ; results 2 to 4 are limits for N → ∞.

**1. Long lifetime.** From the state with all neurons active, E τ ≥ e^(24ΔN) for every N > 2Δ.

**2. Memoryless extinction.** For the process started from a set A of active neurons, the extinction time divided by its mean converges in law to an exponential variable with mean 1 if and only if |A| → ∞ as N → ∞. From k active neurons the activity dies out early with a probability between about (γ/(1+γ))^k and e^(−50Δk).

**3. Fast relaxation.** After a time that is polynomial in N the process has either died out or agrees with the one started from the full state, with probability tending to 1.

**4. Growth rate on boxes.** On the boxes {1, ..., n}^d with γ ≤ γ₀(2d) the limit of n^(−d) log E τ exists. It lies between 48d and log((1+γ)/γ).

This covers boxes and tori of Z^d in every dimension, all finite trees with degrees at most Δ, and all connected subgraphs of such graphs.

**A bound on the degrees is needed in 1.** On a star with n leaves E τ is at most a power of n times a logarithm, for every γ > 0.

Proofs: [`proofs/PROOFS.md`](proofs/PROOFS.md).

## Checks

`python sim/check.py` (NumPy, SciPy, NetworkX, one core, a few seconds) tests the combinatorial lemmas on small graphs and solves for the extinction time exactly. For γ = 0.1 the ratio E τ²/(2(E τ)²), which is 1 for an exponential law, is 0.9994 on a path of 10 neurons, 0.9999 on a cycle of 10 and 1.0000 on a 3 × 3 grid.

## Scope

- The value of γ₀(Δ) in the proof is explicit but extremely small, about 10^(−57 700) for Δ = 2 and 10^(−3 080 000) for Δ = 4. The theorems therefore show that a range of small γ exists; they do not cover values of γ of practical size.
- Results 2 to 4 are limits for N → ∞. The value of the growth rate is not determined.
- Whether the memoryless law holds without a bound on the degrees is not covered. For random graphs of large degree see [`spiking-random-graph-metastability`](../spiking-random-graph-metastability/).
- The proofs are written proofs, not machine-checked.

## References

[1] M. André, K. de S. Laxa. The Pathwise Approach to Metastability and its Applications to Galves-Löcherbach Models. arXiv:2607.05652.

[2] M. André. A result of metastability for an infinite system of spiking neurons. Journal of Statistical Physics 177, 2019. arXiv:1905.07053.

[3] M. André, L. Planche. The effect of graph connectivity on metastability in a stochastic system of spiking neurons. Stochastic Processes and their Applications 131, 2021. arXiv:1910.00055.

[4] T. Mountford, J.-C. Mourrat, D. Valesin, Q. Yao. Exponential extinction time of the contact process on finite graphs. Stochastic Processes and their Applications 126, 2016. arXiv:1203.2972.

[5] B. Schapira, D. Valesin. Extinction time for the contact process on general graphs. Probability Theory and Related Fields 169, 2017. arXiv:1509.04133.

## Use of AI

The results, proofs and tests were produced with Claude Opus 5.6.
