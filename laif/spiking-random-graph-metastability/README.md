# Memoryless extinction of a spiking network on a random graph

28 December 2026

In a network of N spiking neurons that excite each other, activity can last for a very long time and then stop suddenly. For the binary model with leakage this extinction time is known to be memoryless for large N when all neurons are connected [2], and on a line for small leakage [3]. The survey [1] (Section 5) names other interaction graphs, among them Erdős-Rényi random graphs, as an open problem. For the contact process, a different model in which an active site activates its neighbours one at a time, a memoryless extinction time is known on Erdős-Rényi graphs of large constant average degree [4]. This page treats the spiking model on random graphs G(N, p) with average degree at least a constant D, which includes graphs that are not connected.

## Model

- A neuron is active or inactive. An active neuron spikes at rate 1: it becomes inactive and all its neighbours in the graph become active.
- An active neuron also loses its activity at rate γ > 0 (leakage).
- Extinction is the state with no active neuron. It cannot be left.

γ is fixed, d = Np is the average degree, and D = D(γ) is a large constant. All statements hold with probability tending to 1 over the random graph, for D ≤ d ≤ N.

## Results

**1. Growth rate.** From the state with all neurons active,

    log E τ = N log((1+γ)/γ) + O( N (log d)² / d ).

So the rate is log((1+γ)/γ), the same as for the complete graph, as soon as d → ∞, at any speed. The upper bound on E τ holds on every graph.

**2. Memoryless extinction.** If at least 2N e^(−d/12) neurons are active at the start, and their number tends to infinity, then τ/E τ converges in law to an exponential variable with mean 1.

**3. Which initial states.** For d ≥ 12 log N the limit is exponential if and only if the number of active neurons at the start tends to infinity. With k active neurons, extinction happens early with probability (γ/(1+γ))^k + o(1). With the remaining probability the time is as long as from the full state.

**4. Averages before extinction.** The time average of any bounded function of the state over a window that is long compared with the relaxation time and short compared with E τ is close to its mean under one fixed law, for each window that starts before extinction.

Proofs, also for directed graphs: [`proofs/PROOFS.md`](proofs/PROOFS.md).

## Checks

`python sim/check.py` and `python sim/check2.py` (NumPy, SciPy, a few seconds each) test the duality relation of the proof with matrix exponentials, its supermartingale identity on random states, the upper bound on E τ on graphs with up to 10 neurons, and the coupling of two copies of the network by simulation.

## Scope

- D is not optimized. With the constants in the proof it is about 10^11 for γ = 1, and the statements then need a very large N. The limits for d → ∞ are not affected.
- For bounded d ≥ D the rate is known up to an error of order (log d)²/d.
- Below D nothing is claimed. On a graph in which every neuron has d < 1 + γ neighbours the activity dies out in a time of order log N, so some lower bound on d is needed.
- For d < 12 log N the bound on the relaxation time is far below E τ but may be exponentially large in N.
- Result 4 is about one window at a time.
- For a fixed p the outcome is the same as for the complete graph. The part with content is d of order log N and below.
- The proofs are written proofs, not machine-checked.

## References

[1] M. André, K. de S. Laxa. The Pathwise Approach to Metastability and its Applications to Galves-Löcherbach Models. arXiv:2607.05652.

[2] M. André, L. Planche. The effect of graph connectivity on metastability in a stochastic system of spiking neurons. Stochastic Processes and their Applications 131, 2021. arXiv:1910.00055.

[3] M. André. A result of metastability for an infinite system of spiking neurons. Journal of Statistical Physics 177, 2019.

[4] V. H. Can. Exponential extinction time of the contact process on rank-one inhomogeneous random graphs. arXiv:1602.02059.

## Use of AI

The results, proofs and tests were produced with Claude Opus 5.6.
