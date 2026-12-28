# Extinction time of a leaky spiking network in discrete time: exact constant and memoryless law

28 December 2026

In the model of [1], N neurons lose potential in every step and at most one neuron spikes per step. The activity stops at a random time τ. In [1] it is argued that E τ is of order N^m, where m depends on the leakage and the weight, and simulations suggest an exponential law. The survey [2] (Section 4.5) notes that a proof of the memoryless property is not given there. This page proves it, with the exact constant in front of N^m.

## Model

- Neuron j has a potential u_j ≥ 0. In each step it spikes with probability min(u_j, 1)/N. It then returns to 0, and every other potential becomes αu + w.
- If no neuron spikes, the step is silent and every potential becomes αu.
- α in (0, 1) is the leakage factor and w > 0 the weight. While the network is active most potentials are close to γ = w/(1−α).

Let γ > 1, and let m be the number of silent steps in a row that bring γ below 1: the least m with α^m γ < 1. The case α^{m−1} γ = 1 is excluded.

## Result

If all potentials are between 1 and a constant K at the start, then for N → ∞

- **memoryless law:** τ/N^m converges in law to an exponential variable with parameter c,
- **mean:** E τ = (1 + o(1)) N^m / c,

with an explicit c = c(α, w) > 0. From other bounded starting states the network either dies out early or follows the same law.

**The constant.** For m = 1,

    c = Λ · h(αγ),    Λ = Σ_{i≥0} max(0, 1 − γ(1 − α^i)).

Λ/N is the probability of a silent step in the active network. It counts the neurons that spiked recently and have not regained the potential 1. h(x) is the probability that a chain with x → αx + w (probability min(x, 1)) and x → αx (otherwise) makes only finitely many upward moves. For m ≥ 2, c is a finite sum of such products over all patterns in which m silent steps, possibly with spikes in between, bring the potential below 1. The definition is in the proofs.

Proofs: [`proofs/PROOFS.md`](proofs/PROOFS.md).

## Checks

`python sim/constant.py` computes c and compares it with simulations (compile first with `cc -O2 -o sim/sim sim/sim.c -lm`; 1,500 runs per line; a few seconds):

| α | w | m | c | N | mean of τ times c/N^m |
|---|---|---|---|---|---|
| 0.38 | 0.8 | 1 | 0.4609 | 1600 | 1.02 ± 0.03 |
| 0.5 | 0.55 | 1 | 0.5834 | 1600 | 1.01 ± 0.02 |
| 0.56 | 0.8 | 2 | 0.6835 | 200 | 0.97 ± 0.02 |
| 0.7 | 0.45 | 2 | 0.3880 | 200 | 0.90 ± 0.02 |
| 0.66 | 0.8 | 3 | 0.5124 | 40 | 0.75 ± 0.02 |

± is one standard error. The simulated laws in the table are compatible with an exponential law.

## Scope

- The statement is a limit for N → ∞ with α, w and K fixed. No speed of convergence is given.
- Convergence is slow if α^m γ is just below 1, since c is then small. For α = 0.8, w = 0.24 (c = 0.0048) the last column is only 0.30 at N = 200 and 0.82 at N = 1,600.
- For m = 1 and γ just above 1, and for w or α with α^{m−1} γ = 1, the limit is not uniform or not covered.
- The comparison with [1] refers to the arXiv version. The journal version of [1] is not covered.
- The proofs are written proofs, not machine-checked.

## References

[1] L. Brochini, M. Abadi. Metastability and multiscale extinction time on a finite system of interacting stochastic chains. Stochastic Processes and their Applications 196, 104904, 2026. arXiv:1812.09409.

[2] M. André, K. de S. Laxa. The Pathwise Approach to Metastability and its Applications to Galves-Löcherbach Models. arXiv:2607.05652.

## Use of AI

The results, proofs and tests were produced with Claude Opus 5.6.
