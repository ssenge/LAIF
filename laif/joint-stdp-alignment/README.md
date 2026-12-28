# When several output neurons learn at the same time with spike-timing-dependent plasticity

28 December 2026

In [1] a spike-timing-dependent learning rule for one output neuron is analysed: from equal initial weights the neuron aligns with the input of highest firing rate, with an explicit probability and speed. For several output neurons, [1] (Section 4, Algorithm 1) proposes a rule in which all of them learn at the same time and each removes from its weight change the directions of the earlier neurons. The goal is that output neuron j aligns with the input that has the j-th highest rate. A guarantee is proved in [1] for neurons that learn one after another; for joint learning the analysis is left open. This page gives conditions under which joint learning reaches the goal, and conditions under which it does not, however small the learning rates are.

## Setting

- There are d input neurons with firing rates λ₁ > … > λ_d > 0 and d output neurons with weight vectors w₁, …, w_d. For each output neuron j, p_j ∝ λ ⊙ w_j is the vector of probabilities that a given input triggers its next spike (⊙ is the entrywise product).
- In each step, output neuron j computes D_j = α_j w_j ⊙ (B_j + Z_j), where B_j is a random unit vector drawn from p_j and Z_j is uniform noise on [−1, 1]^d. It then adds D_j minus the projections of D_j on the current vectors w₁, …, w_{j−1} to w_j. All draws are independent.
- Two points of the rule in [1] are fixed here. The printed update line does not contain the old vector w_j; it is added, in line with the rule for one neuron. The subtraction can make weights negative, and then p_j is no longer a probability vector; here a weight that reaches 0 or less is set to 0 and stays there.
- The learning rates are α_j = α r_j with fixed r₁, …, r_d, and the results concern small α. "Aligned" means that p_j tends to the j-th unit vector for every j.

## Results

All statements about probabilities are for the random rule, not only for its average. C, c > 0 denote constants that depend on λ, r and the initial weights but not on α.

**1. Two neurons.** Let d = 2 with equal initial weights. If r₂ < r₁, both neurons become aligned with probability at least 1 − C e^(−c/α). If r₂ > r₁, this happens with probability at most C e^(−c/α). This holds for all λ₁ > λ₂.

**2. Later neurons have to be slower.** For every d and equal initial weights, r₂ > r₁ gives alignment with probability at most C e^(−c/α): neuron 2 follows neuron 1 to input 1.

**3. Slower is not enough.** Let d ≥ 3, equal initial weights, and any fixed ratio r₂/r₁ between 0 and 1. If the firing rates are close enough to each other (λ_i = e^(−s a_i) with a₁ < … < a_d and s small), neuron 2 aligns with the input of the *lowest* rate, with probability at least 1 − C e^(−c/α). So for these inputs the probability of the wrong result tends to 1 as the learning rates go to 0.

**4. Much slower is enough.** For all λ₁ > … > λ_d and equal initial weights there are thresholds κ₂, …, κ_d > 0, where κ_j may depend on λ and r₁, …, r_{j−1}, such that r₁ = 1 and r_j ≤ κ_j for all j ≥ 2 give alignment with probability at least 1 − C e^(−c/α). For neuron 2 and d ≥ 3 an explicit threshold is

κ₂ = D · min( log(λ₂/λ₃)/(8Λ), 0.69/(4Λ + d − 1) ), with S = λ₁ + … + λ_d, D = (λ₁ − λ₂)/S and Λ = S/λ₂.

**5. From the average to the random rule.** For small α the rule follows a system of differential equations. If that system leads the d neurons to d different inputs, the random rule does the same with probability at least 1 − C e^(−c/α), and the distance of all p_j to their limits is at most C e^(−γαk) for all steps k, for every γ below the smallest r_j (here C and c also depend on γ).

An informal reason for result 3: as long as the rates are nearly equal, neuron 1 learns the order of the firing rates, and removing its direction from neuron 2 leaves neuron 2 with a drive in the reversed order.

Proofs: [`proofs/PROOFS.md`](proofs/PROOFS.md).

## Relation to the observation in [1]

For λ = (10, 7.5, 5) and rates in the ratio 1 : 0.75 : 0.5, it is reported in [1] that wrong alignments become rarer when the learning rates are reduced. The differential equations have the correct limit there (computed numerically), so this agrees with result 5. Result 3 shows that the observation does not extend to all firing rates.

## Checks

`python sim/check.py ode`, `theorems` and `sim …` (NumPy, SciPy, Numba, one core).

- `theorems`: random cases of result 1 (both orders of r₁ and r₂) and result 2 for the differential equations; all agree.
- `ode`: limits for single examples. For λ = (10, 7.5, 5) and ratios 1 : 0.75 : 0.5 the limit is correct. For λ = (10, 5, 3) neuron 3 follows neuron 2 to input 2. For λ_i = e^(−0.01(i−1)), i = 1, 2, 3, neuron 2 goes to input 3 for r₂/r₁ = 0.1, 0.3, 0.5, 0.7 and 0.9.
- Simulation of the random rule, 200 runs per row, equal initial weights, 200/α steps for d = 3 and 50/α for d = 2, for example `python sim/check.py sim 10,5,3 1,.75,.5 1e-3 200 200 7`:

| λ | r | α | all aligned | wrong | undecided |
|---|---|---|---|---|---|
| (10, 7.5, 5) | (1, 0.75, 0.5) | 4 · 10⁻³ | 118 | 80 | 2 |
| (10, 7.5, 5) | (1, 0.75, 0.5) | 10⁻³ | 148 | 52 | 0 |
| (10, 7.5, 5) | (1, 0.75, 0.5) | 2.5 · 10⁻⁴ | 177 | 23 | 0 |
| (10, 7.5, 5) | (1, 0.75, 0.5) | 6.25 · 10⁻⁵ | 199 | 1 | 0 |
| (10, 5, 3) | (1, 0.75, 0.5) | 4 · 10⁻³ | 84 | 116 | 0 |
| (10, 5, 3) | (1, 0.75, 0.5) | 10⁻³ | 94 | 106 | 0 |
| (10, 5, 3) | (1, 0.75, 0.5) | 2.5 · 10⁻⁴ | 62 | 137 | 1 |
| (10, 5, 3) | (1, 0.75, 0.5) | 6.25 · 10⁻⁵ | 36 | 164 | 0 |
| (1, 0.6) | (1, 0.8) | 10⁻³ | 197 | 2 | 1 |
| (1, 0.6) | (1, 0.8) | 2.5 · 10⁻⁴ | 200 | 0 | 0 |
| (1, 0.6) | (1, 1.25) | 10⁻³ | 5 | 195 | 0 |
| (1, 0.6) | (1, 1.25) | 2.5 · 10⁻⁴ | 0 | 200 | 0 |

A run counts as undecided if the largest entry of some p_j is at most 0.9 at the end, and as wrong if all largest entries exceed 0.9 but some p_j is at the wrong input.

The case (10, 5, 3) is a numerical example: that its limit is wrong is computed, not proved.

## Scope

- The results are for the rule as fixed above and for small learning rates. The constants C and c are not computed, so the results do not say how small α has to be. In the simulations for (10, 7.5, 5), 23 of 200 runs are still wrong at α = 2.5 · 10⁻⁴.
- Result 3 needs firing rates that are close to each other; how close depends on r₂/r₁ and on a₁, …, a_d. For d ≥ 3 the exact set of (λ, r) with a correct limit is not determined, and κ₂ is far from sharp. The case r₂ = r₁ is not covered for the random rule.
- Noise uniform on [−1, 1], as in Algorithm 1 of [1].
- The proofs are written proofs, not machine-checked.

## References

[1] N. Dexheimer, S. Gaudlitz, J. Schmidt-Hieber, Spike-timing-dependent Hebbian learning as noisy gradient descent, NeurIPS 2025, arXiv:2505.10272v3.

## Use of AI

The results, proofs and tests were produced with Claude Opus 5.6.
