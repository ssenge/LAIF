# When fixed memory helps a spiking sampler: effective sample size against birth-death sampling

28 December 2026

A point process, for example the spikes of a small network, can be used to draw samples from a probability distribution on count vectors. In the sampler of [1] every event stays in memory for exactly one unit of time, and the vector of counts in the current window has the target distribution. If the time in memory is made exponential with mean 1 instead, the sampler becomes a birth-death process with the same stationary distribution. In the simulations of [1] the version with fixed memory was always more efficient, and [1] (Section 6.5) conjectures that this may hold for every target distribution. This page gives exact examples in which the birth-death sampler is more efficient, and cases in which fixed memory is better by exactly a factor 2.

## Setting

- The target on count vectors y with d entries is π(y) ∝ f(y)/(y₁! ⋯ y_d!), where the set of y with f(y) > 0 contains with y every smaller count vector. In both samplers an event of type i is born at rate f(y + e_i)/f(y), where y is the current vector of counts and e_i the i-th unit vector.
- Fixed memory (point process sampler): an event is removed exactly one unit of time after its birth. Birth-death sampler: it is removed after an exponential time with mean 1.
- Efficiency is the multivariate effective sample size of [1]: ess = k (det Ξ/det Σ)^(1/d), where k is the number of births and deaths, Ξ the covariance matrix of π and Σ the limit, as k → ∞, of k times the covariance matrix of the time average of the counts over the first k births and deaths. Both samplers have the same rate of births and deaths, so the ratio of the two values of ess is (det V_bd/det V_pp)^(1/d), where V is the asymptotic covariance matrix per unit of time.

Below, "ratio" is the ess with fixed memory divided by the ess of the birth-death sampler. The conjecture says that it is always above 1; all examples below that contradict it have a ratio strictly below 1.

## Results

**1. One count with values 0, 1, 2.** Let π ∝ (1, 2/B, 1) with B > 0. Then

ratio = 6(B + 1)/(B² + B + 4),

which is below 1 exactly for B > (5 + √33)/2 ≈ 5.37 and tends to 0 as B → ∞. *Example:* for π = (3/7, 1/7, 3/7) the asymptotic variances are 23/7 with fixed memory and 3 for the birth-death sampler, so the ratio is 3/(23/7) = 21/23 ≈ 0.913: per birth or death, fixed memory gives about 9% less effective sample size.

For every positive target on {0, 1, 2} the ratio is given by an explicit formula (Theorem 1 of the proofs). There it never exceeds 2.

**2. Two coupled binary units.** Let π(0,0) = π(1,1) ∝ 1 and π(1,0) = π(0,1) ∝ 1/B. This is a Boltzmann machine with two units, the family of Section 6.3 of [1] for d = 2, with B = e^(βW), β the inverse temperature and W the coupling of the two units. Then

ratio = ( 12(B + 1)/(B² + B + 4) )^(1/2),

which is below 1 exactly for B > (11 + 3√17)/2 ≈ 11.68 and tends to 0 as B → ∞. For B = 12 it is √(39/40) ≈ 0.987, for B = 50 it is 0.490.

**3. Every dimension.** For every d ≥ 2 there are targets, positive on all of {0,1}^d, for which the ratio is arbitrarily small. For one count there are also such targets that are positive on all of {0, 1, 2, …}.

**4. Where fixed memory helps.** The ratio is exactly 2 for one binary unit with any odds, for a Poisson target, and for every target that is a product of such factors (independent counts).

**5. Other observables.** Independence does not extend result 4 to all observables. For two independent binary units with P(1) = p and odds ρ = p/(1 − p), the asymptotic variance of the average of (y₁ − p)(y₂ − p) with fixed memory is (ρ + 4)/6 times that of the birth-death sampler. This factor exceeds 1 for ρ > 2.

An informal reason: with fixed memory the remaining lifetimes repeat almost unchanged from one unit of time to the next. In the example of result 1 with large B, the sampler can therefore stay near the count 2 for a very long time in some visits and leave quickly in others. The mean time between leaving the count 0 and returning to it is the same for both samplers, but for large B its variance is much larger with fixed memory.

Proofs: [`proofs/PROOFS.md`](proofs/PROOFS.md).

## Checks

`python sim/check.py exact`, `one` and `pair` (NumPy, SymPy, one core, under two minutes each).

- `exact` solves the equations of the proof symbolically and confirms the formula on {0, 1, 2}, the values 23/7 and 3, and the factor (ρ + 4)/6.
- `one` and `pair` each simulate both samplers, the point process sampler with exactly fixed memory and the birth-death sampler with exponential memory:

| Target | simulated ratio (± standard error) | exact |
|---|---|---|
| (3/7, 1/7, 3/7) | 0.912 ± 0.007 | 0.913 |
| two units, B = 3 | 1.729 ± 0.016 | 1.732 |
| two units, B = 30 | 0.645 ± 0.012 | 0.631 |

## Scope

- The comparison is per birth or death, as in the definition of ess in [1]. Efficiency per second of computing time is not covered; there [1] reports a further advantage of fixed memory.
- Constant base intensity and the intensities of Theorem 1 of [1]. Time-dependent base intensities and other choices are not covered.
- Which targets satisfy the inequality in general is not determined. Of the targets simulated in [1], the Poisson targets and the case β = 0 of the binary family are covered by result 4. The others, in dimension 100 with random couplings or with a refractory term, are not covered here.
- The proofs are written proofs, not machine-checked.

## References

[1] C. A. Stewart, M. Sahani, Sampling on discrete spaces with temporal point processes, arXiv:2603.09089v3, 2026.

## Use of AI

The results, proofs and tests were produced with Claude Opus 5.6.
