# Stability of a discrete-time Hawkes process with inhibition and memory three

28 December 2026

A Hawkes process models events that make later events more or less likely, for example the spikes of a neuron. In the discrete-time version of [1, 2] the number of events in step n is a Poisson variable whose mean depends on the last few counts, and negative coefficients model inhibition. For memory two the long-term behaviour is known except on a boundary curve [2]. For memory three, sufficient conditions and a conjecture are given in [1]. This page shows that the conjecture holds for b < 1 and does not extend to b = 1, to our knowledge for the first time. It also classifies the case c < 0 up to one surface, and part of the case c > 0.

## Model

X_n given the past is Poisson with mean (a X_{n−1} + b X_{n−2} + c X_{n−3} + λ)₊, where a, b, c are real, λ > 0 and x₊ = max(x, 0). The state is the triple of the last three counts, newest first, and 0 is the state with three zeros. Let P(x) = x³ − ax² − bx − c.

- Ergodic: there is a stationary law and the chain converges to it. Geometrically ergodic: it does so exponentially fast.
- Transient: from 0, with positive probability the chain never returns to 0.
- Null recurrent: the chain returns to 0 with probability 1, but the mean return time is infinite. There is no stationary law.

## Results

**1. Classification for c < 0.** Let c < 0 and λ > 0.

| Condition | Behaviour |
|---|---|
| b < 1 and P has no real root ≥ 1 | geometrically ergodic |
| b = 1 and P has no real root ≥ 1, λ ≤ 1/2 | null recurrent |
| b = 1 and P has no real root ≥ 1, λ > 1/2 | transient |
| b > 1, or P has a real root > 1 | transient |

The one case not covered is b ≤ 1 with largest real root of P equal to 1.

**2. Conjecture 2.5 of [1].** It says that the chain is ergodic if b ≤ 1, c < 0 and the discriminant of P is negative. Under these conditions P has no positive root, so result 1 applies: the conjecture holds for every b < 1, and at b = 1 the chain is not ergodic for any λ > 0. Previously, ergodicity under these conditions was known for b < 0 [1, Theorem 2.2] and for 0 ≤ b < 1 with a₊ + b < 1 [1, Theorem 2.1]. The new part is 0 ≤ b < 1 with a₊ + b ≥ 1, and the case b = 1.

*Example.* Take (a, b, c) = (−2, 1, −2) and λ = 1. The discriminant is −236. Started from 0, the chain never returns to 0 with probability 0.446. Here the counts in every second step form a critical branching process with immigration until 0 is hit, which gives the probability as an explicit series.

**3. Large positive c.** If c > 0, the chain can be stable although one coefficient is arbitrarily large. It is geometrically ergodic in each of these cases:

- a < 0 < b < 1 and ab + c ≤ 0;
- a > 0, a² + b ≤ 0, ab + c ≤ 0 and ac < 1.

In the second case the bound on ac is sharp: for a > 0, a² + b < 0, ab + c < 0 and ac > 1 the chain is transient. More ergodic and transient regions for c > 0 are Theorems 3 and 4 in [`proofs/PROOFS.md`](proofs/PROOFS.md).

**4. A criterion for any memory.** Let the memory be p, with coefficients a₁, …, a_p. If every orbit of the deterministic map x_n = (a₁ x_{n−1} + … + a_p x_{n−p})₊ with nonnegative start tends to 0, the chain is geometrically ergodic for every λ > 0.

Why b = 1 is critical: let b = 1 and c < 0, and let P have no real root ≥ 1. Then a + c < 0. From a state (0, z, 0) with z large, the next count is about z. For the count after it, the expression inside the positive part is (a + c)z + λ up to fluctuations. This is negative, so that count is exactly 0. As long as the counts stay large, every second count is 0 and the others follow z → Poisson(z + λ). This is a critical branching process with Poisson(1) offspring and Poisson(λ) immigration, which is recurrent exactly for λ ≤ 1/2 and never has a stationary law.

Proofs: [`proofs/PROOFS.md`](proofs/PROOFS.md).

## Checks

`python sim/check.py example`, `fluid`, `regions` and `chain` (NumPy, one core, under two minutes each).

- `example`: the exact probability 0.4462 of the example against 0.4447 in 50 000 simulated runs, each stopped after 4000 steps.
- `fluid`: for 1500 random triples with c < 0 (those with b or the largest real root within 0.02 of 1 are left out), the deterministic map tends to 0 from all sampled starts exactly if b < 1 and there is no real root ≥ 1.
- `regions`: 3000 random triples with |a|, |b| ≤ 3 and 0 < c ≤ 3. The conditions coded there (Theorems 3 and 4 without T5) decide 2665 of them, no triple is assigned to both sides, and the deterministic map agrees.
- `chain`: (a, b, c) = (3, 1, −15), start (0, 100, 0), 500 runs for each λ. Fraction in which the sum of the last three counts reaches 3000 before the chain hits 0 (for λ ≤ 1/2 this fraction tends to 0 as the target size grows):

| λ | 0.1 | 0.25 | 0.5 | 0.75 | 1 | 2 |
|---|---|---|---|---|---|---|
| fraction | 0.12 | 0.23 | 0.66 | 0.96 | 0.99 | 1.00 |

## Scope

- Memory three, Poisson counts, λ > 0 inside the positive part. Only result 4 covers other memories.
- For c < 0 the surface "b ≤ 1 and largest real root of P equal to 1" is not covered. For c > 0 part of the parameter space with a and b of opposite sign is not covered, and neither are some boundary cases for the other signs. Section 6 of the proofs lists them. The case c > 0 is continued on the page [hawkes-memory-three-classification](../hawkes-memory-three-classification/), which decides it outside a set of volume zero.
- Statements about [1] refer to version 1 of the arXiv paper; other versions of [1] are not covered.
- The proofs are written proofs, not machine-checked. The classical theorems they use are listed in Section 7 of the proofs.

## References

[1] M. Costa, P. Maillard, A. Muraro, Stability of discrete-time Hawkes process with inhibition: towards a general condition, arXiv:2409.01660v1, 2024.

[2] M. Costa, P. Maillard, A. Muraro, (Almost) complete characterization of the stability of a discrete-time Hawkes process with inhibition and memory of length two, Journal of Applied Probability 61 (2024), 1463–1484, arXiv:2305.08498.

## Use of AI

The results, proofs and tests were produced with Claude Opus 5.6.
