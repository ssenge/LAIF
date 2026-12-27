# Selective learning with two models: the non-adaptive excess risk is of order loglog n / log n

_26 December 2026_

Limits: the lower bound is for learners that fix the window (start and length) independently of the data; adaptive learners are not covered and for them the rate remains between 1/log n and loglog n/log n. The constants are small and the bound is positive for every n > 2^12 and informative from about n = 2^13; the instance is a fixed deterministic sequence per (n, learner).

In selective learning [661] a learner observes a sequence of n loss vectors for a model class L (full information), chooses a window of length w and a model, and its excess risk is the expected difference between the average loss of the chosen model over the window and the smallest average loss of a model of L over the window. [661] gives a non-adaptive algorithm (the window is decided before seeing the data) with excess risk O((loglog|L| + loglog n)/log n) and, for non-adaptive learners, the lower bound Ω(loglog|L|/log n) (Theorem 2 there), which for |L| = 2 is Ω(1/log n); it states that even for non-adaptive algorithms a factor loglog n remains open between O(loglog n/log n) and Ω(1/log n). The problem arises again in the bandit identification task of [662].

## Result

| Quantity | Value |
|---|---|
| Previous best bound | upper O(loglog n/log n) and lower Ω(1/log n) for two models, non-adaptive learners [661] |
| This folder | lower bound Ω(loglog n/log n) for two models, non-adaptive learners |

**Theorem 1.** Let M = ⌈log₂ n⌉ + 2 ≥ 15. For every learner that chooses the window (t, w) independently of the data (the choice may be random; the model may depend on the whole past) there is a fixed sequence of two losses with a gap of absolute value at most 1 per round on which the excess risk is at least (log₂(M + 2) − 4)/(6144 (M + 2)) = Ω(loglog n/log n). The bound also holds for any |L| ≥ 2 (add models that are never better than the two).

**Corollary 2.** Together with Theorem 1 and Theorem 2 (case 1) of [661], the minimax excess risk of non-adaptive learners is Θ(min{(loglog|L| + loglog n)/log n, 1}) for every |L| ≥ 2 and n: the loglog n factor is needed also for two models.

The instance is a binary tree with 2^M leaves whose node values (averages of the gap over the leaves below) follow a Markov chain with states 0 and ±2^k x₀ (k < κ): a zero node has children ±x₀ with a fresh random sign, a node in state k has children 0 and 2^{k+1} x₀ in random order. A window of length w ≈ 2^m is hidden inside a run of nonzero nodes of every scale 2^k x₀ with probability about 2^{−k}, and on that event the sign of the gap on the window is independent of everything the learner has seen, so every choice of model loses about 2^k x₀; summing over the κ − 5 scales gives the factor κ x₀ ≈ log₂M/M.

## Proof

See [proof.md](proof.md).

## Status and checks

Proof.paper: complete written proof. No part is formalized in Lean. Numerical sanity checks (the inequalities used for the occupancy of the Markov chain and the averaging property of the tree) pass; the exact minimax value for tiny n, computed by linear programming, decreases from 0.333 to 0.196 for n from 2 to 14 and is consistent with both loglog n/log n and 1/log n, so the rate rests on the proof.
