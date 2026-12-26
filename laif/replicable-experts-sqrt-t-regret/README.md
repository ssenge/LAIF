# Replicable online learning with experts: regret of order √T at fixed replicability parameter

_26 December 2026_

Limits: stated as of v1 of [665], the repository [666] and version 2 of [667] (12 December 2026); the improvement over [667] is the removal of all factors of log T at fixed n and ρ, and the bound here is worse in n (n⁸ against polylog n) and in ρ (ρ^(−4) against ρ^(−3)); known horizon T, full information, costs in [0, 1]^n; the bound is asymptotic with a very large absolute constant; the dependence on ρ (ρ^(−4) here, ρ^(−1) in the lower bound of [665]) and on n (n⁸ log(2n) here, √(log n) in the lower bound of [665]) is not tight; unknown T, bandit feedback and online linear optimization are not treated. The result is for adversarial replicability against oblivious adversaries as defined in [665]. The proof was written as a paper proof and is not formalized.

In replicable online learning [665] the input sequence is drawn from time-varying product laws chosen obliviously; a learner is adversarially ρ-replicable if, run on two independent samples with the same internal random tape, the whole sequence of actions agrees with probability at least 1 − ρ. For the experts problem [665] gives regret Õ(T^(5/6) ln^(5/6)(n) ρ^(−1/3)) (Theorem 4.6 there) and lower bounds min{Ω(√T/ρ), T/64} (n = 2) and min{Ω(√(T log n)/ρ), T/64} (Theorems 7.2 and 7.3). It states in Section 1.3 the open question to prove an ω(√T) lower bound for a fixed ρ in the experts setting or to design an algorithm with O(√T) regret that remains ρ-replicable. Near-square-root bounds with additional logarithmic factors are given in [666] (regret O_(n,ρ)(√T log^(7/2) T) for fixed n and ρ) and in [667] (regret at most 110 √T log₂(2n) √(log(4T) log(4nT))/ρ³ for the same model); both state that the strict O(√T) bound at fixed n and ρ is open.

## Result

| Quantity | Value |
|---|---|
| Previous best bound | Õ(T^(5/6) ln^(5/6)(n) ρ^(−1/3)) [665]; O_(n,ρ)(√T log^(7/2) T) [666]; min{T, 110 √T log₂(2n) √(log(4T) log(4nT))/ρ³} [667] |
| This folder | O(ρ^(−4) √T) for two experts and O(n⁸ log(2n) ρ^(−4) √T) for n experts, with no logarithm in T |

**Theorem 1 (two experts).** There is an absolute constant C and, for every ρ ∈ (0, 1] and every known horizon T, a learner for two experts such that (i) for every product law P = D_1 × … × D_T of cost vectors in [0, 1]², two independent samples S, S′ ~ P with the same tape R give the same action in every round with probability at least 1 − ρ, and (ii) for every fixed cost sequence the expected regret over the tape is at most C ρ^(−4) √T.

**Theorem 2 (n experts).** For n ≥ 2 there is a learner with the same two properties for costs in [0, 1]^n and regret at most C n⁸ log(2n) ρ^(−4) √T.

**Consequence.** With the classical Ω(√T) bound, the optimal regret of an adversarially ρ-replicable learner is Θ(√T) for every fixed n ≥ 2 and ρ: an ω(√T) lower bound at fixed ρ is not possible.

The learner redraws its action at random times, at a rate proportional to the variation of the cost path since the last redraw (a "variation clock" measured on dyadic windows with a penalty of order 2^(−a/4) at scale a), so that randomness is spent per unit of realized variation and not per time step; after each redraw the clock restarts on fresh data and the width grows geometrically. A rare second branch (Cover's prediction rule) cancels the remaining variation term in the regret. The compensating branch, the use of Cover's rule, a width growing with the variation and the tournament over n experts are taken from [666].

## Proof

See [proof.md](proof.md).

## Status and checks

Proof.paper: complete written proof (Theorems 1 and 2). No part is formalized in Lean. The reward inequality of the relay was checked by exact dynamic programming over the tape on 57 path and parameter combinations (T = 128, 256) and the mismatch probability per epoch by simulation for T = 64 to 4096 (no upward trend); the proof's constants are far larger than anything that can be simulated, so these checks test the inequalities, not the final bounds.
