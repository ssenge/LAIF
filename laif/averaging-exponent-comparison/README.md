# Does a larger exponent reach consensus faster from the same start?

1 January 2027. Status: written proof, with simulations.

## Question

Every vertex of a connected graph with n vertices holds a number. In each step a random vertex replaces its number by the ℓ^p mean of the numbers of its neighbours, where 1 < p < ∞. Let τ_p(ε) be the number of steps until all numbers lie within ε of each other.

The bounds in [1] over all graphs of a given size become smaller as p grows up to 3, and keep the same order for p ≥ 3. In [1, Question 6.1] it is asked whether this holds in every single case: is there an absolute constant C with E τ_q(ε) ≤ C·E τ_p(ε) for all p < q, all graphs, all starts and all ε > 0?

## Result

**The answer is no, for every pair of exponents.** Let p ≠ q be two exponents in (1, ∞). There are constants ε, c, C > 0 that depend on p and q only, and graphs with n → ∞ vertices and starts with

E τ_p(ε) ≤ 4·n·log n and E τ_q(ε) ≥ c·n³/(log n)^C.

So the ratio of the two times is at least of order n², up to powers of log n, at a fixed accuracy ε. The constant C asked for cannot even depend on p, q and ε. As p > q is allowed too, no comparison holds in the other direction either.

## Idea

Take a cycle of L groups with m vertices each, and join neighbouring groups completely. In one half of the cycle, one third of each group starts at 1 and two thirds at -b, where b < 1 is chosen so that the ℓ^p mean of this pattern is 0. In the other half all signs are reversed.

With the exponent p, every vertex lands close to 0 at its first update, and it stays there. So the time is the time until every vertex has been chosen once, about n·log n steps. With the exponent q, the mean of the same pattern is a number a ≠ 0. After the first updates one half of the cycle is close to a and the other half close to -a. This difference has to spread around the cycle, which takes about L² rounds of n steps. The group size m is a power of log n, so L is n up to such a power.

## Scope

- Both times are taken from the same start, as in the question. How the times from the worst start for each exponent compare is a different question. For 2 ≤ p < ∞ and 0 < ε ≤ 1/2, the worst-start time is at most C_p·log(en/ε) times that for p = 2 [3, Corollary 4.6].
- The exponent ∞ is not covered.
- The groups have to be large for the first time to be short. In the simulations with the exponent 3 in that role, groups of 150 vertices are too small on long cycles.
- Nothing on this page is formalized in Lean.

To our knowledge the result is new.

## Simulation

[sim/blobs.py](sim/blobs.py) runs both exponents from the same start for L from 8 to 128. It updates a quarter of the vertices at a time, not one vertex at a time. The number of rounds for q grows like 0.08·L² for most pairs, close to the value 0.0825 of the heat equation. For p and m = 6000 it stays between 8 and 41 rounds. There is one run per entry, so single numbers fluctuate.

## Use of AI

Claude Opus 5.6 was used to find and write the proof and the script.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): the theorem with its proof
- [sim/blobs.py](sim/blobs.py): simulation (`python sim/blobs.py`)

## References

1. G. Amir, F. Nazarov, Y. Peres. Convergence rate of ℓ^p-energy minimization on graphs: sharp polynomial bounds and a phase transition at p = 3. 2025. arXiv:2508.19411
2. [Consensus by ℓ^p averaging: the maximum degree in the lower bound](../midrange-consensus-degree-loss/), proofs for finite p
3. C. Gan. Consensus time for asynchronous ℓ^p relaxation: graph dependence. 2026. arXiv:2609.03856
