# One parameter for the consensus time of ℓ^p averaging

1 January 2027. Status: written proofs, with numerical checks on finite examples.

## Question

Every vertex of a connected graph with n vertices holds a number in [-1, 1]. In each step a random vertex replaces its number by the ℓ^p mean of the numbers of its neighbours, where 1 < p < ∞. Let T_p(G) be the expected number of steps until all numbers lie within 1/2 of each other, for the worst start.

The defect κ_p(G) is the smallest possible value of the largest change in one synchronous update, over all profiles in which the largest and the smallest number differ by 1. In [1, Open question 9.2] it is asked whether some quantity of the graph gives T_p(G) up to constants and powers of log n, for fixed p ≠ 2, and in particular whether n/κ_p(G) does. The bound T_p(G) ≥ c_p·n/κ_p(G) holds on every graph [3]. So the question is whether T_p(G) ≤ C_p·(log n)^C·n/κ_p(G).

## Results

Constants depend on p only, unless stated otherwise.

1. **Graphs on which the answer is yes:**
   - all trees;
   - all boxes [L]^d with d, L ≥ 2;
   - graphs with conductance bounded from below (the constant depends on this bound);
   - for p ≥ 2, Cayley graphs of finite abelian groups with at most a power of log n generators.

2. **An upper bound for every graph.** T_p(G) ≤ C_p·n·log(en)/κ_p(G)^a with a = 2(p-1)/p for p ≥ 2 and a = p/(2(p-1)) for p ≤ 2.

3. **Comparison with the energy parameter.** The general upper bound in [1, (108)] is n·log(en)/λ_p(G), where λ_p(G) is the smallest relative loss of energy in one round.
   - For every p > 2 there are graphs on which this bound is too large by a power of n, while n/κ_p(G) gives T_p(G) up to a factor log n.
   - For every p ≠ 2 there are graphs with λ_p(G) ≤ C_p·κ_p(G)^b with b > 1 and κ_p(G) → 0 as a power of n. So the full upper bound cannot be derived from a bound of λ_p by κ_p up to logarithms.

4. **What κ_p measures.** For a set A of vertices let w_A be the solution of w = 0 on A and w = 1 + (ℓ^p mean of w over the neighbours) outside A. For p = 2 this is the expected time in which a random walk reaches A. Let W_A be its maximum. Then 1/κ_p(G) equals, up to a factor 2, the largest value of min(W_A, W_B) over all partitions of the vertices into two nonempty sets A and B.

5. **Boxes.** For p ≠ 2 the lower bound for boxes in [1, (6)] holds without the logarithm: T_p ≥ c_p·n·d·L² for p > 2 and T_p ≥ c_p·n·d^(1/(p-1))·L^(p/(p-1)) for p < 2.

## Idea

Result 3, for p > 2: take a stack of 2L layers, each joined completely to the next one, and one hub joined to all vertices. A profile that is steep in the middle and flat at both ends has nearly all its energy in the middle, and this energy falls slowly, in about L² rounds. But the flat ends are pulled towards the hub and lose their height within about L^(p/(p-1)) rounds, which is much shorter. The defect κ_p sees this loss, and the energy does not.

## Scope

- For general graphs the question is open. No graph is given here on which n/κ_p(G) fails.
- In result 3 for 1 < p < 2 the consensus time of the graphs is not determined. So for p < 2 it is not shown that the bound with λ_p(G) is too large there.
- Result 1 is a short consequence of the bound of [3] and of upper bounds and slow profiles from [1]. The Cayley graphs also need a slow profile that is given here.
- The scripts cover small graphs only. Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): results 2 and 4, trees and expanders, result 3 for p > 2
- [proofs/CASES.md](proofs/CASES.md): abelian Cayley graphs, boxes, result 3 for p < 2, and two variants of the process
- [sim/](sim): numerical checks (`python sim/check_general.py`, `python sim/check_cases.py`)

## References

1. C. Gan. Consensus time for asynchronous ℓ^p relaxation: graph dependence. 2026. arXiv:2609.03856
2. G. Amir, F. Nazarov, Y. Peres. Convergence rate of ℓ^p-energy minimization on graphs: sharp polynomial bounds and a phase transition at p = 3. 2025. arXiv:2508.19411
3. [Consensus by ℓ^p averaging: the maximum degree in the lower bound](../midrange-consensus-degree-loss/)
