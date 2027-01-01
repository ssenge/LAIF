# ℓ^p averaging from the worst start: is a larger exponent faster?

1 January 2027. Status: written proofs, with numerical checks.

## Question

The vertices of a connected graph with n vertices are split into an interior I and a boundary B with fixed values. In each step a random vertex of I replaces its number by the ℓ^p mean of the numbers of its neighbours, where 1 < p < ∞. Let T_p(ε) be the expected number of steps until all numbers are within ε of the limit, for the worst start in [0, 1] and the worst boundary values. In [1, Question 6.1] it is asked whether T_p is almost decreasing in p: is T_q(ε) ≤ C·T_p(ε) for p < q, with a constant C that depends on p and q only? For p = 2 against q > 2 and ε → 0 the answer is no for general boundary values [2]. Here the accuracy ε is fixed, and the main case is equal boundary values.

For equal boundary values the time is |I|·(W_p + log|I|) at fixed ε, up to constants [2]. Here W_p is the maximum of the solution w of w = 0 on B and w = 1 + (ℓ^p mean of w over the neighbours) on I. For p = 2 it is the maximal mean hitting time of B. So the question becomes: is W_q ≤ C·W_p for p < q?

## Results

Constants depend on the exponents only.

1. **1 < p < q < 2: no.** There are graphs with n → ∞ and W_q ≥ c·n^δ·W_p, where δ = (q-p)(2-q)/((q-1)(1+p)) > 0. So Question 6.1 of [1] has the answer no for these pairs already at ε = 1/2, also for equal boundary values. It is no also for graphs with a single boundary vertex, with δ replaced by (q-p)(2-q)/(2p(q-1)).

2. **1 < p ≤ 2 ≤ q: yes, up to a logarithm.** On every graph and for every boundary, W_q ≤ C·log(en)·W_p. So for equal boundary values T_q ≤ C·log(en)·T_p at fixed ε.

3. **No boundary.** Let T_p be the expected number of steps until all numbers are within 1/2 of each other, for the worst start in [-1, 1]. The same division holds:
   - For 1 < p ≤ 2 ≤ q, T_q ≤ C·log(en)·T_p on every graph. For p = 2 this is in [4, Corollary 4.6].
   - For 1 < p < q < 2 there are graphs with n → ∞ and T_q ≥ c·n^δ·T_p, where δ = (q-p)(2-q)/((q-1)(2p+2)) > 0.

   The defect κ_p of [4, (106)] behaves in the same way: κ_p ≤ C·log(en)·κ_q in the first case, and this fails by a power of n in the second.

4. **Other pairs.** W_q ≤ C·log(en)·W_p^a with a = q/(2(q-1)) for p < q ≤ 2 and a = 2(p-1)/p for 2 ≤ p < q.

## Idea

Result 1 uses a stack of 2l + 1 layers of about l^p vertices each. Consecutive layers are joined completely, and the first layer is the boundary. Each vertex in the far half, except in its first layer, also has one long edge to the middle layer. For the exponent p, these long edges carry no more than the short ones. For q > p they carry much more, so the differences between consecutive layers become small in the far half. For q < 2, small differences make each vertex of the far half a stronger source. All of this has to leave through the near half, where there are no long edges, and the values there become large. At q = 2 the strength of the source does not depend on the differences, and the effect is gone. Without boundary, two stacks of the variant with a single boundary vertex are joined at that vertex, which also gets a very large number of leaves. Once the leaves agree with it, this vertex hardly moves for the exponent p, and so it acts as a boundary.

Result 2 compares both numbers with Poincaré constants for functions that vanish on B. These constants can be compared for different exponents; a monotonicity of this kind for eigenvalues of graph p-Laplacians is shown in [5].

## Scope

- For 2 < p < q, whether W_q ≤ C·W_p holds is open, also up to logarithms.
- It is not known whether the logarithm in result 2 is needed.
- For fixed ε and boundary values that are not equal, nothing is shown in the positive direction.
- Result 1 and the second part of result 3 are asymptotic. At the sizes that were computed, W_q/l² grows, but the ratio W_q/W_p is still small.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks (`python sim/check.py`)

## References

1. C. Gan, Y. Peres, J. Zuo. Sharp polynomial convergence rates for ℓ^p-relaxation on graphs with boundary. 2025. arXiv:2512.05424
2. [ℓ^p relaxation with fixed boundary values: how long does it take?](../boundary-relaxation-time/)
3. [One parameter for the consensus time of ℓ^p averaging](../consensus-defect-parameter/)
4. C. Gan. Consensus time for asynchronous ℓ^p relaxation: graph dependence. 2026. arXiv:2609.03856
5. D. Zhang. Homological eigenvalues of graph p-Laplacians. 2021. arXiv:2110.06054
