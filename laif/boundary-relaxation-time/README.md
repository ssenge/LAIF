# ℓ^p relaxation with fixed boundary values: how long does it take?

1 January 2027. Status: written proofs, with numerical checks on finite examples.

## Question

The vertices of a connected graph with n vertices, edge set E and diameter Diam(G) are split into an interior I and a boundary B. Every vertex holds a number in [0, 1]. The numbers on B stay fixed. In each step a random vertex of I replaces its number by the ℓ^p mean of the numbers of its neighbours, where 1 < p < ∞. The numbers converge to the p-harmonic extension of the boundary values. Let T_p(ε) be the expected number of steps until all numbers are within ε of this limit, for the worst start and the worst boundary values. Throughout, 0 < ε ≤ 1/2.

For p = 2, T_2(ε) is given in [1, Proposition 1.6] up to a logarithm by |I|·t_B, where t_B is the largest mean hitting time of B for the random walk. Two questions are asked in [1] for other p:

- **Question 6.2:** are there precise bounds in terms of the graph? For example, does the bound of order |I|·|E|·Diam(G)·log(n/ε) for p = 2 also hold for p > 2?
- **Question 6.1:** is T_p almost decreasing in p, that is, T_q(ε) ≤ C·T_p(ε) for p < q, with a constant C that depends on p and q only?

## Results

Constants depend on p only.

1. **Equal boundary values: the order at fixed ε, for every p and every graph.** Let w be the solution of w = 0 on B and w = 1 + (ℓ^p mean of w over the neighbours) on I, and let W_p be its maximum. For p = 2 this is t_B. For the worst start among those that are constant on B, the expected time lies between

   c·|I|·(W_p + log|I|) and C·|I|·(W_p·log(2/ε) + log(2|I|)).

   For fixed ε the two bounds agree up to a constant.

2. **Equal boundary values, p ≥ 2:** W_p ≤ C·|E|·Diam(G). So the example in Question 6.2 has the answer yes here.

3. **General boundary values, p > 2: the example in Question 6.2 has the answer no.** For large even L there are graphs with 2L+1 vertices, 3L edges and diameter at most 4 with T_p(ε) ≥ c·L³ for ε of order L^(-p/(p-2)), while |I|·|E|·Diam(G)·log(n/ε) is at most of order L²·log L.

4. **Question 6.1 has the answer no** in the form in which one constant serves all ε. On the same graphs and for the same ε, T_2(ε) ≤ C·L·log L. So T_p(ε)/T_2(ε) is at least of order n²/log n, for every p > 2. On a second family, with many such graphs joined at one vertex, the ratio is at least of order log n already for ε equal to a power of 1/log n.

5. **General boundary values, every p.** Let Θ(ε) be the largest distance from the limit per unit of defect, over profiles with the same defect at all interior vertices and distance between ε and 1. Then

   T_p(ε) ≥ c·|I|·(Θ(4ε) + log|I|) for ε ≤ 1/4, and T_p(ε) ≤ C·|I|·log(2/ε)·(Θ(ε/2) + log(2|I|)).

   For p ≥ 2, Θ(ε) ≤ C·n·|E|. When |I| is of order n, the time bound that follows is not better than [1, Theorem 1.3].

6. **Equal boundary values, dependence on p:** W_p is nonincreasing in p on trees with one boundary vertex, and nonincreasing up to a constant on radial graphs, in which the numbers of neighbours depend only on the distance to B and all edges join consecutive distances. Both come from explicit formulas.

## Idea

For result 1, all numbers are compared with the profile W_p + w. The ratio, raised to a power of order W_p, is bounded by a linear process whose weights depend on the graph only. Its expected value falls by a constant factor per round. One process covers the whole run, so the logarithm of |I| is added and not multiplied.

For results 3 and 4, take a path x_0, ..., x_L with the values 0 and 1 at its ends. Each inner vertex x_i gets one more neighbour in B with the fixed value i/L. The limit is the linear profile, and there the extra edge has difference 0. For p = 2 the extra neighbour pulls x_i back at once. For p > 2, an edge with difference near 0 has almost no influence, so small deviations spread along the path as if the extra neighbours were missing, and this takes L² rounds. One more boundary vertex joins all ends and makes the diameter at most 4.

## Scope

- The graphs in results 3 and 4 use ε → 0: a negative power of n in result 3, and a negative power of n or of log n in result 4. For fixed ε, with a constant that may depend on ε, and general boundary values both questions are open.
- Result 4 compares p = 2 with larger p. Other pairs of exponents are not covered.
- For equal boundary values and fixed ε, Question 6.1 follows from W_q ≤ C·W_p, which is shown here for the classes in result 6 only. For ε → 0 a factor log(2/ε) remains.
- Results 1 and 5 reduce the time to stationary nonlinear problems. Explicit formulas in terms of the graph are given only for W_p and only for the classes in result 6. For p < 2, no bound of Θ in terms of the graph is given.
- The scripts cover small graphs only. Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py), [sim/check_combs.py](sim/check_combs.py): numerical checks

## References

1. C. Gan, Y. Peres, J. Zuo. Sharp polynomial convergence rates for ℓ^p-relaxation on graphs with boundary. 2025. arXiv:2512.05424
2. [Consensus by ℓ^p averaging: the maximum degree in the lower bound](../midrange-consensus-degree-loss/), proofs for finite p
3. [One parameter for the consensus time of ℓ^p averaging](../consensus-defect-parameter/), Section 1 of the general proofs
