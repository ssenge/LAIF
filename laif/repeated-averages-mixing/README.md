# How long do repeated averages on a graph take to mix in L1?

1 January 2027. Status: written proofs, with numerical checks.

## Question

G is a connected graph with n vertices and edge set E. In each step a uniformly random edge is chosen, and the values at its two ends are replaced by their average. Let t(ε) be the number of steps after which the expected L1 distance to the constant vector is at most ε, for the worst start with L1 norm 1. Let λ₂ be the smallest positive eigenvalue of the graph Laplacian and γ = |E|/λ₂.

In [1] it is shown that t(ε) is at least of order n·log n (for ε < 1) and at most of order γ·log n, and it is conjectured that t(ε) has the order max{γ, n·log n}. In [2] it is noted that the hypercube does not seem to follow this order: there t(ε) is larger by a factor of order log log n.

## Results

For every fixed ε < 2:

1. **The gap can be a full factor log n.** Take a binary tree with m leaves and a complete graph on m further vertices, and join each leaf to its own vertex of the complete graph. Then γ is of order n², and t(ε) is of order γ·log n. So the upper bound of [1] is attained while max{γ, n·log n} is smaller by the factor log n.

2. **Also with degrees at most 3.** Replace every edge of a cubic expander by a path of equal length. If the length is a power of the number of vertices, t(ε) is of order γ·log n, and γ is larger than n·log n. By the choice of the length, γ can have the order of any power of n with an exponent strictly between 1 and 3.

3. **The mixing time of the random walk does not repair the order.** The mean of the process is a random walk, so its mixing time T (in the same steps) is a lower bound for t(ε). There are graphs on which γ and T have the same order, both larger than n·log n, and t(ε) is of order γ·log n. So max{T, n·log n} is not the right order either.

| Lower bound for the worst graphs, relative to max{γ, n·log n} | Factor |
|---|---|
| hypercube [2] | order log log n |
| here | order log n, the largest possible by [1] |

## Idea

*Results 1 and 2.* The walk that describes the mean starts at the root of the tree, or at a branch vertex of the stretched expander, and needs a time of order γ·log n until it has seen a positive fraction of the graph. The value γ alone only accounts for one step of this way.

*Result 3.* When a mass is averaged over two vertices, its entropy rises by at most one bit per unit of mass. The walk has no such limit: one jump from a vertex with d neighbours can give up to log d units. In the graph of result 3 most vertices form a square grid whose rows and columns are complete graphs, and most edges lie in a small complete graph beside it. The walk needs only a bounded number of jumps in the grid. The averages need about log n updates at each vertex of the grid, and these updates are rare, since most steps choose an edge of the small complete graph.

## Related work

- The model, the general bounds and the conjecture are from [1].
- On the hypercube and on complete bipartite graphs the process mixes abruptly, at times that are known exactly [2].
- A second conjecture of [1], on the mixing time from L2 to L1, is answered in [3].

## Scope

- The statements are about orders of magnitude; the constants in the proofs are explicit but not optimal.
- The graphs in result 3 have very unequal degrees. On graphs of bounded degree and on many regular graphs max{T, n·log n} is the right order, see [repeated-averages-walk-comparison](../repeated-averages-walk-comparison/). A formula for all graphs in terms of T and n alone is open.
- The checks are for finite sizes. In result 3 the slow growth of the factor log n is not visible clearly at these sizes, and the statement rests on the proof. Nothing on this page is formalized in Lean.

To our knowledge results 1 to 3 are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks (`python sim/check.py`)

## References

1. R. Movassagh, M. Szegedy, G. Wang. Repeated averages on graphs. The Annals of Applied Probability 34 (4), 2024. arXiv:2205.04535
2. P. Caputo, M. Quattropani, F. Sau. Cutoff for the averaging process on the hypercube and complete bipartite graphs. Electronic Journal of Probability, 2023. arXiv:2212.08870
3. N. Gupta. A counterexample to a mixing-time conjecture for repeated averages on graphs. 2026. arXiv:2609.21215
