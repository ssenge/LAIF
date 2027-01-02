# How long does it take to visit a network that keeps changing?

2 January 2027. Status: written proofs, with numerical checks.

## Question

A random walk moves on a fixed set of n vertices, and the connections may change over time. In step t it uses a transition matrix P_t. All P_t are irreducible, reversible and lazy, and they have the same stationary distribution. The cover time t_cov is the expected time until every vertex has been visited, from the worst start, and the hitting time t_hit is the largest expected time to reach a given vertex.

In [1, Theorem 1.4] it is shown that changes do little harm to the hitting time: t_hit of the changing walk is at most a constant times the largest t_hit(P_t). In [1, Section 8] it is asked whether the same holds for the cover time: is t_cov((P_t)) = O(max_t t_cov(P_t))?

## Results

Here c and C are positive constants that do not depend on n, and the sequence of graphs is fixed before the walk starts.

1. **The cover time can be larger by a factor log n.** For every large n there are connected graphs G_1, G_2, ... on the same n vertices, all copies of one graph with permuted vertices, such that the d_max-lazy walks P_t on G_t satisfy

   t_cov((P_t)) ≥ c·log n·max_t t_cov(P_t).

   So the question in [1, Section 8] is answered: no. The factor log n is the largest possible order, since t_cov((P_t)) = O(log n·max_t t_hit(P_t)) by [1, Theorem 1.4].

2. **Regular graphs.** The same holds for lazy simple walks on regular graphs, even with a fixed degree: for every fixed d ≥ 3 and every large n with n·d even, there is a sequence of connected d-regular graphs, all copies of one graph, with a loss of at least c·log n. Here c does not depend on d.

3. **Cycles.** For lazy simple walks on a changing sequence of n-cycles, with n large, the factor can be at least c·log n/√(log log n). So the answer is also no for graphs in which all vertices look the same. If the vertices of the cycle are permuted uniformly at random at times fixed in advance, this is the largest possible order for the cover time averaged over the permutations.

4. **What decides the size of the loss.** Let ρ = max_t t_cov(P_t)/max_t t_hit(P_t). The cover time of the changing walk is at most C·(log n/ρ)·max_t t_cov(P_t). For every large n and every r between 1 and (ln n)/2 there is a sequence with ρ of order r where this bound is attained up to a constant. If t_cov(P_t) ≥ a·log n·t_hit(P_t) for all t and a constant a > 0, then the answer to the question is yes. This is the case for regular expanders of bounded degree.

## Idea

The graph has one centre. Joined to it are a big clique and about (log₂ n)/2 paths, each with a clique at its end. These cliques contain 1/8, 1/16, 1/32, ... of the vertices, and the later paths are slightly shorter, so that the walk finds the smaller cliques a little sooner. On the fixed graph all cliques are then found in a time of the order of the hitting time.

Now the vertices are permuted at random after each period of a small constant times this length. In one period the walk typically misses one of the first few cliques, so a constant fraction of the vertices. After the permutation the missed set is a uniformly random set. So the number of vertices that were never visited falls by a constant factor per period, and about log n periods are needed. A fixed sequence of permutations exists, since the average over all of them has this property.

For regular graphs the cliques are replaced by d-regular pieces of small diameter, and the paths by chains of small blocks that are joined by two edges.

## Scope

- Result 1 is for the walk that moves along each edge with probability 1/(2·d_max), where d_max is the largest degree.
- In result 2, how large n has to be depends on d.
- Open are the order for the worst fixed sequence of cycles, which lies between log n/√(log log n) and log n, and whether graphs in which all vertices look the same can lose the full factor log n.
- In result 4 the sequences use one more graph at the end, which has the large static cover time. For large r, sequences in which all P_t have the same ratio of cover time and hitting time are not covered.
- The constants are small and not optimized, and with the period used in the proof the loss shows only for very large n. For the graphs in the proof with n up to 2048, shorter paths and the period used there, the changing walk covers the vertices faster than the walk on the fixed graph. In a simplified model of the excursions from the centre, the ratio with this period passes 1 between n = 2^32 and n = 2^64 and then grows linearly in log n. In the same model a period four times as long gives a ratio of about 1.5 at n = 2^16.
- The numerical checks cover single steps of the proofs and a simplified model. They do not show the asymptotic statements. For regular graphs the loss of order log n is not visible at the sizes that were simulated.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [proofs/REGULAR.md](proofs/REGULAR.md): regular graphs of fixed degree, and upper bounds for cycles
- [sim/check.py](sim/check.py), [sim/check_regular.py](sim/check_regular.py): numerical checks
- [sim/walk.c](sim/walk.c): direct simulation on changing cycles and on the graph of result 1 with shorter paths
- [sim/excursion_model.py](sim/excursion_model.py): the simplified model for very large n

## References

1. N. Shimizu, T. Shiraga. Reversible random walks on dynamic graphs. Theorem and section numbers are those of arXiv:2102.08002
