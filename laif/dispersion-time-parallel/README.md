# Is it slower if all walkers move at once?

2 January 2027. Status: written proofs, with numerical checks.

## Question

There are n particles at one vertex of a connected graph G with n vertices. Each particle does a random walk until it meets a vertex that is not occupied, and settles there. In the sequential process the particles walk one after the other, in the parallel process all unsettled particles move at the same time. The dispersion time is the largest number of steps of a particle. Let t_seq(G) and t_par(G) be its expected values, maximized over the start vertex.

In [1, Theorem 1] it is shown that t_seq ≤ t_par = O(t_seq·log n). The total number of steps has the same law in both processes, and no graph was known where t_par and t_seq are of different order. Two questions are stated in [1, Section 7]:

- Open Problem 2: is t_par(G) = O(t_seq(G)) for every graph G?
- Conjecture 7.2: is t_par(G) ≤ t_seq(G) + t_cov(G), where t_cov is the cover time?

## Results

1. **The largest ratio is of order log log n.** There is a constant C such that for every connected graph with n ≥ 16 vertices

   t_par(G) ≤ C·t_seq(G)·log log n.

   There are also a constant c > 0 and, for every large n, a graph with n vertices and t_par(G) ≥ c·t_seq(G)·log log n. So Open Problem 2 is answered: no, the two times can be of different order, and in the bound t_par = O(t_seq·log n) of [1] the factor log n can be replaced by log log n, which is the right order.

2. **On the path, the difference is larger than the cover time.** For the path with n vertices, with the natural logarithm,

   t_seq = (8/π²)·n²·(log n - log log n + O(1)),

   t_par = (8/π²)·n²·(log n + O(1)).

   In [1] it is shown that the two times agree up to terms of lower order. The difference is (8/π²)·n²·(log log n + O(1)), and the cover time is at most (5/4)·n². So the bound of Conjecture 7.2 does not hold for long paths, also not with a constant factor in front of t_cov.

## Idea

*Graphs with a large ratio.* The graph is a chain of J + 1 cliques of sizes 4, 16, 256, ..., each the square of the one before. Neighbouring cliques are joined by 2, 4, 8, ... edges, and all particles start in the largest clique. The cliques are filled one after the other, from the largest to the smallest. A walk from the largest clique needs about N²/2^j steps to reach clique j, where N is the largest size, and about 2^(2^j) particles have to go there. In both processes the last of these particles needs about N² steps, since the logarithm of their number cancels the factor 2^j. In the parallel process the times for the different cliques add up, which gives J·N². In the sequential process only the longest walk counts, which gives N². Here J is about log log n.

*Upper bound.* Number the particles, and let a particle with a smaller number take the place of a settled one with a larger number. This does not change the law of the parallel process. Now the vertices taken by the first n - k particles have the same law as the occupied set of the sequential process with k particles left. For k ≤ √n, such a set of k vacant vertices is typically hit from every start within order t_seq steps, except with probability 1/(8√k). This uses that t_seq is a maximum over all starts. So the time in which the number of particles left drops from k to √k is of order t_seq, and there are about log log n such stages.

*Path.* If the start is an end of the path, the occupied vertices form an interval. In the sequential process only the last n/log n walks can be among the longest, since the earlier ones have a shorter interval to cross. In the parallel process all n walks are on their way from the beginning. A weighted sum over the unsettled particles is close to a martingale, and a bound on its variance shows that particles are left until the time (8/π²)·n²·(log n - C).

## Scope

- The walks are simple random walks. By [1, Theorem 4.3], lazy walks change the dispersion times by constant factors only, so result 1 holds for them too.
- The upper bound in result 1 compares the values maximized over the start vertex. In [1] the bound with log n is shown for each start vertex separately, and result 1 does not give this with log log n.
- On the chain of cliques the proof gives the ratio (J - 3)/6600, where J is about log₂ log₂ n, and (J - 3)/7524 for the version that covers every large n. The constant C in the upper bound is large. The constants are not optimized, and the size from which result 2 breaks the bound of Conjecture 7.2 is not computed.
- The proof gives no small example of a large ratio. The numerical checks cover single steps of the proofs and a simulation on the graph with 276 vertices. They do not show the asymptotic statements.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): the path and the chain of cliques
- [proofs/UPPER_BOUND.md](proofs/UPPER_BOUND.md): the upper bound for every graph
- [proofs/LOWER_BOUND.md](proofs/LOWER_BOUND.md): a graph with a ratio of order log log n for every large n
- [sim/check.py](sim/check.py), [sim/check_upper_bound.py](sim/check_upper_bound.py): numerical checks (need numpy and mpmath)

## References

1. N. Rivera, T. Sauerwald, A. Stauffer, J. Sylvester. The dispersion time of random walks on finite graphs. SPAA 2019. Theorem and problem numbers are those of the arXiv version, arXiv:1808.09219
