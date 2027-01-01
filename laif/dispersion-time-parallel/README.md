# Is it slower if all walkers move at once?

2 January 2027. Status: written proofs, with numerical checks.

## Question

There are n particles at one vertex of a connected graph G with n vertices. Each particle does a random walk until it meets a vertex that is not occupied, and settles there. In the sequential process the particles walk one after the other, in the parallel process all unsettled particles move at the same time. The dispersion time is the largest number of steps of a particle. Let t_seq(G) and t_par(G) be its expected values, maximized over the start vertex.

In [1, Theorem 1] it is shown that t_seq ≤ t_par = O(t_seq·log n). The total number of steps has the same law in both processes, and no graph was known where t_par and t_seq are of different order. Two questions are stated in [1, Section 7]:

- Open Problem 2: is t_par(G) = O(t_seq(G)) for every graph G?
- Conjecture 7.2: is t_par(G) ≤ t_seq(G) + t_cov(G), where t_cov is the cover time?

## Results

1. **The two dispersion times can be of different order.** There are graphs with arbitrarily large n and

   t_par(G)/t_seq(G) ≥ c·log log n,

   with a constant c > 0. On these graphs the ratio is exactly of order log log n. So Open Problem 2 is answered: no.

2. **On the path, the difference is larger than the cover time.** For the path with n vertices, with the natural logarithm,

   t_seq = (8/π²)·n²·(log n - log log n + O(1)),

   t_par = (8/π²)·n²·(log n + O(1)).

   In [1] it is shown that the two times agree up to terms of lower order. The difference is (8/π²)·n²·(log log n + O(1)), and the cover time is at most (5/4)·n². So the bound of Conjecture 7.2 does not hold for long paths, also not with a constant factor in front of t_cov.

3. **An upper bound for every graph, a variant of [1, Theorem 3.3].** There the bound is a sum over scales of the mixing time and the largest hitting time of a set from the stationary distribution, for lazy walks. The same argument gives a version for simple walks, without the mixing time and with the worst start. Let H(k) be the largest expected time to hit a set of at least k vertices, over all such sets and all starts. Then t_par is at most 24 times the sum of H(⌈m/2⌉) over m = n - 1, ⌊(n - 1)/2⌋, ..., 1, where m is halved and rounded down in each step. If H(k) = O(t_seq/log(k + 1)) for all k, this gives t_par = O(t_seq·log log n).

## Idea

*Different order.* The graph is a chain of J + 1 cliques of sizes 4, 16, 256, ..., each the square of the one before. Neighbouring cliques are joined by 2, 4, 8, ... edges, and all particles start in the largest clique. The cliques are filled one after the other, from the largest to the smallest. A walk from the largest clique needs about N²/2^j steps to reach clique j, where N is the largest size, and about 2^(2^j) particles have to go there. In both processes the last of these particles needs about N² steps, since the logarithm of their number cancels the factor 2^j. In the parallel process the times for the different cliques add up, which gives J·N². In the sequential process only the longest walk counts, which gives N². Here J is about log log n.

*Path.* If the start is an end of the path, the occupied vertices form an interval. In the sequential process only the last n/log n walks can be among the longest, since the earlier ones have a shorter interval to cross. In the parallel process all n walks are on their way from the beginning. A weighted sum over the unsettled particles is close to a martingale, and a bound on its variance shows that particles are left until the time (8/π²)·n²·(log n - C).

## Scope

- The walks are simple random walks. By [1, Theorem 4.3], lazy walks change the dispersion times by constant factors only, so result 1 holds for them too.
- The proof gives the ratio (J - 3)/6600 for result 1, where J is about log₂ log₂ n. The constants are not optimized, and the size from which result 2 breaks the bound of Conjecture 7.2 is not computed.
- Whether t_par = O(t_seq·log log n) holds for every graph is open. The general bound is O(t_seq·log n) [1].
- The proof gives no small example of a large ratio. The numerical checks cover single steps of the proofs and a simulation on the graph with 276 vertices. They do not show the asymptotic statements.
- Nothing on this page is formalized in Lean.

To our knowledge results 1 and 2 are new. Result 3 is a variant of a known bound.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks (`python sim/check.py`, needs numpy and mpmath)

## References

1. N. Rivera, T. Sauerwald, A. Stauffer, J. Sylvester. The dispersion time of random walks on finite graphs. SPAA 2019. Theorem and problem numbers are those of the arXiv version, arXiv:1808.09219
