# Two notions of mixing for several random walks

Date: 2 January 2027

**Status.** Written proofs in [proofs/PROOFS.md](proofs/PROOFS.md), numerical checks in [sim/check.py](sim/check.py). Not formalized in Lean.

## Setting

Start k independent lazy random walks at the worst vertices of a connected graph. To bound their cover time, [1] introduced two notions which ask that only k' of the k walks have mixed. Write δ = k'/k.

- The *partial mixing time* t_mix(k',k) is the first time t with P^t(x,y) ≥ δ·π(y) for all x and y.
- The *large-set hitting time* t_hit(k',k) is the first time by which every set of stationary measure at least 1/4 is hit with probability at least δ, from every start.

For a single walk the corresponding notions are equivalent up to constants [2]. Whether this is true for the two notions above is left as an open problem in [1, Section 4.1]. They enter an upper and a lower bound for the cover time of k walks [1, Theorems 4.7 and 4.8]. In [1, Section 6] it is asked for a general approximation guarantee for these min-max bounds, or for graph classes that are counterexamples.

## Results

1. **Comparison on every graph.** For all connected graphs with at least 3 vertices and all k' < k, t_hit ≤ 18·t_mix and t_mix ≤ C·√(k/k')·t_hit with an absolute constant C.
2. **The square root is needed.** Join two cliques with n vertices to a clique with 4n vertices by one edge each. On this graph t_mix ≥ √(k/k')·t_hit/1280 for all k'/k between 1/(256n²) and 1/64. For every small enough ratio k'/k there are also 3-regular graphs with t_mix ≥ c·√(k/k')·t_hit. So the two notions are not equivalent up to constants, and the largest possible ratio has the exact order √(k/k'). They are equivalent when k'/k is bounded away from 0.
3. **Graphs on which the min-max bounds are far off.** There are 3-regular graphs with n vertices on which, for k = n walks, the upper bound of [1, Theorem 4.7] exceeds the cover time by a factor of order n^(1/9) up to logarithms. On one 3-regular graph the upper bound is too large by n^(1/12) and the lower bound of [1, Theorem 4.8] too small by n^(1/6), up to logarithms. Without regularity the upper bound can be off by k^(1/6) up to logarithms, for all k between C·log n and n.

## Idea

*Upper bound.* Suppose every large set is hit with probability p by time t. Then by time 64·t every start x reaches most vertices z with probability at least of order p·π(z). Two such starts x and y share a large set of vertices z, and by reversibility P^(128t)(x,y) is at least of order p²·π(y). With p of order √δ this is δ·π(y), and p = √δ is reached after about 1/√δ rounds of length t_hit.

*Lower bound.* Take a large clique or an expander and attach two smaller copies, the traps, by single edges. Let T be the time a walk needs to leave a trap. To hit a large set from a trap with probability δ, a walk has to leave one trap, which takes time of order δ·T. To get from one trap to the other with probability δ times its measure, it has to leave the first and enter the second, and by time t this has probability of order (t/T)². So this takes time of order √δ·T.

For the cover time, the walks have to go from trap to trap only for covering, and not with the probability that partial mixing asks for. A long path of diamonds at the expander makes the stationary cover time large without slowing the k walks.

## Scope

- Result 1 gives the order of the worst ratio, not the constant.
- In result 2 the 3-regular graphs depend on k'/k, and one edge is chosen by averaging, so they are not fully explicit.
- Result 3 gives examples only. A general approximation guarantee for the min-max bounds stays open, and the exponents are not shown to be optimal.
- The numerical checks cover small graphs, on which the exponents are not visible.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and the script.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): result 1 on 40 small graphs over all sets, and the bounds on the two constructions

## References

1. N. Rivera, T. Sauerwald, J. Sylvester. Multiple random walks on graphs: mixing few to cover many. ICALP 2021, LIPIcs 198, 107. Combinatorics, Probability and Computing 32, 594-637, 2023. arXiv:2011.07893. Theorem and section numbers refer to the arXiv version of the journal paper.
2. Y. Peres, P. Sousi. Mixing times are hitting times of large sets. Journal of Theoretical Probability, 2015. arXiv:1108.0133
