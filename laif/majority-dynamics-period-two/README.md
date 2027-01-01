# Majority dynamics on graphs of bounded degree need not settle

1 January 2027. Status: written proofs, with exact computations for the explicit constants.

## Question

Every vertex of an infinite graph holds an opinion, +1 or -1. At the start the opinions are independent fair coin flips. Then all vertices update at the same time, again and again, and each takes the opinion of the majority of its neighbours. (All degrees are odd here, so there are no ties.)

On a finite graph every opinion is eventually constant or alternates between two values, so it has period at most two. An infinite graph has the *almost sure period two property* if the same is true, with probability 1, for every vertex. This was proved in [1] for unimodular random graphs, for example for regular trees and for all transitive graphs that are unimodular, and it holds for graphs of bounded degree that grow slowly enough (see [2] and the references there). An example without the property was given in [1]. Its degrees are unbounded, and it was conjectured that every graph of bounded degree has the property.

## Results

1. **Bounded degree is not enough.** There are infinite connected graphs of bounded degree on which, almost surely, no opinion settles. Even more, no opinion is eventually periodic with any period.

2. **Explicit degrees.** The degree in result 1 is not explicit. On graphs of the same kind with the following degrees, almost surely infinitely many opinions never settle:

| Maximum degree | Probability that the opinion of a given vertex does not settle |
|---|---|
| 131 | at least 0.106 |
| 403 | at least 0.30 |
| 803 | at least 0.52 |

So these graphs do not have the almost sure period two property, although their degrees are bounded.

## Idea

The graph is a tree of small clusters, and neighbouring clusters are completely joined. Going outwards, the cluster sizes are 1, 3, 2, 1, 3, 2, and so on. Each cluster of size 2 has a large number b of clusters of size 1 below it, and every other cluster has one cluster below it.

A cluster agrees with itself after one step. A cluster of size 1 or 3 has a larger cluster below it than above it, so it copies the opinion from below, and information there only moves towards the root. A cluster of size 2 takes the majority of b independent opinions that come from far below, and the cluster of size 3 above it matters only if this vote is almost tied.

Let p be the probability that one of these b opinions changes between the times s and s+2. For large b the majority of the b opinions then changes with a probability close to arccos(1-2p)/π, which is larger than p for 0 < p < 1/2. So the changes are amplified on the way up instead of dying out, and the probability of a change stays above a fixed positive number at arbitrarily late times.

For result 1 one needs more, namely that the opinions of a cluster at two times far apart are almost independent. The covariance of two such votes is at most about 2/π times the covariance of the votes one level below, apart from the influence of ties. Ties that last for many steps are so rare that the covariance tends to 0.

## Scope

- The graphs are built for this purpose. They are not transitive or unimodular, and they grow fast, so they are consistent with the theorems in [1] and [2].
- For the explicit degrees the proof does not show that the probability is exactly 1.
- 131 is the smallest degree covered by the proof, and smaller degrees are open. So are natural classes such as transitive graphs that are not unimodular.
- The constants for degrees 131, 403 and 803 come from exact rational arithmetic in `sim/constants.py`. The simulations in `sim/dynamics.py` compare the reduction with the dynamics on finite parts of the graph. They cover early times only. Nothing on this page is formalized in Lean.

To our knowledge these results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): statements and proofs
- [sim/constants.py](sim/constants.py): exact checks of the constants
- [sim/dynamics.py](sim/dynamics.py): the dynamics on finite parts of the graph

## References

1. I. Benjamini, S.-O. Chan, R. O'Donnell, O. Tamuz, L.-Y. Tan. Convergence, unanimity and disagreement in majority dynamics on unimodular graphs and random graphs. Stochastic Processes and their Applications 126 (9), 2016. arXiv:1405.2486
2. O. Tamuz, R. J. Tessler. Majority dynamics and the retention of information. Israel Journal of Mathematics, 2015. arXiv:1307.4035
