# How much can faster edges lower the entropy of a walk?

Date: 2 January 2027

**Status.** Written proofs in [proofs/PROOFS.md](proofs/PROOFS.md), numerical checks in [sim/](sim/). Not formalized in Lean.

## Setting

A walk moves on a finite graph in continuous time. Every edge has a rate, and the walk crosses each edge at its rate. Start at a uniform vertex, and let H(t) be the mean entropy: the entropy of the position at time t, averaged over the starting vertex. Raise the rates edge by edge, where a rate 0 may become positive, and let H'(t) be the new mean entropy.

One might expect H'(t) ≥ H(t). In [1] it is shown that this can fail by a small amount, for a star with 5 leaves. It is added there that a lower bound on the factor by which the mean entropy can decrease would be enough for an application, and that it is not known whether there is one.

For invariant percolation on an infinite Cayley graph, an example in which the smaller configuration has the larger asymptotic entropy is announced in [2].

The universal factor for all graphs is not determined here. We show that there is one for the classes in results 1 to 3, up to log k in result 3, and give bounds for all graphs in results 4 and 5.

## Results

1. **A universal factor for many graphs.** If the faster graph is outerplanar, for example a tree, a cycle, a cactus or a triangulated polygon, then H'(t) ≥ H(t)/3.6 for all times, sizes and weights. The same holds if the faster rates are a Cartesian product of outerplanar or complete factors: boxes in Z^k, tori, hypercubes and Hamming graphs with product rates, for every k. The slower rates are arbitrary, for example those of a percolation subgraph.
2. **Exact monotonicity at exponential times.** If the faster graph is outerplanar, the mean entropy at an independent exponential time does not decrease. An example shows that this is not true for all graphs.
3. **Small blocks.** If every 2-connected piece of the faster graph has at most k vertices, then H'(t) ≥ c·H(t)/(1 + log k), with an absolute constant c.
4. **All graphs, in terms of the size.** H'(t) ≥ H(t)/(1444 + 235·√(log n)) for every graph with n vertices.
5. **All graphs, in terms of the entropy.** H'(t) ≥ H(t)/(256 + 1232·K), where K is the largest entropy of the faster walk at time t over its starting vertices. There is no n in this bound.

## Idea

The entropy of the slower walk is at most the mean length of any code for its position given the start. For results 1 to 3 the code is taken from the resolvent U' of the faster walk. Up to terms for the single vertices its length is a metric d. On outerplanar graphs d is a sum of cuts: two paths that join crossing pairs of vertices on a circle must meet. The probability that a walk is on different sides of a cut at two times goes up with the rates at exponential times, and up to a factor 1.3 at fixed times. So the slower walk has no longer code than the faster one, up to constants.

For results 4 and 5 the slower walk is coded by the vertices at which the law of the faster walk has changed noticeably. The number of such changes is bounded by the entropy production of the faster walk, which is a sum over the edges and goes up with the rates.

## Scope

- Whether there is one factor for all finite graphs stays open.
- On boxes and tori with k ≥ 2 the faster rates have to be product rates.
- The constants are not optimized.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check_outerplanar.py](sim/check_outerplanar.py): results 1 to 3 on random weighted graphs
- [sim/check_general.py](sim/check_general.py), [sim/check_local.py](sim/check_local.py): results 4 and 5 and their lemmas on random graphs
- [sim/example.py](sim/example.py): graphs on which the mean entropy decreases

## References

1. R. Lyons, G. White. Monotonicity for continuous-time random walks. Annals of Probability 51, 1112-1138, 2023. arXiv:2109.10386
2. Z. Wang. A counterexample to asymptotic entropy monotonicity for invariant percolation. Zenodo, 2026. doi:10.5281/zenodo.25780290
