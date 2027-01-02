# Arc-transitive graphs on which the longest commute exceeds the average one

Date: 2 January 2027

**Status.** Written proofs in [proofs/LIMIT.md](proofs/LIMIT.md) and [proofs/RINGS.md](proofs/RINGS.md), numerical checks in [sim](sim). Not formalized in Lean.

## Setting

Simple random walk on a finite connected graph with n vertices and degree D. Let τ* be the largest mean commute time between two vertices and τ₀ the mean hitting time of v from w, averaged over independent uniform v and w. Let τ₂ be the relaxation time.

On every vertex-transitive graph 1 ≤ τ*/(2τ₀) ≤ 2 (the upper bound is [2, Lemma 7.2], as stated in [1]). On long cycles the ratio tends to 3/2.

Problem 7.27 of [2], as stated in [1], asks about arc-transitive graphs other than cycles: is τ* = O(n log n), is τ₂ = O(n), and does τ*/(2τ₀) tend to 1? In [1] the answer is shown to be no for all three, by cycles in which every vertex is replaced by several twins, that is vertices with the same neighbours. Question 1.4 of [1] asks the same for graphs without twins.

## Results

1. **Question 1.4 of [1].** The answer is no for all three parts. The Praeger-Xu graphs C(2;r,s) [3] with fixed s ≥ 2 and r → ∞ are arc-transitive of degree 4 and have no twins. On them τ* and τ₂ are of order n², and τ*/(2τ₀) → 3/2.
2. **Only rings.** For every ε > 0, all but finitely many arc-transitive graphs with τ*/(2τ₀) ≥ 1+ε are rings: the vertices split into N ≥ 3 classes of equal size in cyclic order, and every vertex has D/2 neighbours in the next class, D/2 in the previous one and no others. As n → ∞ their ratio is given by 2τ₀/τ* = 1 - N²/(6τ*) + o(1). So the ratio stays above 1 exactly for rings with N² at least a constant times τ*.

## Idea

Fix two vertices at the largest resistance. The potential of the unit current between them is a function on the graph, and the mean resistance is at least the largest one times 1/2 + 2·(variance of the distribution function of the normalized potential). If the ratio stays above 1, the potential does not concentrate at its mean. This needs low eigenvalues. The symmetry group acts on their eigenfunctions by rotations and reflections, and the images of the vertices fill a smooth orbit. Since the reciprocals of the eigenvalues have a bounded sum, this orbit is a circle.

On an arc-transitive graph all edges have the same length on that circle. So each step of the walk moves by one place forward or backward, and the classes of the ring are the points of the circle.

On the Praeger-Xu graph a vertex is a place on the r-cycle with a window of s bits. The place performs a simple random walk, and 2s steps connect any two vertices at the same place, so the hitting times are those of the cycle up to O(r).

## Scope

- The finite number of exceptions in result 2 is not explicit.
- Result 2 uses arc-transitivity. Vertex-transitive graphs such as the circular ladder have edges inside the classes.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/LIMIT.md](proofs/LIMIT.md): the limit of graphs whose ratio stays above 1
- [proofs/RINGS.md](proofs/RINGS.md): results 1 and 2
- [sim/check_rings.py](sim/check_rings.py): arc-transitivity, twins and hitting times of Praeger-Xu graphs with up to 800 vertices

## References

[1] Y. Shmalo. Arc-transitive graphs that mimic the cycle. 2026. doi:10.5281/zenodo.23329729.

[2] D. Aldous, J. A. Fill. Reversible Markov Chains and Random Walks on Graphs. Unfinished monograph, 2002, recompiled 2014.

[3] C. E. Praeger, M.-Y. Xu. A characterization of a class of symmetric graphs of twice prime valency. European Journal of Combinatorics 10, 91-102, 1989.
