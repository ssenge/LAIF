# Repeated averages and the random walk: when do they mix equally fast?

1 January 2027. Status: written proofs, with numerical checks.

## Question

G is a connected graph with n vertices and edge set E. In each step a uniformly random edge is chosen, and the values at its two ends are replaced by their average. Let t(ε) be the number of steps after which the expected L1 distance to the constant vector is at most ε, for the worst start with L1 norm 1.

The mean of this process is a lazy random walk on G. Let T(ε) be the number of steps after which the walk is within L1 distance ε of the uniform distribution, for the worst start. Then t(ε) ≥ T(ε). In [1] it is shown that t(ε) is at least of order n·log n, and its upper bound implies that t(ε) is at most of order T(ε)·log n.

There are graphs on which the factor log n is needed [2]. On which graphs is it not needed?

## Results

ε in (0,1) is fixed, and the constants depend on ε.

1. **Bounded degree: the two times have the same order.** If all degrees are at most Δ, then T(ε) ≤ t(ε) ≤ C(Δ,ε)·T(ε). In general the factor is at most of order L²·log²(eL) with L = log(eΔ), so it does not depend on n.

2. **Regular graphs without parallel edges.**
   - If the degree is at least a fixed power of n, then t(ε) has the order max{T(ε), n·log n}.
   - If T(ε) is at least n to a fixed power larger than 1, then t(ε) has the order of T(ε).
   - For all these graphs, t(ε) is at most of order (log n)^(2/3)·(log log n)²·(T(ε) + n·log n).

3. **Parallel edges matter.** There are regular graphs with parallel edges on which t(ε) is larger than max{T(ε), n·log n} by a factor of order log n, the largest possible.

4. **Every graph: a description by entropy.** For a small constant β let S be the number of steps after which, from every start at a single vertex, the expected entropy of the vector is at least β·log n. Then t(ε) has the order of T(ε) + S. So reaching a small fraction of the full entropy is the only obstacle besides the mixing of the walk.

5. **Every graph: a bound by return probabilities.** If all return probabilities of the walk are at most 3/(2n) after R steps, then t(ε) is at most of order R.

| Upper bound for t(ε) | Implied by [1] | Here |
|---|---|---|
| bounded degree | order T·log n | order T, tight |
| regular, degree at least a power of n | order T·log n | order max{T, n·log n}, tight |
| all regular graphs without parallel edges | order T·log n | order (log n)^(2/3)·(log log n)²·(T + n·log n) |

## Idea

*Entropy.* The averages can be read as a random walk in a random environment, the sequence of chosen edges. The entropy of the walk given the environment grows at least by the information that one step of the walk leaves behind. On graphs with maximum degree Δ this is at least a fraction 1/log(eΔ) of the growth of the entropy of the walk itself. So after the mixing time of the walk the averages have spread over at least a small power of n of the vertices.

*From a little entropy to mixing.* Once the entropy is a fixed fraction of log n, most of the mass can be split into pieces with small entries. One further block of steps then splits the vector into its mean, which the walk has already mixed, and noise whose L2 norm is smaller by a fixed power of n. A bounded number of blocks makes the noise negligible in L1.

## Related work

- The model and the general bounds are from [1].
- Graphs on which max{T, n·log n} is not the right order are given in [2]. They have very unequal and large degrees.
- The two times were known to have the same order on bounded-degree expanders and cycles [1], and on graphs that satisfy a Nash inequality of fixed dimension, such as tori [3].
- On random regular graphs of fixed degree the averages mix abruptly, at a time that exceeds the one of the walk by a constant factor larger than 1 [4]. Result 1 shows that on graphs of bounded degree the two times never differ by more than a constant factor. A criterion for abrupt mixing in terms of the entropy and the spectral gap is also given in [4].

## Scope

- The statements are about orders of magnitude, and the constants are not optimized.
- For regular graphs without parallel edges whose degree grows more slowly than every power of n, and on which T is n·log n up to smaller factors, the exact order is open. Result 2 leaves a factor of at most (log n)^(2/3)·(log log n)² there.
- The checks test the inequalities of the proofs on small graphs. Nothing on this page is formalized in Lean.

To our knowledge results 1 to 5 are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks (`python sim/check.py`)

## References

1. R. Movassagh, M. Szegedy, G. Wang. Repeated averages on graphs. The Annals of Applied Probability 34 (4), 2024. arXiv:2205.04535
2. [Repeated averages on graphs: the order of the L1 mixing time](../repeated-averages-mixing/), in this repository.
3. M. Quattropani, F. Sau. Mixing of the averaging process and its discrete dual on finite-dimensional geometries. The Annals of Applied Probability 33, 2023. arXiv:2106.09552
4. D. Yao, L. Zhang. Repeated averaging on random d-regular graphs. 2026. arXiv:2609.25729
