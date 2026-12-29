# Sparse linear threshold functions: how many there are, and their VC dimension

29 December 2026. Status: written proofs. Several finite statements are checked by a script for small n.

## Question

A linear threshold function on {0,1}^n is true at x when w·x + b > 0. It is p-sparse if it is true at exactly M = p·2^n of the N = 2^n points; M is rounded down if necessary. Section 10.2 of [1] asks

- which fraction of the p-sparse Boolean functions are threshold functions, or equivalently which fraction of the threshold functions is p-sparse, and gives two approximate formulas as possible answers;
- for the VC dimension of the class T_p of p-sparse threshold functions;
- for the discriminant dimension of all threshold functions and of T_p, the size of the smallest set of points on which all functions of the class differ from each other.

## Results

Write T_M for the threshold functions with exactly M true points. Complements map T_M onto T_{N-M}, so M ≤ N/2 is enough. Logarithms have base 2.

1. **Number.** Uniformly in 1 ≤ M ≤ N/2,

   log |T_M| = n log M + o(n²),

   and the same holds for "at most M true points". Every M from 0 to N occurs. For p = 2^{-cn} with c in (0,1] this gives log |T_p| = (1 - c + o(1)) n². For every fixed p in (0,1) it gives log |T_p| = (1 + o(1)) n², so on this scale a fixed density costs nothing. For M = 2^{o(n)} the statement says only that log |T_M| = o(n²).
2. **The two formulas of [1].** The first, 2^{n²} C(N,M)/2^N, has the right exponent exactly when |p - 1/2| = o(n 2^{-n/2}), that is, very close to density one half. The second, C(D, pD) with D the discriminant dimension of all threshold functions, has D = 2^n by result 4, so it counts all p-sparse Boolean functions. It is exact for M in {0, 1, N-1, N} and too large otherwise. Result 1 gives the exponent for all densities.
3. **VC dimension, exact.** For 1 ≤ M ≤ N/2 it is min(n, M) if M ≤ 3 and min(n, M - 1) if M ≥ 4, both for "exactly" and for "at most". So for every fixed p in (0,1) and large n the VC dimension of T_p is n, one less than for all threshold functions. For "at most M" with M > N/2 it is n + 1.
4. **Discriminant dimension.** It is 2^n for all threshold functions, 2^{n-1} for T_{1/2}, and between 2^n - 4 and 2^n - 1 for every other fixed p and large n. The proofs give the exact value in most cases.

## Idea

*Upper bound.* After a reflection of the cube a sparse threshold function is {x : w·x ≤ 1} with nonnegative weights. Rounding weights up to 1 down to multiples of 1/n², and replacing larger ones by 2, gives a slightly larger set from a list of only 2^{O(n log n)} sets, and its size is at most (n+1)² M. Inside a set of K points a half-space can cut out at most 2K^n subsets, which gives n log M.

*Lower bound.* Take the Hamming ball of radius ρn with about M points. With high probability, slightly fewer than n random points with density ρ span a space that contains no further cube points, except for zero. This gives about M^n/n! different flats of the hyperplane arrangement that belongs to the ball, and at least as many half-spaces with different traces on the ball. A small extra factor of the cube places all these points on a common level of a linear function, and moving the half-space changes the number of true points one by one, so every trace also occurs with exactly M true points.

*VC dimension.* If n + 1 points are shattered, the centre of the cube is an affine combination of them. An affine function that is positive on exactly those of them with positive coefficients is then positive at the centre, and it is positive at more than half of all points. So this cannot happen for M ≤ N/2.

## Related work

The number of all threshold functions on n variables is known much more precisely: it is 2·C(2^n - 1, n)·(1 + O(n^{-99})) by [3]. At density p = 1/2 the sparse functions are as many as all threshold functions on n - 1 variables (fact F3 of the proofs), so there the formula of [3] applies with n - 1 in place of n. For other fixed densities only the leading term of result 1 is given here.

## Scope

- Result 1 and the statement on the first formula in result 2 are asymptotic for n → ∞. The second-order term of log |T_M| is not determined in general; for M = N/2 it follows from [3].
- The discriminant dimension is not determined for some M (Section 6 of the proofs); for fixed p and large n at most three values remain possible.
- Threshold functions of higher degree, also mentioned in [1], are not covered.
- For all threshold functions together the exponent n² is a known theorem [2].

To our knowledge results 1 to 4 are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py), [sim/ltf.py](sim/ltf.py): enumeration of all threshold functions for n ≤ 5; the VC dimension for all M at n ≤ 4, the exact counts for small M, and further finite steps of the proofs

## References

1. P. Baldi, R. Vershynin. A theory of capacity and sparse neural encoding. Neural Networks, 2021. arXiv:2102.10148
2. Yu. A. Zuev. Asymptotics of the logarithm of the number of threshold functions of the algebra of logic. 1989
3. X. Xie. Boolean threshold functions, neuron capacity, and memory retrieval. 2026. arXiv:2609.29756
