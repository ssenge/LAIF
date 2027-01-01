# Cyclic block coordinate methods: the price of the cycle is logarithmic

1 January 2027. Status: written proofs, with a numerical check.

## Question

Let g be a convex function of K blocks of variables whose gradient is L-Lipschitz. Cyclic block coordinate gradient descent goes through the blocks in a fixed order and takes in each block a gradient step of length 1/L. Let g* be the minimum and R₀ the largest distance of a point of the level set of the start from its nearest minimizer. Gradient descent reaches an error of order L·R₀²/r after r steps. How much worse is the cyclic method after r cycles?

For quadratic functions the factor is at most of order log²K [1]. For general convex functions the known factor is K [1, 2]. In [1] it is conjectured that a bound of order L·R₀²/r cannot be achieved for general convex functions, and it is left open whether the gap between K and the quadratic case is artificial. For cyclic methods with an additional extrapolation step the best known factors in terms of K and L alone are of order √K, with the error of order √K·L·R²/r for monotone operators [3] and √K·L·R²/r² for the accelerated method [4]. Here R is the distance of the start from a minimizer.

## Results

Let m = ⌈log₂K⌉.

1. **Upper bound for all convex functions.** For every convex g with L-Lipschitz gradient and every r ≥ 1,

   g(x_r) - g* ≤ 2(1 + m)²·L·R₀²/(r + 4(1 + m)²).

   So the factor K is replaced by log²K. The bound holds for blocks of any size and for any order of the blocks, which may change from cycle to cycle. Versions for other step sizes and for additional convex terms that are separable over the blocks are in the proofs.
2. **The factor is necessary.** For K ≥ 64 and every r ≥ 1 there is a convex quadratic function with

   g(x_r) - g* ≥ 4·10⁻⁶·L·R₀²·min(1, log²K/r).

   So there is no bound of order L·R₀²/r with a constant that is independent of K, as conjectured in [1], already for quadratic functions. The loss is only logarithmic: the exact order of the worst case is L·R₀²·min(1, log²K/r), for quadratic and for general convex functions.
3. **If only the distance R of the start from a minimizer is known, the answer is different.** For quadratic functions the factor lies between the orders log²K and log³K. For general convex functions a bound A(K)·L·R²/r for all r needs A(K) ≥ exp(c·√(log K)) for large K, with a constant c > 0, which is more than every power of log K. An upper bound that tends to 0 as r → ∞ holds for every K. (For two blocks of any size and steps 1/L_i, it is shown in [5] that no bound of order R²/r holds from the start distance alone.)
4. **Methods with extrapolation.** The same lemma improves the factor √K of [3, 4] to log K, with the start distance R and for the same algorithms, if their parameter is chosen as below. The gain is for operators that are not linear and functions that are not quadratic: in the linear case the finer constants of [3, 4] are already of order L·log K.
   - For a monotone L-Lipschitz operator, with a convex term that is separable over the blocks, the method of [3] with parameter ⌈log₂(K+1)⌉·L has a gap of at most ⌈log₂(K+1)⌉·L·R²/r after r cycles. Here R is the distance of the start from the comparison point. The linear rate for strongly convex terms holds with the same parameter.
   - For convex functions with L-Lipschitz gradient, K ≥ 2, the accelerated method of [4] with parameter √2·⌈log₂K⌉·L has an error of at most 5√2·⌈log₂K⌉·L·R²/r². So after the same number of cycles and of full gradient steps, the bound is within a factor of order log K of the one for the accelerated gradient method, and the number of cycles for a given error is larger by a factor of order √(log K) only.

## Idea

*Upper bound.* In a cycle each partial derivative is taken at a different point. Cut the cycle into halves, quarters, and so on. The point that is used at block k is reached from the start of the cycle in at most m jumps, one for each scale, and each jump is a whole dyadic piece of the cycle. For one scale the pieces are disjoint and all blocks in a piece use the same two points. So the Lipschitz condition of the full gradient can be used once per piece, and each scale costs the length of the cycle step once. This replaces the triangular truncation of a matrix, which is used for quadratic functions.

*Extrapolation.* Apart from the ordinary smoothness of the function, the proofs in [3, 4] need the condition on the blocks only for the difference between the full gradient at the end (or start) of a cycle and the gradient blocks that were used in it. The lemma bounds exactly this vector.

*Lower bound.* A circulant matrix has one slow plane. Its strictly lower triangular part acts in this plane as a rotation with an angle of order log K, so a cycle moves the iterate mostly sideways, and the progress is smaller by log²K.

## Scope

- The constants are not optimized. The constant in result 1 is smaller than the one of the known bound 2(1 + K) for K ≥ 49. The lower bound in result 2 is for K ≥ 64, the quadratic function depends on K and r, and the growth with log²K is asymptotic and not visible at practical K.
- R₀ can be infinite if the level set of the start is unbounded. The proof of result 1 uses only the largest distance of the iterates from one minimizer.
- Steps of length 1/L_i with the Lipschitz constants of the single blocks are covered by the version for other step sizes, with a factor that contains L²/min L_i. If only the constants L_i are known, see [cyclic-kaczmarz-forgetting](../cyclic-kaczmarz-forgetting) for quadratic functions.
- The lower bound for general convex functions in result 3 is for r → ∞ with K fixed. Whether the rate 1/r holds there for fixed K is open.
- The script checks the lemma behind result 1 on random functions that are not quadratic, result 2 for K up to 600, and single steps of the proofs of result 3. A second script runs both methods of result 4 for K up to 100. Result 4 builds on the proofs in [3, 4], and whether the factor log K is needed there is treated on the page [cyclic-extrapolation-log-factor](../cyclic-extrapolation-log-factor): for monotone operators it is needed. The parameter ⌈log₂(K+1)⌉ is smaller than √K for K = 26 to 31 and for all K ≥ 37. Nothing on this page is formalized in Lean.

To our knowledge results 1 to 4 are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks of results 1 to 3
- [sim/extrapolated.py](sim/extrapolated.py): the two methods of result 4

## References

1. R. Sun, M. Hong. Improved Iteration Complexity Bounds of Cyclic Block Coordinate Descent for Convex Problems. NIPS 2015. arXiv:1512.04680
2. A. Beck, L. Tetruashvili. On the convergence of block coordinate descent type methods. SIAM Journal on Optimization 23, 2013
3. C. Song, J. Diakonikolas. Cyclic Coordinate Dual Averaging with Extrapolation. SIAM Journal on Optimization, 2023. arXiv:2102.13244
4. C. Y. Lin, C. Song, J. Diakonikolas. Accelerated Cyclic Coordinate Dual Averaging with Extrapolation for Composite Convex Optimization. ICML 2023. arXiv:2303.16279
5. Y. Fang. Worst-case rates for two-block cyclic coordinate descent under an initial distance bound. 2026. doi:10.5281/zenodo.25782455
