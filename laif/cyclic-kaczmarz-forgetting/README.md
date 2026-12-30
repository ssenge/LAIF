# Cyclic Kaczmarz and cyclic coordinate descent: the exact order of the worst case

29 December 2026. Status: written proofs, with a numerical check. The upper bound of result 1 is also proved in Lean, and that of result 3 for functions that are scaled to second derivative 1 in every coordinate.

## Question

The Kaczmarz method solves a linear system with T equations by satisfying one equation after the other: each step projects the current point onto the solutions of one equation. One pass through all equations is a cycle. The same process describes a linear model that learns T tasks with one data point each, again and again in the same order. After m cycles it has partly forgotten the earlier tasks, and the forgetting F is the average squared error over the T tasks.

Let the equations have rows x_1, ..., x_T of length 1 in R^d and a common solution at distance 1 from the start. How large can F be? For tasks with any number of data points the worst case has order min(1, T²/m) [1, 3]. For one data point per task the known bounds left a gap: at least of order T/m for m ≥ T, already in dimension 2 [2], and at most of order T·min(T, d)/m [1, 2]. The author of [3] points out that the case of one data point per task is separate.

## Results

The bounds hold for all T ≥ 2, d ≥ 2 and m ≥ 1 and, in result 3, for all n ≥ 2 and k ≥ 1. Θ hides absolute constants.

1. **One data point per task.** The worst case over all rows and starts is

   Θ(min(1, T·min(√T, d-1)/m)).

   In particular F ≤ 432·T^{3/2}/m in every dimension, and this order is attained once d is of order √T and m is at least of order T^{3/2}. The squared residual of the Kaczmarz method, which is T·F, has worst case Θ(min(T, T^{5/2}/m)).
2. **Several data points per task.** If every task has r linearly independent data points, its data matrix has spectral norm at most 1, and q = d - r ≥ 1, the worst case is

   Θ(min(1, T·min(√(rT), T, q)/m)).

   So the order T²/m needs tasks with at least of order T data points and solution spaces of dimension at least of order T.

3. **Cyclic coordinate descent.** Let f be a convex quadratic function of n variables with a minimizer y*, and let l_j > 0 be its second derivative in coordinate j. One cycle minimizes f exactly over each coordinate in turn. After k cycles

   f(y^k) - f(y*) ≤ 216 · n^{5/2} · Σ_j l_j (y^0_j - y*_j)² / k,

   and the worst case over all such f and all starts has order min(n, n^{5/2}/k) times this sum.

The upper bound F ≤ 432·(T-1)·√(r_1+...+r_T)/(m+1) also holds for tasks with different ranks r_j.

## Idea

*Upper bound.* Let D = I - M, where M is the map of one cycle. The identity D = E'ᵀ L E connects three quantities: E and E' measure the energy lost in one cycle, forwards and backwards in the order, and L is the lower triangle of the matrix of inner products of the rows. The matrix (I + zL)^{-1} is triangular with known diagonal, so its trace is known for every z > 0. This gives a subspace of small codimension on which L is small. Call the squared length of the error its energy, and split the error into independent directions (modes). After about m cycles at most of order T/Λ modes can still move faster than Λ/m per cycle. Each of these fast modes loses energy of order 1/m per cycle, and the slow part loses at most of order Λ/m. The choice Λ = √T balances the two and gives a loss of order √T/m per cycle, hence F of order T^{3/2}/m.

*Coordinate descent.* If H = A Aᵀ is the matrix of the quadratic function, then w = Aᵀ(y - y*) follows the Kaczmarz steps with the rows of A. For l_j = 1 and |y^0 - y*| = 1, twice the largest value of f(y^k) - f(y*) is |M^k Aᵀ|², and the transposed matrix describes the Kaczmarz residual for the reversed order. So result 3 is equivalent to the part of result 1 that does not depend on the dimension.

*Lower bound.* For d at least of order √T, about √T modes turn slowly with different frequencies. Each of them needs about √T rows for its rotation, which uses up the T rows. The modes come into phase after m cycles, and then the energy meets a group of rows that see a large error.

## Lean

`lean/CyclicKaczmarz` (Lean 4 with Mathlib, only the standard axioms) contains the upper bounds for one data point per task:

- `forgetting_le`: for T ≥ 1 unit vectors in R^d, a start in the unit ball and every m, the forgetting after m cycles is at most 432·T^{3/2}/(m+1);
- `forgetting_le_div`: for m ≥ 1 it is at most 432·(T-1)·√T/m;
- `cd_unit`: if H is the matrix of the inner products of n ≥ 1 unit vectors, then k ≥ 1 cycles of exact coordinate descent on f(y) = yᵀHy/2 give f(y^k) ≤ 216·n^{5/2}·|y^0|²/k. Every positive semidefinite matrix with unit diagonal is of this form;
- `forgetting_pos`: two unit vectors and a start for which the forgetting after one cycle is positive.

Not formalized: the lower bounds, the bound T·(d-1)/m, result 2, and in result 3 the step from general second derivatives l_j and minimizers y* to l_j = 1 and y* = 0.

## Related work

- The upper bound T²/m for every order and rank is from [1], the bound T·(d-1)/(2m) for one data point per task and the lower bound T/m from [2].
- The exact order without a restriction on the number of data points, min(1, T·min(T, q)/m) with q the smallest dimension of a solution space, is from [3]. Result 2 agrees with it for r ≥ T.
- Bounds for the residual of the cyclic Kaczmarz method that depend on the rank, the correlations of the rows and the singular values of the matrix are in [4].
- For cyclic coordinate descent, [5] bounds the error after k cycles for quadratic functions by a constant times log²(2n)·(L²/l_min + l_max)·R²/k, where L is the largest eigenvalue of H, l_min and l_max are the extreme values of l_j, and R is the largest distance to a minimizer within the level set of the start. It also gives a constant times n²·l_max·R²/k. Result 3 uses the distance at the start, which is at most R; R is infinite if H is singular. Neither bound implies the other. Section 3.1 of the arXiv version of [5] names the lower bound for exact cyclic coordinate descent on quadratic functions as an open question. Result 3 answers it for single variables, in terms of n, k and the starting distance. The question in terms of L, l_min and R is not covered.
- For cyclic coordinate descent on quadratic functions the previous bounds in terms of n, k and the starting distance are of order n³/k from above (implied by [1] and the duality above) and of order n²/k from below for large k (implied by [8]). The example of [8], a matrix with equal entries off the diagonal, gives n²/k for every order of the variables. In [8] the rate for a given condition number is determined up to constant factors when all l_j are equal.
- For all convex functions with Lipschitz continuous partial derivatives, [9] and [10] compute upper bounds with semidefinite programs for given numbers of blocks and cycles. In [9] these numbers grow linearly in the number of blocks for 1 to 3 cycles. This agrees with the order min(n, n^{5/2}/k) of result 3, which is n for such k. The lower bound of result 3 also holds for this larger class. [10] also computes such bounds for quadratic functions in terms of the starting distance, with numerical values for 2 to 4 variables.
- For a random order that is drawn once and reused, rates of block methods over bounded domains are given in [6].
- For positive definite H with a prescribed condition number, or with unit diagonal and a prescribed smallest eigenvalue, the exact asymptotic factor per cycle of cyclic coordinate descent and of the Kaczmarz method is determined in [7], together with a bound for the decrease of the function value in one cycle. These bounds tend to 1 when the smallest eigenvalue tends to 0. Results 1 to 3 hold without a condition on the eigenvalues and give the order in 1/m and 1/k instead.
- Coordinate descent with a new random order in every cycle is studied in [11].

## Scope

- The results give the order of the worst case. The constants in the upper and the lower bound are far apart, by a factor of about 10^9.
- The rows of the lower bound depend on m. For a fixed system the error decays exponentially in the number of cycles.
- Result 2 uses the bound of [1] for r ≥ T. The lower bound is for tasks of the same rank.
- Result 3 is for exact steps on quadratic functions. Other convex functions and shorter steps are not covered.
- The order of the equations is fixed. Random orders are not covered.
- Related work on iterated orthogonal projections is in the thesis [12]. A comparison with it is not included here.
- The script builds the rows of the lower bound for up to 6 modes and tests the identities and bounds of the proof on several families of tasks. Nothing on this page is formalized in Lean.

To our knowledge the upper bound and the exact order for one data point per task and for coordinate descent in terms of the starting distance are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- `lean/`: the Lean project with `axioms.txt`
- [sim/check.py](sim/check.py): numerical checks

## References

1. W. Swartworth, D. Needell, R. Ward, M. Kong, H. Jeong. Nearly Optimal Bounds for Cyclic Forgetting. NeurIPS 2023.
2. I. Evron, E. Moroshko, R. Ward, N. Srebro, D. Soudry. How catastrophic can catastrophic forgetting be in linear regression? COLT 2022. arXiv:2205.09588
3. J. Zhu. Sharp Cyclic Forgetting in Linear Regression. Research Square, 2026. doi:10.21203/rs.3.rs-11817786/v1
4. R. Yu, J. Diakonikolas. Tight Convergence Bounds for the Classical Kaczmarz Method. 2026. arXiv:2609.32034
5. R. Sun, M. Hong. Improved Iteration Complexity Bounds of Cyclic Block Coordinate Descent for Convex Problems. NIPS 2015.
6. Y. Fujita. Random triangular truncation with sharp leading constant and convergence rates for a single reused block order. 2026. doi:10.83249/gzgr-my34
7. E. Ercan. Sharp worst-case rates for Gauss-Seidel and successive over-relaxation. 2026. hexagon:2612.11191
8. R. Sun, Y. Ye. Worst-case complexity of cyclic coordinate descent: O(n^2) gap with randomized version. Mathematical Programming 185, 2021. arXiv:1604.07130
9. Y. Kamri, F. Glineur, J. M. Hendrickx, I. Necoara. On the Worst-Case Analysis of Cyclic Block Coordinate Descent type Algorithms. 2025. arXiv:2507.16675
10. H. Abbaszadehpeivasti, E. de Klerk, M. Zamani. Convergence rate analysis of randomized and cyclic coordinate descent for convex optimization through semidefinite programming. 2022. arXiv:2212.12384
11. X. Li, R. Sun. Tight Complexity of Randomly Permuted Coordinate Descent. 2026. arXiv:2612.09654
12. M. H.-Y. Kong. Trajectories of Iterates of Orthogonal Projections. PhD thesis, University of California, Los Angeles, 2026.
