# Incremental gradient descent over few epochs: do varying step sizes help?

30 December 2026. Status: written proofs, with numerical checks.

## Question

Incremental gradient descent minimizes an average F of n functions f_1, ..., f_n by taking one gradient step on f_1, then on f_2, and so on, always in the same order. One pass is an epoch. Let F be μ-strongly convex and L-smooth with condition number κ = L/μ, and let the gradients of the f_i differ from that of F by at most G.

In [1] it is shown that this method is slow when the number K of epochs is at most κ/2: for some F, every constant step size leaves an error F(x) - F* of order at least G²/(μK) after K epochs, even if all f_i have the same Hessian. Stochastic gradient descent, which draws the functions at random, reaches order G²/(μnK), up to logarithms, but with a step size that varies over time. Section 3.1 of [1] therefore leaves "open the possibility that IGD can converge faster under such a scheme" and asks for an extension of its Theorem 3.1 to varying step sizes.

## Results

Throughout, all f_i have the same Hessian (wherever it exists), as in Theorem 3.1 of [1], and the step sizes lie in [0, 1/L].

1. **Varying steps do not help in general.** In every dimension d ≥ 2, for all n ≥ 2, κ ≥ 2 and K ≤ κ/2, there are one function F, one order and one start x_0 with F(x_0) - F* = G²/(882·μK) such that every sequence of nK step sizes leaves

   F(x) - F* ≥ c·G²/(μK).

   This holds after every single step and for every weighted average of the iterates, and also for step sizes that are chosen with full knowledge of F. The constant is c = 10^(-9) in all cases, 5·10^(-7) for κ ≥ 32 and 2.6·10^(-5) for K ≤ κ/16. A start at the minimiser of F gives the same order, as soon as the sum of the step sizes is large enough to forget a start: at least of order 1/μ. So Theorem 3.1 of [1] extends to varying step sizes up to 1/L.

2. **They help in dimension one.** If nK ≥ 3κΛ with Λ ≥ 1, step sizes proportional to (nK-t+1)(nK-t+2) in step t = 1, ..., nK, scaled so that their sum is Λ/μ, give, for every order in every epoch,

   F(x) - F* ≤ 12·Λ^(2/3)·G²/(μK²) + L·e^(-2Λ)·|x_0 - x*|².

3. **They help for quadratic functions in every dimension.** With the same step sizes, κ ≥ 2, Λ ≥ 1 and nK ≥ 3κΛ, for every order in every epoch,

   F(x) - F* ≤ 136·Λ·G²/(μK²) + 2·e^(-2Λ)·(F(x_0) - F*).

   A value Λ of order log K is enough if the start is not too far away. If the order may change from epoch to epoch, no step sizes give a better order than G²/(μK²).

4. **Quadratic functions, one fixed order.** Geometrically decreasing step sizes do better than every fixed power of T = nK: for every m ≥ 1, K ≥ (m+1)²·ln²T and T ≥ 48(m+1)²·κ·ln²T they give

   F(x) - F* ≤ T^(-2m)·G²/μ + T^(-13(m+1))·μ|x_0 - x*|².

   This needs step sizes that change within an epoch. If they are constant within each epoch, the error can be at least G²/(1200·μK²).

The instances in the proof of Theorem 3.1 of [1] are quadratic. By result 3 quadratic functions with a start error F(x_0) - F* of order G²/(μK) cannot give the extension in result 1 once K and nK/(κ·log K) are large, so a different kind of function is needed.

## Idea

*Result 1.* The function has two variables. The f_i push the second variable to one side in the first half of an epoch and to the other side in the second half. Where the curvature in this direction is about μK, any useful step sizes move it by about G/(μK) for a good part of the time. The two pushes cancel for a quadratic function. Here F has two kinks, placed symmetrically, so that a displacement to either side pushes the first variable, along which F is flat, in the same direction. This effect cannot average out. If the steps are too small to build up the displacement, the start is not forgotten and the error stays as well. The proof makes this precise for every step sequence with a test function that follows the sum of the step sizes.

*Results 2 to 4.* For quadratic functions the error caused by the differences between the f_i is a weighted sum in which only the changes of the weights matter. Step sizes that go to zero smoothly make these changes small. For a fixed order the sums over the epochs are close to integrals that do not depend on i, and the differences cancel almost completely. In dimension one, a monotonicity argument replaces the formula for quadratic functions.

## Related work

- The lower bound for constant step sizes, the question and an upper bound of order G²/(μK) for a constant step size in dimension one, up to logarithms, are from [1]. The upper bound known for smooth strongly convex components is of order L²G²/(μ³K²) [2].
- For orders chosen as well as possible, lower bounds of order L·G²/(μ²n²K²) are proved in [3]. In [4] it is proved for every order, and also for step sizes in [0, 1/L] that vary adaptively, that the error can be at least of order M·L·G²/(μ²T²) with T = nK and M = min(d, n), if T is at least Mκ, κ ≥ 4 and d ≥ 4. For a fixed order, K ≤ κ/2 and T in this range, result 1 is larger by a factor of at least order n.
- That step sizes which change during the run can avoid an error that every constant step size leaves is also shown in [4], for an example with two functions in a fixed order; there, smaller steps in the second half of the run are enough. Step sizes that decay from epoch to epoch give upper bounds in [4] for well chosen or random orders and K at least of order κ.
- For the incremental gradient method with step sizes decreasing like a power of the epoch number, rates for a large number of epochs are given in [5].

## Scope

- The step sizes are at most 1/L. For K ≤ κ/2, result 1 also holds for step sizes up to 1/(2μK), which is at least 1/L, with c = 10^(-9), and with c = 5·10^(-7) if K ≥ 16. Longer steps are not covered; Theorem 3.1 of [1] covers all constant step sizes.
- Result 1 is for one fixed block order. It is not a statement about random reshuffling or the best order. The constants are small.
- The function in result 1 has a Lipschitz continuous gradient, but its Hessian jumps. There is a version with infinitely many derivatives and the constant c/2. Functions with a prescribed Lipschitz constant of the Hessian are not covered in dimension d ≥ 2, and neither is K > κ - 1. For κ/2 < K ≤ κ - 1 result 1 holds with c = 10^(-9).
- An upper bound of order G²/(μK) for all functions of the class in d ≥ 2 is not shown here.
- In result 4 the constants are loose. The bound is below that of constant steps only for large n, for example n = 14400, K = 64, κ = 128. In the numerical checks the gain appears for much smaller n.
- The scripts test the inequalities of the proofs on finite families of functions and step sequences. Nothing on this page is formalized in Lean.

To our knowledge results 1 to 4 are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check_general.py](sim/check_general.py): checks for results 1 and 2
- [sim/check_quadratic.py](sim/check_quadratic.py): checks for results 3 and 4

## References

1. Y. Kim, J. Cha, C. Yun. Incremental Gradient Descent with Small Epoch Counts is Surprisingly Slow on Ill-Conditioned Problems. ICML 2025. arXiv:2506.04126
2. K. Mishchenko, A. Khaled, P. Richtárik. Random Reshuffling: Simple Analysis with Vast Improvements. NeurIPS 2020. arXiv:2006.05988
3. J. Cha, J. Lee, C. Yun. Tighter Lower Bounds for Shuffling SGD: Random Permutations and Beyond. ICML 2023. arXiv:2303.07160
4. Z. Zou, K. Guo. The Dimension Cost of Ordering Stochastic Gradients. Zenodo, 2026. doi:10.5281/zenodo.25629923
5. M. Gürbüzbalaban, A. Ozdaglar, P. A. Parrilo. Convergence Rate of Incremental Gradient and Incremental Newton Methods. SIAM Journal on Optimization 29, 2019. arXiv:1510.08562
