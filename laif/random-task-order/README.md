# Repeating tasks in one random order: the worst-case rate of forgetting does not improve

29 December 2026. Status: written proofs, with a numerical check.

## Question

A linear model learns T regression tasks one after the other, each until it fits exactly, and repeats the whole cycle m times. All tasks have a common solution of norm at most 1. The forgetting F is the average squared error over the T tasks after the m cycles. In geometric terms each task is an orthogonal projection P_j, a cycle is the product M of the T projections, and

F = (1/T) Σ_j |(I - P_j) M^m w_0|²,  |w_0| = 1.

Here w_0 is the initial error, that is, the start minus the common solution.

For every order of the tasks F ≤ O(T²/m) [1]. Section 5 of [1] asks: "if one visits the T tasks cyclically, but in a random order is it possible to beat the O(T²/m) bound, perhaps with some weak dependence on the ambient dimension?"

## Result

**In general it is not possible.** For every T ≥ 40 and every m ≥ 1000·T⁹ there are T tasks in dimension at most T³/8 and a start w_0, chosen before the order, such that F is exactly the same number for all T! orders of the tasks, and

3·10⁻¹² · T²/m ≤ F ≤ T²/m.

So for these m and T the worst case over tasks has order T²/m for the expected forgetting under a random order, for every quantile, and even for the best order. The upper bound is that of [1] with an explicit constant.

For the same T and m, and 5T² ≤ d ≤ T³/8, the construction gives F ≥ c·d/(T·m) with an absolute constant c > 0, again for every order.

## Idea

The state of the model is, up to small corrections, a T × T table with entries in an auxiliary space, and task j reads row j and column j. Exchanging the names of the tasks exchanges rows and columns, so all orders are equivalent, and the start, which is constant on the diagonal, does not prefer any of them.

The table still notices the order while the cycles run. The learning steps turn the start into a wave that depends on the difference of the positions of two tasks in the order, whatever this order is. This wave changes slowly from one task to the next, so a cycle loses little energy, although the errors on tasks far from the last one in the order are large. The auxiliary space stores the wave in many modes with slightly different frequencies, which come into phase again after m cycles. With about 2N modes, the energy is lost at this moment at a rate of order N times the average. N is proportional to T, which raises T/m to T²/m.

## Related work

For a fixed order, the worst case over tasks is known up to constant factors: it is min(1, T·min(T, q)/m), where q is the smallest dimension of a solution space [3]; see also [4]. If a fresh random order is drawn in every cycle, a rate of order 1/k after k = mT steps is stated in [4]. Upper bounds for tasks drawn independently and uniformly at each step are in [2], tasks drawn independently from a distribution are studied in [9], and for a single pass through a random order (m = 1) in [5]. The result here is for the case in between, one random order that is used again in all cycles. For block methods that minimize a quadratic function over a bounded domain, rates with a single reused random order are given in [6]; there the start of the lower bound may depend on the order, and the function value is measured. For tasks with one data point each, an example that is equally slow in every order is known from cyclic coordinate descent [7]: all pairs of data points have the same inner product. It gives a forgetting of order T/m for every order and large m, if the start may depend on the order (implied by [7]). The result here has order T²/m with a start that is chosen before the order, for tasks that have many data points. For stochastic gradient descent with noisy component functions, single shuffling, which also reuses one random order, is studied in [8]. To our knowledge the order T²/m for a reused random order is new.

## Scope

- The lower bound is proved for T ≥ 40 and m ≥ 1000·T⁹, with a very small constant. Neither is optimized, and smaller m and T are not covered.
- The dimension of the example is of order T³. For smaller dimension the question of [1] about a weak dependence on the dimension remains open.
- The tasks have many data points each. Tasks with a single data point (the cyclic Kaczmarz method) are not covered.
- Related work on iterated orthogonal projections is in the thesis [10]. A comparison with it is not included here.
- The tasks depend on m, as in the known lower bounds for a fixed order. For fixed tasks the forgetting decays exponentially.
- The script builds the projections for T = 4 and T = 8 and compares four random orders. It solves the reduced equation with the constants of the proof for T = 40, 80 and 120, and with larger constants up to T = 160. Nothing on this page is formalized in Lean.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks

## References

1. W. Swartworth, D. Needell, R. Ward, M. Kong, H. Jeong. Nearly Optimal Bounds for Cyclic Forgetting. NeurIPS 2023.
2. I. Evron, E. Moroshko, R. Ward, N. Srebro, D. Soudry. How catastrophic can catastrophic forgetting be in linear regression? COLT 2022. arXiv:2205.09588
3. J. Zhu. Sharp Cyclic Forgetting in Linear Regression. Research Square, 2026. doi:10.21203/rs.3.rs-11817786/v1
4. P. Wu, Q. Peng. Sharp Last-Iterate Forgetting Laws and Bit-Time Streaming Lower Bounds in Linear Regression. Zenodo, 2026. doi:10.5281/zenodo.25423204
5. I. Evron et al. From Continual Learning to SGD and Back: Better Rates for Continual Linear Models. 2025. arXiv:2504.04579
6. Y. Fujita. Random triangular truncation with sharp leading constant and convergence rates for a single reused block order. 2026. doi:10.83249/gzgr-my34
7. R. Sun, Y. Ye. Worst-case complexity of cyclic coordinate descent: O(n^2) gap with randomized version. Mathematical Programming 185, 2021. arXiv:1604.07130
8. I. Safran, O. Shamir. Random Shuffling Beats SGD Only After Many Epochs on Ill-Conditioned Problems. NeurIPS 2021. arXiv:2106.06880
9. Z. Xu, X. Ma. From Order to Distribution: An Exact Operator Framework for Forgetting in Continual Learning. 2026. arXiv:2604.13460
10. M. H.-Y. Kong. Trajectories of Iterates of Orthogonal Projections. PhD thesis, University of California, Los Angeles, 2026.
