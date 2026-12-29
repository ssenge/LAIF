# Oja's rule with a self-adjusting learning rate: it converges, with error of order 1/√n, and averaging restores 1/n

29 December 2026. Status: written proofs, with a numerical check.

## Question

Let x_1, x_2, ... be independent samples of one distribution on R^d, d ≥ 2, and let λ_1 ≥ λ_2 ≥ ... be the eigenvalues of E[x xᵀ] (the covariance, if the data are centred) with eigenvectors v_1, v_2, .... Oja's rule finds the top direction v_1 from this stream. Its accuracy depends on the learning rate, and the best choice needs the gap between the two largest eigenvalues λ_1 > λ_2, which is unknown. The rule AdaOja [2] sets the learning rate from the data. For one component and one sample per step it reads

g_t = x_t ⟨x_t, w_{t-1}⟩,  b_t² = b_{t-1}² + |g_t|²,  w_t = (w_{t-1} + g_t/b_t) / |w_{t-1} + g_t/b_t|.

Section 6 of [1] says about this procedure: "Obtaining theoretical guarantees for this or similar algorithms is an important open problem." A guarantee is also named as future work in [2].

## Results

Let |x| ≤ 1 for every sample x, gap = λ_1 - λ_2, a = ⟨x, v_1⟩, z_i = ⟨x, v_i⟩ for i ≥ 2, s² = E[|x|² a²], and let e_n = 1 - ⟨w_n, v_1⟩² be the error after n samples. Condition (ND): E[a² ⟨x, w⟩²] > 0 for every unit vector w orthogonal to v_1. Every distribution with a density satisfies it.

1. **Convergence from every start, with the exact order.** Under (ND), for every unit w_0 (also orthogonal to v_1) and every b_0 > 0,

   √n · E[e_n] → L = (1/(2s)) Σ_{i≥2} E[a² z_i²]/(λ_1 - λ_i) > 0,

   and for all large n, e_n is at least L/(2√n) with probability bounded away from 0. So the error has order exactly 1/√n, while a learning rate tuned to the gap gives 1/n, in [1] up to a logarithmic factor [1, 3]. In the distance used in [1], which is √e_n, this is n^{-1/4}. There is also an explicit bound for all n above an explicit threshold, with constants that are not sharp.
2. **A bound without (ND), for a good start.** If e_0 ≤ 1/4 and b_0 ≥ (C/gap)·log(C/(gap·λ_1·δ)), with a numerical constant C, then there is an event S, the same for all n, with probability at least 1-δ and E[e_n·1_S] at most

   (1/4)·exp(-2 gap (√(b_0²+n) - b_0)) + 49/(gap·λ_1²·√(b_0²+n)).

3. **Averaging restores 1/n.** Under (ND), let ŵ_n be the normalized sum of the iterates of the second half of the run. Then the expected error of ŵ_n is at most C/n, for every w_0 and b_0 > 0. The algorithm uses no property of the distribution; the constant C depends on it, including the gap and the dimension, and on b_0.
4. **Without noise the rule is fast.** If with probability 1 every sample is parallel or orthogonal to v_1 and ⟨w_0, v_1⟩ ≠ 0, then almost surely limsup log(e_n)/√n ≤ -4 gap/s. In dimension 2, if also e_0 > 0, this is the exact limit.

## Idea

At w = v_1 the change |g_t|² does not go to zero: its mean is s² > 0. So b_n grows like s√n and the learning rate falls only like 1/(s√n). A learning rate η that changes slowly leaves an error proportional to η, which gives 1/√n and the constant L. Averaging cancels most of this error, since the fluctuations around v_1 are nearly independent over long times.

The convergence from every start uses one potential, 1/(K/b_t + ⟨w_t, v_1⟩²) - 1 + K/b_t. Once b_t is large, it decreases on average until it is of order 1/b_t. This also holds near the directions orthogonal to v_1, where the mean change of the rule has no component along v_1 and only the noise moves the weights towards it.

## Related work

For learning rates fixed in advance, the rate 1/n for averaged iterates of streaming PCA without knowledge of the gap is known: [4] shows it asymptotically for iterates that stay near the solution, with learning rates n^{-α}, 1/2 < α < 1, and [5] proves it with explicit sample sizes for Oja's rule with a warm start and such learning rates, also for several components. Result 3 is the counterpart for the learning rate that the rule generates itself.

## Scope

- One component and one sample per step. The rule of [2] is also defined for batches of samples and for several components, and the question of [1] covers both; they are not treated here.
- Results 1 and 3 need (ND), which excludes a covariance without full rank and data with one nonzero coordinate per sample. It cannot simply be dropped: there are distributions without it for which some starts orthogonal to v_1 never move.
- In result 2 the choice of b_0 uses the gap, and the bound is below 1 only if b_0² + n > (49/(gap·λ_1²))².
- The script computes the one-step estimates exactly for one distribution in dimension 3 and simulates the rule up to n = 32000, and up to n = 40000 for one example of result 4 in dimension 2. Nothing on this page is formalized in Lean.

To our knowledge results 1, 2 and 4 are the first guarantees for this rule.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): exact one-step estimates and simulation

## References

1. D. Huang, J. Niles-Weed, R. Ward. Streaming k-PCA: Efficient guarantees for Oja's algorithm, beyond rank-one updates. COLT 2021. arXiv:2102.03646
2. A. Henriksen, R. Ward. AdaOja: Adaptive Learning Rates for Streaming PCA. 2019. arXiv:1905.12115
3. P. Jain, C. Jin, S. M. Kakade, P. Netrapalli, A. Sidford. Streaming PCA: Matching Matrix Bernstein and Near-Optimal Finite Sample Guarantees for Oja's Algorithm. COLT 2016. arXiv:1602.06929
4. N. Tripuraneni, N. Flammarion, F. Bach, M. I. Jordan. Averaging Stochastic Gradient Descent on Riemannian Manifolds. COLT 2018.
5. T. Pham, A. Rinaldo, P. Sarkar. Streaming PCA: averaging from a geometric perspective. 2026. arXiv:2609.23332
