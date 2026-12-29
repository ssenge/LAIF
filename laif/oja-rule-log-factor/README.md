# The biological Oja rule: a fixed learning rate costs a factor log(1/ε), a decreasing one does not

29 December 2026. Status: written proofs, with a numerical check.

## Question

A neuron with weights w receives samples x_t of length 1 with covariance A, answers y_t = ⟨x_t, w_{t-1}⟩ and changes its weights by the biological Oja rule

w_t = w_{t-1} + η_t y_t (x_t - y_t w_{t-1}).

The weights then turn towards the top eigenvector v_1 of A. Let λ_1 > λ_2 be the two largest eigenvalues, gap = λ_1 - λ_2, and let the error be 1 - ⟨w, v_1⟩²/|w|². In [1] error ε is reached with a constant learning rate after about λ_1/(ε gap²) samples, times logarithms that contain a factor log(1/ε). Section 8.2 of [1] says: "we suspect the log(1/ε) term in the convergence rate of biological Oja's rule might be necessary. Thus, showing a lower bound with log(1/ε) would be of great interest."

## Results

All statements are for the full rule and for a start at constant distance, the local setting of [1].

1. **Constant learning rate: the factor is necessary.** For all 0 < λ_2 < λ_1 ≤ 1/2 there is an explicit distribution on the unit sphere and a start with ⟨w_0, v_1⟩² = 3/4 such that for every ε ≤ 10^{-12}, every constant learning rate η ≤ 2/5 and every

   T ≤ λ_1 ln(1/ε) / (512 ε gap²),

   the error after T samples is larger than ε with probability at least 1/8. If η > 128 ε gap/λ_1, this holds for every T.
2. **Constant learning rate: a matching upper bound.** For every distribution on the unit sphere, ⟨w_0, v_1⟩² ≥ 1/2, ε < 1/16 and δ ≤ 1/2, a suitable constant learning rate reaches error ε with probability at least 1-δ after O(λ_1 log(1/ε) log(1/δ)/(ε gap²)) samples. This is the bound of [1] for a fixed time, without its iterated logarithm.
3. **Decreasing learning rate: the factor disappears.** In the setting of result 2, a learning rate that decreases in epochs fixed in advance reaches error ε with probability at least 1-δ after at most

   2300 λ_1 (ln(1/δ) + 2) / (ε gap²)

   samples. Up to a constant this is the lower bound for all algorithms quoted in [1].

With a random start, the first phase of [1] can be run to a constant error and result 3 used from there. The factor 1/ε is then multiplied only by log(1/δ).

## Idea

*Lower bound.* Near v_1 the squared error behaves like a sum of two parts. The initial error shrinks by the factor 1 - 2η gap per step, and each step adds noise of order η² λ_1. For error ε the noise has to be small, so η is at most of order ε gap/λ_1. With such a small η the initial error needs about log(1/ε)/(η gap) steps to fall below ε. In the proof, the part of w orthogonal to v_1, divided by known factors, is an exact martingale for the chosen distribution, so no linearization is needed for this step.

*Upper bound.* With a large learning rate the error falls fast to a constant. In each later epoch the target is halved and the learning rate reduced by a similar factor, so an epoch only has to halve the error, and the last and longest epoch has no factor log(1/ε). The lengths of the epochs grow geometrically, so their sum is at most a constant times the last one.

## Related work

For the normalized rule, in which w is rescaled to length 1 after each step or at the end, rates of order 1/T without a further factor log T are known for learning rates that decrease like 1/t, in [3] after a constant first phase: with constant success probability in [2, Theorem 1.3], in expectation on an event of high probability and for subspaces in [3], and uniformly in time with a term log log t in [4]. Result 3 gives a bound of this kind for the biological rule. A related rule without rescaling, whose correction term is divided by |w|², is also covered in [4]. Result 1 concerns the constant learning rate of [1].

## Scope

- Result 1 is proved for λ_1 ≤ 1/2, η ≤ 2/5 and ε ≤ 10^{-12}; the constants are not optimized. The dimension of the example depends on λ_1 and λ_2.
- Result 1 is for a start at constant distance. For a random start the lower bound is open.
- Results 2 and 3 are for a fixed time, while the theorem of [1] also covers a time interval. The epochs of result 3 depend on ε and δ.
- That a constant step costs a logarithm and decreasing steps do not is a known effect in stochastic approximation. The results here prove it for the biological rule, with the dependence on λ_1 and gap, and on δ in results 2 and 3.
- The script simulates the full rule at ε between 5·10^{-2} and 10^{-3} and evaluates the constants of the proof. Nothing on this page is formalized in Lean.

To our knowledge results 1 and 3 are new for this rule.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): simulation and constants

## References

1. C.-N. Chou, M. B. Wang. ODE-Inspired Analysis for the Biological Version of Oja's Rule in Solving Streaming PCA. COLT 2020. arXiv:1911.02363
2. P. Jain, C. Jin, S. M. Kakade, P. Netrapalli, A. Sidford. Streaming PCA: Matching Matrix Bernstein and Near-Optimal Finite Sample Guarantees for Oja's Algorithm. COLT 2016. arXiv:1602.06929
3. X. Liang. On the Optimality of the Oja's Algorithm for Online PCA. 2021. arXiv:2104.00512
4. T. Pham, A. Rinaldo, P. Sarkar. Time-uniform concentration bounds for iterative algorithms. 2025. arXiv:2511.18273
