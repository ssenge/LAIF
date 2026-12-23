# Plain gradient flow from a random start learns orthonormal teacher neurons exactly

Written 23 Dec 2026.

A two-layer student is trained on a teacher with k orthonormal neurons in R^d, with Gaussian inputs and the population squared loss. For a student with absolute-value units and random Gaussian initial rows, unmodified gradient flow converges to an exact fit with high probability once the width is at least d^(O(1)) · exp(k^(O(1))). For every fixed k, and more generally for k up to a small power of log d, this width is polynomial in d. In the limit of infinite width the flow converges for all k ≤ d. The same holds for ReLU students with a learned linear term that starts at the best linear fit of the teacher.

| Global convergence from random initialization, square loss | Training | Width | Range of k |
|---|---|---|---|
| Previous best bound [1] | gradient flow with weight decay and a modified step size in one short stage, polynomially many samples | polynomial in d | log² d < k / log² k and k log² k < log³ d |
| Here | unmodified gradient flow, population loss | d^(O(1)) · exp(k^(O(1))) | every 1 ≤ k ≤ d |

## Setting

The student is f(x) = Σ_{i≤m} ‖z_i‖ |z_i·x|, the teacher is Σ_{a≤k} |e_a·x| with orthonormal e_a in R^d, x is standard Gaussian and the loss is L = ½ E (f − f*)². This is the parametrization of [1, 2, 3], up to the normalization by the width in [1]. The rows start independent, either Gaussian with covariance S₀ I/(md) or uniform on the sphere of radius (S₀/m)^(1/2), so S₀ is the typical initial value of Σ ‖z_i‖².

In the ReLU model the student is b·x + Σ_i ‖z_i‖ σ(z_i·x), the teacher is b*·x + Σ_a σ(e_a·x), and b is trained together with the rows from b(0) = b* + ½ Σ_a e_a, the coefficient of the best linear fit of the teacher.

## Results

- **Theorem I (infinite width).** From a uniform start with any S₀ > 0 the loss tends to zero, for all k ≤ d. If d^(−B) ≤ S₀ ≤ B d, the loss is below ε after time at most C_B log(2d) + C_B (k/ε)^(C_B).
- **Theorem II (finite width).** Let d^(−B) ≤ S₀ ≤ B d. If m ≥ ξ⁻¹ (2d)^(C_B) exp(C_B k^(C_B)), the parameters converge to an exact fit with probability at least 1 − ξ.
- **Rate.** Once the loss is below ε₀ = 2⁻⁵⁸⁴ k⁻¹¹⁰, it decays at least as fast as 1/t², as in [relu-local-rate](../relu-local-rate/).

The proofs are in [PROOF.md](PROOF.md). The central identity compares the total mass S = Σ ‖z_i‖² with the potential h₀ at a teacher direction. For a distribution of rows with the symmetry of the teacher, and with E the normalized loss and S′ the time derivative, −h₀ = 2E/k + S′/(4k). Rows near a teacher direction therefore gain mass at a rate controlled by the loss, and since the total mass is bounded, the loss has to become small.

## Numerical illustration

[`sim/check_global.py`](sim/check_global.py) checks the kernel, the gradient formulas and the central identity numerically. It also follows a ReLU student with k = 2, d = 4 and m = 200 from a Gaussian start by small Euler steps:

| Time | 0 | 10 | 20 | 30 | 40 | 50 |
|---|---|---|---|---|---|---|
| Loss | 0.0585 | 0.0059 | 0.0023 | 0.0012 | 0.0008 | 0.0005 |

## Scope

- For general k the width is exponential in a power of k. A width polynomial in k and d jointly is not covered.
- The training is continuous-time gradient flow on the population loss. The result in [1] covers finite samples.
- The teacher rows are orthonormal with equal weights.
- For ReLU students the linear term has to start at the best linear fit. Other starting values are not covered.
- For a constant number of teacher and student ReLU neurons, gradient descent from a suitable small initialization after weak recovery converges at rate t^(−3) [4]. For k = d, truncated gradient descent reaches a small loss at polynomial width [2].
- The proofs are written out in full and are not formalized in Lean.

## References

1. M. Zhou, W. Xu, S. S. Du, M. Fazel. Learning Orthogonal Multi-Index Models Beyond Small Initialization: Incremental Learning, Competitive Dynamics and Symmetry. arXiv:2609.10879, 2026.
2. Y. Li, T. Ma, H. R. Zhang. Learning Over-Parametrized Two-Layer Neural Networks beyond NTK. COLT 2020, PMLR 125, 2613-2682.
3. M. Zhou, R. Ge, C. Jin. A Local Convergence Theory for Mildly Over-Parameterized Two-Layer Neural Network. COLT 2021, PMLR 134. arXiv:2102.02410.
4. Z. Zhu, F. Liu, V. Cevher. How Gradient Descent Balances Features: A Dynamical Analysis For Two-Layer Neural Networks. ICLR 2025.
