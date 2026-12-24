# Gradient training near an exact fit has loss of order 1/t², and no faster guarantee is possible with an extra neuron

Written 23 Dec 2026.

A two-layer student with absolute-value units is trained on a teacher with k units of the same kind, with Gaussian inputs and the population squared loss. Once the loss is below a threshold, the gradient is at least c · loss^(3/4) and training brings the loss to zero at rate 1/t², for every student width and input dimension. Both the exponent 3/4 and the rate 1/t² are optimal as guarantees over all starts near a fit as soon as the student has one additional neuron and d ≥ 2. The same holds for ReLU networks with a learned linear term b·x.

For k orthonormal teacher units, the loss threshold can be chosen as one absolute constant. It does not depend on the number k of teacher units, on the input dimension or on the student width. The constant in the rate 1/t² grows with k, at most like k for absolute values and like k³ for ReLU. For unequal weights between 1/κ and κ the same holds with a constant that depends only on κ.

| Near an exact fit | Previous best bound [1] | Here |
|---|---|---|
| Gradient norm is at least | κ · loss | c · loss^(3/4) |
| Gradient descent steps to loss ε, fixed step size | O(1/ε) | O(1/√ε) |
| Optimal? | | yes, for every width m ≥ k + 1 and d ≥ 2 |
| Loss threshold | polynomial in the teacher data | polynomial in the teacher data, with explicit constants |
| Loss threshold for k orthonormal teacher units | polynomial in 1/k | an absolute constant, for every k, d and m; with weights in [1/κ, κ], a constant depending only on κ |

## Setting

The student is f(x) = Σ_{i≤m} ‖z_i‖ |z_i·x| and the teacher is Σ_{a≤k} |v_a·x|, with m ≥ k, nonzero v_a on pairwise different lines, x standard Gaussian in R^d and loss L = ½ E (f − f*)². This is the model of [1], in the same trainable variables z_i. The teacher rows may be linearly dependent. All constants depend only on k, on lower and upper bounds for the lengths ‖v_a‖ and on a lower bound for the angles between teacher lines. They do not depend on m or d.

## Results

- **Theorem 1 (gradient).** For L ≤ ε₀ the gradient satisfies ‖∇L‖ ≥ c L^(3/4).
- **Theorem 2 (training).** From every start with L ≤ ε₀, gradient flow and gradient descent with any fixed step η ≤ η₀ satisfy L(t) ≤ (L(0)^(−1/2) + a t)^(−2), where t = nη after n steps. The path has finite length and converges to an exact fit.
- **Explicit constants.** Let 0 < A₋ ≤ ‖v_a‖ ≤ A₊ and let σ be a lower bound for the sine of the angle between two teacher lines (σ = 1 for k = 1). Theorems 1 and 2, and their versions with a learned linear term, hold with ε₀ = 2⁻⁵⁸⁴ min(1, A₋)² (σ/k)¹¹⁰, c = 2⁻¹⁵² (σ/k)²⁸ (1 + kA₊)^(−1/2), η₀ = 2⁻¹⁰ (1 + kA₊)⁻², and a = c²/2 for gradient flow and c²/4 for gradient descent.
- **Theorem 3 (optimality).** Let d ≥ 2 and m ≥ k + 1. For every such teacher no exponent below 3/4 is possible, and for each method there are starts arbitrarily close to an exact fit from which the loss stays between two positive multiples of 1/(1 + t)² for all times. In these starts k student rows fit the teacher exactly and one additional row is small.
- **Theorem 4 (ReLU with a learned linear term).** For the student b·x + Σ_i ‖z_i‖ σ(z_i·x) and the teacher b*·x + Σ_a σ(v_a·x), with σ = ReLU and b trained together with the rows, the conclusions of Theorems 1 to 3 hold for the joint gradient.
- **Theorem 5 (absolute threshold).** Let the teacher rows v_a be orthonormal, 1 ≤ k ≤ d. There are absolute constants c, c′ > 0 such that at every parameter with L ≤ c the gradient satisfies ‖∇L‖ ≥ c′ k^(−1/4) L^(3/4) for absolute values, and ‖∇L‖ ≥ c′ k^(−3/4) L^(3/4) for ReLU students with a learned linear term. From every start with L ≤ c, gradient flow converges to an exact fit, and the loss at time t is at most C k/t² for absolute values and at most C k³/t² for ReLU students, with an absolute constant C. The constants c, c′ and C do not depend on k, d or m, and nothing else is assumed about the start. **Unequal weights:** for the teacher Σ_a ω_a |v_a·x|, or b*·x + Σ_a ω_a σ(v_a·x), with 1/κ ≤ ω_a ≤ κ, the same statements hold with constants c, c′, C that depend only on κ.
- **Theorem 6 (mass near every teacher line).** Take the ReLU model with a learned linear term and orthonormal teacher rows v_a, 1 ≤ k ≤ d. There are absolute constants η, c₁ > 0 such that the following holds for every student width. Suppose that for every a the rows z_i with |cos(z_i, v_a)| ≥ (1 + η²)^(−1/2) have total squared length Σ ‖z_i‖² at least 1 − η, and that ‖∇L‖ ≤ c₁/k. Then L is below the threshold of Theorem 5, and gradient flow converges to an exact fit. In particular, every critical point with this much mass near each teacher line is an exact fit. No upper bound on the mass is assumed, and the mass near a line can be divided between its two directions in any way.
- **Exact width.** For m = k the optimal exponent is 1/2 and the loss decays exponentially. For d ≥ 2 one additional neuron therefore changes the guaranteed local rate from exponential to 1/t².

The proofs of Theorems 1 to 4 are in [PROOF.md](PROOF.md), the proof of Theorem 5 is in [PROOF_THRESHOLD.md](PROOF_THRESHOLD.md), for unequal weights in [PROOF_THRESHOLD_WEIGHTS.md](PROOF_THRESHOLD_WEIGHTS.md), and the proof of Theorem 6 is in [PROOF_MASS.md](PROOF_MASS.md).

**The linear term matters for Theorem 5.** For ReLU students and teachers without a linear term, with orthonormal teacher units and k = m = d, there are local minima whose loss is (1/2 − 2/π²)/k + O(k^(−3/2)) [3]. In that model no absolute threshold is possible. In these minima one student row points to the opposite side of its teacher unit. Absolute values do not distinguish the two sides, and in the ReLU model of Theorem 4 the linear term absorbs the difference.

## Numerical illustration

[`sim/check_rate.py`](sim/check_rate.py) follows gradient flow from one start with a small additional row, of squared length r. The product L(t)(1/r + t)² settles near a positive constant:

| t | 0 | 10 | 100 | 500 | 2000 | 10000 |
|---|---|---|---|---|---|---|
| L(t)(1/r + t)² | 0.500 | 0.195 | 0.081 | 0.059 | 0.054 | 0.053 |

[`sim/check_constants.py`](sim/check_constants.py) checks the chain of scalar constants in exact arithmetic over a range of k, σ, A₋ and A₊, and the interpolating polynomial of the proof for nearly parallel teachers. The first script also compares the gradient formulas with finite differences and prints ‖∇L‖/L^(3/4) for several families of perturbed fits.

[`sim/check_threshold.cpp`](sim/check_threshold.cpp) minimizes k^(1/4) ‖∇L‖ / L^(3/4) over structured families of absolute-value students, with the exact kernel formulas and k = d. The smallest values found for losses between 10⁻⁶ and 10⁻⁴ do not fall towards zero as k grows:

| k | 1 | 2 | 4 | 8 | 16 |
|---|---|---|---|---|---|
| Smallest ratio found | 28.0 | 4.0 | 3.7 | 4.0 | 4.2 |

## Scope

- The results are local. They say nothing about reaching the small-loss region. The explicit constants are far from optimal, and the constants of Theorem 3 and of the case m = k are not made explicit. The thresholds of Theorem 1 and of [1] are polynomial in the teacher data. No claim is made about which of the two is larger.
- Theorems 5 and 6 are for orthonormal teacher directions and for gradient flow, and Theorem 6 is for equal weights. Their constants are not explicit. Theorem 6 does not say when training reaches such a state.
- The slow starts of Theorem 3 are shown to exist. Their share among all starts near a fit is not determined.
- For a single ReLU neuron without a linear term, with the rows themselves as trainable variables, randomly initialized training has rate t^(−3) [2]. The parametrization there differs from the one used here and in [1].
- Inputs are Gaussian, the gradient is the population gradient, and output weights are positive.
- The proofs are written out in full and are not formalized in Lean.

## References

1. M. Zhou, R. Ge, C. Jin. A Local Convergence Theory for Mildly Over-Parameterized Two-Layer Neural Network. COLT 2021, PMLR 134. arXiv:2102.02410.
2. W. Xu, S. S. Du. Over-Parameterization Exponentially Slows Down Gradient Descent for Learning a Single Neuron. COLT 2023. arXiv:2302.10034.
3. Y. Arjevani, M. Field. Symmetry & Critical Points for a Model Shallow Neural Network. Physica D 427, 2021. arXiv:2003.10576.
