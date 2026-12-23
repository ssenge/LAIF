# Gradient training near an exact fit has loss of order 1/t², and no faster guarantee is possible with an extra neuron

Written 23 Dec 2026.

A two-layer student with absolute-value units is trained on a teacher with k units of the same kind, with Gaussian inputs and the population squared loss. Once the loss is below a threshold, the gradient is at least c · loss^(3/4) and training brings the loss to zero at rate 1/t², for every student width and input dimension. Both the exponent 3/4 and the rate 1/t² are optimal as guarantees over all starts near a fit as soon as the student has one additional neuron and d ≥ 2. The same holds for ReLU networks with a learned linear term b·x.

| Near an exact fit | Previous best bound [1] | Here |
|---|---|---|
| Gradient norm is at least | κ · loss | c · loss^(3/4) |
| Gradient descent steps to loss ε, fixed step size | O(1/ε) | O(1/√ε) |
| Optimal? | | yes, for every width m ≥ k + 1 and d ≥ 2 |
| Loss threshold | polynomial in the teacher data | polynomial in the teacher data, with explicit constants |

## Setting

The student is f(x) = Σ_{i≤m} ‖z_i‖ |z_i·x| and the teacher is Σ_{a≤k} |v_a·x|, with m ≥ k, nonzero v_a on pairwise different lines, x standard Gaussian in R^d and loss L = ½ E (f − f*)². This is the model of [1], in the same trainable variables z_i. The teacher rows may be linearly dependent. All constants depend only on k, on lower and upper bounds for the lengths ‖v_a‖ and on a lower bound for the angles between teacher lines. They do not depend on m or d.

## Results

- **Theorem 1 (gradient).** For L ≤ ε₀ the gradient satisfies ‖∇L‖ ≥ c L^(3/4).
- **Theorem 2 (training).** From every start with L ≤ ε₀, gradient flow and gradient descent with any fixed step η ≤ η₀ satisfy L(t) ≤ (L(0)^(−1/2) + a t)^(−2), where t = nη after n steps. The path has finite length and converges to an exact fit.
- **Explicit constants.** Let 0 < A₋ ≤ ‖v_a‖ ≤ A₊ and let σ be a lower bound for the sine of the angle between two teacher lines (σ = 1 for k = 1). Theorems 1 and 2, and their versions with a learned linear term, hold with ε₀ = 2⁻⁵⁸⁴ min(1, A₋)² (σ/k)¹¹⁰, c = 2⁻¹⁵² (σ/k)²⁸ (1 + kA₊)^(−1/2), η₀ = 2⁻¹⁰ (1 + kA₊)⁻², and a = c²/2 for gradient flow and c²/4 for gradient descent.
- **Theorem 3 (optimality).** Let d ≥ 2 and m ≥ k + 1. For every such teacher no exponent below 3/4 is possible, and for each method there are starts arbitrarily close to an exact fit from which the loss stays between two positive multiples of 1/(1 + t)² for all times. In these starts k student rows fit the teacher exactly and one additional row is small.
- **Theorem 4 (ReLU with a learned linear term).** For the student b·x + Σ_i ‖z_i‖ σ(z_i·x) and the teacher b*·x + Σ_a σ(v_a·x), with σ = ReLU and b trained together with the rows, the conclusions of Theorems 1 to 3 hold for the joint gradient.
- **Exact width.** For m = k the optimal exponent is 1/2 and the loss decays exponentially. For d ≥ 2 one additional neuron therefore changes the guaranteed local rate from exponential to 1/t².

The proofs are in [PROOF.md](PROOF.md).

## Numerical illustration

[`sim/check_rate.py`](sim/check_rate.py) follows gradient flow from one start with a small additional row, of squared length r. The product L(t)(1/r + t)² settles near a positive constant:

| t | 0 | 10 | 100 | 500 | 2000 | 10000 |
|---|---|---|---|---|---|---|
| L(t)(1/r + t)² | 0.500 | 0.195 | 0.081 | 0.059 | 0.054 | 0.053 |

[`sim/check_constants.py`](sim/check_constants.py) checks the chain of scalar constants in exact arithmetic over a range of k, σ, A₋ and A₊, and the interpolating polynomial of the proof for nearly parallel teachers. The first script also compares the gradient formulas with finite differences and prints ‖∇L‖/L^(3/4) for several families of perturbed fits.

## Scope

- The results are local. They say nothing about reaching the small-loss region. The explicit constants are far from optimal, and the constants of Theorem 3 and of the case m = k are not made explicit. Both thresholds, here and in [1], are polynomial in the teacher data. No claim is made about which one is larger.
- The slow starts of Theorem 3 are shown to exist. Their share among all starts near a fit is not determined.
- For a single ReLU neuron without a linear term, with the rows themselves as trainable variables, randomly initialized training has rate t^(−3) [2]. The parametrization there differs from the one used here and in [1].
- Inputs are Gaussian, the gradient is the population gradient, and output weights are positive.
- The proofs are written out in full and are not formalized in Lean.

## References

1. M. Zhou, R. Ge, C. Jin. A Local Convergence Theory for Mildly Over-Parameterized Two-Layer Neural Network. COLT 2021, PMLR 134. arXiv:2102.02410.
2. W. Xu, S. S. Du. Over-Parameterization Exponentially Slows Down Gradient Descent for Learning a Single Neuron. COLT 2023. arXiv:2302.10034.
