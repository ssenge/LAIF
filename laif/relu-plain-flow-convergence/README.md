# Plain gradient flow from a random start learns orthonormal teacher neurons exactly

Written 23 Dec 2026.

A two-layer student is trained on a teacher with k orthonormal neurons in R^d, with Gaussian inputs and the population squared loss. For a student with absolute-value units and random Gaussian initial rows, unmodified gradient flow converges to an exact fit with high probability once the width is at least d^(O(1)) · exp(k^(O(1))). For every fixed k, and more generally for k up to a small power of log d, this width is polynomial in d. In the limit of infinite width the flow converges for all k ≤ d. The same holds for ReLU students with a learned linear term that starts at the best linear fit of the teacher.

For growing k, a width polynomial in d is enough whenever k log(2k) ≤ (log d)³, with probability 1 − o(1) as d grows. This is proved for absolute-value students, and for ReLU students whose initial rows come in opposite pairs. For ReLU students with independent initial rows it is proved for k ≤ (log d)².

All results are for the population loss. Training on finitely many samples is not covered.

| Convergence to zero loss, k orthonormal teacher neurons, square loss | Start | Training | Width | Range of k |
|---|---|---|---|---|
| Previous best bound, k = 1 [5] | random | gradient descent, population loss, ReLU | every m ≥ 2 | k = 1 |
| Previous best bound, constant k [4] | small Gaussian, assuming that every student neuron already has a constant correlation with exactly one teacher neuron | gradient descent, population loss, ReLU | constant | constant k |
| Previous best bound, growing k [1] | random | gradient flow with weight decay and a modified step size in one short stage, polynomially many samples | polynomial in d | log² d < k / log² k and k log² k < log³ d |
| Here | random | unmodified gradient flow, population loss, absolute value or ReLU with a learned linear term | d^(O(1)) · exp(k^(O(1))) | every 1 ≤ k ≤ d |
| Here | random | unmodified gradient flow, population loss, absolute value or ReLU with opposite initial pairs | polynomial in d | k log(2k) ≤ (log d)³ |
| Here | random | unmodified gradient flow, population loss, ReLU with independent initial rows and a learned linear term | polynomial in d | k ≤ (log d)² |

## Setting

The student is f(x) = Σ_{i≤m} ‖z_i‖ |z_i·x|, the teacher is Σ_{a≤k} |e_a·x| with orthonormal e_a in R^d, x is standard Gaussian and the loss is L = ½ E (f − f*)². This is the parametrization of [1, 2, 3], up to the normalization by the width in [1]. The rows start independent, either Gaussian with covariance S₀ I/(md) or uniform on the sphere of radius (S₀/m)^(1/2), so S₀ is the typical initial value of Σ ‖z_i‖².

In the ReLU model the student is b·x + Σ_i ‖z_i‖ σ(z_i·x), the teacher is b*·x + Σ_a σ(e_a·x), and b is trained together with the rows from b(0) = b* + ½ Σ_a e_a, the coefficient of the best linear fit of the teacher.

## Results

- **Theorem I (infinite width).** From a uniform start with any S₀ > 0 the loss tends to zero, for all k ≤ d. If d^(−B) ≤ S₀ ≤ B d, the loss is below ε after time at most C_B log(2d) + C_B (k/ε)^(C_B).
- **Theorem II (finite width).** Let d^(−B) ≤ S₀ ≤ B d. If m ≥ ξ⁻¹ (2d)^(C_B) exp(C_B k^(C_B)), the parameters converge to an exact fit with probability at least 1 − ξ.
- **Theorem III (polynomial width).** For every B there are P and C such that the following holds for centred Gaussian initial rows with d^(−B) ≤ S₀ ≤ B d. If k log(2k) ≤ (log d)³ and m ≥ d^P, then with probability 1 − o(1) as d → ∞ the loss falls below ε₀ by time d^C and the parameters converge to an exact fit. The same holds for ReLU students with b(0) as above whose rows start in opposite pairs z, −z.
- **Theorem IV (independent ReLU rows).** Let the ReLU student start from independent centred Gaussian rows with d^(−B) ≤ S₀ ≤ B d and b(0) as above. There is a P depending only on B such that for k ≤ (log d)² and width d^P the conclusions of Theorem III hold. More generally, for k log(2k) ≤ (log d)³ it is enough that m ≥ d^P and log m ≥ (3(π − 3)k)^(1/2) + A k^(1/4) (log(2k))^(1/2), with A depending only on B.
- **Rate.** Once the loss is below ε₀ = 2⁻⁵⁸⁴ k⁻¹¹⁰, it decays at least as fast as 1/t², as in [relu-local-rate](../relu-local-rate/).

The proofs of Theorems I and II are in [PROOF.md](PROOF.md), the proof of Theorem III is in [PROOF_POLY.md](PROOF_POLY.md) and the proof of Theorem IV in [PROOF_RELU.md](PROOF_RELU.md). The central identity compares the total mass S = Σ ‖z_i‖² with the potential h₀ at a teacher direction. For a distribution of rows with the symmetry of the teacher, and with E the normalized loss and S′ the time derivative, −h₀ = 2E/k + S′/(4k). Rows near a teacher direction therefore gain mass at a rate controlled by the loss, and since the total mass is bounded, the loss has to become small.

For Theorem III, the teacher directions acquire their mass at different times. The network is compared with a symmetric distribution of rows that carries one separate mass per teacher direction. During the interval in which these masses arrive, the remaining rows keep a sufficient second moment in many teacher directions, which prevents them from concentrating too early. For Theorem IV, the masses that arrive at the two opposite poles of a teacher direction have to be nearly equal. The width condition ensures that many rows contribute to each pole, and the random signs of these rows then balance.

## Relation to earlier theorems

**Constant k [4, Theorem 2].** Gradient descent on the population loss of a ReLU student without a linear term converges at rate T^(−3) for orthogonal teachers of equal norm. The theorem assumes three conditions at the start: each student neuron has an angle to its closest teacher neuron that is smaller than π/2 by a constant and is nearly orthogonal to all others, every teacher neuron has between m/(3k) and 3m/k students closest to it, and the initial variance is sufficiently small. Independent Gaussian rows in high dimension are nearly orthogonal to all teacher neurons [4, Lemma 2], so the first condition is a separate assumption there. Theorem II starts from independent Gaussian rows and needs none of the three conditions. In return it needs a width that grows with d, and its rate is 1/t² instead of T^(−3).

**One teacher neuron [5].** For k = 1, randomly initialized gradient descent converges at rate T^(−3), with a matching lower bound. The content of Theorem II for fixed k is therefore the case k ≥ 2.

**Growing k [1, Theorem 3.1].** The theorem covers |x| and a class of smooth even activations in the range of k shown in the table, with d³ ≤ m ≤ poly(d) and about d^(3+c) samples. It also describes the order in which the parts of the teacher are learned. The lower limit on k excludes every fixed k. For d large, its range of k lies inside the range k log(2k) ≤ (log d)³ of Theorem III, which has a width polynomial in d and also covers smaller k. It treats finite samples and smooth activations, which Theorem III does not. For ReLU, [1] uses rows in opposite pairs, as Theorem III does.

New here, to our knowledge, are convergence from a random start for every fixed k ≥ 2 at a width polynomial in d, convergence for every k ≤ d at a finite width, and a polynomial width for the unmodified flow whenever k log(2k) ≤ (log d)³.

## Numerical illustration

[`sim/check_global.py`](sim/check_global.py) checks the kernel, the gradient formulas and the central identity numerically. It also follows a ReLU student with k = 2, d = 4 and m = 200 from a Gaussian start by small Euler steps:

| Time | 0 | 10 | 20 | 30 | 40 | 50 |
|---|---|---|---|---|---|---|
| Loss | 0.0585 | 0.0059 | 0.0023 | 0.0012 | 0.0008 | 0.0005 |

[`sim/check_pairs.py`](sim/check_pairs.py) checks numerically that a ReLU student with opposite pairs has the same velocities as the absolute-value student, up to the factor 1/4.

## Scope

- Beyond k log(2k) ≤ (log d)³ the width is exponential in a power of k. A width polynomial in k and d jointly for all k ≤ d is not covered.
- For ReLU students, Theorem III assumes opposite initial pairs. Independent ReLU rows are covered by Theorem IV for k ≤ (log d)² at polynomial width, and by Theorem II for all k.
- Theorems III and IV are asymptotic in d, and their constants are not explicit.
- The training is continuous-time gradient flow on the population loss. The result in [1] covers finite samples.
- The teacher rows are orthonormal with equal weights. For positive combinations of arbitrary ReLU units there is a different learning algorithm, not gradient training of a network, with polynomially many samples and polynomial time [6].
- For ReLU students the linear term has to start at the best linear fit. Other starting values are not covered.
- For k = d, truncated gradient descent reaches a small loss at polynomial width [2], which is smaller than the width here.
- The proofs are written out in full and are not formalized in Lean.

## References

1. M. Zhou, W. Xu, S. S. Du, M. Fazel. Learning Orthogonal Multi-Index Models Beyond Small Initialization: Incremental Learning, Competitive Dynamics and Symmetry. arXiv:2609.10879, 2026.
2. Y. Li, T. Ma, H. R. Zhang. Learning Over-Parametrized Two-Layer Neural Networks beyond NTK. COLT 2020, PMLR 125, 2613-2682.
3. M. Zhou, R. Ge, C. Jin. A Local Convergence Theory for Mildly Over-Parameterized Two-Layer Neural Network. COLT 2021, PMLR 134. arXiv:2102.02410.
4. Z. Zhu, F. Liu, V. Cevher. How Gradient Descent Balances Features: A Dynamical Analysis For Two-Layer Neural Networks. ICLR 2025.
5. W. Xu, S. S. Du. Over-Parameterization Exponentially Slows Down Gradient Descent for Learning a Single Neuron. COLT 2023. arXiv:2302.10034.
6. I. Diakonikolas, J. Diakonikolas, P. Wang, N. Zarifis. Learning Positive Linear Combinations of ReLUs in Fully Polynomial Time. arXiv:2610.32940, 2026.
