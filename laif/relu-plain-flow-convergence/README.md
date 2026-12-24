# Plain gradient flow from a random start learns orthonormal teacher neurons exactly

Written 23 Dec 2026.

**Paper:** [`paper/main.pdf`](paper/main.pdf), with its source in [`paper/`](paper/).

A two-layer student is trained on a teacher with k orthonormal neurons in R^d, with Gaussian inputs and the population squared loss. From independent Gaussian initial rows, unmodified gradient flow converges to an exact fit at a width polynomial in d, for every number 1 ≤ k ≤ d of teacher neurons, with probability 1 − o(1) as d grows. The degree of the polynomial does not depend on k. This is proved for students with absolute-value units, and for ReLU students with a learned linear term whose initial rows come in opposite pairs. The linear term starts at the best linear fit of the teacher.

For ReLU students with independent initial rows, a width polynomial in d is enough for k ≤ (log d)², and the width d^(O(1)) · exp(k^(O(1))) is enough for every k ≤ d. In ranges of k somewhat above (log d)², stated in Theorems VI and VII, a polynomial width still suffices to learn all or almost all teacher neurons at the same time, up to a loss that is small compared with k. In the limit of infinite width the flow converges for all k ≤ d.

For absolute-value units and for ReLU units in opposite pairs, the same holds for training on data, for every 1 ≤ k ≤ d: with a number of samples polynomial in d and noiseless labels, gradient descent with a constant step size on the empirical loss reaches population loss d^(−A) in polynomially many steps, for every fixed A (Theorem VIII). The statements on exact fits, and all statements for independent ReLU rows, are for the population loss.

| Convergence to zero loss (or to the loss stated in the row), k orthonormal teacher neurons | Start | Training | Width | Range of k |
|---|---|---|---|---|
| Previous best bound, k = 1 [5] | random | gradient descent, population loss, ReLU | every m ≥ 2 | k = 1 |
| Previous best bound, k = 2 [7] | almost every start | unmodified gradient flow, population loss, ReLU, teacher angle at most π/2 | m = 2 | k = 2 |
| Previous best bound, bounded teacher complexity, loss at most any ε > 0 [8] | random | one gradient step, a convex fit of the norms, then gradient descent with decreasing weight decay; ReLU with a linear term, unit teacher directions separated by an angle | independent of d and ε | bounded k |
| Previous best bound, constant k [4] | small Gaussian, assuming that every student neuron already has a constant correlation with exactly one teacher neuron | gradient descent, population loss, ReLU | constant | constant k |
| Previous best bound, growing k [1] | random | gradient flow with weight decay and a modified step size in one short stage, polynomially many samples | polynomial in d | log² d < k / log² k and k log² k < log³ d |
| Previous best bound, k = d, loss O(1/d^(1+Q)) with a small constant Q > 0, teacher weights of order 1/d [2] | random | truncated gradient descent in two stages, polynomially many samples, absolute-value teacher | polynomial in d | k = d |
| Previous best bound, large k, loss at most any ε > 0 [9] | random | spherical gradient steps on the correlation loss with fixed output weights, then ridge regression, about d k^(L−1) samples; link functions with positive Hermite coefficients of degrees 2 and L ≥ 3 and none in between | k up to logarithmic factors | (log d)^C ≤ k ≤ d |
| Here | random | unmodified gradient flow, population loss, absolute value or ReLU with opposite initial pairs | polynomial in d | every 1 ≤ k ≤ d |
| Here, loss at most d^(−A) for any fixed A | random | gradient descent with a constant step size d^(−C), polynomially many samples, absolute value or ReLU with opposite initial pairs | polynomial in d, the same for every A | every 1 ≤ k ≤ d |
| Here | random | unmodified gradient flow, population loss, ReLU with independent initial rows and a learned linear term | polynomial in d | k ≤ (log d)² |
| Here | random | the same as in the previous row | d^(O(1)) · exp(k^(O(1))) | every 1 ≤ k ≤ d |
| Here, loss O(k/(log k)²) and mass 1 − O(1/log k) near every teacher line | random | the same as in the previous row | polynomial in d | log log k ≤ k/(log m)² ≤ c log k/log log k, with m the width |
| Here, loss o(k) and mass 1 + o(1) near k − o(k) of the teacher lines | random | the same as in the previous row | polynomial in d | log log k ≤ k/(log m)² ≤ k^c with a very small absolute constant c > 0 and m the width; includes k = ⌊(log d)^(2+c)⌋ |

## Setting

The student is f(x) = Σ_{i≤m} ‖z_i‖ |z_i·x|, the teacher is Σ_{a≤k} |e_a·x| with orthonormal e_a in R^d, x is standard Gaussian and the loss is L = ½ E (f − f*)². This is the parametrization of [1, 2, 3], up to the normalization by the width in [1]. The rows start independent, either Gaussian with covariance S₀ I/(md) or uniform on the sphere of radius (S₀/m)^(1/2), so S₀ is the typical initial value of Σ ‖z_i‖².

In the ReLU model the student is b·x + Σ_i ‖z_i‖ σ(z_i·x), the teacher is b*·x + Σ_a σ(e_a·x), and b is trained together with the rows from b(0) = b* + ½ Σ_a e_a, the coefficient of the best linear fit of the teacher.

## Results

- **Theorem I (infinite width).** From a uniform start with any S₀ > 0 the loss tends to zero, for all k ≤ d. If d^(−B) ≤ S₀ ≤ B d, the loss is below ε after time at most C_B log(2d) + C_B (k/ε)^(C_B).
- **Theorem II (finite width).** Let d^(−B) ≤ S₀ ≤ B d. If m ≥ ξ⁻¹ (2d)^(C_B) exp(C_B k^(C_B)), the parameters converge to an exact fit with probability at least 1 − ξ.
- **Theorem III (polynomial width).** For every B there are P and C such that the following holds for centred Gaussian initial rows with d^(−B) ≤ S₀ ≤ B d. If k log(2k) ≤ (log d)³ and m ≥ d^P, then with probability 1 − o(1) as d → ∞ the loss falls below ε₀ by time d^C and the parameters converge to an exact fit. The same holds for ReLU students with b(0) as above whose rows start in opposite pairs z, −z.
- **Theorem IV (independent ReLU rows).** Let the ReLU student start from independent centred Gaussian rows with d^(−B) ≤ S₀ ≤ B d and b(0) as above. There is a P depending only on B such that for k ≤ (log d)² and width d^P the conclusions of Theorem III hold. More generally, for k log(2k) ≤ (log d)³ it is enough that m ≥ d^P and log m ≥ (3(π − 3)k)^(1/2) + A k^(1/4) (log(2k))^(1/2), with A depending only on B.
- **Theorem V (polynomial width for every k).** For every B there are P and C such that the following holds for every 1 ≤ k ≤ d, for d^(−B) ≤ S₀ ≤ B d and for independent centred Gaussian initial rows at width m = ⌈d^P⌉. With probability 1 − o(1) as d → ∞, uniformly in k and S₀, the loss falls below ε₀ by time d^C and the parameters converge to an exact fit. The same holds for ReLU students with b(0) as above that start from ⌈d^P⌉ independent opposite pairs z, −z.
- **Theorem VI (all teacher neurons at once, independent ReLU rows).** For every B there are P₀ and c, C > 0 such that the following holds for every fixed P ≥ P₀. Let the ReLU student start from m = ⌈d^P⌉ independent centred Gaussian rows with d^(−B) ≤ S₀ ≤ B d and b(0) as above, and let log log k ≤ k/(log m)² ≤ c log k/log log k, with k → ∞. With probability 1 − o(1) as d → ∞ there is a time interval of length c log k, in the clock of the proof, on which for all teacher neurons at the same time the rows within distance k^(−1/10) of the line of e_a have total squared length at least 1 − C/log k. From the start of this interval on, the loss is at most C k/(log k)², so the loss divided by k tends to zero as d grows. An example is k = ⌊(log d)² (log log d)^(1/3)⌋. During the interval the loss is still at least c k/(log k)^(2π−4). The theorem does not state convergence to an exact fit.
- **Theorem VII (almost all teacher neurons at once, independent ReLU rows).** There is an absolute constant c > 0 such that the following holds. Let the ReLU student start as in Theorem VI, at the width m = ⌈d^P⌉ with a fixed P ≥ 10⁶(B + 2), and let log log k ≤ k/(log m)² ≤ k^c with k → ∞. With probability 1 − o(1) as d → ∞ there are a common time and a set of k − o(k) teacher neurons such that for each of them the rows within distance 2k^(−1/10) of its line have total squared length 1 + o(1), and from this time on the loss is o(k). The range includes k = ⌊(log d)^(2+c)⌋. The constant c is explicit but extremely small: with N₀ = 10¹⁰⁰⁰ and N_(i+1) = exp(N_i) it is 1/N₂₅. The theorem does not state convergence to an exact fit.
- **Theorem VIII (finite samples and gradient descent, every k).** For every B there is a P such that for every A > 0 there are T and C with the following property. Let 1 ≤ k ≤ d and d^(−B) ≤ S₀ ≤ B d, and start as in Theorem V at the width given by m = ⌈d^P⌉, with absolute-value rows or with ReLU rows in opposite pairs. Let n ≥ d^C independent Gaussian inputs be given with noiseless teacher labels. With probability 1 − o(1) as d → ∞, over the start and the data, full-batch gradient descent on the empirical loss with the constant step size d^(−C) has population loss at most d^(−A) at step ⌊d^(C+T)⌋, and gradient flow on the empirical loss has it at time d^T. The width exponent P does not depend on A. The ReLU pairs are opposite only at the start and are trained freely.
- **Stability.** Theorem VIII follows from a statement on perturbed flows. There is an H, depending on B and A, such that with probability 1 − o(1) over the start, every trajectory that follows the population gradient flow up to an error of at most d^(−H) ‖z_i‖ in each row, and d^(−H) in the linear coefficient, has loss at most d^(−A) at time d^T. The errors may depend on the start and on the trajectory.
- **Rate.** For the population flow, once the loss is below ε₀ = 2⁻⁵⁸⁴ k⁻¹¹⁰, it decays at least as fast as 1/t², as in [relu-local-rate](../relu-local-rate/).

The proofs of Theorems I and II are in [PROOF.md](PROOF.md), the proof of Theorem III is in [PROOF_POLY.md](PROOF_POLY.md), the proof of Theorem IV in [PROOF_RELU.md](PROOF_RELU.md) the proof of Theorem V in [PROOF_ALL.md](PROOF_ALL.md), the proof of Theorem VI in [PROOF_PARTIAL.md](PROOF_PARTIAL.md) and the proof of Theorem VII in [PROOF_WAVE.md](PROOF_WAVE.md) for k/(log m)² = exp(o((log k)^(1/2))) and in [PROOF_POWER.md](PROOF_POWER.md) for the full range. Theorem VIII is proved in [PROOF_SAMPLES.md](PROOF_SAMPLES.md), with the loss threshold of [relu-local-rate/PROOF_THRESHOLD.md](../relu-local-rate/PROOF_THRESHOLD.md). The central identity compares the total mass S = Σ ‖z_i‖² with the potential h₀ at a teacher direction. For a distribution of rows with the symmetry of the teacher, and with E the normalized loss and S′ the time derivative, −h₀ = 2E/k + S′/(4k). Rows near a teacher direction therefore gain mass at a rate controlled by the loss, and since the total mass is bounded, the loss has to become small.

For Theorem III, the teacher directions acquire their mass at different times. The network is compared with a symmetric distribution of rows that carries one separate mass per teacher direction. During the interval in which these masses arrive, the remaining rows keep a sufficient second moment in many teacher directions, which prevents them from concentrating too early. For Theorem IV, the masses that arrive at the two opposite poles of a teacher direction have to be nearly equal. The width condition ensures that many rows contribute to each pole, and the random signs of these rows then balance.

For Theorem V, the order in which the teacher directions are learned has to be known when there are many of them. For most rows, the time at which they reach a teacher direction is predicted by one common clock and by the largest initial coordinate of the rows in that direction. The few remaining rows can disturb only few directions. This determines the set of directions that are still to be learned up to a small error, and it controls every row, including those with an inaccurate clock.

For Theorem VIII, the empirical gradient in a row differs from the population gradient by a small multiple of the length of the row, for all networks of polynomially bounded size at once. The comparison in the proof of Theorem V tolerates such an error. For ReLU the two rows of a pair drift apart, and the resulting odd part of the network is bounded by adding up the response to each learned teacher direction.

## Relation to earlier theorems

**Constant k [4, Theorem 2].** Gradient descent on the population loss of a ReLU student without a linear term converges at rate T^(−3) for orthogonal teachers of equal norm. The theorem assumes three conditions at the start: each student neuron has an angle to its closest teacher neuron that is smaller than π/2 by a constant and is nearly orthogonal to all others, every teacher neuron has between m/(3k) and 3m/k students closest to it, and the initial variance is sufficiently small. Independent Gaussian rows in high dimension are nearly orthogonal to all teacher neurons [4, Lemma 2], so the first condition is a separate assumption there. Theorems II to V start from random Gaussian rows and need none of the three conditions. In return they need a width that grows with d, and their rate is 1/t² instead of T^(−3).

**One teacher neuron [5].** For k = 1, randomly initialized gradient descent converges at rate T^(−3), with a matching lower bound. The content of Theorem II for fixed k is therefore the case k ≥ 2.

**Two teacher neurons [7, Theorem 4.3].** For two ReLU teacher neurons at an angle of at most π/2 and a student with two neurons and no linear term, the population gradient flow converges to the teacher from almost every start, in every dimension. The theorem gives no rate. Theorem II covers k = 2 at larger widths, with a time bound, and with a learned linear term in the ReLU case.

**Special starts [12, Theorem 7].** For orthonormal ReLU teachers that form a basis and an equally wide student, the population gradient flow converges to the teacher from starts in which every student row has one coordinate x₀ along its own teacher neuron and the same smaller coordinate y₀ along all others.

**Bounded teacher complexity [8, Theorem 2].** From a random start, a training procedure in three stages reaches every loss ε > 0 at a width that depends only on the teacher. The teacher directions need not be orthogonal, and its output weights may have both signs. The stages are one large gradient step, a convex program for the norms, and gradient descent with a decreasing weight decay, on labels from which the constant and linear parts have been removed. Theorem II treats a single run of the unmodified flow, and its width grows with d.

**Many teacher neurons [2, Theorem 1.1], [9, Theorem 2.1] and [13, Section 2].** For k = d and teacher weights between 1/(κd) and κ/d, truncated gradient descent on polynomially many samples reaches the population loss O(1/d^(1+Q)) at a width polynomial in d. In [9] the student neurons are trained on the correlation loss, in which they do not interact, and the output weights are fitted afterwards. This reaches every loss ε > 0 for (log d)^C ≤ k ≤ d. Its assumptions on the link function are stated for positive Hermite coefficients, while |x| has a positive coefficient of degree 2 and a negative one of degree 4. In [13], each unit row follows the gradient flow of the correlation loss separately and converges to its nearest teacher direction, so about k log k random rows find all k orthogonal directions. This includes |x| for student and teacher. It concerns the directions, not the square loss. Theorem V concerns the unmodified flow of the square loss, in which the student neurons interact, and convergence to an exact fit. Theorem VIII covers k = d with equal teacher weights, polynomially many samples and gradient descent without truncation, and reaches the loss d^(−A) for every A. The theorem in [2] also allows unequal weights within a constant factor. The width here is larger than in [9].

**Growing k [1, Theorem 3.1].** The theorem covers |x| and a class of smooth even activations in the range of k shown in the table, with d³ ≤ m ≤ poly(d) and about d^(3+c) samples. It also describes the order in which the parts of the teacher are learned. The step size is modified in one short stage, and [1] names as its most immediate open question whether this modification can be removed. Theorems V and VIII treat unmodified training, without weight decay, for |x| and for ReLU rows in opposite pairs. The lower limit on k excludes every fixed k. For d large, its range of k lies inside the range of Theorem III, and Theorem V covers every k ≤ d. Finite samples are treated in [1] with an explicit sample size and in Theorem VIII with an unspecified power of d. The smooth activations of [1] are not covered here. For ReLU, [1] uses rows in opposite pairs, as Theorems III and V do.

New here, to our knowledge, is that a single run of the unmodified gradient flow converges from a random start to an exact fit at a width polynomial in d, for every 1 ≤ k ≤ d, and that gradient descent with a constant step size on polynomially many samples reaches every loss d^(−A) in the same setting. For fixed k this is new for k ≥ 3, and for k = 2 beyond two student neurons. Learning such teachers from a random start with modified training was known in the ranges shown in the table. ReLU teachers have also been learned with a specific regularization and a step size that depends on the norms [10], and by noisy gradient descent followed by gradient descent [11].

## Numerical illustration

[`sim/check_global.py`](sim/check_global.py) checks the kernel, the gradient formulas and the central identity numerically. It also follows a ReLU student with k = 2, d = 4 and m = 200 from a Gaussian start by small Euler steps:

| Time | 0 | 10 | 20 | 30 | 40 | 50 |
|---|---|---|---|---|---|---|
| Loss | 0.0585 | 0.0059 | 0.0023 | 0.0012 | 0.0008 | 0.0005 |

[`sim/check_pairs.py`](sim/check_pairs.py) checks numerically that a ReLU student with opposite pairs has the same velocities as the absolute-value student, up to the factor 1/4.

[`sim/check_all_k.py`](sim/check_all_k.py) checks the formula for the potential, the coordinate rates, the mass inequality and the constants of PROOF_ALL.md for k between 1 and d. It also follows absolute-value students with m = 400 rows in dimension d = 12 from a Gaussian start with S₀ = 1. All k teacher directions are learned in each case:

| k | 1 | 6 | 12 |
|---|---|---|---|
| Normalized loss divided by k at time 60 | 1.8·10⁻⁵ | 7.2·10⁻⁵ | 9.9·10⁻⁵ |

These sizes illustrate the statement. They are far too small to test the exponents of Theorem V.

## Scope

- For ReLU students, Theorems III, V and VIII assume opposite initial pairs. Independent ReLU rows are covered by Theorem IV for k ≤ (log d)² at polynomial width, and by Theorem II for all k at a width that is exponential in a power of k. In the ranges of Theorems VI and VII the loss is shown to be small compared with k, not to tend to zero.
- Theorems III to VIII are asymptotic in d, and their constants are not explicit. Theorems V to VIII are stated for the width ⌈d^P⌉, Theorem III for every width m ≥ d^P.
- Theorems I to VII are for continuous-time gradient flow on the population loss. Theorem VIII covers full-batch gradient descent on finitely many samples with noiseless labels. It gives a small loss d^(−A), not convergence to an exact fit, and the powers of d in the sample size, the step size and the number of steps are not explicit.
- The teacher rows are orthonormal with equal weights. For positive combinations of arbitrary ReLU units there is a different learning algorithm, not gradient training of a network, with polynomially many samples and polynomial time [6].
- For ReLU students the linear term has to start at the best linear fit. Other starting values are not covered.
- The proofs are written out in full and are not formalized in Lean.

## References

1. M. Zhou, W. Xu, S. S. Du, M. Fazel. Learning Orthogonal Multi-Index Models Beyond Small Initialization: Incremental Learning, Competitive Dynamics and Symmetry. arXiv:2609.10879, 2026.
2. Y. Li, T. Ma, H. R. Zhang. Learning Over-Parametrized Two-Layer Neural Networks beyond NTK. COLT 2020, PMLR 125, 2613-2682.
3. M. Zhou, R. Ge, C. Jin. A Local Convergence Theory for Mildly Over-Parameterized Two-Layer Neural Network. COLT 2021, PMLR 134. arXiv:2102.02410.
4. Z. Zhu, F. Liu, V. Cevher. How Gradient Descent Balances Features: A Dynamical Analysis For Two-Layer Neural Networks. ICLR 2025.
5. W. Xu, S. S. Du. Over-Parameterization Exponentially Slows Down Gradient Descent for Learning a Single Neuron. COLT 2023. arXiv:2302.10034.
6. I. Diakonikolas, J. Diakonikolas, P. Wang, N. Zarifis. Learning Positive Linear Combinations of ReLUs in Fully Polynomial Time. arXiv:2610.32940, 2026.
7. B. Li, M. Li, D. Wu, T. Wang. Gradient Descent on Two ReLU Neurons: Global Landscape and Bifurcation Dynamics. arXiv:2610.42118, 2026.
8. M. Zhou, R. Ge. How Does Gradient Descent Learn Features: A Local Analysis for Regularized Two-Layer Neural Networks. NeurIPS 2024. arXiv:2406.01766.
9. Y. Ren, J. D. Lee. Learning Orthogonal Multi-Index Models: A Fine-Grained Information Exponent Analysis. NeurIPS 2025. arXiv:2410.09678.
10. S. Akiyama, T. Suzuki. On Learnability via Gradient Method for Two-Layer ReLU Neural Networks in Teacher-Student Setting. ICML 2021. arXiv:2106.06251.
11. S. Akiyama, T. Suzuki. Excess Risk of Two-Layer ReLU Neural Networks in Teacher-Student Settings and its Superiority to Kernel Methods. arXiv:2205.14818, 2022.
12. Y. Tian. An Analytical Formula of Population Gradient for Two-Layered ReLU Network and Its Applications in Convergence and Critical Point Analysis. ICML 2017. arXiv:1703.00560.
13. B. Şimşek, A. Bendjeddou, D. Hsu. Learning Gaussian Multi-Index Models with Gradient Flow: Time Complexity and Directional Convergence. AISTATS 2025. arXiv:2411.08798.
