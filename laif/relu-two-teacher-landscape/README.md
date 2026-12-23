# The loss landscape of a ReLU student of any width with two orthogonal teacher neurons

Written 22 Dec 2026, Theorems R and S added 23 Dec 2026.

## Setting

The teacher is f*(x) = σ(x₁) + σ(x₂) with σ = ReLU, and the student with m ≥ 2 hidden units is f_W(x) = Σ_{i≤m} σ(w_i·x), with output weights fixed to 1 and loss L(W) = ½ E (f_W − f*)². The input x is standard Gaussian in R^d or uniform on the unit sphere, d ≥ 2, and the rows w_i lie in the plane of the two teacher neurons e₁ and e₂. Only the distribution of x in this plane matters. For d = 2 the condition on the rows is empty.

For width m = 2 the critical points were classified in [1], for every teacher angle up to π/2 and for rows in R^d. The results below are for every width m, with orthogonal teacher neurons and rows in the teacher plane, except for Corollary D, which allows rows in R^d.

Related results for teachers with any number of neurons in a plane and students of any width are in [2]. At a local minimum with non-negative output weights, every student neuron that contributes lies in the span of the teacher neurons. For d = 2, a critical point with positive masses has at most twice as many distinct directions as the teacher has neurons, so at most four here. A teacher with three neurons can have spurious local minima at every student width m ≥ 3. For a teacher with positive output weights whose neurons span at most a plane, and a student with a learned linear skip connection that is at least as wide as the teacher, every local minimum with non-negative output weights fits the teacher exactly.

Let e = (e₁ + e₂)/√2 be the bisector, s₀ = √2 (3/4 + 1/π) ≈ 1.511 and s₋ = s₀ − √2 ≈ 0.097. The mass on a ray is the sum of the lengths of the rows on it.

## Results

**Theorem A (critical points).** Let W be a critical point in which two nonzero rows are not parallel, or in which some row is zero. Then f_W = f*. So W splits e₁ and e₂ into positive multiples of themselves whose masses sum to 1 for each, up to zero rows. A zero row counts as critical if the loss does not decrease to first order in any direction of that row.

**Proposition C (the other critical points).** The critical points with all rows nonzero that are not global minima are exactly the following, with any positive splitting of the masses among the rows of a ray.

| Mass on the ray of e | Mass on the ray of −e | L / L(0) |
|---|---|---|
| s₀ | 0 | 0.13428 |
| 0 | s₋ | 0.99646 |
| s₀ | s₋ | 0.13074 |

Each of them has a direction in which the second derivative of L is strictly negative. So L has no spurious local minimum with all rows nonzero, for any width m ≥ 2.

**Corollary D (local minima with rows in R^d).** Let d ≥ 2 and let the rows w_i be arbitrary vectors in R^d. Then every local minimum of L is a global minimum, for every width m ≥ 2. This combines Theorem A and Proposition C with the span result of [2] (Proposition 8 there), which is used as stated.

**Theorem B (convergence after the collapse).** Consider a gradient flow that leaves the collapsed saddle, where all rows equal (s₀/m) e, with rows on both sides of the bisector. It converges to a single global minimum. This covers every orbit w_i(t) = (s₀/m) e + e^{λt} z_i (e₁ − e₂)/√2 + o(e^{λt}) as t → −∞ with Σ z_i = 0 and z ≠ 0, where λ > 0 is the unstable eigenvalue. Rows that reach zero stay at zero, and rows may tend to zero in the limit. This happens for m = 3 and z = (1, 0, −1).

**Theorem R (barrier between two trained networks).** Draw independent labels Z_1, ..., Z_m from one symmetric law and let the flow leave the collapsed saddle along w_i = (s₀/m) e + e^{λt} (Z_i − Z̄) f/m + o(e^{λt}), with f = (e₁ − e₂)/√2 and Z̄ the mean label. Let 𝓑 be the maximum of L on the segment between the limits of two independent runs, minimized over the permutations of the hidden units and divided by L(0). Suppose the law is supported in [−1−a, −1+a] ∪ [1−a, 1+a] with 0 ≤ a ≤ 0.13, so that the labels lie in two groups around −1 and 1.

- There are absolute constants 0 < c < C with c/m ≤ E 𝓑 ≤ C/m for every m ≥ 3.
- With probability at least 1 − C e^{−cm} every row of the limit has length between 1/m and 5/m and lies on the axis given by the sign of its label.
- If the labels are ±1 with probability 1/2 each, then m E 𝓑 tends to (π − 2)/(4(π + 1)) ≈ 0.0689.

**Theorem S (a small share of arbitrary labels).** In the setting of Theorem R let each label come with probability 1 − p from a symmetric law supported within a of ±1, as before, and with probability p from any symmetric law on [−1, 1], for example the uniform law. There are absolute constants a₀, p₀, C > 0 such that for 0 ≤ a ≤ a₀ and 0 ≤ p ≤ p₀:

- E 𝓑 ≤ C (1/m + p²) for every m ≥ 1.
- For every fixed K ≥ 0 there are constants 0 < c_K < C_K with c_K/m ≤ E 𝓑 ≤ C_K/m for every m ≥ 3 with p ≤ K/√m.

So the order 1/m persists when up to about √m rows start anywhere, including next to the bisector. The two laws may depend on m.

For comparison, the expected barrier is of order m^(−2) when the global minima are drawn from the distribution assumed in [3], in which the masses on each axis are uniform on the simplex ([permuted-barrier-rate](../permuted-barrier-rate/)). In Theorem R the numbers of rows on the two axes differ between the runs by about √m, and with high probability no row is much shorter than the average.

The complete proofs are in [PROOF.md](PROOF.md) and, for Theorem R, in [PROOF_RATE.md](PROOF_RATE.md) and [PROOF_WIDE.md](PROOF_WIDE.md). The first of these treats a ≤ 10⁻¹⁷ with the explicit failure probability 2 exp(−2·10⁻⁴⁸ m) in the second item and contains the barrier calculation; the second extends the three statements to a ≤ 0.13. Theorem S is proved in [PROOF_MIX.md](PROOF_MIX.md).

## Idea of the proofs

Take d = 2 and standard Gaussian input; the other cases differ by a constant factor. Write R = f* − f_W and let F(t) = E[R(x) 1{u·x > 0} x] for the unit vector u at angle t in the teacher plane. The gradient flow of a nonzero row is w_i' = F(t_i), where t_i is the angle of w_i. The derivative of F is q(t) u'(t)/π, with the sum over the nonzero rows in

q(t) = |cos t| + |sin t| − Σ_i |w_i| |sin(t − t_i)|.

On the circle of lines, q'' + q is a sum of point masses, with a positive contribution from each of the two teacher lines and a negative one from each row line. At a critical point F vanishes at each nonzero row. If two neighbouring rows are less than π apart and no row line lies between them, the integral of q u' between them is zero. This forces q to vanish there or to change sign at least twice, and the second case needs a teacher line in between. Neighbouring lines whose rows point to opposite sides give a similar equation with the vector e₁ + e₂ − Σ w_i in place of zero. Since there are only two teacher lines, few configurations remain, and projections onto sinusoids exclude them.

If some row is zero there is a short argument. The condition at the zero row gives E[R f*] ≤ 0, the conditions at the other rows give E[R f_W] = 0, and together E R² ≤ 0.

For Theorem B the flow has finite length by the gradient inequality for analytic functions, so it has a single limit. The loss is below its value at the collapsed saddle, which leaves the global minima and the saddle with both rays occupied. Rows stay on both sides of the bisector at all times, and a flow that tends to the latter saddle would end with all rows on one side.

For Theorem R the flow is first studied for the label law itself in place of a sample. By symmetry this is the flow of one group and its mirror image. The rows of the group form a curve parametrized by the label, and its length relative to the mean distance from the bisector stays below 0.212 until the group is close to its axis. After that the ranges of the two coordinates stay bounded, and the mean distance to the axis tends to zero. For large m a sample follows this flow up to any fixed time, outside an event of exponentially small probability. From there the residual is split into its projection onto the four features 1{e_j·x > 0} x_k and the rest. The projection decays exponentially, the rest pulls every row to its axis, and together they bound the remaining path of each row. So the final lengths stay between 1/m and 5/m. The numbers of rows on an axis are binomial, and every permutation leaves at least |k − k'| pairs on different axes, each with a contribution of order 1/m to the residual.

For Theorem S the rows with arbitrary labels act as a perturbation of size p on the other rows. These settle near their axes up to an error of order p, so the loss falls to order p². From then on an estimate for the time integral of the loss, which needs no lower bound on the lengths of the rows, shows that only a share of order p of the rows can still change its axis.

## Script

`sim/landscape.py` (numpy and scipy, fixed seeds, asserts): the closed form of the loss against numerical integration, and the closed form of the gradient against difference quotients of the loss; roots of the gradient from 1200 random starts for m = 2 to 5, where every root found (residual below 10⁻¹⁰, all rows longer than 10⁻³) is a global minimum or one of the three families above; the negative second derivatives for m = 2, 3, 5; and the flow out of the collapsed saddle for m = 2, 3, 5, 8, 16, which reaches a relative loss below 10⁻⁶ in all 20 runs with no increase of the relative loss above 10⁻⁹ between time steps.

`sim/rate.py` (standard library only, asserts): the closed form of the barrier for labels ±1 against the closed form of the loss, and m E 𝓑 for m = 64, 256, 1024, 4096, which rises from 0.0535 to 0.0666 towards the limit 0.0689.

`sim/wide.py` (standard library only, fixed seed, asserts): the equations of motion for a symmetric group in PROOF_WIDE.md, Section 2, and the formula for the residual of a single row in Section 5, against the closed form of the ReLU force, on 1000 random configurations and 4000 random pairs of rows.

## Scope and limits

- The teacher neurons are orthogonal and of equal length, and the output weights are fixed to 1.
- For d ≥ 3, Theorems A and B and Proposition C are about rows in the teacher plane; Corollary D has no such condition. Critical points with rows outside this plane exist already for m = 2 ([1], Theorem 3.5) and are not covered.
- Theorem B starts at the collapsed saddle. The way from a small random initialization to this saddle is not covered here; for m = 2 it is treated in [1].
- The constants c and C in Theorem R are not explicit for a up to 0.13 and not optimized for a ≤ 10⁻¹⁷, so the general bounds are asymptotic statements. At small m a row can end on the axis opposite to the sign of its label. The value 0.13 comes from the proof and is not claimed to be optimal. Theorem R does not cover laws with mass near zero. Theorem S allows such mass only in a small share p of the labels, and its thresholds a₀ ≤ 10⁻¹⁷ and p₀ are not explicit. For a fixed p > 0 it bounds the barrier by a multiple of p² and gives no decay in m.
- The proofs are written out in full and are not formalized in Lean.

## References

1. B. Li, M. Li, D. Wu, T. Wang. Gradient Descent on Two ReLU Neurons: Global Landscape and Bifurcation Dynamics. arXiv:2610.42118.
2. J. P. Zimmermann, A. Balakin, M. Grillo, G. Loho. Removing spurious minima for planar features by skip connections. arXiv:2610.01728.
3. K. Zhan, P. Li, L. Wu. Analyzing the Role of Permutation Invariance in Linear Mode Connectivity. AISTATS 2025, arXiv:2503.06001.
4. S. Łojasiewicz. Ensembles semi-analytiques. Institut des Hautes Études Scientifiques, 1965.
