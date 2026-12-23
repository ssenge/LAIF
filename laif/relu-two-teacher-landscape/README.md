# Two ReLU teacher neurons need one extra student neuron, three can trap a student of any width

Written 22 Dec 2026, Theorems E, F, G, H, R and S added 23 Dec 2026.

**Paper:** [`paper/main.pdf`](paper/main.pdf), with its source in [`paper/`](paper/).

A student of m ReLU neurons with output weights 1 learns a teacher of two ReLU neurons, of any lengths and at any angle below π. For m = 2 it can have a local minimum with positive loss when one teacher neuron is much shorter than the other. For every m ≥ 3 it has none (Theorem F). At angle π such minima remain exactly when the length ratio ρ ≤ 1 is below 2/m. For teacher neurons of equal length there are none for any m ≥ 2 and any angle (Theorem E).

For three teacher neurons this is different: for unit neurons at angles −a, 0, a in a plane, with any 0 < a < 2π/3, there is a local minimum with positive loss at every width m ≥ 3 (Theorem G). If the middle neuron has length ρ and a is small, this happens exactly for ρ < (2 + 4√7)/3 ≈ 4.194; from this value on, every local minimum at every width m ≥ 4 is a global minimum (Theorem H).

## Setting

Unless stated otherwise the teacher is f*(x) = σ(x₁) + σ(x₂) with σ = ReLU, and the student with m ≥ 2 hidden units is f_W(x) = Σ_{i≤m} σ(w_i·x), with output weights fixed to 1 and loss L(W) = ½ E (f_W − f*)². The input x is standard Gaussian in R^d or uniform on the unit sphere, d ≥ 2, and the rows w_i lie in the plane of the two teacher neurons e₁ and e₂. Only the distribution of x in this plane matters. For d = 2 the condition on the rows is empty.

For width m = 2 the critical points were classified in [1], for every teacher angle up to π/2 with rows in R^d, and up to the threshold α_c ≈ 127.52° defined below with rows in the teacher plane. The results below are for every width m. Theorem E is for every teacher angle, Theorem F for every teacher angle and all teacher lengths, and Theorems G and H for three or more teacher neurons in a plane. The others are for two orthogonal teacher neurons of equal length. The rows lie in the teacher plane, except in Corollary D, Theorem F and the last statement of Theorem E, which allow rows in R^d.

Related results for teachers with any number of neurons in a plane and students of any width are in [2]. At a local minimum with non-negative output weights, every student neuron that contributes lies in the span of the teacher neurons. For d = 2, a critical point with positive masses has at most twice as many distinct directions as the teacher has neurons, so at most four here. A teacher with three neurons can have spurious local minima at every student width m ≥ 3. For a teacher with positive output weights whose neurons span at most a plane, and a student with a learned linear skip connection that is at least as wide as the teacher, every local minimum with non-negative output weights fits the teacher exactly.

For k orthonormal teacher neurons and a non-global minimum of width m ≤ k whose row lengths sum to at most k, some row can be divided into two parallel rows so that the result is a saddle [6]. For the local minima in Theorem G the third row can be divided and the result is again a local minimum, so there the choice of the row matters. For orthonormal teachers with, for example, 17 neurons and one or two additional student neurons, families of local minima with several neurons pointing against the teacher were found to persist in [7], by numerical solution of the critical point equations under a symmetry assumption and by simulation.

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

**Corollary D (local minima with rows in R^d).** Let d ≥ 2 and let the rows w_i be arbitrary vectors in R^d. Then every local minimum of L is a global minimum, for every width m ≥ 2. This combines Theorem A and Proposition C with the span result of [2] (Proposition 8 there), of which a short proof is in PROOF_LENGTHS.md, Section 7.

**Theorem E (any teacher angle).** Let the teacher be σ(v₁·x) + σ(v₂·x) with unit vectors at angle α, 0 < α ≤ π, and let m ≥ 2. Let α_c ≈ 127.52° be the solution of tan(α/2) = π − α/2.

- For α ≤ α_c the critical points with rows in the teacher plane are as in Theorem A and Proposition C: the global minima, and the three families of saddles with all rows on the bisector line.
- For α_c < α < π there are four more families of saddles, in two pairs that are mirror images of each other. In one pair all rows lie on one ray strictly between the bisector and a teacher neuron. In the other pair the rows lie on two non-parallel rays with different masses.
- For α = π there are, beside the global minima, the three families on the line perpendicular to the teacher neurons and the points with all rows on one teacher neuron.
- Every critical point that is not a global minimum is a saddle. So **every local minimum is a global minimum, for every angle α and every width m ≥ 2**. This also holds for rows in R^d, since at a local minimum all rows lie in the span of the teacher neurons ([2], Proposition 8; a short proof is in PROOF_LENGTHS.md, Section 7).

The threshold α_c, the case m = 2 with α ≤ α_c and, for m = 2, the pair of single rays above α_c are in [1]. The absence of spurious local minima for two teacher neurons was conjectured in [5] for m = 2 and proved in [1] for α ≤ π/2 and nonzero rows. A teacher with three neurons can have spurious local minima at every width m ≥ 3 [2].

| Angle α | Angles of the two rays to the bisector | Masses | L / L(0) |
|---|---|---|---|
| 130° | 13.76°, 178.35° | 1.1173, 0.2698 | 0.37929 |
| 140° | 34.53°, 165.91° | 1.0237, 0.2963 | 0.43329 |
| 150° | 46.12°, 151.45° | 0.9304, 0.3136 | 0.46829 |
| 160° | 55.91°, 136.09° | 0.8294, 0.3351 | 0.48872 |

The table gives numerical values for the family on two non-parallel rays. The equations for it are in [PROOF_ANGLE.md](PROOF_ANGLE.md).

**Theorem F (teacher neurons of different lengths).** Let the teacher be σ(v₁·x) + σ(v₂·x) with |v₁| = 1, |v₂| = ρ, 0 < ρ ≤ 1, at angle α, 0 < α ≤ π. By homogeneity this covers all pairs of lengths. The rows are in R^d, d ≥ 2.

- **Width 2 is not enough.** For every angle 0 < α < π there is ρ₀(α) > 0 such that for all ρ < ρ₀(α) the student of width m = 2 has a strict local minimum with positive loss.
- **Width 3 is enough.** For every angle 0 < α < π, every ρ and every width m ≥ 3, every local minimum is a global minimum.
- **Opposite teacher neurons.** For α = π and m ≥ 2 there is a local minimum with positive loss if and only if ρ < 2/m. All rows then lie on the longer teacher neuron.

In the local minimum of width 2 one row is close to v₁, and the other has length of order ρ and lies on the other side of v₁ than v₂. Numerically it exists up to these values of ρ:

| Angle α | 30° | 60° | 90° | 120° | 150° | 170° |
|---|---|---|---|---|---|---|
| Largest ρ (numerical, rounded down) | 0.116 | 0.110 | 0.113 | 0.125 | 0.149 | 0.175 |

Theorem F shows for two teacher neurons that no local minimum with positive loss is left at any width m ≥ 3, except for α = π.

**Theorem G (three teacher neurons).** Let the teacher have three unit neurons in a plane of R^d, d ≥ 2, at angles −a, 0, a with 0 < a < 2π/3.

- For width m = 3 there is a strict local minimum with positive loss and a positive definite Hessian. Two rows have the same length s and lie at angles ±b, the third has length r < 1 and lies opposite to the middle teacher neuron.
- For every width m ≥ 3 there is a local minimum with the same positive loss. It is obtained by dividing the third row into m − 2 parallel rows with positive lengths of sum r. Only this row can be divided: dividing one of the other two gives a saddle, since q > 0 there.
- Both statements remain true, for all widths at once, when the three teacher neurons are changed slightly, in length and in direction in R^d.
- For every k ≥ 3 and every open cone there are teachers with k distinct neurons in the cone that have a local minimum with positive loss at every width m ≥ k. For k > 3 the additional neurons are short.

As a → 0, b/a → 4/5, s → 3/2 and r ≈ 58a³/(375π). At a = 2π/3 the point becomes an exact fit.

| Angle a | b | s | r | Loss L / L(0) |
|---|---|---|---|---|
| 20° | 15.94° | 1.4978 | 0.00212 | 1.74e-04 |
| 30° | 23.79° | 1.4947 | 0.00732 | 6.39e-04 |
| 45° | 35.20° | 1.4853 | 0.02625 | 2.50e-03 |
| 60° | 45.84° | 1.4642 | 0.06887 | 6.72e-03 |
| 75° | 55.08° | 1.4200 | 0.15548 | 1.33e-02 |
| 90° | 61.69° | 1.3355 | 0.32223 | 1.61e-02 |
| 105° | 63.72° | 1.1932 | 0.60981 | 5.29e-03 |
| 115° | 61.87° | 1.0679 | 0.86357 | 5.01e-04 |

The first example of a teacher with three neurons and local minima of this kind at every width, with angles 0, 5π/6 and 4π/3, is in [2]. Theorem F shows that teachers with two neurons at an angle below π have no such minimum for m ≥ 3.

**Theorem H (teacher neurons in a narrow cone).** Let the teacher neurons have fixed lengths p_1, ..., p_k and angles a x_1 < ... < a x_k in a plane of R^d, d ≥ 2, and let a > 0 be small. The bound on a depends on the p_j and x_j, but not on m.

- **Three neurons with lengths 1, ρ, 1 at angles −a, 0, a.** Let ρ* = (2 + 4√7)/3 ≈ 4.194. For 0 < ρ < ρ* there is a local minimum with positive loss at every width m ≥ 3. For ρ ≥ ρ* every local minimum is a global minimum, for every width m ≥ 4. Width 4 cannot be replaced by 3 here: for large ρ there is a local minimum with positive loss at m = 3.
- **Any number of neurons.** As a → 0 the problem becomes the least-squares fit of the convex broken line f_μ(x) = Σ p_j (x − x_j)₊ by a convex broken line f_ν with fewer kinks and the same two outer lines. Let u = f_ν − f_μ at a critical point of this fit with u ≠ 0 and positive semidefinite Hessian, and let h(z) = −6 ∫ |z − t| u(t) dt. Suppose that all these Hessians are positive definite and that h' and u have no common zero. If h has a strict local maximum for one of these fits, there is a local minimum with positive loss at every width m ≥ k. If not, every local minimum is a global minimum, for every width m ≥ k + 1.
- **Any three neurons.** Let the lengths be P, 1, R, and let the middle angle divide the cone in the ratio t : 1 − t. Beside the fit with one kink, which has no such maximum, the critical fits are given by the roots 0 < τ < 1 of a cubic. With w = 1 − τ, A = w²/P, B = τ²/R and d = A − B it is τ − t + (1 − t)τA − twB = 0. The Hessian is positive definite if and only if 1 + (w − τ)d − AB > 0, and h has a strict local maximum if and only if −2/(1 + 2τ) < d < 2/(1 + 2w).

**Explicit angles for lengths 1, ρ, 1 at −a, 0, a (radians).** There is a local minimum with positive loss at every width m ≥ 3 in each of these ranges:

| Angle | Middle length |
|---|---|
| 0 < a ≤ 0.01 | 0.1 ≤ ρ ≤ 4.16 |
| 0 < a ≤ 0.001 | 0.1 ≤ ρ ≤ 4.19 |
| 0 < a ≤ 0.00001 | 0.1 ≤ ρ ≤ 4.194 |

For 0 < a ≤ 0.00002 and 4.195 ≤ ρ ≤ 4.8 every local minimum is a global minimum, for every width m ≥ 4.

It is not enough to look at the local minima of the fit. For P = 32/75, R = 21/475, t = 21/85 none of them gives a maximum of h, but a double root of the cubic gives local minima with positive loss at every width m ≥ 3. For P = 64/75, R = 27/725, t = 27/155 a double root passes the maximum test, but every local minimum is a global minimum for every m ≥ 4.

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

The complete proofs are in [PROOF.md](PROOF.md) and, for Theorem R, in [PROOF_RATE.md](PROOF_RATE.md) and [PROOF_WIDE.md](PROOF_WIDE.md). The first of these treats a ≤ 10⁻¹⁷ with the explicit failure probability 2 exp(−2·10⁻⁴⁸ m) in the second item and contains the barrier calculation; the second extends the three statements to a ≤ 0.13. Theorem S is proved in [PROOF_MIX.md](PROOF_MIX.md), Theorem E in [PROOF_ANGLE.md](PROOF_ANGLE.md), Theorem F in [PROOF_LENGTHS.md](PROOF_LENGTHS.md), Theorem G in [PROOF_THREE.md](PROOF_THREE.md) and Theorem H in [PROOF_CONE.md](PROOF_CONE.md), with its explicit angles in [PROOF_CONE_EXPLICIT.md](PROOF_CONE_EXPLICIT.md). The proof of Theorem E uses four inequalities on bounded boxes that are verified with exact rational interval arithmetic by `sim/angle_certify.py`.

## Idea of the proofs

Take d = 2 and standard Gaussian input; the other cases differ by a constant factor. Write R = f* − f_W and let F(t) = E[R(x) 1{u·x > 0} x] for the unit vector u at angle t in the teacher plane. The gradient flow of a nonzero row is w_i' = F(t_i), where t_i is the angle of w_i. The derivative of F is q(t) u'(t)/π, with the sum over the nonzero rows in

q(t) = |cos t| + |sin t| − Σ_i |w_i| |sin(t − t_i)|.

On the circle of lines, q'' + q is a sum of point masses, with a positive contribution from each of the two teacher lines and a negative one from each row line. At a critical point F vanishes at each nonzero row. If two neighbouring rows are less than π apart and no row line lies between them, the integral of q u' between them is zero. This forces q to vanish there or to change sign at least twice, and the second case needs a teacher line in between. Neighbouring lines whose rows point to opposite sides give a similar equation with the vector e₁ + e₂ − Σ w_i in place of zero. Since there are only two teacher lines, few configurations remain, and projections onto sinusoids exclude them.

For a general angle the same functions q show that all rows lie on one arc shorter than π. At most three rays are possible, and matching the values of q at the ends of the arc excludes three rays and leaves two equations for two rays. These have no solution up to α_c and exactly one, up to reflection, above it. The solution is followed from α = π, where it starts at the points with all rows on one teacher neuron, down to α_c, where it ends in the saddle with both rays of the bisector line occupied.

For Theorem F the limit ρ → 0 is computed in closed form for width 2: after rescaling, the loss reduces to a function of one angle with a nondegenerate minimum. For width m ≥ 3, a critical point with positive loss occupies at most three rays. With one or two rays, two rows share a ray, and q > 0 on every occupied ray, so turning the two rows in opposite directions lowers the loss at second order. Three distinct rays are excluded by one more inequality, verified with rational interval arithmetic. For α = π the second-order test is degenerate, and a third-order test decides.

For Theorem G the symmetric critical points reduce to one scalar equation for b/a. Its solution and the positive definite Hessian are verified for all a by exact rational interval arithmetic, with rescaled formulas near a = 0 and derivatives near a = 2π/3. At the third row q is negative, so parallel parts of this row that turn apart increase the loss. This carries the minimum to every width.

For Theorem H the number of distinct rays at a critical point with nonzero rows in the teacher plane and positive loss is bounded by 4k for every width. Along a sequence a → 0 of local minima with positive loss, at most k − 1 rows stay in the cone. They converge after rescaling to a critical fit and have q > 0. The other rows are either one row at an angle between the cone and its opposite, also with q > 0, or rows opposite to the cone at stationary points of h. Only the latter can be divided, and only at a local maximum of h. For lengths 1, ρ, 1 the critical fits are explicit, and at ρ = 4 and ρ = ρ* the next order in a decides. For the explicit angles, the local minimum is found by minimizing over a compact box and excluding its boundary, with 4094 exact rational checks. In the other direction every step of the limit argument is replaced by an estimate at fixed a.

If some row is zero there is a short argument. The condition at the zero row gives E[R f*] ≤ 0, the conditions at the other rows give E[R f_W] = 0, and together E R² ≤ 0.

For Theorem B the flow has finite length by the gradient inequality for analytic functions, so it has a single limit. The loss is below its value at the collapsed saddle, which leaves the global minima and the saddle with both rays occupied. Rows stay on both sides of the bisector at all times, and a flow that tends to the latter saddle would end with all rows on one side.

For Theorem R the flow is first studied for the label law itself in place of a sample. By symmetry this is the flow of one group and its mirror image. The rows of the group form a curve parametrized by the label, and its length relative to the mean distance from the bisector stays below 0.212 until the group is close to its axis. After that the ranges of the two coordinates stay bounded, and the mean distance to the axis tends to zero. For large m a sample follows this flow up to any fixed time, outside an event of exponentially small probability. From there the residual is split into its projection onto the four features 1{e_j·x > 0} x_k and the rest. The projection decays exponentially, the rest pulls every row to its axis, and together they bound the remaining path of each row. So the final lengths stay between 1/m and 5/m. The numbers of rows on an axis are binomial, and every permutation leaves at least |k − k'| pairs on different axes, each with a contribution of order 1/m to the residual.

For Theorem S the rows with arbitrary labels act as a perturbation of size p on the other rows. These settle near their axes up to an error of order p, so the loss falls to order p². From then on an estimate for the time integral of the loss, which needs no lower bound on the lengths of the rows, shows that only a share of order p of the rows can still change its axis.

## Script

`sim/landscape.py` (numpy and scipy, fixed seeds, asserts): the closed form of the loss against numerical integration, and the closed form of the gradient against difference quotients of the loss; roots of the gradient from 1200 random starts for m = 2 to 5, where every root found (residual below 10⁻¹⁰, all rows longer than 10⁻³) is a global minimum or one of the three families above; the negative second derivatives for m = 2, 3, 5; and the flow out of the collapsed saddle for m = 2, 3, 5, 8, 16, which reaches a relative loss below 10⁻⁶ in all 20 runs with no increase of the relative loss above 10⁻⁹ between time steps.

`sim/rate.py` (standard library only, asserts): the closed form of the barrier for labels ±1 against the closed form of the loss, and m E 𝓑 for m = 64, 256, 1024, 4096, which rises from 0.0535 to 0.0666 towards the limit 0.0689.

`sim/wide.py` (standard library only, fixed seed, asserts): the equations of motion for a symmetric group in PROOF_WIDE.md, Section 2, and the formula for the residual of a single row in Section 5, against the closed form of the ReLU force, on 1000 random configurations and 4000 random pairs of rows.

`sim/angle_certify.py` (standard library only, exact integer arithmetic): the four inequalities of PROOF_ANGLE.md, Section 7, on 27, 233, 2625 and 2327 boxes. `sim/angle_check.py` (standard library only, asserts): the equations for the two rays and the closed form of the forces for angles between 127.53° and 179.9°, and the sign of the smallest eigenvalue of the Hessian.

`sim/angle_certify.py` also verifies the inequality for three rays (1269 boxes) and the constants for α = π/2 of PROOF_LENGTHS.md. `sim/lengths_check.py` (standard library only, asserts) compares the formulas of PROOF_LENGTHS.md with direct numerical values, and `sim/lengths_threshold.py` (mpmath) computes the table of Theorem F.

`sim/three_certify.py` (standard library only, exact integer arithmetic) verifies the interval lemma of PROOF_THREE.md on 117 intervals and near a = 2π/3. `sim/three_check.py` (standard library only) compares its formulas with direct numerical values.

`sim/cone_check.py` (mpmath, 60 digits, fixed seed, asserts, about one minute) checks Theorem H against the exact loss at small a: the two local minima at ρ = 4, the angular equation at ρ = ρ*, the example with a double root, the local minimum of width 3 at ρ = 100, and 1008 starts at widths 4 and 5 for seven teachers without a trap, which all end at an exact fit or at a point with a direction of negative curvature.

`sim/cone_explicit.py` (standard library and mpmath, a few seconds) runs the rational checks for the explicit angles of Theorem H and shows six examples with 70 digits.

## Scope and limits

- The output weights are fixed to 1. Except in Theorem F the teacher neurons have equal length, and except in Theorems E and F they are orthogonal. Theorems G and H are about more than two teacher neurons and have their own assumptions.
- Theorem G gives one family of local minima for three teacher neurons and does not list the others. It makes no statement on how often gradient descent reaches them.
- For lengths 1, ρ, 1 Theorem H has explicit angles only in the ranges listed there, which leave out ρ between 4.194 and 4.195, ρ < 0.1 and ρ > 4.8. For other teachers it gives no explicit bound on a. For teachers outside a narrow cone the set of lengths and angles with a local minimum of positive loss at every width is not determined here.
- For width 2, Theorem F gives the local minimum for small ρ. The value of ρ at which it disappears is numerical.
- For d ≥ 3, Theorems A and B, Proposition C and the lists of critical points in Theorem E are about rows in the teacher plane; Corollary D and the statement on local minima in Theorem E have no such condition. Critical points with rows outside this plane exist already for m = 2 ([1], Theorem 3.5) and are not covered.
- Theorem B starts at the collapsed saddle. The way from a small random initialization to this saddle is not covered here; for m = 2 it is treated in [1].
- The constants c and C in Theorem R are not explicit for a up to 0.13 and not optimized for a ≤ 10⁻¹⁷, so the general bounds are asymptotic statements. At small m a row can end on the axis opposite to the sign of its label. The value 0.13 comes from the proof and is not claimed to be optimal. Theorem R does not cover laws with mass near zero. Theorem S allows such mass only in a small share p of the labels, and its thresholds a₀ ≤ 10⁻¹⁷ and p₀ are not explicit. For a fixed p > 0 it bounds the barrier by a multiple of p² and gives no decay in m.
- Theorem A for the exact fit f_W = f* is proved in Lean, see below. The other theorems are written out in full and are not formalized.

## Lean

[`lean/`](lean/) is a Lean 4 project with the library `ReluTwoTeacher`, with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound), as listed in [`lean/axioms.txt`](lean/axioms.txt). It uses Lean v4.36.0-rc1 and Mathlib at revision d875a8de5222f62cf1c2fafc7984588adadc990a. Build with `lake exe cache get` and then `lake build` in `lean/`. No theorem is assumed.

- `Defs.lean`: teacher, student, loss, and critical points for rows in the plane, with input uniform on a circle. A critical point is defined by the gradient formula: E[R 1{w_i·x > 0} x] = 0 at every nonzero row, and for a zero row the one-sided first-order condition in every direction. That these are the derivatives of the loss is not part of the formalization.
- `Main.lean`: `theoremA`, for every width m. At a critical point with a zero row or with two nonparallel rows the student equals the teacher at every point of the plane. `critical_nonparallel` is the case of two nonparallel rows, `Angular.lean` has the case of a zero row (`zero_row`).
- `FanSwitch.lean` and `FanCases.lean`: `one_switch` shows that at a critical point with D ≠ 0 the rows lie on an arc shorter than π, and `fan_empty`, `fan_one` and `fan_two` exclude the three positions of the teacher neurons. The other modules contain the angular formulas, the gap lemmas and the inequalities.
- `NonVacuous.lean`: `orthogonal_critical` shows that the teacher itself satisfies all assumptions, `zero_student_not_critical` that the zero student is not critical, and `collapsed_critical`, `collapsed_parallel` and `collapsed_differs` that a critical point with all rows on the bisector differs from the teacher, so the assumption on the rows cannot be dropped.

Not formalized: the description of the splitting in Theorem A, and all other statements of this page.

## References

1. B. Li, M. Li, D. Wu, T. Wang. Gradient Descent on Two ReLU Neurons: Global Landscape and Bifurcation Dynamics. arXiv:2610.42118.
2. J. P. Zimmermann, A. Balakin, M. Grillo, G. Loho. Removing spurious minima for planar features by skip connections. arXiv:2610.01728.
3. K. Zhan, P. Li, L. Wu. Analyzing the Role of Permutation Invariance in Linear Mode Connectivity. AISTATS 2025, arXiv:2503.06001.
4. S. Łojasiewicz. Ensembles semi-analytiques. Institut des Hautes Études Scientifiques, 1965.
5. Y. Tian. An Analytical Formula of Population Gradient for Two-Layered ReLU Network and Its Applications in Convergence and Critical Point Analysis. ICML 2017, arXiv:1703.00560.
6. I. Safran, G. Yehudai, O. Shamir. The Effects of Mild Over-parameterization on the Optimization Landscape of Shallow ReLU Neural Networks. COLT 2021, arXiv:2006.01005.
7. J. Huang, B. Loureiro, S. Sarao Mannelli. Sharp description of local minima in the loss landscape of high-dimensional two-layer ReLU neural networks. ICML 2026, arXiv:2604.09412.
