# Which rotation of a LeJEPA embedding shows the individual latents?

Written 28 Dec 2026.

Under the assumptions of [2], LeJEPA recovers the latent variables z of its world up to a rotation: the embedding is h = Qz with an unknown orthogonal matrix Q. DSReg [1] removes the rotation without retraining. It estimates the Jacobian of the observed variables x with respect to h at some anchor points and picks the rotation that makes these Jacobians sparsest. Its theorems concern the number of nonzero entries, while its experiments by default minimize a continuous substitute, the mean absolute entry (ℓ1). The authors note that the two can disagree and that ℓ1 sometimes returns a slightly mixed rotation. They also compare other substitutes and a thresholded count, and find that refining the ℓ1 solution by the count closes the remaining gap in their test.

This page says when that happens in a family of worlds, and studies a one-line change: over the anchors, take the **root mean square** (or the **standard deviation**) of each entry instead of the mean absolute value, then sum. The first is, up to a constant factor, the norm of the group lasso, used in [5] for a related problem.

    ℓ1:   Σ_{r,i} mean_a |(J_a R')_{ri}|      root mean square:  Σ_{r,i} ( mean_a (J_a R')²_{ri} )^{1/2}      standard deviation:  Σ_{r,i} sd_a (J_a R')_{ri}

J_a is the Jacobian at anchor a, r runs over observed variables, i over the columns, R over rotations. In code the change is `(W**2).mean(0).sqrt().sum()` or `W.std(0).sum()` for `W.abs().mean(0).sum()`.

- **ℓ1** can fail although every assumption of [1] holds. In the family of Theorem 1 the threshold is exact, and the wrong angle is the arctangent of a strength ratio.
- **Root mean square** finds every latent if, for each observed variable, the product of its derivatives with respect to any two different latents averages to zero over the anchors, unless two latents act equally strongly on every observed variable. Zero covariance is not enough when the derivatives have nonzero means (Theorem 2). Under the assumptions of [1] this condition can be tested before the rotation is known: certain matrices must commute (Proposition 3). Small correlations do no harm if every two latents are separated by enough observed variables that depend on one of them and not on the other (Theorem 4).
- **Standard deviation** does the same for sums of one-variable functions of independent latents (Proposition 6). It cannot see effects that are linear.
- **None is always best.** With effects that switch on and off, as with a ReLU, ℓ1 can be right where the root mean square is wrong (Proposition 5).

A small test with two latents, 20 observed variables f(z₁) + f(z₂), b variables f(z₁), and one variable each for z₁ and z₂ alone. z is standard normal, and the Jacobians are estimated at 200 anchors from 5000 samples with noise. Median over 5 repetitions of the angle between the rotation found and the truth, in degrees (45 is the worst possible; errors above 10 degrees in bold):

| f | b | ℓ1 | root mean square | standard deviation |
|---|---|---|---|---|
| absolute value | 5 | **45.0** | 0.1 | 0.0 |
| absolute value | 1 | **45.0** | 0.0 | 0.1 |
| absolute value | 0 | **45.0** | 0.1 | **39.1** |
| square | 5 | 0.3 | 0.1 | 0.1 |
| square | 1 | 0.8 | 0.1 | 0.1 |
| square | 0 | **14.1** | 0.1 | **15.0** |
| ReLU | 5 | 0.1 | 0.1 | 0.0 |
| ReLU | 1 | 0.1 | 0.2 | 0.1 |
| ReLU | 0 | 0.1 | **38.0** | **31.6** |
| tanh(2z) | 5 | 0.1 | 0.1 | 0.1 |
| tanh(2z) | 1 | 0.1 | **42.9** | 0.2 |
| tanh(2z) | 0 | 0.2 | **42.6** | **38.7** |

These worlds are built to separate the criteria. In several benchmarks of [1] ℓ1 is already near the ceiling. In others a gap remains, and for one of them (mean correlation 0.90 with exact Jacobians) [1] attributes it to the ℓ1 relaxation. Whether the change helps there was not tested.

**How to use it.** Compute the matrices H_r of Proposition 3. If they commute up to noise, use the root mean square. If only their centred versions, the covariance matrices of the b_r, commute, the standard deviation is the candidate, but this is safe only if A1 and A2 also hold for the derivatives minus their means. Commuting alone does not show that: linear effects vanish after centring, and in the rows "absolute value, b = 0" and "square, b = 0" the centred matrices commute and the criterion still fails. If neither commutes, these results give no reason to leave ℓ1, or the count of [1], which needs no such condition and tolerates noise [1, Theorem 3]. In small dimension it costs little to run all three: if the rotations found differ by more than order and signs, at most one of them is right. Agreement proves nothing. For gradient descent add a tiny constant under the square root. Unlike ℓ1, the other two are not averages over the anchors, so the unbiased anchor sampling of [1] does not carry over.

## Setting

z has a law on ℝᵈ, h(z) = Qz with Q orthogonal, and D(z) is the Jacobian of the p observed variables with respect to z, with E|D|² < ∞. Expectations may also be means over a finite set of anchors. A candidate rotation gives the matrix D(z)U with U = Q'R' orthogonal. It shows the individual latents if and only if U is a *signed permutation*. D_r is row r of D, and G_r = E[D_r'D_r]. A latent k is *active* in row r if (G_r)_kk > 0, and I_r is the set of these latents. The assumptions of [1] are

- (A1) no two latents are active in exactly the same rows;
- (A2) in no row do the active derivatives satisfy a linear relation with constant coefficients. Equivalently, G_r is positive definite on ℝ^{I_r}.

F(U) = Σ_r Σ_i ((U'G_rU)_ii)^{1/2} is the root mean square criterion, L(U) = E Σ_{r,i} |(DU)_ri| the ℓ1 criterion. All criteria here take one and the same value at all signed permutations.

## Results

**Theorem 1 (when ℓ1 fails).** Let d = 2 and let z₁, z₂ be independent and symmetric without atoms. Take observed variables α_r(|z₁| + ρ|z₂|), with 0 < ρ ≤ 1 and A = Σα_r, α_r > 0, and variables βz₁ and γz₂, at least one of each, with B the sum of all |β| and |γ|, all nonzero. Then x determines z, and A1 and A2 hold. Put ω = (1 + ρ²)^{1/2}. The minimizers of ℓ1 are exactly the signed permutations if

    A (1 + ρ)(ω − 1) < B (1 + ρ − ω),

and if ">" holds, every minimizer has the angle arctan ρ to the nearest signed permutation. For ρ = 1 the condition is A < B/√2. The root mean square is correct for all A and B.

**Theorem 2 (root mean square).** Let all G_r be diagonal, that is, E[D_rk D_rl] = 0 for all r and k ≠ l (a condition on products, not on covariances). Then U minimizes F if and only if each column of U is supported on latents with the same energies (G_r)_kk in every row r. So all minimizers are signed permutations if and only if no two latents have the same energies in all rows. In general, groups of latents with equal energies are recovered as groups and all others individually.

This does not need A1. Two latents may be active in the same rows, if their strengths differ in one of them.

**Proposition 3 (a test before the rotation is known).** Let H_r = E[b_r'b_r] with b_r row r of the Jacobian with respect to h. Under A1 and A2, all G_r are diagonal if and only if H_rH_s = H_sH_r for all r and s. Moreover |(G_s)_kl| ≤ max_r ‖H_rH_s − H_sH_r‖/λ_r for all k ≠ l, with the maximum over nonzero H_r and λ_r the smallest nonzero eigenvalue of H_r.

**Theorem 4 (small correlations and noise).** Write a_rk = ((G_r)_kk)^{1/2}, ā_r = max_k a_rk, and κ_r for the norm of the matrix of correlations E[D_rkD_rl]/(a_rk a_rl), k ≠ l in I_r, with zeros on the diagonal. Let σ be the minimum over pairs k ≠ l of Σ_r min{a_rj : j ∈ I_r}, summed over the rows in which exactly one of k, l is active.

(a) If 11 d^{3/2} Σ_r κ_r ā_r < σ, all minimizers of F are signed permutations.

(b) Let all expectations be means over m anchors, and let the Jacobians there be known with errors Δ_r in row r (an m × d matrix), η_r = |Δ_r|_F/√m, and ε = √d Σ_r (κ_r (Σ_k a_rk²)^{1/2} + 2η_r). If ε < σ/8, then for every minimizer U of the criterion with the noisy Jacobians there is a signed permutation such that all entries of U outside it are at most 3.42 ε/σ.

So the error grows at most linearly with the noise, although the square root is not smooth at the zero entries. The constants are far from sharp.

**Proposition 5 (where the root mean square is worse).** Let z be standard normal in ℝ². Take s variables max(z₁, 0) + max(z₂, 0) and variables βz₁ and γz₂ as in Theorem 1. ℓ1 is correct for all s and B. The root mean square is correct if and only if s < cB with c = (√2 − 1)/(√2 − (√1.5 + √0.5)/√2) = 8.5957...

The reason: the two derivatives are 0 or 1, so their product has a positive mean. ℓ1 profits from anchors at which only one latent acts, and second moments do not see them.

**Proposition 6 (standard deviation).** Let x_r = Σ_i φ_ri(z_i) with independent z_i that have densities, φ_ri locally absolutely continuous, and φ_ri'(z_i) square integrable. All minimizers of the standard deviation criterion are signed permutations if and only if no two latents have the same variances Var φ_ri'(z_i) in all rows r. In particular at most one latent may act on x only through affine functions.

**Proposition 7 (adding orthogonality does not always help).** [1, Appendix B] asks which latents are recovered by the contrast of independent mechanism analysis [3], c(U) = E[½ Σ_i log (U'MU)_ii − ½ log det M] with M = D'D, and by a term that penalizes both non-orthogonal columns and shared support. We take the sum with ℓ1 as such a term. Take s variables |z₁| + |z₂| and variables βz₁, γz₂ as in Theorem 1 with |β|, |γ| ≤ 1. If s > B/√2, then for every λ ≥ 0 the criterion ℓ1 + λc is smaller at 45 degrees than at the truth, while the root mean square alone is correct.

If the columns of D(z) are orthogonal and nonzero for almost every z, the contrast alone is correct if and only if no two columns have equal length almost everywhere. This is the classical uniqueness condition of joint diagonalization, given in [1] for that method.

## Proofs

**Theorem 1.** Reflections and swaps of the columns allow the angle t ∈ [0, π/4], since the two derivatives of a shared row are α_r(e₁, ρe₂) with independent fair signs. Write C = cos t, S = sin t. A row that sees one latent with strength β contributes |β|(C + S). As E|e₁x + e₂y| = max(|x|, |y|), a shared row contributes α_r[max(C, ρS) + max(S, ρC)]. So L = A(1 + ρ)C + B(C + S) for tan t ≤ ρ and L = (A + B)(C + S) beyond. The second piece increases strictly, the first is strictly concave. Hence the minimum is at t = 0 or t = arctan ρ and nowhere else, and comparing the two values gives the condition. The matrices G_r are diagonal, and a row with one latent distinguishes the energies, so Theorem 2 applies to the root mean square. ∎

**Theorem 2.** The numbers P_ki = U_ki² form a doubly stochastic matrix, and (U'G_rU)_ii = Σ_k P_ki g_rk with g_rk = (G_r)_kk. The square root is strictly concave on [0, ∞), so (Σ_k P_ki g_rk)^{1/2} ≥ Σ_k P_ki g_rk^{1/2}. The sum over i and r is F(U) ≥ F(I), with equality if and only if for all r and i the numbers g_rk agree on {k : U_ki ≠ 0}. If all groups of equal latents are single, every column has one nonzero entry. Columns supported in a group K are orthonormal in ℝᴷ, so there are at most |K| of them, and as all d columns are distributed over the groups, exactly |K|. If a group has two elements, a rotation by 45 degrees inside it is a minimizer. ∎

This is the usual concavity argument for joint diagonalization. Any strictly concave function can replace the square root. For −t² it gives joint diagonalization of the G_r, which is smooth but has no analogue of Theorem 4 (a): if d = 2, one row has G₁₁ ≠ G₂₂ and G₁₂ ≠ 0 and all others see one latent only, the derivative of Σ_r Σ_i (U'G_rU)_ii² at the truth is a nonzero multiple of G₁₂(G₁₁ − G₂₂), so the truth is not optimal, however many rows of the second kind there are.

**Proposition 3.** H_r = QG_rQ', so commutators have equal norms in both coordinates, and diagonal matrices commute. Let k ≠ l. By A1 some row r contains one of them, say k, and not the other. Then G_r e_l = 0, so (G_rG_s − G_sG_r)e_l = G_rG_s e_l. By A2, G_r acts on ℝ^{I_r} with smallest eigenvalue λ_r and vanishes on its complement, so |G_rG_s e_l| ≥ λ_r |(G_s)_kl|. ∎

**Theorem 4.** Let N_r(U) = Σ_i (Σ_k P_ki a_rk²)^{1/2} and F₀ = Σ_r N_r, the criterion without correlations.

*Growth of F₀.* Let e_i = 1 − max_k P_ki, let τ be the largest |U_ki| that is not the chosen largest entry of its column i, q_ri = Σ_{k ∈ I_r} P_ki, and μ_r = min{a_rj : j ∈ I_r}. As Σ_i P_ki = 1, F₀(U) − F₀(I) = Σ_{r,i} δ_ri with δ_ri = (Σ_k P_ki a_rk²)^{1/2} − Σ_k P_ki a_rk. By the Cauchy-Schwarz inequality Σ_k P_ki a_rk ≤ q_ri^{1/2}(Σ_k P_ki a_rk²)^{1/2}, so

    (1) δ_ri ≥ q_ri^{1/2}(1 − q_ri^{1/2}) μ_r ≥ ½ μ_r q_ri(1 − q_ri).

Here 2q_ri(1 − q_ri) is the sum of P_ki P_li over ordered pairs (k, l) separated by row r, so summing over r

    (2) F₀(U) − F₀(I) ≥ (σ/4) Σ_i (1 − Σ_k P_ki²) ≥ (σ/4) Σ_i e_i.

If all e_i < ½, the largest entry of each column i is in a unique row k(i), and i ↦ k(i) is injective because the rows of P sum to 1. Then

    (3) F₀(U) − F₀(I) ≥ (1 − 1/√2) σ τ.

To see this let τ = |U_li|, l ≠ k(i), and let r separate l and k(i). If l ∈ I_r and k(i) ∉ I_r, then τ² ≤ q_ri < ½ and (1) gives δ_ri ≥ (1 − 1/√2)μ_rτ. If k(i) ∈ I_r and l ∉ I_r, use Σ_j q_rj = |I_r| = #{j : k(j) ∈ I_r}: the sum of q_rj over j with k(j) ∉ I_r equals the sum of 1 − q_rj over the other j, which is at least 1 − q_ri ≥ τ². All these q_rj are below ½, so by (1) Σ_j δ_rj ≥ (1 − 1/√2)μ_r Σ_j q_rj^{1/2} ≥ (1 − 1/√2)μ_rτ. Sum over the rows that separate l and k(i).

*Part (b).* With t_r = Σ_k a_rk², u'G_ru lies between (1 − κ_r)₊ and 1 + κ_r times Σ_k a_rk²u_k². So the criterion F with exact Jacobians satisfies F(U) ≥ Σ_r (1 − κ_r)N_r(U), and F(I) = F₀(I). The errors enter through norms of m-vectors, |(D_r + Δ_r)u| and |D_ru| differ by at most |Δ_ru|, and Σ_i |Δ_ru_i| ≤ √d |Δ_r|_F, so the noisy criterion differs from F by at most √d Σ_r η_r. As N_r ≤ (d t_r)^{1/2}, a minimizer U of the noisy criterion has F₀(U) − F₀(I) ≤ ε. By (2) all e_i ≤ 4ε/σ < ½, and (3) gives τ ≤ ε/((1 − 1/√2)σ) ≤ 3.42 ε/σ.

*Part (a).* Let F(U) ≤ F(I). As in (b) without noise, F₀(U) − F₀(I) ≤ Σ_r κ_r(d t_r)^{1/2} ≤ d Σ_r κ_rā_r < σ/8, so all e_i < ½. Relabel so that k(i) = i. Fix r and i, let u be column i, v the same column with entry i set to 0, x = Σ_k a_rk²u_k², y = u'G_ru − x and w = (Σ_k a_rk²v_k²)^{1/2} ≤ ā_r e_i^{1/2}. If i ∉ I_r, then |y| ≤ κ_rw² and x = w². If i ∈ I_r, then |y| ≤ 2κ_r|u_i|a_ri w + κ_rw² and x^{1/2} ≥ max(|u_i|a_ri, w). So |(x + y)^{1/2} − x^{1/2}| ≤ |y|/x^{1/2} ≤ 3κ_rw in both cases (and 0 if x = 0). As e_i^{1/2} ≤ (d − 1)^{1/2}τ, the sum over i gives |F(U) − F₀(U)| ≤ 3d^{3/2}τ Σ_r κ_rā_r ≤ (3/11)στ. With (3), F(U) − F(I) ≥ (0.292 − 0.273)στ, which is positive unless τ = 0. ∎

**Proposition 5.** A1 and A2 hold and x determines z. The derivatives of a shared row are (1, 1), (1, 0), (0, 1), (0, 0) with probability ¼ each. For ℓ1 and t ∈ [0, π/4] a shared row contributes ¼[2C + 2(C + S)] = C + S/2, and the same for −t. This is concave with the values 1 at 0 and 1.06 at 45 degrees, so it is smallest at 0 only, and so is B(C + S). For the root mean square G_r has diagonal ½ and off-diagonal ¼. With v = |sin 2t| the criterion is (s/√2)[(1 + v/2)^{1/2} + (1 − v/2)^{1/2}] + B(1 + v)^{1/2}, strictly concave in v ∈ [0, 1], so its minimum is at v = 0 or v = 1 only. Comparing the values gives s(√2 − (√1.5 + √0.5)/√2) < B(√2 − 1). ∎

**Proposition 6.** D_ri = φ_ri'(z_i) are independent over i, so the covariance matrix of row r is diagonal with the entries Var φ_ri'(z_i). The criterion is F with the covariance matrices in place of G_r, and Theorem 2 applies. ∎

**Proposition 7.** Let b₁ and b₂ be the sums of the squares of the β and of the γ. M has the diagonal s + b₁, s + b₂ and the off-diagonal entries ±s. At the truth the product of the diagonal entries is (s + b₁)(s + b₂), at 45 degrees it is (s + (b₁ + b₂)/2)² − s² for either sign, and the second minus the first is ((b₁ − b₂)/2)² − s². As the strengths are at most 1, |b₁ − b₂| < B < √2 s, so c is smaller at 45 degrees. By the proof of Theorem 1 so is ℓ1. The root mean square is correct by Theorem 1. For orthogonal columns c ≥ 0 by Hadamard's inequality, with equality if and only if U'MU is diagonal almost everywhere. Then the columns of D in the support of a column of U have equal length almost everywhere. Conversely, if two columns of D have equal length almost everywhere, rotating them by 45 degrees leaves c = 0. ∎

## Scope

All statements assume h = Qz exactly, and those on correctness concern global minimizers over rotations. How well an optimizer finds them, and how well h = Qz holds for a trained encoder, is not treated. Nothing here was run on trained encoders or on the benchmarks of [1]. The test of Proposition 3 relies on A1 and A2. Without them matrices H_r that do not commute still rule out diagonal G_r, but commuting ones do not confirm them: if z is standard normal, a rotated world gives the same x and h, and its G_r are in general not diagonal. To evaluate ε/σ from estimated Jacobians at the rotation found, first set the small columns of each row to zero and count them in η_r, since otherwise every latent is active everywhere and σ = 0. A small value then shows that all optima lie near this rotation, within the bound of Theorem 4, not that it is the true one.

**Earlier work.** The support criterion, its guarantee under A1 and A2, its version for noisy Jacobians, and the observation that ℓ1 can return a mixed rotation are from [1]. The matrices G_r, their positivity under A2, and the use of row-wise Gram matrices of the estimated Jacobians as a diagnostic that does not depend on the rotation are also in [1], there to detect cancellations. [1] further proposes, as an untested baseline, joint diagonalization of the matrices J_a'J_a over the anchors. The matrices H_r here are formed per observed variable instead. The root mean square criterion is, up to a constant factor, a group lasso norm, with one group per observed variable and column that runs over the anchors. [5, Theorems 3.1 and B.5] show, for the weight matrices of infinitely many prediction tasks in place of Jacobians, that the number of nonzero groups identifies the latents among all invertible linear maps, under conditions related to A1 and A2. The group lasso is used there as a tractable substitute for this number, without a guarantee of its own. For rotations, Theorems 2 and 4 give conditions under which the substitute is correct.

Sparsity of the Jacobian, measured by its support, has been used before to make nonlinear independent component analysis identifiable [4, Theorem 1] and to remove a rotation of Gaussianized sources [4, Theorem 3]. Orthogonality of its columns is used in [3], and [6, Proposition 1] shows that it identifies independent latents, at most one of them Gaussian, under a regularity condition and a further condition on how the column directions of any two models in the class vary relative to each other. Orthogonality is a different condition from the one in Theorem 2: orthogonal columns mean that the products of derivatives sum to zero over the observed variables at every z, while in Theorem 2 they average to zero over z for every single observed variable. [7, Theorem 3.2] needs neither sparsity nor orthogonality: it maximizes the volume of the Jacobian under an ℓ1 bound on its rows, for observed variables that are influenced in sufficiently different ways. For weights that change along a tree of environments, [8, Proposition 3.7] shows that counting the nonzero entries of these changes removes every invertible linear map except permutations and scalings, if each change affects at most one latent and every latent changes at least once.

## Lean

Theorems 1, 2 and 4 and Propositions 3, 5, 6 and 7 are proved in Lean 4 with Mathlib (folder `lean/`). The simulation and its table, the remarks and the advice under "How to use it" are not in Lean.

| Statement | Lean |
|---|---|
| Setting, A2 as positive definiteness | `A2_iff` |
| Theorem 1, x determines z, A1, A2 | `abs_assumptions` |
| Theorem 1, ℓ1 correct | `l1_correct` |
| Theorem 1, ℓ1 fails, angle arctan ρ | `l1_fails` |
| Theorem 1, condition for ρ = 1 | `condition_one` |
| Theorem 1, root mean square | `abs_rms_correct` |
| Theorem 2, minimizers, correctness, groups | `rms_minimizer_iff`, `rms_correct_iff`, `rms_groups` |
| Proposition 3, test and bound | `diagonal_iff_commute`, `offdiag_le` |
| Theorem 4 (a) | `rms_robust` |
| Theorem 4 (b) | `rms_noisy` |
| Proposition 5, value of c | `relu_world`, `reluConst_bounds` |
| Proposition 6, last sentence | `sd_correct_iff`, `sd_affine` |
| All signed permutations give the same value of ℓ1, of the standard deviation and of the contrast | `l1_signed`, `sd_signed`, `contrast_signed` |
| Proposition 7, ℓ1 plus contrast | `contrast_harms` |
| Proposition 7, contrast alone, orthogonal columns | `contrast_correct_iff`, `contrast_minimizer_iff` |

How the Lean statements read:
- z has any probability law, and means over m anchors are the uniform law on m points (`integral_anchors`). In Theorems 2 and 4 and Proposition 3 the Jacobian is any square integrable matrix function, and in the second paragraph of Proposition 7 any measurable one. Elsewhere it is the derivative of x where that exists, which is almost everywhere. The Jacobian with respect to h = Qz is D(z)Q' (`jac_rotated`).
- A rotation is an orthogonal matrix, with determinant 1 or −1, as under "Setting".
- The angle in Theorem 1 is the largest angle between matching columns, minimized over all signed permutations. The theorem also says that a minimizer exists.
- The norms in Proposition 3 and in the definition of κ_r are operator norms.
- The contrast in Proposition 7 is an expectation with values in [0, ∞], with −log 0 = ∞ where det M = 0. Its integrand is at least 0 for every rotation (`contrastAt_nonneg`).
- For d = 1 there are no pairs of latents, σ is 0 in Lean, and Theorem 4 says nothing.
- In Theorem 4 (b) the signs of the large entries of U agree with those of the signed permutation as well.

`lean/LatentRotation/Instances.lean` has worlds that satisfy the assumptions of each result (`instance_*`), with standard normal latents, or fixed Jacobians for Theorem 4. For Theorem 1 with ρ = 3/4 these are one world in which ℓ1 is correct and one in which it fails, for Proposition 5 with B = 2 they are the case s = 18, in which only ℓ1 is correct, and s = 17, in which the root mean square is correct (and ℓ1 too, by `relu_world`). `lean/axioms.txt` lists the axioms of the named theorems: only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce

`python sim/check.py` checks the thresholds and angles of Theorem 1 and Proposition 5, tests Theorem 2 on random tables, and prints the table above. It needs numpy and takes about half a minute on one core.

`cd lean && lake exe cache get && lake build` checks the Lean files.

## References

1. DSReg: provably recovering individual world latents without reconstruction. arXiv:2610.09457.
2. When does LeJEPA learn a world model? arXiv:2605.26379.
3. Independent mechanism analysis, a new concept? arXiv:2106.05200.
4. On the identifiability of nonlinear ICA: sparsity and beyond. arXiv:2206.07751.
5. Synergies between disentanglement and sparsity: generalization and identifiability in multi-task learning. arXiv:2211.14666.
6. Unsupervised disentanglement without compromises: how functional orthogonality enforces identifiability. arXiv:2606.21385.
7. Diverse influence component analysis: a geometric approach to nonlinear mixture identifiability. arXiv:2510.17040.
8. Sparsity regularization via tree-structured environments for disentangled representations. arXiv:2405.20482.
