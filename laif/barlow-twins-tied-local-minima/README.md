# Linear Barlow Twins with shared weights: when do local minima find the most correlated directions?

Written 26 Dec 2026, last changed 27 Dec 2026.

Barlow Twins [2] trains one encoder on two augmented views of the same data. For a linear encoder, [1] asks whether the trained weights span the directions of largest correlation between the views, a canonical correlation (CCA) subspace. That the best linear weights solve a CCA problem, also with shared weights when the views are related symmetrically, was derived in [3]. The untied and global cases are also discussed in [1], and the case of shared weights and local minima is stated as Conjecture D.11, with a proof that rests on a further matrix statement, Conjecture B.5. This page settles both.

- Conjecture D.11 is true as soon as the views have at least K + 1 positive canonical correlations, where K is the embedding dimension. This is the usual situation. The only case left out is exactly K positive correlations together with a local minimum of rank K − 1.
- In that remaining case it fails for every K ≥ 2 and every β in (0, 1): there are views with a local minimum of rank K − 1 that does not span a CCA subspace. For β ≥ 1 it is true in that case as well.
- Conjecture B.5 holds after sorting and a rotation inside groups of equal eigenvalues. Without these two changes it can fail.

**Setting.** X⁽¹⁾, X⁽²⁾ are two independent augmentations of one random datum in ℝ^D [1, eq. (27)], Σ = Var X⁽¹⁾ is invertible, and

    M = Σ^{−1/2} Cov(X⁽¹⁾, X⁽²⁾) Σ^{−1/2}.

M is positive semidefinite, and its eigenvalues are the canonical correlations, in [0, 1]. The encoder is z = Bᵀx with B ∈ ℝ^{D×K} and no zero column. The loss depends on correlations only, so the columns w_k of W = Σ^{1/2}B may be scaled to unit length. With C = WᵀMW it is

    ℓ(W) = Σ_k (1 − C_kk)² + β Σ_{k≠l} C_kl²,   β > 0.

Let S be the span of W and R its dimension. A **top-R subspace** is spanned by eigenvectors for the R largest eigenvalues of M. Conjecture D.11 says: if M has at least K positive eigenvalues, W is a local minimum, and the R correlations inside S are all positive, then S is a CCA subspace of rank R.

## Results

**Theorem 1 (when local minima are top-R subspaces).** Let W be a local minimum of ℓ.

(a) S is a top-R subspace if and only if it is invariant under M.

(b) This is the case if rank M ≥ 2 + min(K − 1, R).

(c) It is also the case if R = K and the correlations inside S are positive.

If rank M ≥ K, as in Conjecture D.11, then (b) and (c) cover rank M ≥ K + 1 for every R, and rank M = K for R = K and for R ≤ K − 2. What remains is rank M = K with R = K − 1.

**Theorem 2 (a local minimum that is not a CCA subspace).** Let D = K = 2, M = diag(9/10, 1/10), β = 1/3 and w_1 = w_2 = w = (√13, √3)/4. This W is a local minimum of ℓ, strict up to the scaling of the columns of B. It has rank 1 and correlation wᵀMw = 3/4, and w is not an eigenvector of M. Its loss is 1/2, against a global minimum of about 0.4606, so the example concerns local minima only.

**Proposition 3 (K = 2, R = 1).** If β ≥ 1 and wᵀMw > 0, every local minimum of rank 1 spans the top eigenvector. For every β in (0, 1) there is an M of rank 2 with a local minimum as in Theorem 2.

**Theorem 4 (every K).** Let K ≥ 2, β in (0, 1) and q = (K − 1)/(β + K − 1). Let the columns of W be the K vertices of a regular simplex, that is, unit vectors with sum 0 in S = ℝ^{K−1} × {0} ⊂ ℝ^K, and let

    M = [ qI  b ; bᵀ  d ],   b ∈ ℝ^{K−1} with bᵀw_k ≠ 0 for all k,   d > |b|²/q.

If b is small enough and d is close enough to |b|²/q, then M has rank K and eigenvalues in (0, 1), W is a local minimum of ℓ, the K − 1 correlations inside S are all equal to q > 0, and S is not a CCA subspace. The minimum is strict up to small rotations of the simplex inside S and the scaling of the columns of B.

**Theorem 5 (weights β ≥ 1).** Let β ≥ 1, K ≥ 2 and rank M = K, and let W be a local minimum of ℓ with R = K − 1 and positive correlations inside S. Then S is a top-(K − 1) subspace.

Together with Theorem 1, this gives the full answer to Conjecture D.11. It holds for every β ≥ 1, and for β in (0, 1) it holds except when rank M = K and R = K − 1, where Theorem 4 gives counterexamples for every K.

**Theorem 6 (raising all eigenvalues at once).** Let M be symmetric with eigenvalues λ*_1 ≥ ... ≥ λ*_D, and let V̄ ∈ ℝ^{D×K} have orthonormal columns with V̄ᵀMV̄ = diag(μ_1 ≥ ... ≥ μ_K). Then there are an orthogonal O that commutes with diag(μ) and an analytic path V(t), 0 ≤ t ≤ 1, of matrices with orthonormal columns, such that V(0) = V̄O, V(t)ᵀMV(t) is diagonal, every entry with μ_k < λ*_k increases strictly, and all other entries stay constant. One can take O = I unless some group of equal μ_k contains both entries with μ_k < λ*_k and entries with μ_k = λ*_k. In particular O = I if the μ_k are distinct.

Conjecture B.5 is this statement without the sorting and with O = I. Both changes are needed in general.

**Example 7.** (i) Let λ*_1 > λ*_2, K = 2 and V̄ = (v_2, v_1), the top two eigenvectors in the wrong order. No path as in Conjecture B.5 exists. (ii) Let M = diag(3, 2, 2, 1), K = 3, u = (e_1 + e_4)/√2 and V̄ = (e_2, e_3, u)(I − (2/3)11ᵀ). Then V̄ᵀMV̄ = 2I is sorted, and no continuous path that starts at V̄ keeps V(t)ᵀMV(t) diagonal and raises its first entry.

**Scope.** Linear encoders, population loss, shared weights. Theorems 2 and 4 concern local minima, not global ones.

## Proofs

### First and second order conditions

Let F be the K×K matrix with F_kk = 1 − C_kk and F_kl = −βC_kl. At a local minimum with unit columns [1, Appendix D.4],

    (S1)  M W F = W diag(L_k),   L_k = (1 − C_kk)C_kk − β Σ_{l≠k} C_kl².

For H with columns h_k orthogonal to w_k and Δ = HᵀMW + WᵀMH,

    (S2)  −2 tr(F HᵀMH) + Σ_k Δ_kk² + β Σ_{k≠l} Δ_kl² + 2 Σ_k L_k|h_k|² ≥ 0.

**Fact.** If for every k either L_k ≠ 0 or C_kk = 1, then S is invariant under M. If L_k ≠ 0, then w_k ∈ MS by (S1). If C_kk = 1, then Mw_k = w_k because the eigenvalues are at most 1, so again w_k ∈ MS. Hence S ⊆ MS, and dim MS ≤ dim S gives MS = S.

### Theorem 1

*(a)* A top-R subspace is invariant. Conversely, let S be invariant and not top-R. Then there are unit eigenvectors u ∈ S and v ⊥ S with eigenvalues μ < μ′, so μ′ > 0. Take H = vcᵀ with c ∈ ℝ^K. Since vᵀMW = μ′vᵀW = 0, Δ = 0, and (S2) gives Σ L_kc_k² ≥ μ′cᵀFc. With c = e_k this is L_k ≥ μ′(1 − C_kk) ≥ 0. Now let c = Wᵀu, which is nonzero as u ∈ S. Multiplying (S1) by uᵀ from the left and c from the right gives μ cᵀFc = Σ L_kc_k² =: Q. If C_kk = 1, then w_k is an eigenvector for the eigenvalue 1 and c_k = w_kᵀu = 0, as μ < 1. So some k has c_k ≠ 0 and L_k > 0, and Q > 0. Then μ > 0, cᵀFc = Q/μ and Q ≥ μ′Q/μ > Q, a contradiction.

*(b)* Fix k with C_kk < 1. The vectors w_k and Mw_l, l ≠ k, span a space of dimension at most 1 + min(K − 1, R). So the range of M contains a unit vector p orthogonal to all of them. Column k of (S1), multiplied by pᵀ, reads (1 − C_kk) pᵀMw_k = 0, so pᵀMw_l = 0 for all l. Then H = pe_kᵀ has Δ = 0, and (S2) gives L_k ≥ (1 − C_kk) pᵀMp > 0. So the Fact applies, and (a) finishes the proof. This is the perturbation used in [1, Lemma D.12], with the number of conditions counted.

*(c)* For R = K, positive correlations inside S mean that WᵀMW is nonsingular. If L_k = 0, then (S1) gives (WᵀMW)Fe_k = 0, so Fe_k = 0 and C_kk = 1. Use the Fact and (a). ∎

### Theorem 2 and Proposition 3

Let w_1 = w_2 = w and q = wᵀMw. Then W is stationary if (1 − q) = βq, that is q = 1/(1 + β), which is 3/4 here. In that case L_1 = L_2 = 0. For tangent vectors h_1, h_2 ⊥ w and s_i = h_iᵀMw, the second-order term of ℓ is

    4(s_1² + s_2²) + 2β(s_1 + s_2)² − 2(1 − q)(h_1 − h_2)ᵀM(h_1 − h_2).

For D = 2 it is diagonal in h_1 + h_2 and h_1 − h_2. The first direction is positive. In the direction (h, −h) with |h| = 1 it equals 8[(hᵀMw)² − (1 − q)hᵀMh] = 8[0.0975 − 0.0625] = 0.28 > 0. As a function of the two angles, the Hessian has the eigenvalues 26/25 and 7/25. The datum X⁰ ∼ N(0, M) with augmentation x ↦ x + N(0, I − M) has this M and Σ = I. The vanishing L_k show that the second part of [1, Lemma D.12], L_k > 0, needs an extra condition such as the one in Theorem 1(b).

*All β in (0, 1).* With π = λ_1 + λ_2 − q one has (hᵀMw)² = qπ − λ_1λ_2 and hᵀMh = π. So the condition is λ_2 < q < λ_1 and (2q − 1)(λ_1 + λ_2 − q) > λ_1λ_2. For β < 1, q > 1/2, and it holds for every λ_1 in (q, 1) and all small λ_2 > 0.

*β ≥ 1.* After a change of sign w_1 = w_2 = w, and L_1 = L_2 = q(1 − q − βq). If this is not zero, use the Fact and Theorem 1(a). Otherwise q = 1/(1 + β) ≤ 1/2, and (S2) with H = (h, −h), h ⊥ w, and the Cauchy-Schwarz inequality for M give

    (1 − q) hᵀMh ≤ (hᵀMw)² ≤ q hᵀMh.

If β > 1, then hᵀMh = 0 and Mh = 0 for all h ⊥ w, so w is an eigenvector, and (a) applies. If β = 1 and hᵀMh > 0 for some h, both are equalities, and equality in Cauchy-Schwarz for every h ⊥ w puts M^{1/2}h in the span of M^{1/2}w. Then M has rank 1, against rank M ≥ K = 2. ∎

### Theorem 4

*Stationary.* The simplex has w_k·w_l = −1/(K − 1) for k ≠ l and WWᵀ = (K/(K − 1))I on S. So C_kk = q and C_kl = −1/(β + K − 1), hence F = (1 − q)11ᵀ, WF = 0 and L_k = 0, and (S1) holds. This is true for every rotation of W inside S. So these rotations form a manifold 𝓞 of stationary points, and its tangent vectors lie in the kernel of the second-order form.

*The case d = |b|²/q.* Write a tangent vector as h_k = (a_k, t_k) with a_k ⊥ w_k in S. Put ã_k = a_k + t_k b/q ∈ S. Then h_kᵀMw_l = q ã_k·w_l, and the vector h = Σh_k has hᵀMh = q|Σã_k|². Let N be the K×K matrix N_kl = w_k·ã_l. Its columns sum to 0, and |N1|² = (K/(K − 1))|Σã_k|². As (1 − q)/q = β/(K − 1), the form in (S2) equals

    q² [ 4(1 − β) Σ_k N_kk² + β ( |Y|² − (2/K)|N1|² ) ],   Y = N + Nᵀ,

with the Frobenius norm |Y|. Here Y1 = N1 and 1ᵀY1 = 0. In an orthonormal basis that starts with 1/√K, the first row and the first column of the symmetric matrix Y each have squared norm |Y1|²/K, and their common entry is 0. So |Y|² ≥ (2/K)|Y1|², and the form is at least 4(1 − β)q² Σ_k N_kk² ≥ 0.

*Its kernel.* If the form vanishes, then N_kk = 0 for all k and equality holds for Y, so Y = 1gᵀ + g1ᵀ with Σg_k = 0. The diagonal gives 2g_k = 2N_kk = 0, so Y = 0 and N is skew. Also N_kk = t_k bᵀw_k/q, so t = 0. Then WᵀA is skew for A = (a_1, ..., a_K), and multiplying by W from the left and Wᵀ from the right shows that AWᵀ is skew on S, so A = ((K − 1)/K)(AWᵀ)W is a tangent vector of 𝓞. (Here A = AWᵀW(K − 1)/K uses A1 = 0, which holds as N1 = Y1 = 0.)

*The case d > |b|²/q.* The form changes by −2(1 − q)(d − |b|²/q)(Σt_k)². It is positive definite on a complement of the tangent space of 𝓞 for d = |b|²/q, so it still is for d close to |b|²/q, and it still vanishes on the tangent space. The loss is constant on 𝓞, all points of 𝓞 are stationary, and at W the second-order form is positive definite across 𝓞. By the Morse-Bott lemma the loss near W is at least its value at W, with equality only on 𝓞. (For K ≥ 3 this is a statement about W and its small rotations only. A rotation with bᵀw_k = 0 for some k gives a saddle with the same loss.)

*The matrix M.* Its determinant is q^{K−1}(d − |b|²/q) > 0, so rank M = K. For b and d small its eigenvalues are close to q and 0, so they lie in (0, 1). As b ≠ 0, S is not invariant under M, and Theorem 1(a) shows that it is not a CCA subspace. The datum X⁰ ∼ N(0, M) with augmentation x ↦ x + N(0, I − M) has this M and Σ = I. ∎

### Theorem 5

Let δ = β − 1 and suppose that S is not invariant under M. Theorem 1(a) then reduces the claim to a contradiction with (S2).

*Step 1 (reduction to D = K).*
Write M = [A B; Bᵀ D′] on S + S^⊥. A > 0 since rank C = K−1. The Schur complement D′ − BᵀA⁻¹B is positive semidefinite of rank 1, and B ≠ 0. A generic unit v in S^⊥ has Bv ≠ 0 and positive Schur value. Compress M to S + span(v): W is still a local minimum, the eigenvalues stay in [0,1], the rank is K. So let D = K, M = [A b; bᵀ d], b ≠ 0, d > d₀ := bᵀA⁻¹b, 0 < A ≤ 1. Put u₀ = A⁻¹b and x₀ = Wᵀb ≠ 0 (W has full rank on S). Let G = WᵀW, ker W = ker C = span(n).

(S1) splits into **AWF = WL** and **Fx₀ = 0**, L = diag(L_k). Also CF = GL.

*Step 2 (structure).*
*L ≥ 0 on columns orthogonal to u₀.* If w_k·u₀ = 0, H = (v − u₀)e_kᵀ is tangent with Δ = 0, and (S2) gives L_k|v − u₀|² ≥ (1−C_kk)(d − d₀) ≥ 0, strictly if C_kk < 1.

*x₀ is supported on Z.* 0 = CFx₀ = GLx₀, so L_k (x₀)_k = c₀ n_k. Let Z = {k : L_k = 0, C_kk < 1}, Y the rest. Z is nonempty by the Fact. For k in Z, WFe_k = 0, so Fe_k is a multiple of n, nonzero as F_kk > 0; so n_k ≠ 0, hence c₀ = 0. Thus (x₀)_k = 0 where L_k ≠ 0. If C_kk = 1, Mw_k = w_k and (x₀)_k = b·w_k = 0. So supp x₀ is in Z. As x₀ is orthogonal to n (x₀ in range Wᵀ) and n_k ≠ 0 on Z, z := |Z| ≥ 2.

*C and F.* By symmetry of F, F_lk = βγn_l n_k for k in Z and all l, with one γ > 0. So C_lk = −γn_l n_k (l ≠ k), and Cn = 0 gives, with N = |n|² and ρ = γN,

    C e_k = γ(N e_k − n_k n),  k in Z.

For β ≠ 1, comparing the two values of C_kk gives n_k² equal on Z; normalize n_k = 1 on Z (flip signs of columns). Then N = z + y, y = Σ_Y y_k, y_k = n_k², and **1/γ = N + δ**, ρ = N/(N+δ).

*Y.* C x₀ = ρx₀ (x₀ on Z, orthogonal to n), so u₀ = W x₀/ρ, d₀ = |x₀|²/ρ. Let k in Y.
- If C_kk = 1, then w_k is an eigenvector of A with eigenvalue 1, b·w_k = 0, so u₀·w_k = 0, L_k ≥ 0. But L_k = −β Σ_{l ≠ k} C_kl², so L_k = 0, C_kl = 0 for l ≠ k, and n_k = 0.
- If L_k ≠ 0: row k of CF = GL (transposed: LG = FC) at l in Z is
  L_k G_kl = γn_k n_l (βρ − 1 − δ C_kk). So G_kl = g_k n_l, and u₀·w_k = (Gx₀)_k/ρ = g_k n·x₀/ρ = 0. So L_k > 0.

In both cases G_kl = g_k n_l on Z (g_k = 0 in the first). Gn = 0 then gives G_ZZ n_Z = s₀ n_Z with s₀ = −Σ_Y g_k n_k.

*y = 0 or β = 1.* For β = 1, βρ − 1 = γN − 1 = 0 (from Ce_k and F_kk = βγn_k²), so g_k = 0 for all k, W n_Z = 0, n_Z is a multiple of n, and n = 0 on Y. So in both cases n = n_Z. Take H = v nᵀ, tangent. Δ = n x₀ᵀ + x₀ nᵀ, L n = 0, nᵀFn = βγN², and (S2) is

    2βN|x₀|² − 4δ Σ n_k² (x₀)_k² − 2d βγN² < 2βN|x₀|² − 2βN|x₀|² = 0,

as d > |x₀|²/(γN). Contradiction. **From now on β > 1 and y > 0.**

*Step 3 (three consequences of A ≤ 1).*
WLWᵀ = A·WFWᵀ is symmetric, so A commutes with WFWᵀ and with WLWᵀ, and L ≥ 0. So WFWᵀ − WLWᵀ = A⁻¹(1 − A)WLWᵀ ≥ 0, that is, cᵀFc ≥ cᵀ L c for all c orthogonal to n. For r in ℝ^Y take c = (−(n_Y·r)/z n_Z, r):

    (1)  rᵀ F_YY r − βγ(n_Y·r)² ≥ Σ L_k r_k².

Put e_k = C_kk/γ − (N−1), E = Σ_Y y_k e_k.
- r = e_k: 1 − C_kk ≥ βγy_k, so e_k ≤ β(1 − y_k) and E < βy.
- r = n_Y: n_Yᵀ F_YY n_Y = y − βγz y + δγ Σ y_k C_kk/γ = βγy² + δγE (use 1 − βρ = −δγ(N−1)). So with Λ = Σ_Y L_k y_k:  **0 ≤ Λ ≤ γδE.**
- C ≤ G (as A ≤ 1). On n_Y: γz y = n_YᵀC n_Y ≤ |W n_Y|² = |W n_Z|² = z s₀, so **s₀ ≥ γy**. On vectors on Z orthogonal to n_Z: **G_ZZ ≥ ρ**.

*Step 4 (test directions).*
Let U = span{w_k : k in Y}. It is A-invariant (range of WLWᵀ plus eigenvectors), of dimension K − z since only multiples of n are in ker W. T = U^⊥ in S is A-invariant of dimension z−1. For k in Z let w̄ = mean of w_l over Z and P_k = w_k − w̄. From Step 2, w_k = P_k + w̄ with w̄ = −W_Y n_Y/z in U, and P_k is in T: indeed P_kᵀAw_l = 0 for l in Y, and AU = U. Moreover P_kᵀAP_l = −ρ/z for k ≠ l and P_kᵀAP_k = ρ(1 − 1/z).

Take x in ℝ^Z, Σ x_k = 0, |x| = 1, u = Σ_Z x_l w_l/ρ in T. Then WᵀAu = x (extended by 0), u·w_k = 0 for k in Y, uᵀAu = 1/ρ, |u|² = θ/ρ² with θ = xᵀGx. For real κ let

    h_k = κ(1 + δ/z) u + (δκ/ρ) x_k P_k  (k in Z),    h_k = n_k u  (k in Y).

**Tangency.** Columns in Y are fine. For k in Z the condition may fail. Two changes repair it without increasing (S2):

(i) Add c_k(v − u₀) to h_k. M(v − u₀) = (d − d₀)v, so Δ is unchanged, L_k = 0, and (S2) changes by −2βγ(d − d₀)(Σ c_k)² ≤ 0. This repairs every k with u₀·w_k ≠ 0. Call the others bad; not all of Z is bad, since u₀ ≠ 0 is in T, which the P_k span.

(ii) Replace h_k by h_k + A^{−1/2} Ω A^{1/2} P_k, Ω skew on T. This adds a skew matrix to (w_kᵀAh_l) on Z, does not change Δ, and does not change Σ_Z h_k, which is all that enters tr(F HᵀMH) since F_kl = βγn_k n_l if k or l is in Z. So (S2) is unchanged. By linear algebra Ω can repair all bad k unless some μ supported on bad indices has Σ μ_k p_k p_kᵀ (p_k = A^{1/2} P_k) commuting with A on T and Σ μ_k w_k·h_k ≠ 0. Let 𝓜 be the space of the μ with the commuting property, and J the union of their supports (the support of a generic μ in 𝓜). Under the isometry e → Σ e_k p_k/√ρ from 𝟏^⊥ in ℝ^Z to T, Σ μ_k p_k p_kᵀ is ρ Π D_μ Π and A⁻¹ is G_ZZ/ρ (Π the projection to 𝟏^⊥). So G_ZZ commutes with Π D_μ Π, and preserves its kernel {x : D_μ x constant} = E₀ := {x in 𝟏^⊥ : x = 0 on J} (J ≠ Z). For x in E₀ and μ′ in 𝓜, w_k·h_k is a combination of (Gx)_k, x_k (P_k·P_k = 1 − s₀/z is the same for all k), both 0 on J. **So for every x in E₀ the repair works.** E₀ is not 0: Gx₀ vanishes on the bad set, so Gx₀ is in E₀. Hence z′ := z − |J| ≥ 2, dim E₀ = z′ − 1.

**Choice of x.** Choose x in E₀ with θ at most the average of G over E₀. With 𝟏′ the indicator of Z minus J, 𝟏′ᵀG 𝟏′ ≥ z′² s₀/z + ρz′(z − z′)/z by Step 3, so

    θ ≤ (z′ − 𝟏′ᵀG 𝟏′/z′)/(z′ − 1) ≤ (z′ − z′ s₀/z − ρ(z − z′)/z)/(z′ − 1),

and with s₀/ρ ≥ y/N, 1/ρ = 1 + δ/N, z = N − y:

    (2)  θ/ρ − 1 ≤ (z′/(z′ − 1)) β/N ≤ 2β/N.

*Step 5 (the value of the form).*
On Z, Δ has diagonal 2βκx_k and entries κ(x_k+x_l); Δ_kl = n_k x_l for k in Y, l in Z; 0 on Y × Y. With c = κ(z+2δ):
- Z × Z part of the Δ terms: 2βc²/(z+2δ) (as Σ_{k≠l}(x_k+x_l)² = 2(z−2));  Z × Y part: 2βy.
- Σ_Z Ah_k pairs to c x on Z, so |A^{1/2} Σ_Z h_k|² = c²/ρ and uᵀAΣ_Z h_k = c/ρ.
- −2tr(F HᵀMH) = −2βc²/N − 4βy c/N − (2/ρ)(βγy² + δγE).
- L term: 2Λ θ/ρ².

The sum is Φ = 2β [ c² (y−2δ)/(N(z+2δ)) − 2yc/N + yz/N ] + 2E′,  E′ = Λ θ/ρ² − δE/N.

*If y ≤ 2δ,* let c → infinity: Φ < 0, a contradiction.

*If y > 2δ,* take c = y(z+2δ)/(y−2δ), i.e. κ = y/(y−2δ). Then

    (3)  Φ = −4δβy/(y−2δ) + 2E′.

By Λ ≤ γδE, E ≥ 0 and (2), E′ ≤ (δE/N)(θ/ρ − 1) ≤ 2δβE/N² < 2δβ² y/N². So Φ < 0 as soon as β(y−2δ) ≤ N². Now (1+δ)(y−2δ) is at most y if y ≤ 2, and at most (y+2)²/8 if y > 2; both are below (z+y)² = N² as z ≥ 2. So Φ < 0, a contradiction to (S2). ∎

### Example 7

(i) Entry 1 starts at λ*_2 < λ*_1, so it must increase, and is above λ*_2 for t > 0. By Cauchy interlacing the smaller eigenvalue of V(t)ᵀMV(t) is at most λ*_2, so entry 2 is at most λ*_2 for t > 0. But entry 2 is continuous and starts at λ*_1 > λ*_2.

(ii) Here uᵀMu = 2 and uᵀMe_2 = uᵀMe_3 = 0. The targets are (3, 2, 2), so only entry 1 must increase. Let E = span(e_2, e_3) = ker(M − 2) and S(t) = span V(t), t > 0. Then column 2 or column 3 of V(t) lies in E:

- If E is not contained in S(t), then dim(S ∩ E) = 1, and S/(S ∩ E) is isomorphic to ℝ⁴/E, where M − 2 has one positive and one negative eigenvalue. So M − 2 restricted to S has one positive, one zero and one negative eigenvalue. Entry 1 is above 2, so exactly one of the entries 2 and 3 equals 2. If y = V(t)x spans S ∩ E, then My = 2y gives (V(t)ᵀMV(t))x = 2x, so x is a multiple of a unit vector e_j with j = 2 or 3.
- If E ⊆ S(t), the same argument gives x_1 = 0 for every y = V(t)x in E, so columns 2 and 3 span E.

Choose t_n → 0 with the same column j in E. As E is closed, column j of V̄ lies in E. But its u-component is −2/3. ∎

### Theorem 6

Let I = {k : μ_k < λ*_k}. A *block* J is a maximal set of indices with a common value μ, and m = |J|.

*Step 0 (inertia).* Let P = #{k : μ_k > μ} and n = #{j : λ*_j > μ}. Let V_⊥ complete V̄ to an orthonormal basis, G = V_⊥ᵀMV̄, H = V_⊥ᵀMV_⊥, E = span(e_k : k ∈ J), G_J = G restricted to E, g = rank G_J and N = ker G_J, so dim N = m − g. For x ∈ E, Gx = 0 exactly if V̄x is an eigenvector of M. The form M − μ on span(V̄e_k : k ∉ J) is diagonal and nonsingular with P positive entries, and not coupled to V̄E. By Haynsworth's inertia additivity n = P + n_+(Q), where on E ⊕ ℝ^{D−K}

    Q = [ 0  G_Jᵀ ; G_J  T ],   T = H − μ − Σ_{k∉J} (Ge_k)(Ge_k)ᵀ/(μ_k − μ).

(i) n_+(Q) ≥ g, since on {(x, εG_Jx) : x ∈ N^⊥ ∩ E} the form is 2ε|G_Jx|² + O(ε²|x|²) > 0 for small ε > 0. (ii) Let 𝓕 be the orthogonal complement of G_JE in ℝ^{D−K}. Then n_+(T on 𝓕) ≥ n_+(Q) − g: cut a maximal positive subspace of Q by the g conditions y ∈ 𝓕. On what is left the form is yᵀTy > 0, so y ≠ 0 there and the projection to y is injective. The set J ∩ I consists of the first p = min(m, n − P) indices of J.

*Step 1 (fixed columns).* If p < m, then p = n − P ≥ g, so dim N = m − g ≥ m − p. Choose a new orthonormal basis of E whose last m − p vectors lie in N. This is O on the block. If p = 0, then g = 0, all columns of the block are eigenvectors already, and no change is needed. If p = m, no change is needed either. Now all columns outside I are eigenvectors of M. Keep them constant and restrict M to their orthogonal complement. At any level μ, a removed column with a larger value lowers n and P by one each, and other removed columns change neither. So n − P is unchanged and at least the new block size. From now on I = {1, ..., K}, n − P ≥ m for every block, and by (ii) n_+(T_J on 𝓕_J) ≥ m − g = dim N_J.

*Step 2 (coordinates).* In the basis (V̄, V_⊥) put V = exp(Ω)[I; 0] with Ω = [A, −Yᵀ; Y, 0] and A skew. Write Λ = diag(μ). Then

    VᵀMV = Λ + 𝓛(Ω) + q(Ω) + O(|Ω|³),   𝓛(Ω) = ΛA − AΛ + GᵀY + YᵀG,
    q(Ω) = ½([𝓛(Ω), A] + 𝓝ᵀY + Yᵀ𝓝),   𝓝 = GA + HY − YΛ.

A symmetric X is orthogonal to the range of 𝓛 exactly if [X, Λ] = 0 and GX = 0, that is, if X is block diagonal with blocks supported on the N_J. So a symmetric matrix lies in the range of 𝓛 exactly if its compression to every N_J vanishes.

*Step 3 (first order).* For each J let Y_J vanish on E_J ∩ N_J^⊥ and map an orthonormal basis of N_J to τ_i^{−1/2}f_i, where the f_i are orthonormal eigenvectors of T_J on 𝓕_J with eigenvalues τ_i > 0. Enough of them exist by Step 1. Between different blocks put A_{JJ′} = −(GᵀY + YᵀG)_{JJ′}/(μ_J − μ_J′), which is skew, and A = 0 inside blocks. Inside blocks G_JᵀY_J = 0. So Ω_1 = (A, Y) lies in ker 𝓛. For (A, Y) in ker 𝓛, x ∈ N_J and y = Yx, the equation 𝓛x = 0 reads (Λ − μ)Ax + Gᵀy = 0, hence

    xᵀq x = yᵀ(H − μ)y + (Gᵀy)ᵀAx = yᵀ(H − μ)y − (Ax)ᵀ(Λ − μ)(Ax) = yᵀT_Jy.

So the compression of q to N_J is Y_JᵀT_JY_J, which is the identity at Ω_1.

*Step 4 (exact solution).* Put Ω = tw + t²z with w ∈ ker 𝓛 and z free. Then Ψ(t, w, z) = (VᵀMV − Λ)/t² = 𝓛(z) + q(w) + O(t) is analytic near t = 0. By Steps 2 and 3 there is z_1 with Ψ(0, Ω_1, z_1) = I. The derivative of Ψ in (w, z) there is onto the symmetric matrices: z covers the range of 𝓛, and changing Y_J by δ = ½Y_JX changes the compression to N_J by δᵀT_JY_J + Y_JᵀT_Jδ = X, for each J separately. By the analytic implicit function theorem there are analytic w(t), z(t) with Ψ = I near t = 0. So V(t)ᵀMV(t) = Λ + t²I on some [0, ε], and all entries rise at once by the same amount. Rescale t to [0, 1]. ∎

## Reproduce

`python sim/exact.py` checks Theorem 2 in exact arithmetic. `python sim/simplex.py` checks Theorem 4 for K = 2 to 6, also by minimizing from nearby starts. `python sim/large_weight.py` minimizes the loss for β between 1 and 5 with rank M = K and checks that every local minimum of rank K − 1 with positive correlations is a top-(K − 1) subspace. `python sim/path.py` computes the path of Theorem 6 in four cases. `python sim/minima.py` minimizes the loss from random starts for random M and tests Theorem 1(b). They need one core and about a minute, with numpy, scipy and sympy.

## References

1. J. Chapman, L. Wells, A. Lawry Aguila. Unconstrained Stochastic CCA: Unifying Multiview and Self-Supervised Learning. ICLR 2024, arXiv:2310.01012.
2. J. Zbontar, L. Jing, I. Misra, Y. LeCun, S. Deny. Barlow Twins: Self-Supervised Learning via Redundancy Reduction. ICML 2021, arXiv:2103.03230.
3. R. Balestriero, Y. LeCun. Contrastive and non-contrastive self-supervised learning recover global and local spectral embedding methods. NeurIPS 2022, arXiv:2205.11508.
