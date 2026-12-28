# Proofs

## 0. Setting

L ≥ 2, widths n_0, …, n_L ≥ 1, k = n_{L−1}. Data X ∈ R^{n_0×N}, Y ∈ R^{n_L×N}. Weights W = (W_1, …, W_L), W_l ∈ R^{n_l×n_{l−1}}. Activities Z = (Z_1, …, Z_{L−1}), Z_l ∈ R^{n_l×N}, with Z_0 = X and Z_L = Y fixed. Errors ε_l = Z_l − W_l Z_{l−1}. The energy is E(W, Z) = ½ Σ_{l=1}^{L} |ε_l|² (Frobenius norm), and the equilibrated energy is F(W) = min_Z E(W, Z). A constant factor such as 1/N changes nothing below.

For fixed W, E is a quadratic function of Z. Its quadratic part vanishes only if Z_1 = 0, Z_2 = W_2 Z_1 = 0, and so on. So E is strictly convex in Z, the minimizer Z*(W) is unique and smooth in W, and F is smooth.

A critical point W of F is a *strict saddle* if the Hessian of F has a negative eigenvalue. A *non-strict saddle* is a critical point that is not a local minimum and whose Hessian is positive semidefinite.

Notation: A = YᵀY. T ⊂ R^N is the row space of X. A subspace S ⊂ R^N is *invariant* if AS ⊂ S; then S and S^⊥ are spanned by right singular vectors of Y (with singular value 0 allowed). σ_1 ≥ σ_2 ≥ … are the singular values of Y, with σ_i = 0 for i > rank Y. P_U is the orthogonal projection onto U. For an invariant S ≠ 0, σ_min(S) = min |Yv| over unit vectors v ∈ S. S is *leading* if |Yd| ≤ σ_min(S) for all unit d ∈ S^⊥.

**Lemma 0.** W is critical for F iff (W, Z*(W)) is critical for E. The second-order form of F at a critical W is the minimum over U of the second-order form of E in the direction (V, U). So F has a negative direction at W iff E has one at (W, Z*(W)).

Proof. E is strictly convex in Z with invertible Z-Hessian; this is the Schur complement of the Hessian of E. ∎

## 1. Critical points

**Theorem 1.** Let Z = W_{L−1}⋯W_1 X and R = Y − W_L Z. Then W is critical for F iff R Zᵀ = 0 and W_Lᵀ R = 0. In this case Z*_l = W_l⋯W_1 X for l < L, all hidden errors vanish and F(W) = ½|R|².

Proof. The equilibrium conditions are ε_l = W_{l+1}ᵀ ε_{l+1} for 1 ≤ l ≤ L−1, and the conditions for the weights are ε_l Z_{l−1}ᵀ = 0 for 1 ≤ l ≤ L. Insert Z_{L−1} = W_{L−1}Z_{L−2} + ε_{L−1} into ε_L Z_{L−1}ᵀ = 0 and multiply by W_Lᵀ from the left. With W_Lᵀ ε_L = ε_{L−1} this gives ε_{L−1}Z_{L−2}ᵀW_{L−1}ᵀ + ε_{L−1}ε_{L−1}ᵀ = 0. The first term vanishes, so ε_{L−1} = 0, and then ε_l = 0 for all l < L. Hence Z_{L−1} = Z, ε_L = R, and the remaining conditions are R Zᵀ = 0 and W_Lᵀ R = 0. Conversely, if both hold, the activities W_l⋯W_1 X with ε_L = R satisfy all conditions. ∎

**Lemma 2 (infimum).** inf F = ½ Σ_{i>k} σ_i², for every X and all widths.

Proof. E ≥ ½|Y − W_L Z_{L−1}|², and W_L Z_{L−1} has rank at most k, so the lower bound is the theorem on best low-rank approximation. For the upper bound let BC be a best approximation of Y of rank at most k with C ∈ R^{k×N}. Take W_L = B/t, all other weights 0, Z_{L−1} = tC and all other activities 0. Then F ≤ ½|Y − BC|² + ½t²|C|², and t → 0. ∎

**Lemma 3 (invariance).** Let W be critical, let S be the row space of Z and P = P_S. Then W_L Z = YP, R = Y(I − P), and S is contained in T. If rank Z = k, then W_L = YZ⁺ and S is invariant. Conversely, if W_1, …, W_{L−1} are such that Z has rank k and its row space S is invariant, then W_L = YZ⁺ gives a critical point.

Proof. R Zᵀ = 0 means RP = 0, and W_L Z P = W_L Z, so W_L Z = YP. If rank Z = k, then ZZ⁺ = I and W_L = YZ⁺. From W_Lᵀ R = 0 we get P Yᵀ R = Zᵀ W_Lᵀ R = 0, that is PA(I − P) = 0. Since A is symmetric, S is invariant. The converse is the same computation backwards. ∎

## 2. The second-order form

At a critical point, put W + tV and Z* + tU, with U_0 = 0 and U_L = 0. Then ε_l(t) = ε_l + t a_l − t² V_l U_{l−1} with a_l = U_l − V_l Z_{l−1} − W_l U_{l−1}. Hidden errors vanish, so the coefficient of t² in E is

 Q(V, U) = ½ Σ_{l=1}^{L} |a_l|² − ⟨R, V_L U_{L−1}⟩, with a_L = −(V_L Z + W_L U_{L−1}).  (1)

**Theorem 4 (rank below k).** Every critical point with rank Z < k is a strict saddle or satisfies R = 0, which is a global minimum with F = 0.

Proof. Let R ≠ 0. Take a unit vector v with vᵀZ = 0 and vectors u, d with uᵀRd > 0. Let U_{L−1} = v dᵀ, V_L = s u vᵀ, and all other directions 0. Then V_L Z = 0, and Q = ½|v dᵀ|² + ½|W_L v dᵀ|² − s uᵀRd, which is negative for large s. ∎

**Theorem 5 (rank k).** Let W be critical with rank Z = k and row space S. Let A_l = W_{L−1}⋯W_{l+1} for 1 ≤ l ≤ L−1 (A_{L−1} = I), K = Σ_{l=1}^{L−1} A_l A_lᵀ and G = P_S Zᵀ K^{−1} Z P_S, a positive definite form on S. Then the Hessian of F is positive semidefinite iff the operator

 M = A|_S ⊗ I + G ⊗ P_{T^⊥} − I ⊗ A|_{S^⊥} on S ⊗ S^⊥

is positive semidefinite. (T^⊥ ⊂ S^⊥.)

Proof. Write U = U_{L−1} and split its rows: U = U_S + U_1 + U_2 along S, T ∩ S^⊥ and T^⊥.

*Hidden cost.* For given U, minimize ½ Σ_{l<L} |a_l|² over V_1, …, V_{L−1}, U_1, …, U_{L−2}. The rows of V_l Z_{l−1} lie in T. Unrolling U_l = W_l U_{l−1} + V_l Z_{l−1} + a_l gives U = Σ_{l<L} A_l (V_l Z_{l−1} + a_l). Restricted to T^⊥ this is U_2 = Σ A_l a_l P_{T^⊥}, and the least cost of this is ½ tr(U_2ᵀ K^{−1} U_2). Restricted to T, the cost 0 is possible: Z = A_1 W_1 X has rank k, so A_1 is onto R^k, and U_l = W_l⋯W_2 V_1 X with a suitable V_1 gives every matrix with rows in T. Since |a_l|² ≥ |a_l P_{T^⊥}|² and the constraint is linear, both solutions can be added, and the least hidden cost is ½ tr(U_2ᵀ K^{−1} U_2).

*Output.* Put U′ = U_1 + U_2. Since RP_S = 0, ⟨R, V_L U⟩ = ⟨R, V_L U′⟩. Also |a_L|² = |V_L Z + W_L U_S|² + |W_L U′|². Put H = V_L Z + W_L U_S; for each U_S the map V_L ↦ H is a bijection onto the matrices with rows in S, and V_L = (H − W_L U_S) Z⁺. Since W_Lᵀ R = 0, ⟨R, V_L U′⟩ = ⟨R, H Z⁺ U′⟩. So with B = Z⁺ U′, an N×N matrix with column space in S and row space in S^⊥ (Z⁺ maps R^k bijectively to S, so every such B occurs), and W_L U′ = Y Z⁺ U′ = YB, U′ = ZB,

 min Q = min_H ½|H|² − ⟨R, HB⟩ + ½|YB|² + ½ tr((ZBP_{T^⊥})ᵀ K^{−1} (ZBP_{T^⊥})).

The minimum over H (rows in S; RBᵀ has rows in S) is −½|RBᵀ|² = −½|YBᵀ|², since the rows of B lie in S^⊥, where R = Y. So the minimum is ½⟨B, M B⟩. ∎

**Corollary 6.** Let W be critical with rank Z = k and row space S. (a) If S is leading, W is a global minimum. (b) If there is a unit vector d ∈ T ∩ S^⊥ with |Yd| > σ_min(S), W is a strict saddle.

Proof. (a) F(W) = ½|Y(I − P_S)|² = ½ Σ_{i>k} σ_i² for a leading S of dimension k, which is inf F. (b) Take B = v dᵀ with a unit v ∈ S, |Yv| = σ_min(S). Then ⟨B, MB⟩ = σ_min(S)² − |Yd|² < 0. ∎

## 3. When all saddles are strict

**Theorem 7.** In each of the following cases, for all depths L ≥ 2 and all widths, every critical point of F is a global minimum or a strict saddle:

(a) Y = CX for some matrix C; in particular if X has rank N;
(b) for all (X, Y) outside a set of Lebesgue measure zero, for each choice of n_0, n_L and N.

If N > n_0, then for almost all (X, Y) every critical point is a strict saddle, F has no local minimum, and the infimum ½ Σ_{i>k} σ_i² is not attained.

Proof. Critical points with rank Z < k are covered by Theorem 4. Let rank Z = k.

(a) The rows of Y lie in T, so Y vanishes on T^⊥, and A maps T into T. Suppose S is not leading. Then some unit d ∈ S^⊥ has |Yd| > σ_min(S). Its component d_1 in T satisfies Yd_1 = Yd, so d_1 ≠ 0, and |d_1| ≤ 1, and d_1 ∈ S^⊥ because d and P_{T^⊥}d are orthogonal to S ⊂ T. After normalization d_1 satisfies Corollary 6(b).

(b) If N ≤ n_0, almost every X has rank N, and (a) applies. Let N > n_0. For almost every Y the positive singular values are distinct, so there are finitely many lines of right singular vectors with positive singular value. For almost every X the space T, spanned by n_0 < N vectors, contains none of these lines, and YXᵀ ≠ 0. Let S ⊂ T be invariant of dimension k. S is spanned by right singular vectors, so all of them have singular value 0 and YP_S = 0. Hence σ_min(S) = 0. Since YXᵀ ≠ 0, there is x ∈ T with Yx ≠ 0; then d = (I − P_S)x ∈ T ∩ S^⊥ has Yd = Yx ≠ 0, and Corollary 6(b) applies. So W is a strict saddle.

For the last statement, the only other critical points are those with R = 0 in Theorem 4. Then Y = W_L Z has its rows in T, which is false for almost all (X, Y) if N > n_0. A local minimum would be a critical point that is not a strict saddle. ∎

## 4. The exact condition on the data

Call an invariant subspace S ⊂ T of dimension k a *trap* if it is not leading and, with λ = σ_min(S)²,

 |Yd|² ≤ λ for all unit d ∈ T ∩ S^⊥, with equality only if Ad = λd.

**Theorem 8.** (a) If n_l < k for some l < L, or if there is no trap, then every critical point of F is a global minimum or a strict saddle. (b) If n_l ≥ k for all l < L and there is a trap, then F has local minima that are not global, and it has non-strict saddles.

Proof of (a). Critical points with rank Z < k are covered by Theorem 4, and rank Z = k needs n_l ≥ k for all l < L. Let rank Z = k with row space S, not leading and not a trap. If |Yd|² > λ for a unit d ∈ T ∩ S^⊥, use Corollary 6(b). Otherwise the maximum of |Yd|² over unit d ∈ T ∩ S^⊥ is λ, and it is attained at some d with w = Ad − λd ≠ 0. Since d is a maximizer, the projection of Ad onto T ∩ S^⊥ is λd, and Ad ∈ S^⊥, so w ∈ T^⊥. Take a unit v ∈ S with Av = λv and B = v(d + sw)ᵀ. Then

 ⟨B, MB⟩ = λ(1 + s²|w|²) + s²|w|² vᵀGv − (λ + 2s|w|² + s²|Yw|²) = −2s|w|² + O(s²),

which is negative for small s > 0. So W is a strict saddle.

Proof of (b). Let S be a trap. Choose W_1, …, W_{L−1} such that Z has rank k and row space S. (Let W_1 X have k rows that form a basis of S and zero rows otherwise, and let the other W_l pass these k rows on.) Put W_L = YZ⁺. By Lemma 3 this is critical. Replace W_1 by mW_1 and W_L by W_L/m for m > 0. The point stays critical with the same S and the same value of F, K does not change, and G is multiplied by m². Write M(m).

*The kernel that does not depend on m.* Let S_λ = {v ∈ S : Av = λv} and D = {d ∈ T ∩ S^⊥ : Ad = λd}. On S_λ ⊗ D the operator M(m) is 0. Let 𝓑 be the orthogonal complement of S_λ ⊗ D in S ⊗ S^⊥; M(m) maps it to itself. Split 𝓑 into 𝓑_1 = 𝓑 ∩ (S ⊗ (T ∩ S^⊥)) and 𝓑_2 = S ⊗ T^⊥. On 𝓑_1 the form of M(m) is that of A|_S ⊗ I − I ⊗ (A compressed to T ∩ S^⊥). The eigenvalues of A|_S are at least λ with eigenspace S_λ for λ, and those of the compression are at most λ with eigenspace D for λ, by the definition of a trap. So the form is positive definite on 𝓑_1. The mixed terms between 𝓑_1 and 𝓑_2 do not depend on m, and on 𝓑_2 the form is that of m² G ⊗ I plus a fixed operator. So M(m) is positive definite on 𝓑 for large m.

*Threshold.* For m → 0, M(m) tends to A|_S ⊗ I − I ⊗ A|_{S^⊥}, which has a negative direction, since S is not leading. The form of M(m) is non-decreasing in m. Let m_0 be the infimum of all m for which M(m) is positive definite on 𝓑. Then m_0 > 0, and M(m_0) is positive semidefinite and has a kernel vector B ≠ 0 in 𝓑. Here BP_{T^⊥} ≠ 0, because the form is positive definite on 𝓑_1. So ⟨B, M(m)B⟩ is strictly increasing in m, and M(m) has a negative eigenvalue for every m < m_0.

*Non-strict saddle.* At m_0 the Hessian of F is positive semidefinite. The points with m < m_0 close to m_0 have the same value of F and are strict saddles, so every neighbourhood of the point m_0 contains points with a smaller value. So the point m_0 is not a local minimum. (The decrease is visible in the third order: the derivative of ⟨B, M(m)B⟩ in m is positive at m_0, and both tangent directions lie in the kernel of the Hessian, so the third derivative of F is negative in a direction of the kernel.)

*Local minimum.* Let m > m_0. Let 𝒢 be the set of the subspaces S′ = (S ∩ S_λ^⊥) ⊕ S″ with S″ ⊂ S_λ ⊕ D and dim S″ = dim S_λ. Each S′ ∈ 𝒢 is an invariant subspace of T, and |Y(I − P_{S′})|² = tr A − tr(AP_{S′}) is the same for all of them. Let C be the set of all (W_1, …, W_L) near the point for which the row space of Z is in 𝒢 and W_L = YZ⁺. By Lemma 3 all points of C are critical, and F is constant on C. The map from (W_1, …, W_{L−1}) to Z is onto the k×N matrices with rows in T to first order (vary W_1; A_1 is onto), so the map to the row space, a point of the Grassmannian of k-dimensional subspaces of T, is a submersion near the point. 𝒢 is a submanifold of this Grassmannian, whose tangent space at S consists of the maps S → T ∩ S^⊥ that vanish on S ∩ S_λ^⊥ and map S_λ to D. So C is a manifold. Its tangent space consists of the V for which B = Z⁺ (Σ_{l<L} A_l V_l Z_{l−1}) P_{S^⊥} lies in S_λ ⊗ D, and V_L is determined by the others.

The Hessian vanishes on the tangent space of C. Conversely, let V be in the kernel of the Hessian and take the minimizing U. Then Q(V, U) = 0. By the proof of Theorem 5, Q(V, U) ≥ ½⟨B, MB⟩ ≥ 0 with B = Z⁺U′, so ⟨B, MB⟩ = 0, B ∈ S_λ ⊗ D, and equality holds in each minimization. In particular the rows of U′ lie in T, so the hidden cost is 0, all a_l with l < L vanish and U = Σ_{l<L} A_l V_l Z_{l−1}, and H is the unique minimizer, which determines V_L. So V has the first property above, and the kernel has at most the dimension of C. Hence the kernel is the tangent space of C. A positive semidefinite Hessian whose kernel is the tangent space of a manifold of critical points gives a local minimum. Since S is not leading and has dimension k, the value ½|Y(I − P_S)|² is larger than inf F. ∎

**Example 9.** (a) L = 2, widths 1, 1, 1, N = 2, X = (1, 0), Y = (0, 1), W_1 = m > 0, W_2 = 0. Here T = S is the first axis, σ_min(S) = 0, d = e_2 with |Yd| = 1, K = 1, G = m², and M = m² − 1. F(W) = ½(1 + W_1²W_2²)/(1 + W_2²), all points (m, 0) have F = ½, and inf F = 0. The point is a strict saddle for m < 1, a non-strict saddle for m = 1 and a local minimum that is not global for m > 1.

(b) L = 2, widths 1, 1, 2, N = 2, X = (1, 0), Y = diag(1, 2), W_1 = m, W_2 = (1/m, 0)ᵀ. Here T = S is the first axis, σ_min(S) = 1, d = e_2 with |Yd| = 2, K = 1, G = m², and M = 1 + m² − 4. All points have F = 2, and inf F = ½. The point is a strict saddle for m² < 3, a non-strict saddle for m² = 3 and a local minimum that is not global for m² > 3.

**Example 10 (as many input as output dimensions, whitened inputs).** L = 2, k = 1, X = ((1, 0, 0), (0, ¼, √15/4)), Y = ((1, 0, 0), (0, 2, 0)), W_1 = (m, 0), W_2 = (1/m, 0)ᵀ. Here XXᵀ = I, YXᵀ has full rank, S is the first axis and T ∩ S^⊥ is spanned by d = (0, ¼, √15/4) with |Yd|² = ¼ < 1. So S is a trap. On T^⊥, spanned by e = (0, √15/4, −¼), |Ye|² = 15/4 and dᵀAe = √15/4. M is the matrix ((¾, −√15/4), (−√15/4, m² − 11/4)), which is positive semidefinite iff m² ≥ 4. So m = 2 is a non-strict saddle, and every m > 2 is a local minimum that is not global.
