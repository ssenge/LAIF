# Smooth stationary densities at fast random switching under the weak Hörmander condition

Numbers in square brackets refer to the list at the end. Labels: PROVED (written proof here, using quoted results where named), COMPUTED (floating point, no part of a proof), OPEN.

| Statement | Status |
|---|---|
| Proposition A: one word of flows is a submersion near a whole compact set | PROVED |
| Theorem 1: Conjecture 2.9 of [1] | PROVED, using the remaining part of the proof of Theorem 2.8 of [1] |
| Theorem 2: the required speed grows at most linearly in k | PROVED, using the construction of the stopping time in [1] |
| Proposition 4: an example whose density is not C^∞ at any speed | PROVED |

## 0. Setting

**The process.** E = {1,...,n}, n >= 2. v_1,...,v_n are C^∞ vector fields on R^d with compact support, φ^i_t is the flow of v_i. M ⊂ R^d is compact and forward invariant under all φ^i. I_t is a Markov chain on E with rate matrix Q, and X' = v_{I}(X). 𝒬 is the set of rate matrices whose off-diagonal entries are all positive. For λ > 0 the matrix λQ describes the same chain run λ times faster.

**Brackets.** [v,w] = (Dw)v − (Dv)w. V_0 = {v_1,...,v_n} and V_{m+1} = V_m ∪ {[v,w] : v ∈ V_0, w ∈ V_m}. The *weak Hörmander condition* holds at x if the vectors of all V_m(x) together span R^d. The *1-Hörmander condition* holds at x if V_1(x) spans R^d (at most one bracket).

**Standing assumption S** ([1]). Some accessible point satisfies the weak condition. (Accessible: every neighbourhood of the point can be reached from every point of M by following the flows.) Under S the process has a unique stationary law for every Q ∈ 𝒬, and it has a density π^Q on M × E; this is known, see the references in [1].

**Averaging.** ϖ^Q is the stationary law of the chain, v̄^Q = Σ_i ϖ^Q(i)v_i, φ̄^Q its flow, and K^Q = ∩_{t>=0} φ̄^Q_t(M) its global attractor. All three are the same for Q and λQ.

**Function space.** C^k_0(int M): C^k functions on int M whose derivatives of order <= k tend to 0 at the boundary.

**The source.** [1], p. 6:

> "Theorem 2.8. We assume that assumption S holds, and that Q0 is non-empty. Then for every 0 ⩽ k < ∞ there exists a locally bounded function Λk : Q0 → [0, ∞) such that π^{λQ} ∈ C^k_0(int(M) × E) whenever Q ∈ Q0 and λ ⩾ Λk(Q)."

Here Q0 is the set of Q ∈ 𝒬 for which the 1-Hörmander condition holds at every x ∈ K^Q.

> "Conjecture 2.9. In the assumption of theorem 2.8, the 1-Hörmander condition can be replaced with the weak Hörmander condition."

[1], p. 25, Remark 5.2, says that the 1-Hörmander condition "is used only to establish the existence of U, ξ, ϵ > 0 and δ > 0 satisfying part 1 of proposition 5.1", and conjectures that the weak condition is enough for that part.

Let 𝒬_w = {Q ∈ 𝒬 : the weak Hörmander condition holds at every x ∈ K^Q}.

**Theorem 1.** Assume S and 𝒬_w ≠ ∅. For every integer k >= 0 there is a locally bounded function Λ_k : 𝒬_w → [0,∞) such that π^{λQ} ∈ C^k_0(int M × E) whenever Q ∈ 𝒬_w and λ >= Λ_k(Q).

**Theorem 2.** One can take Λ_k(Q) = (1+k)A(Q) with a locally bounded A : 𝒬_w → [0,∞) that does not depend on k.

**When the weak condition gives more.** V_1 contains, up to sign, at most n(n+1)/2 different fields. So if d > n(n+1)/2, the 1-Hörmander condition fails at every point and Theorem 2.8 of [1] is empty. For two fields this happens from d = 4 on. Linear flows v_± = Ax ± b with all eigenvalues of A in the left half-plane and b, Ab, ..., A^{d−1}b linearly independent satisfy the weak condition at every point. For these linear flows sharper results, with explicit thresholds, are already known [3], [4]. Theorems 1 and 2 also apply to smooth nonlinear perturbations that are small in C^{d−1} on M, if d >= 2. Choose M as a large ball in a Euclidean norm for which A contracts, so that the fields point strictly inward, and cut the fields off outside a neighbourhood of M. The field (v_+ − v_−)/2 and its repeated brackets with v_+, which are b, Ab, ..., A^{d−1}b up to sign for the linear flows, still span at each point of M after the perturbation, M stays forward invariant, and the flow of the perturbed v_+ still contracts M to a fixed point, which is accessible.

## 1. One word that works near a whole compact set

For a word ξ = (ξ_1,...,ξ_ℓ) with ξ_j ≠ ξ_{j+1} put Φ^ξ(x,t) = φ^{ξ_ℓ}_{t_ℓ} ∘ ... ∘ φ^{ξ_1}_{t_1}(x). A *submersion* at t is a map whose derivative with respect to t is onto.

**Proposition A.** Let K ⊂ R^d be compact and let the weak condition hold at every point of K. Then there are a compact neighbourhood N of K, a word ξ with ξ_j ≠ ξ_{j+1}, an open ball B whose closure lies in (0,∞)^ℓ, and c_0 > 0 such that for every x ∈ N the map t ↦ Φ^ξ(x,t) is a submersion at every point of

U = {cs : s ∈ B, 0 < c < c_0}.

If brackets of length <= r span at each point of K, one may take ℓ <= rD with D = Σ_{m<=r} (1/m) Σ_{e|m} μ(e) n^{m/e} (μ is the Möbius function).

### 1.1 A uniform number of brackets
Write v_J = [v_{j_1},[v_{j_2},...,v_{j_m}]] and |J| = m. At each x ∈ K finitely many v_J span R^d, and they still span near x. A finite cover gives r and a compact neighbourhood N of K such that the v_J with |J| <= r span R^d at each point of N. By compactness there is σ > 0 such that for each x ∈ N some d of these vectors have a determinant of absolute value >= σ.

### 1.2 The columns, pulled back to the starting point
Put Ψ_j = φ^{ξ_j}_{t_j} ∘ ... ∘ φ^{ξ_1}_{t_1}, and Ψ^*w = (DΨ)^{-1} w∘Ψ for a diffeomorphism Ψ. The chain rule gives

(D_xΦ^ξ)^{-1} ∂_{t_j}Φ^ξ (x,t) = (Ψ_j^* v_{ξ_j})(x) = (Ψ_{j−1}^* v_{ξ_j})(x) =: W_j(t)(x),

because the flow of a field preserves this field. So Φ^ξ(x,·) is a submersion at t if and only if the W_j(t)(x) span R^d. We have d/dt (φ^v_t)^*w = (φ^v_t)^*[v,w], and Ψ_{j−1}^* = (φ^{ξ_1}_{t_1})^* ... (φ^{ξ_{j−1}}_{t_{j−1}})^*. Taylor's formula in t (W_j is smooth in (t,x) and N is compact) gives

W_j(t)(x) = Σ_{|m| <= r−1} (t^m/m!) ((ad v_{ξ_1})^{m_1} ... (ad v_{ξ_{j−1}})^{m_{j−1}} v_{ξ_j})(x) + R_j(t,x),  |R_j| <= C|t|^r for |t| <= 1, x ∈ N.  (1)

### 1.3 The same question in a finite-dimensional algebra
Let L be the free Lie algebra on X_1,...,X_n, L_m its part of degree m, and g = ⊕_{m<=r} L_m, with brackets of degree > r set to 0. Its dimension is D, and it is spanned by the nested brackets X_J, |J| <= r. For s ∈ R^ℓ put

w_j(s) = e^{s_1 ad X_{ξ_1}} ... e^{s_{j−1} ad X_{ξ_{j−1}}} X_{ξ_j} ∈ g  (finite sums).

**Lemma A.** There are a word ξ with ξ_j ≠ ξ_{j+1} and ℓ <= rD, and a point s_0 ∈ (0,∞)^ℓ, such that the w_j(s_0) span g.

*Proof.* Equal neighbouring letters can be merged, adding their times, without changing the span, since e^{u ad X}X = X. So arbitrary words may be used. Let ρ be the largest rank of the family w_j(s) over s > 0, and suppose ρ < D. Take s > 0 where rank ρ is attained. Put S = span{w_j(s)} and a = e^{s_1 ad X_{ξ_1}} ... e^{s_ℓ ad X_{ξ_ℓ}}, an automorphism of g. Suppose that no extension of ξ by at most r letters has a larger maximal rank. Then for all m <= r, all letters i_1,...,i_m and all u_1,...,u_{m−1} > 0,

a e^{u_1 ad X_{i_1}} ... e^{u_{m−1} ad X_{i_{m−1}}} X_{i_m} ∈ S,

because this vector and the w_j(s) are columns of the extended word, whose rank is at most ρ, while S already has dimension ρ. The left side is a polynomial in u, so all its coefficients lie in S. The coefficient of u_1...u_{m−1} is aX_J with J = (i_1,...,i_m). The X_J span g, hence ag ⊂ S and ρ = D, a contradiction. So at most r further letters raise the maximal rank by at least 1. Start with the empty word. ∎

By continuity the w_j(s) span g for all s in the closure of an open ball B around s_0, with closure in (0,∞)^ℓ. Using the right inverse Wᵀ(WWᵀ)^{-1} of the matrix W of the w_j(s), one gets continuous bounded functions a^J_j on this closure with

X_J = Σ_j a^J_j(s) w_j(s),  |J| <= r.  (2)

### 1.4 Scaling and transfer to the fields
For c > 0 the map δ_c = c^m on L_m is an automorphism of g. A term of w_j with |m| factors s has degree |m|+1, so δ_c w_j(s) = c w_j(cs). Applying δ_c to (2) gives

X_J = c^{1−|J|} Σ_j a^J_j(s) w_j(cs).  (3)

Let L → {vector fields} be the Lie homomorphism with X_i ↦ v_i, and let θ be its restriction to the subspace ⊕_{m<=r} L_m. θ is only a linear map on g, not a homomorphism, and no more is needed: the sum in (1) equals θ(w_j(t))(x), since both sides keep exactly the terms of degree <= r. So (1) and (3) give, for x ∈ N, s ∈ B and small c,

v_J(x) = c^{1−|J|} Σ_j a^J_j(s) W_j(cs)(x) + O(c^{1−|J|+r}),

and 1 − |J| + r >= 1. The error is therefore O(c), uniformly in x ∈ N and s ∈ B. For each x take the d brackets with determinant >= σ in absolute value: up to O(c) they lie in the span of the W_j(cs)(x). There is c_0, independent of x and s, such that for c < c_0 the perturbed vectors still have a non-zero determinant. Then the W_j(cs)(x) span R^d. ∎

**Remark (manifolds).** For fixed x all vectors above lie in one tangent space. A finite cover by charts gives the same proposition for compact subsets K of a manifold, in particular for K = M if M is a compact manifold.

## 2. Proof of Theorem 1

Fix Q* ∈ 𝒬_w and apply Proposition A with K = K^{Q*}. Choose δ > 0 such that the 10δ-neighbourhood B(K^{Q*},10δ) lies in N, then ε > 0 with ε sup_j ||v_j||_∞ <= δ, then decrease c_0 until Σt_j < ε on U. This gives part 1 of Proposition 5.1 of [1], which asks for the following:
- (5.60): Φ^ξ(x,·) is a submersion on U for all x ∈ B(K^{Q*},10δ). This is Proposition A.
- (5.61): lim inf_{c→0} Leb((1/c)U ∩ {t > 0, Σt_j < ε}) > 0. For c <= 1 we have (1/c)U ⊃ U, and U is open, non-empty and contained in {Σt_j < ε}.
- Leb(∂U) = 0. U is convex, since θc_1s_1 + (1−θ)c_2s_2 = c̄s̄ with c̄ = θc_1 + (1−θ)c_2 and s̄ ∈ B a convex combination of s_1, s_2. The boundary of a convex set has measure 0.

Part 2 of Proposition 5.1 (the averaged flow brings M into the δ-neighbourhood of K^{Q*} after a time T, for all Q in an open cone C ∋ Q*) is proved in [1] without a bracket condition. The rest of the proof of Theorem 2.8 in [1] uses only Proposition 5.1. **Quoted from [1]:** hence there are an open cone C ∋ Q* and a locally bounded function Λ on C such that π^{λQ} ∈ C^k_0(int M × E) for Q ∈ C and λ >= Λ(Q).

To get one function on 𝒬_w, put

Λ_k(Q) = 1 + inf{b >= 0 : π^{λQ} ∈ C^k_0(int M × E) for all λ > 0 with λ >= b}.

The infimum is finite, and near each Q* it is at most the local bound of Λ, so Λ_k is locally bounded. If λ >= Λ_k(Q), then λ is larger than some b in the set, so π^{λQ} ∈ C^k_0. (The summand 1 is needed because the infimum need not belong to the set.) ∎

**Remarks.**
1. The times t_j are not normalised to a fixed sum, so a stronger ("parabolic") bracket condition is not needed.
2. **What follows from [2] alone together with Proposition A.** [2] treats a compact manifold M and rates αa_ij with fixed a_ij > 0. Its Theorem 4.15 assumes the 1-bracket condition at every point of M and gives, for C^{k+1} fields, C^k densities for α >= α*, where α* may depend on k. Its Proposition 4.17 needs only a word and a non-empty open set U with (1/α)U ⊂ U for α >= 1 on which the word is a submersion for all x ∈ M. Proposition A with K = M supplies both. So if the weak condition holds at every point of M, the conclusion of Theorem 4.15 follows at once from Proposition 4.17 of [2]. By Section 4.5 of [2] its results also hold if M is a compact connected submanifold of full dimension with non-empty boundary and all fields point strictly inward on ∂M; this covers the perturbed linear flows of Section 0. Theorem 1 above asks for the weak condition only on K^Q and gives a bound that is locally uniform in Q.

## 3. Proof of Theorem 2

In [1] the failure probability of one attempt has to be below a number that is exponentially small in k (γ in (5.79)), and it is estimated through a variance bound. Exponential estimates give the linear growth.

Let β = max_i sup_M(−div v_i), L = max(0, max_i sup_M λ_max(−(Dv_i + Dv_iᵀ)/2)) and κ_k = β + kL. Here β >= 0: M has positive volume, since it carries a density, and the flows map M into itself, so the volume cannot grow and ∫_M div v_i <= 0. Hence κ_k >= 0.

### 3.1 Growth of densities along a path
**Lemma B.** For each path of I and each ρ ∈ C^k_0(int M), the density ρ_t of X_t started from ρ satisfies ||ρ_t||_{C^k} <= C_k(1+t)^{N_k} e^{κ_k t} ||ρ||_{C^k}, with C_k and N_k independent of the path and of the rates.

*Proof.* Extend ρ by 0; the extension is C^k. For fixed t let y_u = y_u(x), 0 <= u <= t, solve dy/du = −v_{I_{t−u}}(y), y_0 = x. Then ρ_t(x) = J_t(x)ρ(y_t(x)) with J_t = exp(−∫_0^t div v_{I_{t−u}}(y_u)du). If y_t(x) ∉ M, then ρ_t = 0 near x. If y_t(x) ∈ M, then y_u ∈ M for all u <= t by forward invariance, so at such x:
- J_t <= e^{βt}.
- The linear equation z' = −Dv_{I_{t−u}}(y_u)z satisfies (|z|²)' <= 2L|z|², so its solution operator from time u to time t has norm <= e^{L(t−u)}. In particular |Dy_t| <= e^{Lt}.
- |D^m y_t| <= C_m(1+t)^{N_m}e^{mLt} for 1 <= m <= k. For m >= 2 the function D^m y solves the linear equation with start value 0 and a source that is a sum of terms D^jv(y)[D^{m_1}y,...,D^{m_j}y] with j >= 2 and Σm_i = m. By induction the source is at most C(1+u)^N e^{mLu}, and ∫_0^t e^{L(t−u)}(1+u)^N e^{mLu}du <= (1+t)^{N+1}e^{mLt}.
- In the same way |D^m log J_t| <= C_m(1+t)^{N}e^{mLt}.

The product and chain rules give the claim: every term of D^kρ_t contains J_t and derivatives of y_t and log J_t of total order at most k. ∎

### 3.2 What is taken from [1]
Fix Q* ∈ 𝒬_w and take δ, ε, T, C, ξ, U as in Section 2. **None of them depends on k.** Put H = T + ε. The good stopping time τ of [1, Def. 5.4] works in rounds of length H:
- On the first part, of length T, the path of I must have the property Ξ: it carries every x ∈ M into B(K^{Q*},2δ).
- On the second part, of length ε, the word ξ must occur, with holding times in U, followed by a jump. The first such occurrence is accepted with a probability p that is a smooth function of the holding times. The probabilities are given by a "good family": finitely many smooth functions p_i with compact support in open sets U_i and values in [0,1).
- If both succeed, τ is the time of that jump; otherwise the next round starts.

**Quoted from [1]** (Propositions 3.3 and 3.9, Lemmas 3.6, 3.16, 3.17, and pp. 26-28): if E τ < ∞, the process observed at τ has a stationary law ϱ with a smooth density in C^∞_0(int M × E), and π^Q = ϱG/E_ϱ[τ], where G(z,·) = E_z∫_0^τ 1{(X_t,I_t) ∈ ·}dt. By the proof of Proposition 3.14 of [1], with its Lemma 3.18 replaced by Lemma B, ϱG has a C^k_0 density as soon as E_i∫_0^τ C_k(1+t)^{N_k}e^{κ_kt}dt < ∞ for all i ∈ E. This holds if

E_i[e^{κτ}] < ∞ for all i, with κ = κ_k + 1.  (4)

The constants C_k and N_k decide nothing here: only finiteness matters, and k enters only through κ_k.

### 3.3 One round fails with exponentially small probability
**Claim.** Let 𝒦 ⊂ C be a compact neighbourhood of Q*. There are C_* >= 1, c_* > 0 and λ_0, independent of k, such that for all Q ∈ 𝒦 and λ >= λ_0 and the rates λQ a good family can be chosen with

P(a round fails | the past before this round) <= C_* e^{−c_*λ}.  (5)

*First part.* Let f = 1_{{j}} and let V solve QV = f − ϖ^Q(f), normalised by Σ_iV(i) = 0. V is bounded uniformly for Q ∈ 𝒦. Then

M_t = λ^{-1}(V(I_t) − V(I_0)) − ∫_0^t (f(I_s) − ϖ^Q(f))ds

is a martingale for the rates λQ. Its jumps are at most C_1/λ, and its predictable quadratic variation is at most C_2t/λ, because jumps come at rate O(λ) and have squares O(λ^{-2}). For |θ| <= λ/C_1 the process exp(θM_t − θ²C_2t/λ) is a supermartingale, since e^x − 1 − x <= x² for |x| <= 1. The maximal inequality for ±M gives P(sup_{t<=T}|M_t| > η) <= 2exp(−θη + θ²C_2T/λ). With θ = λ min(η/(2C_2T), 1/C_1) the exponent is at most −θη/2, so the probability is at most 2e^{−c(η)λ}. Hence, for λ >= C_1/η and outside an event of probability at most 2n e^{−c(η)λ}, all occupation times satisfy |∫_0^t 1{I_s=j}ds − tϖ^Q(j)| <= 2η for all t <= T and j ∈ E.

On this event compare X_t with x̄_t = φ̄^Q_t(x). The difference is ∫(v_{I_s}(X_s) − v_{I_s}(x̄_s))ds plus Σ_j∫_0^t v_j(x̄_s)(1{I_s=j} − ϖ^Q(j))ds. The second term is O(η), uniformly in x ∈ M, by integration by parts, because s ↦ v_j(x̄_s) is Lipschitz. Gronwall's inequality gives sup_{x∈M}|X_T − φ̄^Q_T(x)| <= C_3η, and this is < δ for η small. Since φ̄^Q_T(x) is in B(K^{Q*},δ), property Ξ holds.

*Second part.* Fix h > 2sup_{s∈B}Σs_j and divide the time window of length ε into ⌊λε/h⌋ slots of length h/λ. In one slot, from any state at its start, there is a probability at least p_0 > 0 that I jumps into ξ_1 (after leaving it, if it starts there), runs through ξ with holding times in λ^{-1}B, and then jumps, all within the slot. After multiplying time by λ this is an event for the chain with rates Q and a slot of length h. So p_0 does not depend on λ, and it is bounded below for Q ∈ 𝒦. For λ > 1/c_0 we have λ^{-1}B ⊂ U. By the Markov property the word fails to occur in the window with probability at most (1−p_0)^{λε/h − 1}.

As in [1, p. 30], up to an event of probability 0 (holding times in ∂U) the occurrence of the word means that the path from the start of the window up to the first occurrence lies in one of countably many disjoint events, indexed by words i, with holding times in the open set U_i. Choose finitely many words and functions p_i close to the indicator functions of the U_i such that at most e^{−λ} of the probability is lost, for each of the finitely many states at the start of the window. The family may depend on Q and λ; the bound does not. This proves (5). ∎

### 3.4 End of the proof
If the m-th round is the first successful one, then τ <= mH. So (5) gives

E_i[e^{κτ}] <= Σ_{m>=1} (C_*e^{−c_*λ})^{m−1}e^{κHm},

which is finite as soon as c_*λ > κH + log C_*. With κ = β + kL + 1 this holds, together with λ >= λ_0, for all λ >= (1+k)A_*, where

A_* = 1 + λ_0 + ((β + L + 1)H + log C_*)/c_*.

Indeed (1+k)(β+L+1) >= β + kL + 1. The numbers λ_0, H, c_*, C_*, β, L do not depend on k, and A_* serves all Q ∈ 𝒦. By (4), π^{λQ} ∈ C^k_0(int M × E) for all Q ∈ 𝒦, all k and all λ >= (1+k)A_*. Finally put

A(Q) = 1 + inf{b >= 0 : π^{λQ} ∈ C^k_0(int M × E) for all k >= 0 and all λ > 0 with λ >= (1+k)b}.

It is finite, does not depend on k, and is at most 1 + A_* on 𝒦, so it is locally bounded on 𝒬_w. If λ >= (1+k)A(Q), then λ >= (1+k)b for some b in the set. ∎

**In other words:** at speed λ the density has at least k derivatives for every integer k <= λ/A(Q) − 1.

**Linear growth in k cannot be improved in general.** In the example of Section 4 with rates λQ, the density is not C^k when k >= 2λq/a − 1. So Λ_k(Q) >= a(k+1)/(2q) there.

**Remark (the setting of [2]).** If the weak condition holds at every point of a compact M, linear growth can also be read off from the proof of Proposition 4.17 of [2]. Use the norm Σ_{m<=k} η^m sup|D^mρ| with a small η = η_k. Differentiating the transport equation ∂_tρ = −v·∇ρ − (div v)ρ shows that the transport of densities grows at most like e^{(κ_k+1)t} in this norm, without a prefactor, since all terms that couple D^mρ to lower derivatives carry a factor η. The contraction in that proof then needs only that (κ_k+1)/α is below a number that does not depend on k. [2] itself does not state how α* depends on the order of smoothness.

## 4. An example: not C^∞ at any speed

[1], p. 4: "it is not clear that the stationary density is C∞ for any sufficiently fast jump rate."

**Proposition 4.** Let d = 1, M = [−1,1], E = {0,+,−}, a > 0, and v_0 = −ax, v_± = a(±1 − x) on M (cut off outside a neighbourhood of M). From every other state the chain jumps into + at rate q, into − at rate q, and into 0 at rate q_0, with q, q_0 > 0. The fields themselves span R at each point of M. The stationary density on {I = 0} is not C^k near the interior point x = 0 for any integer k >= max(0, 2q/a − 1). So it is not C^∞, however fast the switching is.

*Proof.* Put α = q/a and α_0 = q_0/a.

*Step 1: the density.* Consider the process Y' = a(e_I − Y) on the triangle {y_0+y_++y_− = 1, y_i >= 0} with corners e_i, driven by the same chain. With α_± = α, the stationary density on {I = i} is a constant times p_i = y_iF, F = Π_j y_j^{α_j−1} (a classical fact). To check it, let S be the sum of the α_j. F is homogeneous of degree S − 3, and the divergence of e_i − y on the triangle is −2, so

div(a(e_i − y)y_iF) = aF[−2y_i + (1 − y_i) + (α_i − 1) − (S − 3)y_i] = aF(α_i − Sy_i).

Gain minus loss by jumps into and out of i is aα_iF(1 − y_i) − a(S − α_i)y_iF, which is the same. The flux of p_i through the side y_j = 0 vanishes like y_j^{α_j}. The stationary law is unique, because the flows contract. X = Y_+ − Y_− solves X' = v_I(X). With y = Y_+ + Y_− = 1 − Y_0 and Y_+Y_− = (y² − x²)/4, the density of X on {I = 0} is a constant times

h(x) = ∫_{|x|}^1 (1−y)^{α_0}(y² − x²)^{α−1}dy.

*Step 2: expansion at 0.* Let x > 0 be small and δ = 1/2. The part of the integral over y > δ is analytic and even in x near 0. For y < δ write (1−y)^{α_0} = Σ_m c_my^m, c_0 = 1. Put e = m + 2α − 1 and b_j = (−1)^jC(α−1,j), where C(·,·) is the binomial coefficient. Substituting y = xs,

∫_x^δ y^m(y²−x²)^{α−1}dy = x^e∫_1^{δ/x} s^m(s²−1)^{α−1}ds.

For s > 1 the integrand is Σ_jb_js^{e−1−2j}. Integrating term by term gives a constant K_m with

x^e∫_1^{δ/x} s^m(s²−1)^{α−1}ds = K_mx^e + Σ_{2j≠e} b_jx^{2j}δ^{e−2j}/(e−2j) + [e = 2j_0] b_{j_0}x^e log(δ/x),

where the last term appears only if e is an even integer 2j_0 >= 0. The non-zero numbers e − 2j stay away from 0, and the b_j grow at most polynomially. Taking δ/x = 2 in the formula shows |K_m| <= C·2^m. So all series, also after summation over m, converge absolutely for small x, and

h(x) = E(x) + |x|^{2α−1} P(|x|) + |x|^{2α−1} log(1/|x|) R(|x|),  (6)

with E analytic and even, P and R analytic near 0, and R = 0 unless 2α is an integer.

*Step 3: the first singular term.*
- **α − 1/2 not an integer >= 0.** Then P(0) = K_0 = Γ(α)Γ(½−α)/(2√π) ≠ 0. For α < ½ this is ∫_1^∞(s²−1)^{α−1}ds, and both sides are analytic in α away from ½, 3/2, ....
  - If 2α is not an integer, R = 0 and |x|^{2α−1}(K_0 + O(|x|)) is unbounded for 2α < 1; for 2α > 1 its derivative of order ⌈2α−1⌉ is unbounded at 0.
  - If α is an integer, then R(0) = 0 (e = 2α−1 is odd for m = 0). The derivative of order 2α − 1 of K_0|x|^{2α−1} jumps at 0, and all other terms in (6) are of class C^{2α−1}.
- **α = p + ½ with an integer p >= 0.** Then 2α − 1 = 2p and R(0) = b_p = (−1)^pC(p−½,p) ≠ 0. The derivative of order 2p of x^{2p}log(1/|x|) is unbounded at 0, that of P(|x|)x^{2p} and of the remaining logarithmic terms is bounded.

In each case h is not C^k near 0 for integers k >= max(0, 2α − 1). ∎

**What the example does and does not show.** The singular point x = 0 lies in the interior of M, but it is the zero of v_0. This agrees with [1], p. 4, which reports from [5] that in one dimension the density is C^∞ away from the critical points (zeros) of the fields. So the example answers the quoted sentence in the negative in the sense that no speed is enough in general, but it does so only through a zero of a field. That such zeros cause a loss of smoothness is the subject of [5], which we have not read; the mechanism may be known.

## 5. Open

1. An explicit A(Q) in terms of n, d and the number r of brackets. Only the word length ℓ <= rD is explicit.
2. Position-dependent rates. Proposition A does not involve the rates, but the estimates of Section 3 are written for constant rates.
3. A sharp threshold for nonlinear flows. For two affine flows with a common linear part explicit sufficient conditions are known [3]; they are sharp for continuity, and for C^k if the fastest decay rate belongs to a real eigenvalue [4].
4. Whether the density is C^∞ at some finite speed when d >= 2 and no field has a zero in the interior of M.

## 6. Computed (support only)

`sim/check.py`, about five seconds on one core:
- Lemma A for (n,r) = (2,2), (2,3), (2,4), (2,5), (3,3): cyclic words with random times span g at length exactly D = 3, 5, 8, 14, 14; the scaling δ_cw_j(s) = c w_j(cs) holds.
- v_1 = ∂_x, v_2 = x²∂_y + x∂_z in R³ needs two nested brackets at x = 0. For the word 1,2,1,2,1,2 and times cs, the smallest singular value of the derivative in t, minimised over a grid of |x| <= 1, divided by c² is 0.93, 1.13, 1.18, 1.19 for c = 0.4, 0.2, 0.1, 0.05. This is the scaling c^{r−1} with r = 3.
- The stationarity equation in Step 1 of Proposition 4 holds identically (symbolic).
- First singular coefficient in (6), α_0 = 2: α = 0.9: −1.1223096; α = 2: 2/3; α = 3/2 (logarithm): −1/2. Fit and formula agree to 10 digits.

## References

- [1] Regularity of the stationary density for systems with fast random switching. Nonlinearity 38, 085012 (2025). doi 10.1088/1361-6544/adeef8.
- [2] On invariant distributions of Feller Markov chains with applications to dynamical systems with random switching. arXiv 2310.17543v7 (2024); journal version doi 10.1007/s00440-024-01307-y.
- [3] Regularity of invariant densities for random switching between two linear ODEs in R^d. SIAM J. Appl. Dyn. Syst. 24, 2473 (2025). doi 10.1137/24M1696172.
- [4] Sharp L^p and Sobolev integrability of invariant densities for random switching between two affine flows with a common linear part. Zenodo, record 25022246 (9 December 2026).
- [5] Regularity of invariant densities for 1D-systems with random switching. Nonlinearity 28, 3755 (2015).
