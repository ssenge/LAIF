# Entropies of quadratures of n modes: Gaussian minimisers, a sharp uncertainty relation with position-momentum correlations, equality cases

Numbers in square brackets refer to the list at the end. Labels: PROVED (complete written proof here, using only textbook facts, named in Section 0 or where they are used), COMPUTED (floating point, no part of a proof), OPEN.

| Statement | Status |
|---|---|
| Theorem 1: n modes, weighted entropies of commuting sets plus a quadratic cost are minimised by Gaussian states | PROVED |
| Corollary 2a: the best correction that depends only on the covariance matrix, n modes, is the upper bound of [1] | PROVED |
| Theorem 3: n-mode uncertainty relation with the entropy power of the mixed quadratures | PROVED |
| Counterexample 4: no version for the single eigenvalues when the signs are mixed | PROVED |
| Theorem 5: one mode, inequality (A), stronger than the conjecture of [1] | PROVED; also follows from [3] in about half a page |
| Theorem 6, Corollary 7: equality cases for one mode | PROVED; the minimisers are known from [3] and [12] |
| Theorem 8, Proposition 9: an entanglement criterion and a non-Gaussian example | PROVED |

**Every statement below is about states with finite second moments.** States with infinite second moments are not treated.

## 0. Setting

**Modes.** hbar = 1. R = (x_1,...,x_n,p_1,...,p_n) are the position and momentum operators of n modes on L²(R^n), with [R_a,R_b] = iW_ab, W = [[0,1],[−1,0]] in n×n blocks. A *quadrature* is a real linear combination of the R_a. 𝒮 is the space of φ ∈ L²(R^n) with x_iφ, p_iφ ∈ L² for all i, with its natural norm. A *state* is a density operator ρ with finite second moments. Its spectral decomposition ρ = Σ_i λ_i|ψ_i⟩⟨ψ_i| then has all ψ_i ∈ 𝒮 and Σ_i λ_i⟨R_a²⟩_{ψ_i} < ∞.

**Covariance.** Γ is the symmetrised covariance matrix, Γ_ab = ½⟨{R_a−⟨R_a⟩, R_b−⟨R_b⟩}⟩. By Williamson's normal form Γ = SDSᵀ with S symplectic and D diagonal with the symplectic eigenvalues, all >= ½. As WΓ⁻¹Wᵀ = SD⁻¹Sᵀ,

(1) 4Γ >= WΓ⁻¹Wᵀ,

with equality iff all symplectic eigenvalues are ½, which holds iff the state is a pure Gaussian state (displaced ones included). For n = 1 this is det Γ >= ¼.

**Commuting sets.** A commuting set is a vector Y = NR of m commuting quadratures, with N a real m×2n matrix of rank m and NWNᵀ = 0. So 1 <= m <= n; Y need not be a full set of n quadratures. Y has a joint probability density r_Y on R^m, entropy h(Y) = −∫ r_Y ln r_Y, covariance V = NΓNᵀ, Fisher matrix I_Y = ∫ (∇r_Y)(∇r_Y)ᵀ/r_Y, and entropy power

N(Y) = exp(2h(Y)/m)/(2πe).

At given V the Gaussian law has the largest entropy, so N(Y) <= (det V)^{1/m}. Y can be completed to n commuting quadratures (Y,Z), and a wave function φ can be written as a function of (Y,Z). The *marginal* of a function of (Y,Z) is its integral over Z; r_Y is the marginal of |φ|².

**A binary entropy function.** For |t| <= 1 put L(t) = ½(1+t)ln(1+t) + ½(1−t)ln(1−t) = Σ_{k>=1} t^{2k}/(2k(2k−1)). Then t²/2 <= L(t) <= t²/2 + t⁴.

**Textbook facts used.** Williamson's normal form; Stam's inequality N(Y)·Tr I_Y >= m; the Sobolev and Rellich theorems; the de la Vallée Poussin criterion for uniform integrability; Weyl's inequality for eigenvalues.

**Facts on domains.**

(a) *Entropies are finite.* For φ ∈ 𝒮, g = r_Y^{1/2} is in H¹(R^m) with 4∫|∇g|² = Tr I_Y <= C·Tr Γ (Lemma 2 below). By Sobolev r_Y ∈ L^q for some q > 1, so r ln r is integrable over {r > 1}. Over {r < 1} use −u ln u <= u|y| + e^{−|y|−1} and the second moment.

(b) *Continuity.* If φ_k → φ in L², all unit vectors, with bounded 𝒮-norms, then h(Y)(φ_k) → h(Y)(φ). The densities converge in L¹, are bounded in L^q and have bounded second moments, so by the two bounds in (a) the functions r ln r are uniformly integrable and tight.

(c) *Compactness.* Bounded sets of 𝒮 are relatively compact in L² (Rellich). If moreover ⟨Ψ(x_i)⟩ and ⟨Ψ(p_i)⟩ are bounded for some Ψ >= 0 with Ψ(s)/s² → ∞ as |s| → ∞, the set is relatively compact in 𝒮.

(d) *Concavity for countable mixtures.* For ρ = Σλ_i|ψ_i⟩⟨ψ_i| let r_i be the density of Y in ψ_i, so r = Σλ_ir_i. Then h(Y)(ρ) >= Σλ_ih(Y)(ψ_i), with equality iff all r_i with λ_i > 0 agree. Proof: F(u) = −u ln u is strictly concave, so F(r) >= Σλ_iF(r_i) at each point. Integrate; sum and integral may be exchanged because Σλ_i∫|F(r_i)| < ∞: the positive part of F(r_i) is bounded by second moments as in (a), and the negative part by the positive part minus h(r_i), where −h(r_i) <= C + C ln(1+Tr I_i) <= C + C ln(1+C·Tr Γ_i) by Stam. The left side is finite, being at most the entropy of a Gaussian law.

## 1. A weak measurement lowers all entropies on average

Let φ ∈ 𝒮 be a unit vector, v ∈ R^{2n}, A = v·R and ε > 0. Put

K_± = (cos εA ± sin εA)/√2, p_± = ‖K_±φ‖², φ_± = K_±φ/√p_±.

K_+² + K_−² = 1, so this is a measurement with two outcomes ±, with probabilities p_±; for small ε it disturbs φ only a little. φ_± ∈ 𝒮. Averaged over the outcomes the state becomes

(2) Σ_± K_±|φ⟩⟨φ|K_± = ½Σ_± e^{±iεA}|φ⟩⟨φ|e^{∓iεA}, a random displacement.

This displacement shifts Y by ±εℓ with ℓ = NWv, and R by ±εWv. All sizes o(ε²) below are meant for one fixed φ, as ε → 0; no uniformity in φ is used.

Let μ(y) = E[A | Y=y] be defined by μr = marginal of Re(φ̄Aφ), where r = r_Y.

**Lemma 1.** limsup_{ε→0} ε⁻²[Σ_± p_±h(Y)(φ_±) − h(Y)(φ)] <= ½ℓᵀI_Yℓ − 2Var_r(μ).

*Proof.* Let r_± = r(· ± εℓ) and r̄ = (r_+ + r_−)/2, the density of Y in the averaged state (2). Then Σp_±h(Y)(φ_±) = h(r̄) − J, where J >= 0 is the mutual information of Y and the outcome. So the bracket is [h(r̄) − h(r)] − J.

*Gain.* Since h(r_±) = h(r), h(r̄) − h(r) = ∫r̄L(t) with t = (r_+−r_−)/(2r̄). Let g = r^{1/2}, g_± = r_±^{1/2}. Then (r_+−r_−)²/4 = (g_+−g_−)²(g_++g_−)²/4 <= (g_+−g_−)²r̄, that is r̄t² <= (g_+−g_−)². Hence
∫r̄t²/2 <= ½‖g_+−g_−‖² <= ½(2ε)²‖ℓ·∇g‖² = ½ε²ℓᵀI_Yℓ.
The remainder is at most ∫r̄t⁴ <= ∫t²(g_+−g_−)², and this is o(ε²): (g_+−g_−)/ε → 2ℓ·∇g in L² and |t| <= 1; from every sequence ε → 0 one can choose a subsequence along which t → 0 almost everywhere on {g > 0}; and ∇g = 0 almost everywhere on {g = 0}.

*Loss.* Let 2εd_ε be the marginal of |K_+φ|² − |K_−φ|² = 2Re( conj(cos(εA)φ)·sin(εA)φ ). As sin(εA)φ/ε → Aφ in L², d_ε → μr in L¹, and Δ = p_+−p_− = 2ε⟨A⟩ + o(ε). The mutual information is J = ∫r̄L(2εd_ε/r̄) − L(Δ), so
J >= 2ε²∫d_ε²/r̄ − 2ε²⟨A⟩² − o(ε²).
The functional (d,r) ↦ ∫d²/r is convex and lower semicontinuous in L¹. So liminf J/ε² >= 2∫μ²r − 2⟨A⟩² = 2Var_r(μ). ∎

**Lemma 2.** I_Y <= 4(NWΓ⁻¹WᵀNᵀ)⁻¹. In particular Tr I_Y <= C·Tr Γ with C depending only on N.

*Proof.* For e ∈ R^m take u ∈ R^{2n} with NWu = e and let A = u·R − ⟨u·R⟩. Differentiating the density of Y along the displacement e^{isA} at s = 0 gives, up to a sign, e·∇r = marginal of 2Im(φ̄Aφ). By the Cauchy-Schwarz inequality in Z, (e·∇r)² <= 4r·marginal of |Aφ|². Divide by r and integrate: eᵀI_Ye <= 4uᵀΓu. The minimum of uᵀΓu under NWu = e is eᵀ(NWΓ⁻¹WᵀNᵀ)⁻¹e. For the last claim take for u a fixed linear function of e. ∎

**Proposition (dissipation).** Let v_1,...,v_{2n} be the columns of Γ^{−1/2}, so that Σvvᵀ = Γ⁻¹. For every commuting set Y put

Diss_Y(φ) = 2m − ½Tr[(NWΓ⁻¹WᵀNᵀ)I_Y] >= 0.

(i) The sum over these v of the left sides in Lemma 1 is at most −Diss_Y(φ).
(ii) Σ_vΣ_± p_±(Γ(φ_±) − Γ(φ)) = ε²(WΓ⁻¹Wᵀ − 4Γ) + o(ε²).

*Proof.* Diss_Y >= 0 is Lemma 2. (i) Σ_v ℓℓᵀ = NWΓ⁻¹WᵀNᵀ. The variance of μ is at least that of its best linear approximation: Var μ_v >= c_vᵀV⁻¹c_v with c_v = Cov(Y,v·R) = NΓv, and Σ_v c_vᵀV⁻¹c_v = Tr V⁻¹NΓNᵀ = m. (ii) We may assume ⟨R⟩ = 0 in φ. By (2) the averaged second moments grow by exactly ε²(Wv)(Wv)ᵀ. The averaged mean stays 0, and p_+⟨R⟩_{φ_+} − p_−⟨R⟩_{φ_−} = ⟨cos(εA)R sin(εA) + sin(εA)R cos(εA)⟩ = 2εΓv + o(ε), so ⟨R⟩_{φ_±} = ±2εΓv + o(ε). Subtracting the squares of the means and summing over v gives (ii). ∎

## 2. Gaussian minimisers for n modes

**Theorem 1.** Let Y_1,...,Y_k be commuting sets of quadratures of n modes, of any sizes, with no relation required between different sets. Let w_j >= 0 and let Q >= 0 be a real symmetric 2n×2n matrix. For every state with finite second moments

(3) Φ := Σ_jw_jh(Y_j) + Tr QΓ >= inf{Φ over pure Gaussian states}.

If Q > 0, the infimum is finite and attained, and every pure minimiser is a pure Gaussian state; for a mixed minimiser this holds for each vector of its spectral decomposition.

If Q is not positive definite the infimum can be −∞, for example for one single set, or for h(x) and h(p) with different weights. Then (3) is true but empty.

*Proof. Q > 0, pure states.* Φ is invariant under displacements, so we may use states with ⟨R⟩ = 0. By Stam's inequality and Lemma 2, h(Y_j) >= −C − C ln(1+Tr Γ), while Tr QΓ >= c·Tr Γ with c > 0. So Φ is bounded below, and a minimising sequence is bounded in 𝒮. By (c) a subsequence converges in L², by (b) the entropies converge, and Tr QΓ is lower semicontinuous. Hence there is a minimiser φ. For every v and ε, Φ(φ_±) >= Φ(φ). Average over ±, sum over the v of the Proposition, divide by ε² and let ε → 0:

0 <= −Σ_jw_jDiss_{Y_j}(φ) + Tr Q(WΓ⁻¹Wᵀ − 4Γ) <= 0.

Both terms are <= 0, by Lemma 2 and (1), so both vanish. As Q > 0 and 4Γ − WΓ⁻¹Wᵀ >= 0, we get 4Γ = WΓ⁻¹Wᵀ, and φ is Gaussian by (1).

*Q >= 0, pure states.* Apply the first part to Q + δ·1: Φ(ψ) + δTr Γ_ψ >= inf over pure Gaussians of Φ + δTr Γ >= inf over pure Gaussians of Φ. Let δ → 0.

*Mixed states.* By (d) the entropies are concave, and Γ(ρ) >= Σλ_iΓ(ψ_i). So Φ(ρ) >= Σλ_iΦ(ψ_i), and equality with the infimum forces each ψ_i to be a minimiser. ∎

The right side of (3) is a finite-dimensional problem: for pure Gaussian states h(Y_j) = ½ln((2πe)^{m_j}det N_jΓN_jᵀ).

**Corollary 2.** Let E and E_G be the sets of vectors (h(Y_1),...,h(Y_k)) over all states and over all pure Gaussian states. Then E + [0,∞)^k and E_G + [0,∞)^k have the same closed convex hull.

*Proof.* A closed convex set that contains u + [0,∞)^k with each of its points u is the intersection of half-spaces w·h >= c with w >= 0. By Theorem 1 with Q = 0 the infimum of w·h over E and over E_G is the same. ∎

**The best correction that depends only on the covariance matrix.** For an n-mode covariance matrix γ let B(γ) be the infimum of h(x) + h(p) − n ln(πe) over all states with covariance matrix γ. For a pure Gaussian state with covariance matrix γ_0 and position and momentum blocks A_0, B_0 this difference is

F(γ_0) = ½ln(det A_0·det B_0/det γ_0), as det γ_0 = 4^{−n},

the mutual information between positions and momenta of the Gaussian law with covariance matrix γ_0. Put U(γ) = min{F(γ_0) : γ_0 pure Gaussian, γ_0 <= γ}. The minimum exists, because the set of these γ_0 is compact and, by Williamson's normal form, not empty. [1] shows B <= U.

**Corollary 2a.** B(γ) = U(γ) for every n and every n-mode covariance matrix γ.

*Proof. B <= U* (the mixing argument of [1]). Let γ_0 <= γ be pure Gaussian. For 0 < θ < 1 take the centred Gaussian state with covariance matrix γ_0 with probability 1−θ, and with probability θ the same state displaced by a random Gaussian vector with covariance matrix (γ−γ_0)/θ. The mixture has covariance matrix γ. Each entropy is at most −θ ln θ − (1−θ)ln(1−θ) plus the average of the two entropies, and the second entropy grows only like ln(1/θ). For θ → 0 the entropies are at most those of γ_0 plus o(1).

*U is convex.* Let γ = (1−λ)γ_1 + λγ_2 and let g_i <= γ_i be optimal. Let g = g_1 #_λ g_2 = g_1^{1/2}(g_1^{−1/2}g_2g_1^{−1/2})^λ g_1^{1/2} be the weighted geometric mean. The matrices 2g_i are symplectic and positive, so 2g is symplectic and positive too, and g is a pure Gaussian covariance matrix. Also g <= (1−λ)g_1 + λg_2 <= γ. For a block NgNᵀ one has NgNᵀ <= (Ng_1Nᵀ) #_λ (Ng_2Nᵀ), so ln det NgNᵀ <= (1−λ)ln det Ng_1Nᵀ + λ ln det Ng_2Nᵀ. Hence U(γ) <= F(g) <= (1−λ)F(g_1) + λF(g_2).

*B >= U, if all symplectic eigenvalues of γ are above ½.* Then γ is an interior point of the convex set of covariance matrices, on which U is finite and convex. So there is a symmetric Q with U(γ') >= U(γ) − Tr Q(γ'−γ) for all covariance matrices γ'. U does not increase when a positive matrix is added, so Q >= 0. For γ' = γ_0 pure Gaussian, F(γ_0) + Tr Qγ_0 >= U(γ_0) + Tr Qγ_0 >= U(γ) + Tr Qγ. By Theorem 1 with the sets x and p and this Q, every state with covariance matrix γ has h(x) + h(p) − n ln(πe) + Tr Qγ >= U(γ) + Tr Qγ.

*Other γ.* Let ρ have covariance matrix γ, and let ρ_δ arise from ρ by random Gaussian displacements with covariance matrix δ·1. Then γ + δ·1 has all symplectic eigenvalues above ½, so h(x) + h(p) − n ln(πe) >= U(γ+δ·1) in ρ_δ. For δ → 0 the densities converge in L¹ and the second moments converge, and under these conditions entropy is upper semicontinuous. U is lower semicontinuous, by compactness of {γ_0 <= γ + δ·1}. So the bound holds for ρ. ∎

The textbook facts on # used here: g_1 #_λ g_2 <= (1−λ)g_1 + λg_2, monotonicity under N·Nᵀ, and det(X #_λ Y) = (det X)^{1−λ}(det Y)^λ. For n = 1, U(γ) = G(σ_xσ_p − |σ_xp|) is the function in (B) of Section 4. A closed form of U for n > 1 is not given here.

## 3. An n-mode uncertainty relation

**The function G.** G(v) = ln(v + 1/(4v)) for 0 < v <= ½ and G(v) = 0 for v > ½. With v = e^t, v + 1/(4v) = cosh(t + ln 2). So g(t) := G(e^t) equals ln cosh(t + ln 2) for t <= −ln 2 and 0 for larger t. It is C¹, convex and non-increasing, with g'(t) = tanh(t + ln 2) ∈ (−1,0) for t < −ln 2.

**Theorem 3.** Let K be a real invertible n×n matrix, S = diag(±1,...,±1), and y = (Kx + SK^{−T}p)/√2. These are n commuting quadratures. For every n-mode state with finite second moments

(4) h(x) + h(p) >= n ln(πe) + nG(N(y)) >= n ln(πe) + nG((det Γ_y)^{1/n}) >= n ln(πe) + nG(Tr Γ_y/n),

where h(x), h(p) are joint entropies, N(y) = exp(2h(y)/n)/(2πe) and Γ_y is the covariance matrix of y.

*Equality.* Let K = 1. Products of one-mode states give equality in the first inequality if the i-th factor is an equality state of Theorem 5 with a = 1 for its own sign S_i, and all N(y_i) are equal. For each value N(y) ∈ (0,½] there is such a product, and for v >= ½ take n equal uncorrelated pure Gaussian modes with (σ_x²+σ_p²)/2 = v: then N(y) = v and h(x)+h(p) = n ln(πe). So G is optimal for every value of N(y).

*Proof.* The y_i commute because KK⁻¹Sᵀ − SK^{−T}Kᵀ = 0. The second and third inequality follow from N(y) <= (det Γ_y)^{1/n} <= Tr Γ_y/n and the monotonicity of G. For the first one, the symplectic change x → Kx, p → K^{−T}p leaves h(x) + h(p) unchanged, so let K = 1.

*Step 1: reduction to pure Gaussian states.* Fix a state ρ. Let t_0 = ln N(y)(ρ) and w = −2g'(t_0) ∈ [0,2). We claim that for all pure Gaussian states

(5) h(x) + h(p) + w h(y) >= n[ln(πe) + g(t_0) + (w/2)(ln(2πe) + t_0)].

By Theorem 1 with the sets x, p, y and weights 1, 1, w the same bound holds for ρ. In ρ, w h(y) = n(w/2)(ln(2πe) + t_0), and this cancels: h(x) + h(p) >= n ln(πe) + n g(t_0). Note that w is fixed before Theorem 1 is applied, so no concavity of G(N(y)) in the state is needed.

*Step 2: formulas.* A centred pure Gaussian state is ψ ~ exp(−xᵀ(M+iΛ)x/2) with M > 0 and Λ real symmetric. As pψ = (iM−Λ)xψ, Γ_xx = M⁻¹/2, Γ_pp = (M+ΛM⁻¹Λ)/2 and Γ_y = ¼S[(S−Λ)M⁻¹(S−Λ) + M]S. Put T = M^{−1/2}ΛM^{−1/2}, U = M^{−1/2}SM^{−1/2}, X = U − T, all real symmetric. Then

h(x) + h(p) = n ln(πe) + ½ln det(1+T²), det Γ_y = 4^{−n}det(1+X²)/|det U|.

For w = 0 (5) follows from det(1+T²) >= 1. Let w > 0.

*Step 3: diagonalisation.* Fix T and minimise f(U) = ln det(1+(U−T)²) − ln|det U| over all invertible real symmetric U with the signature of S. By Weyl's inequality the ordered eigenvalues of U − T and U differ by at most ‖T‖. So f → +∞ when an eigenvalue of U tends to 0 or to ±∞, and a minimiser exists. There the derivative vanishes: U⁻¹ = 2X(1+X²)⁻¹ with X = U − T. So U is a function of X, and U, X and T = U − X commute. In a common eigenbasis, with eigenvalues u_i of U and τ_i of T,

h(x) + h(p) + w h(y) >= n ln(πe) + n(w/2)ln(2πe) + Σ_i[½ln(1+τ_i²) + (w/2)ln v_i], v_i = (1+(u_i−τ_i)²)/(4|u_i|).

*Step 4: one eigenvalue.* Drop the index and let s = (1+τ²)^{1/2}. Then 4|u|v >= s² + u² − 2|u||τ| >= 2|u|(s − |τ|), so v >= d := (s−|τ|)/2. As (s−|τ|)(s+|τ|) = 1, s = d + 1/(4d) and d <= ½. So ½ln(1+τ²) = ln s = G(d) >= G(v) = g(ln v). Since g is convex and g'(t_0) = −w/2, g(t) + (w/2)t >= g(t_0) + (w/2)t_0 for all t. Take t = ln v_i and sum over i: this is (5).

*Equality.* In a product, h(x), h(p) and h(y) are sums. If all N(y_i) are equal, N(y) is their common value, and the n one-mode equalities add up. By Corollary 7 (i) each value in (0,½] occurs for each sign. ∎

**Counterexample 4 (no version for single eigenvalues when the signs are mixed).** The stronger inequality h(x) + h(p) >= n ln(πe) + Σ_iG(λ_i(Γ_y)), with the eigenvalues λ_i of Γ_y, is false for n = 2, K = 1, S = diag(1,−1).

*Proof.* Let B = [[cosh r, sinh r],[sinh r, cosh r]] with r > 0; then BSB = S. Take the pure Gaussian state with Γ_xx = BBᵀ/2, Γ_pp = (BBᵀ)⁻¹/2, Γ_xp = 0. Then h(x) + h(p) = 2ln(πe). As SB⁻¹S = B, S(BBᵀ)⁻¹S = BBᵀ, so Γ_y = ½(Γ_xx + SΓ_ppS) = BBᵀ/2, with eigenvalues e^{±2r}/2. The right side is 2ln(πe) + G(e^{−2r}/2) = 2ln(πe) + ln cosh 2r, which is larger than the left side. ∎

This state has no correlation between x and p. Since det Γ_y = ¼, (4) holds for it with equality.

## 4. One mode: a stronger inequality

**Theorem 5.** Let a > 0 and y = (ax ± p/a)/√2 with either sign. For every one-mode state with finite second moments

(A) h(x) + h(p) >= ln(πe) + G(N(y)), N(y) = exp(2h(y))/(2πe).

As N(y) <= Var y, this implies h(x) + h(p) >= ln(πe) + G(Var y). The minimum of Var y over a and the sign is σ_xσ_p − |σ_xp|, where σ_x² = Var x, σ_p² = Var p and σ_xp is the covariance. So (A) contains the inequality

(B) h(x) + h(p) >= ln(πe) + G(σ_xσ_p − |σ_xp|)

conjectured in [1]; the first public proof known to us is [2].

*Proof.* (A) is Theorem 3 with n = 1, K = a. Var y = (a²σ_x² + σ_p²/a²)/2 ± σ_xp is smallest for a² = σ_p/σ_x and the sign with ±σ_xp <= 0. ∎

(A) is strictly stronger than the bound with Var y whenever y is not Gaussian and N(y) < ½. (A) can also be derived from the one-mode inequality of [3] for the three quadratures x, p, y with weights 1, 1, w, 0 < w < 2, by the tangent argument of Step 1.

## 5. One mode: equality cases

**Theorem 6.** Let n = 1, and let w_1,...,w_k >= 0, not all zero, be weights of single quadratures Y_1,...,Y_k. If a state attains the minimum of Φ = Σw_jh(Y_j) over all states with finite second moments, it is a pure Gaussian state.

*Remarks.* Since h(cY) = h(Y) + ln|c|, parallel quadratures can be merged and their weights added. So let the Y_j have different directions and positive weights. For one direction Φ is unbounded below by squeezing. For two directions the same happens unless the two weights are equal; then a minimum exists. So the theorem has content for two directions with equal weights and for three or more directions. The statement is known: [3] proves it for three or more directions and derives the case of two directions from earlier work. The proof below is independent of [3] and is needed because Theorem 1 says nothing on minimisers for Q = 0.

**5.1 First condition on a pure minimiser.** Let φ be a pure minimiser, w_j > 0, Y = Y_j, and let P be a quadrature with [Y,P] = i. As in the proof of Theorem 1, 0 <= −Σw_jDiss_{Y_j}(φ), so Diss_Y(φ) = 0 and I_Y = 4det Γ/Var Y. This is equality in Lemma 2, attained for P' = P − cY with c = Cov(P,Y)/Var Y. For one mode there is no variable Z, and equality in Cauchy-Schwarz means Re(φ̄(P'−⟨P'⟩)φ) = 0. Write Ỹ = Y−⟨Y⟩, P̃ = P−⟨P⟩; then Re(φ̄P̃φ) = cỹ|φ|². With e_k = exp(ikỸ), k ∈ R,

T_k := ½⟨{P̃,e_k}⟩, S_k := ⟨Ỹe_k⟩

satisfy T_k = cS_k for all k, hence

(6) q_{kl} := T_kS_l − T_lS_k = 0 for all k,l ∈ R.

**5.2 First-order change of this condition.** For A = v·R, v ∈ R², let δ_v denote the first-order change under φ → φ_±: ⟨O⟩_{φ_±} = ⟨O⟩ ± εδ_v⟨O⟩ + o(ε) with δ_v⟨O⟩ = ⟨{A,O}⟩ − 2⟨A⟩⟨O⟩. We use O ∈ {Y, P, e^{ikY}, {P,e^{ikY}}, Ye^{ikY}, |χ⟩⟨χ|} with χ a Schwartz function. For these, Oφ ∈ L² for φ ∈ 𝒮, and δ_v⟨O⟩ is continuous on 𝒮. By (2) the average of ⟨O⟩ over the outcomes is an average over two displacements, so

(7) Σp_±⟨O⟩_{φ_±} = ⟨O⟩ + ε²l_v(O) + o(ε²)

with l_v(O) continuous on 𝒮 (for the projector, move the displacement to χ). q_{kl} is a smooth function of finitely many of these moments.

**Lemma 3.** If φ satisfies (6) and δ_vq_{kl}(φ) = 0 for all v ∈ R² and all k,l, then φ is Gaussian.

*Proof.* q_{kl} does not change under displacements or under P → P + const·Y. So let the means be 0 and, using that (6) gives T_k = cS_k (S is not identically 0, because y|φ|² is not), let c = 0. Then T_k = 0 for all k, so the current Im(φ̄φ') = Re(φ̄Pφ) vanishes, where φ is written as a function of y and P = −i d/dy. Hence φ has a constant phase on each component of the open set {φ ≠ 0}.

Take v with v·R = P and write δ for δ_v. With ϱ = |φ|²:
- δϱ = 2Re(φ̄Pφ) = 0. So the moments ⟨e_k⟩, ⟨Y⟩ and S_k do not change to first order.
- δ⟨P⟩ = 2⟨P²⟩ =: 2Π.
- ½δ⟨{P,e^{ikY}}⟩ = ½⟨P²e_k + 2Pe_kP + e_kP²⟩ = ∫e_k(2|φ'|² − ϱ''/2)dy, with ϱ'' as a distribution.

So δT_k = ∫e_k[2|φ'|² − ϱ''/2 − 2Πϱ]dy and 0 = δq_{kl} = (δT_k)S_l − (δT_l)S_k. Choose l with S_l ≠ 0. Then δT_k = βS_k for all k, with β = δT_l/S_l independent of k. β is real, because T_{−k} and S_{−k} are the complex conjugates of T_k and S_k. By uniqueness of the Fourier transform

2|φ'|² − ϱ''/2 = (2Π + βy)ϱ as distributions.

Put f = |φ|, a continuous function in H¹. Since the phase is locally constant, |φ'| = |f'| almost everywhere. Let J be a component of {f > 0}. There (ff')' = 2f'² − (2Π+βy)f², so ff' is absolutely continuous, f' is continuous, f is C², and

(ln f)'' = −(2Π + βy) on J.

So ln f is a polynomial of degree at most 3 on J. It is bounded on bounded sets, so f cannot tend to 0 at a finite end of J. Hence J = R. Integrability at both ends gives β = 0, and φ is Gaussian. ∎

**5.3 A non-Gaussian pure state is not a minimiser.** Suppose ψ is a pure non-Gaussian minimiser, m_0 = Φ(ψ). We perturb Φ so that its minimiser stays near ψ but violates the second-order condition. The objects are chosen **in the following order**; each depends only on earlier ones.

1. *ψ*, then *q and c_0*. By 5.1 ψ satisfies (6). By Lemma 3 some q = q_{kl} has δ_vq(ψ) ≠ 0 for some v. Let v run through the two columns of Γ^{−1/2} of the current state; they form a basis and depend continuously on the state in 𝒮. Choose c_0 > 0 with Σ_v|δ_vq(ψ)|² > 2c_0.
2. *Ψ.* An even function Ψ ∈ C² with Ψ(0) = Ψ'(0) = 0, Ψ''(s) = γ(|s|), γ >= 0 non-decreasing to ∞, γ(s) <= 1+s², such that Ψ_0 := ⟨Ψ(x)+Ψ(p)⟩_ψ < ∞ (de la Vallée Poussin; γ may grow as slowly as needed).
3. *𝒦* = {unit vectors with ⟨Ψ(x)+Ψ(p)⟩ <= 7(1+Ψ_0)}. By (c) it is compact in 𝒮, and ψ ∈ 𝒦.
4. *d_0* > 0 with Σ_v|δ_vq(φ)|² >= c_0 for all φ ∈ 𝒦 with 1−|⟨ψ|φ⟩|² <= 2d_0. It exists by compactness and continuity.
5. *χ*, a Schwartz unit vector with d(ψ) <= d_0/4, where d(φ) := 1−|⟨χ|φ⟩|².
6. *C_1*: the supremum over φ ∈ 𝒦 of ½Σ_v|Wv|²·⟨γ(|x|+1)+γ(|p|+1)⟩. *C_2*: the supremum over 𝒦 of |𝓛d|, where 𝓛O = Σ_vl_v(O) is the second-order rate in (7). Both are finite, since γ(s) <= 1+s² and Σ_v|v|² = Tr Γ⁻¹ = Tr Γ/det Γ <= 4Tr Γ. They depend on Ψ, 𝒦 and χ only.
7. *K* > 0 so small that c_0 − KC_2 > Kd_0C_1/(8(1+Ψ_0)).
8. *M* = 4/(Kd_0) and *η* = Kd_0/(8(1+Ψ_0)).
9. *κ* ∈ (0,1], sent to 0 at the end.

Define b = K(d_0/2 − d) + |q|²/(1+M|q|²), b⁺ = max(b,0), and

F_κ = Φ + κ(η⟨Ψ(x)+Ψ(p)⟩ − b⁺).

*A minimiser of F_κ and where it lies.* Φ >= m_0 and b⁺ is bounded, so along a minimising sequence ⟨Ψ(x)+Ψ(p)⟩ is bounded. By (c) a subsequence converges in 𝒮; Φ and b⁺ are continuous and the Ψ-term is lower semicontinuous. So F_κ has a minimiser φ_κ. We have q(ψ) = 0, so b(ψ) >= Kd_0/4, and b <= Kd_0/2 + 1/M = 3Kd_0/4 everywhere. From F_κ(φ_κ) <= F_κ(ψ) and Φ(φ_κ) >= m_0:

η⟨Ψ(x)+Ψ(p)⟩_{φ_κ} − b⁺(φ_κ) <= ηΨ_0 − Kd_0/4.

- So η⟨Ψ(x)+Ψ(p)⟩_{φ_κ} <= ηΨ_0 + 3Kd_0/4 = η(Ψ_0 + 6(1+Ψ_0)), and φ_κ ∈ 𝒦.
- Also b⁺(φ_κ) >= Kd_0/4 − ηΨ_0 > 0, so b = b⁺ > 0 at φ_κ. Hence K(d(φ_κ) − d_0/2) < 1/M = Kd_0/4, that is d(φ_κ) < 3d_0/4.
- (1−|⟨·|·⟩|²)^{1/2} is a metric on rays. So 1−|⟨ψ|φ_κ⟩|² <= (√(3d_0)/2 + √d_0/2)² < 2d_0.
- Φ(φ_κ) <= m_0 + κKd_0.

*Second-order condition.* Apply the step of Section 1 to the fixed vector φ_κ. F_κ(φ_{κ,±}) >= F_κ(φ_κ), b⁺ >= b at φ_{κ,±}, and b⁺ = b at φ_κ. By (2) the average of ⟨Ψ(x)+Ψ(p)⟩ over the outcomes is an average over two displacements; for each v it grows by at most ½ε²|Wv|²⟨γ(|x|+1)+γ(|p|+1)⟩ once ε|Wv| <= 1. Let 𝓛b be the second-order rate of b summed over v. Dividing by ε² and letting ε → 0,

0 <= −Σw_jDiss_{Y_j}(φ_κ) + κ(ηC_1 − 𝓛b(φ_κ)), hence 𝓛b(φ_κ) <= ηC_1.

*The limit κ → 0.* A subsequence of φ_κ converges in 𝒮 to some φ_0 ∈ 𝒦 with Φ(φ_0) = m_0. So φ_0 is a minimiser and q(φ_0) = 0 by 5.1. b is a smooth function of finitely many moments, so 𝓛b is continuous on 𝒮: it consists of first derivatives of b times the rates l_v and second derivatives of b times products of first-order changes δ_v. Hence 𝓛b(φ_0) <= ηC_1. At a point with q = 0 the first derivatives of |q|²/(1+M|q|²) vanish, and its second-order term is Σ_v|δ_vq|². So by items 4 and 6

𝓛b(φ_0) = Σ_v|δ_vq(φ_0)|² − K𝓛d(φ_0) >= c_0 − KC_2 > Kd_0C_1/(8(1+Ψ_0)) = ηC_1,

by item 7. This is a contradiction. So every pure minimiser is Gaussian.

**5.4 Mixed minimisers.** Let ρ = Σλ_i|ψ_i⟩⟨ψ_i| be a minimiser. By (d) all ψ_i with λ_i > 0 are minimisers, so they are pure Gaussian states, and they have the same law for each Y_j. There are at least two directions, by the remarks.
- *Three or more directions.* The means and variances in two directions give both means and two entries of Γ in the frame of these directions; the variance in a third direction gives the covariance. So all ψ_i have the same means and the same Γ, and are equal.
- *Two directions, equal weights.* After a linear symplectic change and scaling, Φ = w(h(x)+h(p)) + const. For a pure Gaussian state h(x)+h(p) = ln(πe) + ½ln(1+4σ_xp²), so a minimiser has σ_xp = 0. Again all ψ_i have the same means and Γ, and are equal.

So ρ is a pure Gaussian state. ∎

**Corollary 7.** (i) Equality in (A) for y = (ax ± p/a)/√2 holds iff the state is a pure Gaussian state with either σ_xp = 0, or σ_p/σ_x = a² and ±σ_xp < 0.
(ii) Equality in (B) holds iff the state is a pure Gaussian state; every pure Gaussian state gives equality.

*Proof.* The change x → ax, p → p/a reduces (i) to a = 1. For a pure Gaussian state put s = σ_xσ_p, C = σ_xp, d = s − |C|. Then d(s+|C|) = s² − C² = ¼, so 2s = d + 1/(4d), d <= ½ and

(8) h(x) + h(p) = ln(2πes) = ln(πe) + G(d), N(y) = Var y = (σ_x²+σ_p²)/2 ± C >= d.

(i) If equality holds in (A), Step 1 in the proof of Theorem 3 shows that the state minimises h(x)+h(p)+w h(y) with w = −2g'(t_0) >= 0. By Theorem 6 it is a pure Gaussian state. By (8), G(d) = G(Var y). If d < ½, G is strictly decreasing up to ½, so Var y = d, that is σ_x = σ_p and ±C = −|C| < 0. If d = ½, then C = 0. Conversely, if C = 0 then d = ½, Var y >= ½ and both sides are ln(πe); if σ_x = σ_p and ±C < 0 then Var y = d. For a given d ∈ (0,½) the second case is realised by σ_x² = σ_p² = (d+1/(4d))/2 and |C| = (1/(4d)−d)/2.
(ii) Choose a and the sign so that Var y = σ_xσ_p − |σ_xp|. Then ln(πe) + G(Var y) <= ln(πe) + G(N(y)) <= h(x)+h(p). Equality in (B) gives equality in (A), so the state is a pure Gaussian state. The converse is (8). ∎

## 6. An entanglement criterion

Two modes; x_± = (x_1 ± x_2)/√2, p_± = (p_1 ± p_2)/√2. x_+ and p_− commute.

**Theorem 8.** If a two-mode state with finite second moments has a positive partial transpose, in particular if it is separable, then for all a > 0 and both signs

(D) h(x_+) + h(p_−) >= ln(πe) + G(N(y)), y = (ax_+ ± p_−/a)/√2 = ½[(ax_1 ± p_1/a) + (ax_2 ∓ p_2/a)].

*Proof.* Partial transposition of mode 2 changes the sign of p_2 in the law of every quadrature. By assumption the result is a state. In it x_+ has the old law of x_+, p_+ has the old law of p_−, and (ax_+ ± p_+/a)/√2 has the old law of y. Apply (A) to the mode (x_+,p_+). ∎

With G replaced by 0 this is the known entropic criterion [9]. The variable y needs one more pair of local settings.

**Proposition 9 (a non-Gaussian example).** Let ψ = f^{1/2} as a wave function of the commuting quadratures X = x_+ and Z = p_−, with

f = 0.99·N(0,C_0) + 0.01·N(0,100·1), C_0 = [[0.6, −0.5],[−0.5, 0.6]],

where N(0,C) is the Gaussian density with covariance C. This pure state violates (D) for a = 1 and the sign +, so it is entangled. It satisfies the entropic criterion h(x_+)+h(p_−) >= ln(πe), and no criterion that uses only first and second moments of (x_1,x_2,p_1,p_2) detects it.

*Proof.* Let θ = 0.01 and H = −θ ln θ − (1−θ)ln(1−θ) < 0.0561. For a density (1−θ)f_0 + θf_1, (1−θ)h(f_0) + θh(f_1) <= h <= H + (1−θ)h(f_0) + θh(f_1). Let y = (X+Z)/√2 and y' = (X−Z)/√2; under C_0 they are independent with variances 0.1 and 1.1.

*Entropic criterion.* h(X) and h(Z) are at least the entropy for variance 0.6. So h(X)+h(Z) >= ln(πe) + ln 1.2 > ln(πe).

*(D) is violated.* h(X)+h(Z) − ln(πe) <= ln 1.2 + 2H + 0.01·ln(100/0.6) < 0.346. ln N(y) <= ln 0.1 + 2H + 0.01·ln 1000, so N(y) < 0.120 and G(N(y)) > G(0.120) > 0.78.

*Second moments.* Let Γ be the covariance matrix of ψ and Γ' that of its partial transpose, which is Γ with the sign of p_2 changed. If Γ' also satisfies the uncertainty relation Γ' + iW/2 >= 0, there is a separable (Gaussian) state with covariance matrix Γ [8], and no criterion based on second moments can detect ψ. The means are 0. The conjugates of X and Z are p_+ and −x_−. As ψ is real, these are uncorrelated with X and Z, and their covariance matrix is I/4, where I = ∫∇f∇fᵀ/f is the Fisher matrix of f. Under partial transposition p_+ and p_− change places. So Γ' splits into the mode (x_+,p_+), with the covariance matrix of (X,Z), and the mode (x_−,p_−), with the covariance matrix I/4 up to order and sign. We need both determinants to be at least ¼.
- First: variances 0.99·0.6 + 1 = 1.594 and covariance −0.495, determinant > 2.29.
- Second: f is even in y and in y' separately, so I is diagonal in these coordinates. Each diagonal entry is at least the Fisher information of the marginal, which by Stam's inequality is at least 1/N(y) and 1/N(y'). Here N(y) < 0.120, and ln N(y') <= ln 1.1 + 2H + 0.01·ln(100/1.1) gives N(y') < 1.29. So the determinant is at least 1/(16·0.120·1.29) > 0.40.

By the same formula all these moments are finite, and ∇f^{1/2} ∈ L², so ψ ∈ 𝒮. ∎

**What this shows and what it does not.** The gain is over the entropic criterion *at the same quadratures* x_+, p_− and over all criteria based on second moments. The entropic criterion at other local quadratures does detect this state: y and −y' are ½[(x_1+p_1)+(x_2−p_2)] and ½[(p_1−x_1)−(p_2+x_2)], which is the pair (x_+,p_−) after a local rotation of each mode, and N(y)N(y') < 0.155 < ¼. For Gaussian states (D) gives nothing beyond the covariance criterion [8], which is necessary and sufficient there. For example, the Gaussian state with Var x_+ = Var p_− = 0.6 and covariance −0.4 violates (D) and passes the entropic criterion at x_+, p_−, but 0.36 − 0.16 = 0.20 < ¼, so the covariance criterion detects it too.

## 7. Relation to earlier work

- (B) was conjectured in [1]. The first public proof known to us is [2]; it uses the theorem of [7] on Gaussian kernels. [2] also states, without a full proof, that the argument covers n modes with two complementary sets x, p and a quadratic cost. That case is contained in Theorem 1. [1] itself notes that [3], if confirmed, might enable a full proof of (B). For n modes [1] gives the upper bound U(γ) of Corollary 2a for any correction that depends only on γ, without a closed form. Corollary 2a shows that this bound is the exact infimum; the closed form stays open.
- [3] proves, for one mode and any number (at least three) of pairwise non-parallel quadratures, the sharp weighted inequality, with all minimisers whenever the minimum is attained. Its method is a continuous measurement (quantum-state diffusion). The weak measurement of Section 1 is the discrete form of the same idea. (A) and Corollary 7 follow from [3] in about half a page. The step to n modes extends this method; it does not follow from the one-mode statement of [3] by itself.
- [11] proves, for n modes and single quadratures with a nonsingular commutator matrix, that the infimum of the sum of their entropies is the infimum over pure Gaussian states. The method extends the diffusion of [3] to n modes and includes entangled states, and [11] needs no second moments. So for single quadratures the reduction to Gaussian states was known. Theorem 1 adds joint entropies of commuting sets (Fisher matrices in place of Fisher informations), general weights and commutators (the second proof in [11] has weights only for balanced directions), and the cost Tr QΓ, which Corollary 2a needs. Since h(x) <= Σ_i h(x_i), the same lower bound is stronger for joint entropies than for the sums. [12] treats one mode with positive weights, without moment assumptions, with all minimisers; so Theorem 6 is known also from there.
- [4] proves an n-mode inequality for linear combinations of entropies that include the von Neumann entropy. For pure states its constant is not sharp in the situation here; for one mode it is short by ln(e/2), according to [3].
- [5] is the case G = 0 of (4). [6] treats four quadratures of one mode.
- [10] proves, for the entanglement of formation, that the Gaussian value bounds all states with the same covariance matrix from below, and uses convexity along geodesics of pure Gaussian states. The convexity step in Corollary 2a is of the same kind, for a different quantity.

## 8. Open

1. For S = 1: is h(x) + h(p) >= n ln(πe) + Σ_iG(λ_i(Γ_y))? For n = 2 and 3 a numerical search over pure Gaussian states found no violation.
2. All equality cases of Theorem 3, and all minimisers in Theorem 1 for n > 1 when Q is not positive definite.
3. An entangled state that (D) detects and that is missed by the covariance criterion and by the entropic criterion at *all* local quadratures.
4. States with infinite second moments, and a closed form of U(γ) in Corollary 2a for n > 1.
5. Stability: how close to a Gaussian state is a state with almost equality?

## 9. Computed (support only)

`sim/check.py`, about five seconds on one core:
- (A) for 3000 random one-mode states, pure and mixed: smallest excess 4e−5, no violation.
- (4) for 1000 random entangled two-mode states with K diagonal and all signs: smallest excess 5e−4. For 20000 random pure Gaussian states, n = 2 and 3, general K: smallest excess 2e−3. Equality for a product with signs (+,−) is confirmed.
- Counterexample 4 with r = ½: left minus right is −0.433781 = −ln cosh 1.
- Proposition 9: h(x_+)+h(p_−)−ln(πe) = 0.318, N(y) = 0.118, G(N(y)) = 0.803, N(y') = 1.243; determinants 2.296 and 0.555.
- Corollary 2a: the convexity of F along the geometric mean for 3000 random pairs of pure Gaussian states, n = 1 to 3: no violation.

## References

- [1] Entropic uncertainty relations incorporating position-momentum correlations. arXiv 2612.43831 (2026).
- [2] GitHub, repository NetRxn/SK_EFT_Hawking, issue 877 (30 December 2026).
- [3] Sharp entropic uncertainty inequality for several quadratures. Hexagon preprint 2612.01035v1, hexagonmath.org (2026).
- [4] The generalized strong subadditivity of the von Neumann entropy for bosonic quantum systems. J. Math. Phys. 65, 062201 (2024).
- [5] Uncertainty relations for information entropy in wave mechanics. Commun. Math. Phys. 44, 129 (1975).
- [6] Sharp entropic uncertainty relation for four quadratures. arXiv 2612.16528 (2026).
- [7] Gaussian kernels have only Gaussian maximizers. Invent. Math. 102, 179 (1990).
- [8] Peres-Horodecki separability criterion for continuous variable systems. Phys. Rev. Lett. 84, 2726 (2000).
- [9] Entropic entanglement criteria for continuous variables. Phys. Rev. Lett. 103, 160505 (2009).
- [10] Entanglement cost and classical capacity of multimode Gaussian states and channels. arXiv 2611.22915 (2026).
- [11] GitHub, repository OpenRSI-Foundation/physics-commons, issues 6569 (24 December 2026) and 9302 (26 December 2026): entropy sums of several single quadratures of n modes.
- [12] The same repository, issues 3722 (19 December 2026) and 9313 (26 December 2026): one mode, without moment assumptions, with equality cases.
