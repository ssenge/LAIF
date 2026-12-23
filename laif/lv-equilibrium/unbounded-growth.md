# Independent interactions at and above K = √2: typical communities do not stay bounded

[P] = typical-starts-exponential.md.

Setting. γ = 0: G is S x S with independent N(0,1/S) entries, and x_i' = x_i(r_i-x_i+K(Gx)_i). The rates r ∈ [0,R_0]^S and the start x(0) ∈ [a,b]^S, 0 < a ≤ 1, a ≤ b, do not depend on G, and |r|² ≥ m_0S with m_0 > 0.
"e.l." means: with probability ≥ 1-Ce^{-cS}, where C, c > 0 depend on K, a, b, R_0, m_0 and the parameters named, not on S, r, x(0). T* ∈ (0,∞] is the maximal time of existence.

**Theorem.** Let K ≥ √2. There is C_1 = C_1(K,a,b,R_0,m_0) such that for each fixed B ≥ 1, with T = C_1(1+log B), with probability ≥ 1-Ce^{-cS} there is a time t < T*, t ≤ T, with |x(t)|² > BS. Here C, c > 0 depend on B and on K, a, b, R_0, m_0.

For K < √2 the solutions from such starts exist for all times and converge to the unique uninvadable equilibrium with probability ≥ 1-Ce^{-cS} [P, Theorem 1], and the mean square abundance of this equilibrium has a finite limit that depends on K and the law of the rates only. So for independent interactions √2 separates the two regimes for typical starts.

*Scope.* B is fixed before S → ∞. The theorem does not say that the solution ceases to exist in finite time, that |x|² stays large, or that a community with a fixed number of species is unbounded. It is about starts and rates that do not depend on G.

It is enough to show that e.l. the following is false: the solution exists on [0,T] and |x|² ≤ BS there. (If T* ≤ T, then |x(t)| → ∞ as t → T*, so BS is exceeded before T*.)

## 1. The inequality for the time mean
Suppose the solution exists on [0,T] and |x|² ≤ BS there. Let x̄ = T^{-1}∫_0^T x dt. Integrate (log x_i)':
 x̄_i = r_i+K(Gx̄)_i - T^{-1}log(x_i(T)/x_i(0)) ≥ r_i+K(Gx̄)_i - e_i/T,  e_i = log_+(x_i(T)/a) ≥ 0.
As x̄_i ≥ 0:  (r_i+K(Gx̄)_i)_+ ≤ x̄_i+e_i/T, so
 |(r+KGx̄)_+| ≤ |x̄|+|e|/T.   (1)
|e|² ≤ C(1+log B)² S: log_+²(y/a) ≤ C+C·log²(1+y²), and log²(e+·) is concave on [0,∞), so Jensen applies to y² = x_i(T)² with mean ≤ B.

**Proposition 2 (law of Gx̄).** For all B, T, ε it is e.l. that: if the solution exists on [0,T] with |x|² ≤ BS there, then W_2(emp(r_i,(Gx̄)_i), ν_S⊗N(0,|x̄|²/S)) ≤ ε, ν_S = emp(r_i).

Proof of the Theorem. Let m = |x̄|/√S ≤ √B, ρ ~ ν_S, g ~ N(0,1) independent, A(m)² = E(ρ+Kmg)_+². The map law ↦ (E(ρ+Kh)_+²)^{1/2} is (1+K)-Lipschitz for W_2 (it is an L² norm of a (1+K)-Lipschitz function). By Prop. 2 and (1), e.l.
 A(m) ≤ m+C(1+log B)/T+Cε.   (2)
For ρ ≥ 0: (ρ+X)_+² ≥ X_+²+2ρX_+ +ρ²1{X>0}. With X = Kmg:
 A(m)² ≥ K²m²/2+2Km Eρ/√(2π)+½Eρ² ≥ m²+c(1+m), since K² ≥ 2, Eρ ≥ m_0/R_0, Eρ² ≥ m_0.
Also A(m) ≤ C(1+m). So A(m)-m = (A²-m²)/(A+m) ≥ c_0 > 0 for all m ≥ 0, c_0 = c_0(K,R_0,m_0). Take T = C_1(1+log B) and ε small so that the right side of (2) is < m+c_0. Contradiction, so e.l. the assumption is false. ∎

## 2. Proof of Proposition 2
Fix B, T. Put R = √B+b+1. G has ‖G‖ ≤ 3 e.l.

**Small sets.** For η > 0 there is δ > 0 such that e.l. ‖G_{A,A}‖ ≤ η for all A with |A| ≤ δS. (Union over ≤ e^{H(δ)S} sets, ‖G_{A,A}‖ ≤ 2√δ+s with probability ≥ 1-e^{-s²S/2}, s² = 4H(δ), H the entropy function, which tends to 0 with δ.)

**Adapted scheme.** For M ≥ 1, ϑ = T/N: t_m = mϑ, x̂(0) = x(0), on [t_m,t_{m+1}] x̂_i' = x̂_i ĝ_i, ĝ_i = r_i-x̂_i+K h_i, h_i = max(-M,min((Gx̂(t_m))_i,M)).
Then 0 < x̂_i ≤ R_M := b+R_0+KM, and x̂(t) is a deterministic function of (r,x(0)) and Gx̂(t_0),…,Gx̂(t_m) for t ≤ t_{m+1}; x̂(t)-increments in a step of length ϑ are ≤ C_Mϑ per coordinate.
By the lemma on adapted vectors ([P, Lemmas 1 and 4]; Gaussian conditioning on G p^1,…,G p^n: Gp^{n+1} = Σ_j c_jGp^j + |p^⊥|·fresh N(0,I/S)), for fixed M, N, ε e.l. W_2(emp(r_i,(Gx̂(t_0))_i,…,(Gx̂(t_N))_i), ν_S⊗N(0,Γ)) ≤ ε, Γ_{jk} = x̂(t_j)·x̂(t_k)/S.   (3)
The same holds for linear combinations, so for G applied to the time mean of x̂ on the grid.

**Comparison.** Let d = x-x̂, V = Σ_i(x_i-x̂_i-x̂_i log(x_i/x̂_i)) ≥ 0, V(0) = 0. With g_i = r_i-x_i+K(Gx)_i:
 V' = Σ d_i(g_i-ĝ_i)+Σ ĝ_i(d_i-x̂_i log(x_i/x̂_i)) ≤ -|d|²+K d·(Gx-h)+(R_0+KM)V.   (4)
Gx-h = Gd+G(x̂-x̂(t_m))+(Gx̂(t_m)-h). The second part has norm ≤ C_Mϑ√S. Let q_m = Gx̂(t_m)-h, |q_m| = √S τ_m. As long as |x̂|² ≤ 4R²S, (3) gives e.l. τ_m² ≤ E(2Rg)²1{2R|g| > M}+ε ≤ C e^{-cM²}+ε, c = c(R).
*The term K d·Gd.* Let η = 1/(8K), δ = δ(η), L ≥ 1, A = {i: x_i > L or x̂_i > L}, |A| ≤ (B+4R²)S/L² ≤ δS for L = L(R,δ). Outside A: d_i² ≤ C_L(d_i-x̂_i log(x_i/x̂_i)), since for x,x̂ ≤ L the function x-x̂-x̂log(x/x̂) is ≥ (x-x̂)²/(2L). So |d_{A^c}|² ≤ 2L V and
 K d·Gd ≤ Kη|d_A|²+2·3K|d_A||d_{A^c}|+3K|d_{A^c}|² ≤ ¼|d|²+C_K·2L V.
So V' ≤ -½|d|²+(C_L+KM+R_0)V+C S(τ_m²+C_M²ϑ²), with C, C_L free of M. Gronwall: as long as |x̂|² ≤ 4R²S,
 V(t)+½∫_0^t|d|² ≤ S·C e^{(C_L+R_0+KM)T}T(C e^{-cM²}+ε+C_M²ϑ²).   (5)
Given ϵ', choose M large (Gaussian tail beats e^{KMT}), then ϑ, then ε small: the right side is ≤ ϵ'S.

*|x̂|² ≤ 4R²S persists.* |x̂|² ≤ 2|x|²+2|d|², and |d(t)| is only controlled in time mean by (5). |x̂(t)| changes slowly from above: (|x̂|²)' ≤ 2Σx̂_i²(R_0+Kh_i) ≤ C(1+M)|x̂|², so if |x̂(t)|² = 4R²S for the first time t, then |x̂|² ≥ 3R²S on [t-c/(1+M),t] and |d|² ≥ c R²S there (as |x|² ≤ BS ≤ R²S), so ∫|d|² ≥ cR²S/(1+M). With ϵ' < c R²/(4(1+M)) in (5) this is impossible: the bound (5) for M large is of order e^{CM-cM²}, far below 1/(1+M). (t < c/(1+M) is impossible in the same way, as |x̂(0)|² ≤ b²S.)

*Conclusion.* E.l. ∫_0^T|x-x̂|² ≤ 2ϵ'S, so |x̄-(time mean of x̂)|² ≤ 2ϵ'S/T, the grid mean of x̂ differs by C_Mϑ√S, and ‖G‖ ≤ 3. With (3) this gives Prop. 2. ∎
All events used are finitely many events for G, for given r and x(0), defined without reference to the hypothesis on x. On them the comparison is deterministic. The proposition holds for every K > 0. The constants are chosen in the order B, T, δ, L, M, ϑ, ε.
