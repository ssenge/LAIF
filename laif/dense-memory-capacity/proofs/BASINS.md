# Is the one-step angle θ_c the size of the basin?

Reference numbers are those of the README.

**Answer.** Not for all start norms ρ. At ρ = 1 yes for step size η = 1 (precise senses below), and for η < 1 as far as Theorems 3 and 4(b) say. For λ > 1 and small ρ the
state first moves along its own direction, its norm changes, and a later step reaches pattern 1.

## 0. Setting and notation

- P = ⌊e^{αN}⌋ patterns, iid N(0,I_N) ("Gaussian") or uniform on the sphere of radius √N ("spherical").
- Start x = ρ√N x̂ independent of ξ²,…,ξ^P, at angle θ to ξ¹. Write c = cos θ. Since ‖ξ¹‖/√N → 1, x·ξ¹/N → ρc.
- G(y) = Σ_μ softmax(λ y·ξ)_μ ξ^μ. Step size η: x → (1−η)x + ηG(x). Default η = 1. Flow: ẋ = G(x) − x.
- F(y) = (1/λ) log Σ_{μ≥2} e^{λ y·ξ^μ} (the noise). F is convex, and max_μ‖ξ^μ‖ ≤ K√N with probability (w.p.) → 1, so F is
  K√N-Lipschitz. ∇²(1/λ log Σ_μ e^{λy·ξ^μ}) = λ Cov_w ≼ λK²N, so **G is λK²N-Lipschitz**.
- Pattern 1 *wins at y with margin δ* if y·ξ¹ − F(y) ≥ δN, *loses with margin δ* if y·ξ¹ − F(y) ≤ −δN. Then its weight is
  ≥ 1 − e^{−λδN}, resp. ≤ e^{−λδN}.
- *Reached*: limsup_t ‖x_t − ξ¹‖/√N ≤ ε, ε > 0 a small constant (in the positive results the limsup is ≤ e^{−cN}).
- "Tiny" means ≤ e^{−κN} for some κ > 0 not depending on N. Constants c, κ change from line to line.

Rate of g = x̂·ξ/√N, tilted mean, log-moment, edge:

| | Gaussian | spherical |
|---|---|---|
| I(g) | g²/2 | −½ log(1−g²) |
| m(k) = argmax(kg − I) | k | 2k/(1+√(1+4k²)) |
| ψ(k) = k m(k) − I(m(k)) | k²/2 | ½[√(1+4k²) − 1 − log((1+√(1+4k²))/2)] |
| ḡ, I(ḡ) = α | √(2α) | c* := √(1−e^{−2α}) |

s = ‖y‖/√N is *uncondensed* if m(λs) < ḡ and *condensed* otherwise. ϕ(s) = ϕ_{α,s}(λ) = (α+ψ(λs))/λ if uncondensed, ḡ s if
condensed ((5) and (C5) of [1]). **h(s) = ϕ(s)/s**, so the θ_c of [1] is cos θ_c = h(ρ). α₁(λ) = sup{α: ϕ_{α,1}(λ) < 1}; the
Gaussian case is α₁ = λ(1−λ/2) for λ<1 and 1/2 for λ≥1. **Assume 0 < α < α₁(λ) throughout** (otherwise ξ¹ itself is not a stable state).

**(M) h is continuous, strictly decreasing on uncondensed s, constant = ḡ on condensed s.** Indeed for uncondensed s,
s²h'(s) = sϕ' − ϕ = −(1/λ)(α − I(m(λs))) < 0, using ψ' = m.

## 1. The question

In Section IV of [1] the start has "a given norm and angle", with |x| = ρ√N and ρ a free parameter, and θ_c(α, ρ, λ) is conjectured to be the size of the basin.
The basin plots and simulations of [1] are for spherical patterns at ρ = 1, the simulations with η = 0.5.
At ρ = 1 the conjecture is confirmed below in the senses stated. For other ρ a condition is needed.

## 2. Results

### Theorem 1 (Gaussian patterns, η = 1)
Let 0 < α < α₁(λ), ρ > 0, 0 < c < 1. Except for finitely many c, and the values of ρ with λ^{t+1}ρ = √(2α) for some t ≥ 0
(with t = 0 only, if λ ≤ 1), w.p. → 1:

(a) **λ < 1:** ξ¹ is reached if c > h(ρ), and never reached if c < h(ρ). θ_c is tight for every ρ.

(b) **λ > 1:** ξ¹ is reached if c > √(2α), and never reached if c < √(2α), **for every ρ**. The number of steps is bounded in N.
Since h(ρ) > √(2α) exactly when λρ < √(2α), θ_c is tight if ρ > √(2α)/λ and not tight if ρ < √(2α)/λ (at equality this is open). For ρ < √(2α)/λ the open set

    {λ > 1, α < 1/2, λρ < √(2α), √(2α) < cos θ < α/(λρ) + λρ/2}   (minus the finite sets)

lies beyond θ_c and is reached. For ρ → 0 the one-step basin becomes empty (h(ρ) > 1) while the true one stays cos θ > √(2α).

(c) **λ = 1:** ξ¹ is reached if c > h(ρ). If ρ > √(2α) and c < √(2α), it is never reached. If ρ < √(2α) and c < h(ρ), then
‖x_t − x‖ is tiny for all t ≤ e^{κN}, so ξ¹ is not reached in that time.

In particular at **ρ = 1** (and η = 1) θ_c is tight for every λ ≠ √(2α): if λ ≥ 1 then λρ ≥ 1 > √(2α). For λ = √(2α) the case c < √(2α) is not covered.

### Theorem 2 (spherical patterns, η = 1)
Let s* = √(1−1/λ) for λ > 1 and s* = 0 for λ ≤ 1, and **H(ρ) = h(max(ρ, s*))** (h(0) = ∞). For λ ≥ e^{2α}, h(s*) = c*; for 1 < λ < e^{2α},
h(s*) = (α + λ − 1 − ½ log λ)/√(λ(λ−1)). Let 0 < α < α₁(λ), ρ > 0.

(a) c > H(ρ), outside a countable set of c (the values h(s_t), which can only accumulate at H(ρ)): ξ¹ is reached w.p. → 1, in a number of steps bounded in N.

(b) c* < c < H(ρ): if λ ≤ 1, ξ¹ is never reached; if λ > 1, it is not reached within e^{κN} steps (w.p. → 1).

(c) 0 < c < c*: Theorem 3 applies (never, for almost every θ; not within τN/log N steps, for every θ).

Hence θ_c is tight, in this sense, for all ρ if λ ≤ 1 and for ρ ≥ s* if λ > 1; in particular at **ρ = 1**, since s* < 1. It fails iff λ > 1,
ρ < s*, ρ uncondensed and h(s*) < 1; then all c in (h(s*), min(1, h(ρ))) but countably many are reached beyond θ_c. (h(s*) < 1 holds for
all λ ≥ e^{2α}, and for smaller λ iff α < √(λ(λ−1)) − λ + 1 + ½ log λ.)

### Theorem 3 (no rule beats the nearest-pattern angle)
Let the patterns be iid from either ensemble, α, λ, ρ > 0 arbitrary, and let x_t come from *any* fixed measurable rule that uses only x and
the unordered set of patterns, not θ or the label 1 (every step size, gradient flow, projected versions, …). Fix ε small enough (depending on α only) and c* = √(1−e^{−2α}).

(a) For Lebesgue-almost every θ with |cos θ| < c*, P(ξ¹ reached) → 0. More precisely, for every ζ > 0 the exceptional set
{|c| ≤ c*−ζ : P(reached) > e^{−κN}} has measure ≤ e^{−κN}.

(b) For the map with step size η ∈ (0,1] and **every** |c| < c* there is τ > 0 with P(‖x_T − ξ¹‖ ≤ ε√N) ≤ e^{−κN} for each T ≤ τN/log N.

### Theorem 4 (smaller steps and gradient flow)
(a) For fixed η ∈ (0,1]: the positive parts of Theorems 1 and 2 hold with the same regions (other countable exceptional sets, none for the flow except c = h(ρ); the
convergence is then geometric with ratio 1−η). They also hold for gradient flow.
(b) For η ∈ (0,1), λ < 1 (Gaussian) or λ ≤ 1 (spherical), ρ uncondensed: c < h(ρ) implies never reached. This covers the
experiment α = 0.1, λ = 0.2, ρ = 1, η = 0.5 (there m(0.2) < c*).
So the failure for small ρ is not an artefact of step size 1.

## 3. Lemmas

**Lemma 1 (uncondensed noise).** Let S ⊂ [0,∞) be compact and uncondensed. There is κ > 0 such that w.p. ≥ 1 − e^{−κN}, for all s ∈ S and
y = s√N x̂:
(i) F(y)/N = ϕ(s) + o(1); (ii) the noise average G₂(y) = ∇F(y) satisfies ‖G₂(y) − s'√N x̂‖ ≤ e^{−κN}, where s' = m_N(λs), m_N = m for
Gaussian patterns, m_N → m locally uniformly for spherical ones; (iii) the softmax covariance of the noise at y differs in operator norm by ≤ e^{−κN} from the
covariance of ξ under the law tilted by e^{λy·ξ}.

*Proof.* Put k = λs, g_μ = x̂·ξ^μ/√N, so the weight is e^{Nkg_μ}. Let f be 1, a coordinate ξ_i, or ξ_iξ_j. Let E e^{Nkg} = e^{Nψ_N(k)}, ψ_N → ψ, and
let E_k be the tilted expectation. Choose b > m(k) close to m(k), I(b) < α.
Terms with g_μ > b: E Σ|f|e^{Nkg}1_{g>b} / (P e^{Nψ_N}) = E_k[|f|1_{g>b}] ≤ e^{−κN}, because the tilted law of g concentrates at m(k) exponentially.
Terms with g_μ ≤ b: the variance of the sum, divided by (P e^{Nψ_N})², is at most e^{Nkb} E[f²e^{Nkg}] / (P e^{2Nψ_N}) ≤ poly(N) e^{N(kb − ψ(k) − α + o(1))}, and
kb − ψ(k) − α = k(b−m(k)) + I(m(k)) − α < 0 for b close to m(k).
So E|Σ f e^{Nkg}/(P e^{Nψ_N}) − E_k f| ≤ e^{−2κN}. By compactness κ and b−m can be chosen uniformly. Markov and a union bound over a grid of S of mesh
e^{−κN/4}, all N² choices of f, and Lipschitz continuity on {max‖ξ^μ‖ ≤ K√N} give the claim (new κ). By rotation symmetry around x̂,
E_kξ = m_N(k)√N x̂, and it is exactly λy for Gaussian patterns. ∎

**Lemma 2 (all s).** F(s√N x̂)/N → ϕ(s) in probability, locally uniformly in s.
*Proof.* Uncondensed: Lemma 1. Condensed, k = λs: w.p. → 1 no g_μ exceeds ḡ+ε, and E Σe^{Nkg}1_{g≤ḡ+ε} ≤ exp N(sup_{g≤ḡ+ε}(α+kg−I(g)) + o(1)) =
exp N(kḡ + O(ε)), since kg − I(g) increases up to m(k) ≥ ḡ. Below, some g_μ ≥ ḡ−ε exists w.p. → 1. Uniformity: F is K√N-Lipschitz. ∎

**Lemma 3 (small ball, uniform in y).** There are r, κ > 0 with: w.p. → 1, **for all** ‖y‖ ≤ r√N, ‖G(y) − M(y)‖ ≤ e^{−κN}, M(y) = m_N(λ‖y‖/√N)√N y/‖y‖
(for Gaussian patterns M(y) = λy). If λ < 1 (Gaussian) or λ ≤ 1 (spherical), a trajectory (any η ∈ (0,1]) that enters {‖y‖ ≤ r√N} never leaves it.
*Proof.* Truncate f(ξ)e^{λy·ξ}, f ∈ {1, ξ_i}, to ‖ξ‖ ≤ K√N; the summands are then bounded by K√N e^{λKrN}. By Hoeffding the mean over the P iid patterns
deviates by more than e^{−2κN} with probability ≤ 2exp(−e^{(α−4κ−2λKr)N}/poly(N)), doubly exponentially small when 4κ+2λKr < α. This beats a
net of the ball of mesh e^{−N}, of size e^{O(N²)}. The truncated part of the expectation is tiny for K large (Cauchy-Schwarz), w.p. → 1 no pattern is truncated, and
E e^{λy·ξ} ≥ 1. For invariance it is enough that ‖M(y)‖ ≤ (r−δ)√N for ‖y‖ ≤ r√N. Gaussian: λr < r. Spherical: integrating the derivative of (1−σ²)^{(N−1)/2}e^{Nkσ} gives

    m_N(k)/k = (N/(N−1)) (1 − E_kσ²),   σ = g,                                        (S)

and E_kσ² is nondecreasing in k, because its derivative is N Cov_k(σ²,σ) = N Cov_k(σ², |σ| tanh(Nk|σ|)) ≥ 0 (both increasing in |σ|). So
m_N(k)/k is nonincreasing and ≤ 1, and m_N(λr) ≤ m_N(r) → m(r) < r. ∎

**Lemma 4 (once winning, always winning).** If pattern 1 wins with margin δ at y and at ξ¹, then from y ξ¹ is reached, for every η ∈ (0,1] and for the flow,
with final distance tiny.
*Proof.* D(z) = z·ξ¹ − F(z) is concave, so D ≥ δN on the whole segment [y,ξ¹], and D ≥ δN/2 at tiny distance from it. There G(z) = ξ¹ + e with ‖e‖ ≤ 2K√N e^{−λδN/2} =: e₀.
If β_t is the distance to the segment, then β_{t+1} ≤ (1−η)β_t + ηe₀, so β_t ≤ e₀ for all t: the trajectory stays there, and
‖x_t − ξ¹‖ ≤ (1−η)^t‖y − ξ¹‖ + e₀. For the flow replace (1−η)^t by e^{−t}. ∎

Pattern 1 wins at ξ¹ with a fixed margin, since α < α₁ and F(ξ¹)/N → ϕ(1) < 1 (Lemma 2 with x̂ replaced by ξ¹/‖ξ¹‖, also independent of ξ²,…).

**Lemma 5 (dynamics limit while pattern 1 loses).** Let s₀ = ρ, s_{t+1} = (1−η)s_t + ηm(λs_t). If s₀,…,s_{T−1} are uncondensed and c < h(s_t) for t < T (T fixed), then
w.p. → 1 x_T = (s_T+o(1))√N x̂ + (tiny). **After a failed uncondensed step the state is the start direction with a new norm; its overlap with ξ¹ is
s_{t+1}c, and its dependence on the patterns is exponentially small** (for Gaussian patterns x_{t+1} = λx_t + tiny).
*Proof.* Induction. Let y_t = s^N_t√N x̂ be the deterministic sequence with m_N. At y_t pattern 1 loses with fixed margin (Lemma 1(i)), so G(y_t) = G₂(y_t) + tiny = m_N(λs^N_t)√N x̂ + tiny.
G is poly(N)-Lipschitz, so the error grows by a factor poly(N) per step and stays tiny over T steps. ∎

The norm map: Gaussian s → λs (η = 1). Spherical: s → m(λs) is increasing and concave, with fixed point s = m(λs) ⟺ λs = s/(1−s²) ⟺ s² = 1−1/λ,
so s_t moves monotonically to s* (to 0 if λ ≤ 1). For η < 1 the fixed points and the monotonicity are the same (Gaussian factor 1−η+ηλ).

## 4. Proofs of the positive parts (Theorems 1, 2(a), 4(a))

Exclude the c with c = h(s_t), for the steps t used below. If c > h(s_t) for some t with s₀,…,s_{t−1} uncondensed, take the first such t. Then x_t is
s_t√N x̂ + small (Lemma 5), and x_t·ξ¹/N − F(x_t)/N → s_t(c − h(s_t)) > 0 (Lemma 2, Lipschitz). Lemma 4 finishes.
It remains to see that such t exists.
- c > h(ρ): t = 0.
- Gaussian, λ > 1, c > √(2α): s_t = (1−η+ηλ)^tρ grows. At the first condensed s_t, h(s_t) = √(2α) < c, so a win happens at this step or before.
- Spherical, ρ < s*, c > h(s*): s_t ↑ s*, so h(s_t) ↓ h(s*) by (M) as long as the states are uncondensed; if some s_t is condensed, h(s_t) = c* ≤ h(s*) < c. Either way
  h(s_t) < c after boundedly many steps.
- Values: I(m(λs*)) = I(s*) = ½ log λ, so s* is condensed iff λ ≥ e^{2α}; and ψ(λs*) = λs*² − ½ log λ = λ − 1 − ½ log λ gives the formula for h(s*).

**Flow.** Let c > ḡ, c < h(ρ) (else t = 0 wins), and let s(t) solve ṡ = m(λs) − s, s(0) = ρ; here ṡ > 0. By the discrete discussion h(s(t)) = c at a finite time t*, and s(t*) is
uncondensed because c > ḡ. Work in the plane E = span(x̂, ξ¹), which is independent of ξ²,…,ξ^P. Lemma 1 holds uniformly over directions in E and uncondensed norms (union bound over a two-parameter grid), so on the
relevant bounded part of E, G₂(z) = M(z) + tiny with M(z) ∈ E, and by Lemma 1(iii) the Jacobian of G₂ is O(1) within a tiny tube around it.
With p the weight of pattern 1, ẋ = p(ξ¹−x) + (1−p)(G₂(x)−x). The component w of x orthogonal to E satisfies d‖w‖/dt ≤ C‖w‖ + tiny, so over a bounded time w is tiny, whatever p does.
Up to time t* − δ pattern 1 loses with a fixed margin, p is tiny, and x(t) = s(t)√N x̂ + small. From then on the state moves by O(δ')√N in time δ'. Let D(x) = x·ξ¹ − F(x). While D ≤ δ²N,
- the first term contributes p(ξ¹−x)·∇D ≥ p(D(ξ¹) − D(x)) > 0 to dD/dt (concavity of D);
- on the ray, (G₂(x)−x)·∇D/N → ṡ(c − m(λs)) > 0, since m(λs) < ḡ < c; by continuity it is ≥ b > 0 within O(δ')√N of the ray, b independent of δ. For p ≥ 1/2 the first term alone gives a positive constant.

So D/N grows at a rate bounded below, from −O(δ) to δ² within time O(δ). Lemma 4 finishes. ∎

## 5. Proofs of the tightness parts

**λ < 1 (Gaussian) or λ ≤ 1 (spherical), ρ uncondensed, c < h(ρ), any η ∈ (0,1].** s_t decreases to 0, so h(s_t) ≥ h(ρ) > c: pattern 1 loses at every step (M), all states are uncondensed. After finitely
many steps x_t lies in the ball of Lemma 3 and stays there forever, at distance ≥ (1−r−o(1))√N from ξ¹. ∎ (Theorems 1(a) uncondensed, 2(b) for λ ≤ 1, 4(b).)

**Exponentially long times: Gaussian λ = 1, and spherical λ > 1, c* < c < h(max(ρ,s*)).** Here c > c* forces s̄ := max(ρ,s*) to be uncondensed. The reference y_t = s^N_t√N x̂, s^N_{t+1} = m_N(λs^N_t), is monotone, stays below max(ρ, s*_N) with s*_N → s*, hence
uncondensed with h(s^N_t) ≥ h(s̄) − o(1) > c + δ for **all** t, so pattern 1 always loses with fixed margin. (Uniqueness of the positive fixed point of m_N(λ·) follows from (S).) Let δ_t = ‖x_t − y_t‖. The map M(y) = m_N(λ‖y‖/√N)√N y/‖y‖ has orthogonal
derivative m_N(λs)/s and radial derivative ≤ m_N(λs)/s (since m_N(k)/k is nonincreasing), and DM = λ·(tilted covariance). By Lemma 1(iii), inside a tube of radius e^{−κ'N},
‖DG‖ ≤ (s^N_{t+1}/s^N_t)(1+tiny). So δ_{t+1} ≤ (s^N_{t+1}/s^N_t)(1+e^{−κN})δ_t + e^{−κN}. The products telescope to s^N_T/s^N_j ≤ C, hence δ_T ≤ C'T e^{−κN} for T ≤ e^{κ''N}, κ'' small, which also keeps x_t in the tube.
So x_t stays near the ray through x̂, away from ξ¹ (the angle to ξ¹ stays θ > 0). For Gaussian λ = 1, y_t = x and all factors are 1. ∎

**Gaussian, condensed step, c < √(2α)** (Theorem 1(a) for λρ > √(2α), 1(b), 1(c)). For λ > 1 and an uncondensed start, c < √(2α) ≤ h(s_t), so by Lemma 5 pattern 1 loses at each step until the first condensed s_T = λ^Tρ. So let the
current state be y⁰ = s√N x̂ + tiny with λs > √(2α) strictly.

*Step 1.* Pattern 1 loses with margin s(√(2α) − c). Write ξ^μ = √N(g_μx̂ + u_μ), u_μ ⊥ x̂; √N g_μ and √N u_μ are independent standard normals. The weights are ∝ exp(βX_μ), X_μ = √(2αN)(√N g_μ − b_N),
with β = λs/√(2α) > 1 and {X_μ} converging to a Poisson process of intensity e^{−x}dx for the usual b_N. So the ordered weights converge in law to a Poisson-Dirichlet sequence w₁ > w₂ > …, and σ² = Σw_μ² converges with them (β > 1; see the chapter on the random energy model in [5]).
Fix small ζ > 0, H = {μ ≥ 2 : g_μ > √(2α) − ζ}. W.p. → 1: |H| ≤ e^{2ζ√(2α)N}; the weight outside H is tiny (its first moment is exp N(α + kb − b²/2 + o(1)), b = √(2α)−ζ, k = λs > √(2α), below exp(Nk√(2α))). Hence
the new state is y = y^H + tiny, y^H = √N(a x̂ + q), a = √(2α)+O(ζ), q = Σ_H w_μu_μ, the weights depending only on the g's. So q is independent of ξ¹, and |q|² = σ² + o(1).
For ν ∈ H, q·u_ν = w_ν|u_ν|² + (a term that given the rest is centred normal with variance ≤ |q|²/N, approximately); a union bound over |H| gives, uniformly in ν ∈ H,

    y·ξ^ν/N = 2α + w_ν + O(√ζ),     y·ξ¹/N = √(2α)c + O(ζ) + o(1).                       (1)

Given the data of H, the other patterns ν ∉ H, ν ≥ 2, are **iid and independent of y^H**, with the Gaussian law conditioned on g ≤ √(2α)−ζ. Their density is ≤ (1+o(1)) times the Gaussian one, so the upper bound of Lemma 2 gives
F_out(y)/N ≤ ϕ(S) + o(1), S² = |y|²/N = 2α + σ² + O(ζ).

*Step 2.* Let D = 2α + w₁ − ϕ(√(2α+σ²)). If λS ≥ √(2α), then ϕ(S) = √(2α)√(2α+σ²) ≤ 2α + σ²/2 ≤ 2α + w₁/2, since σ² ≤ w₁. So D ≥ w₁/2 > 0. This is always so for λ ≥ 1, as S² ≥ 2α.
For λ < 1, P(D = 0) = 0 in the limit law: if λS < √(2α), D = 0 reads α/λ + (λ/2)(2α+σ²) − 2α − w₁ = 0. With ratios R_i = w_i/w₁, w₁ = 1/(1+ΣR_i), σ² = w₁²(1+ΣR_i²). Fix all but the second Poisson point; R₂ then has a density, and D is a
rational function of R₂, not constant (its 1/R₂ coefficient at infinity is −λ(1+Σ_{i>2}R_i) − 1 ≠ 0). So for each ε' there is κ₀ with P(|D| > κ₀, w₁−w₂ > κ₀, w₁ > κ₀) ≥ 1−ε' for large N; take ζ small given κ₀.

*Case D > κ₀.* By (1) and the bound on F_out, the top pattern ν₁ wins against all others with fixed margin (against pattern 1 since √(2α)c < 2α). The next state is ξ^{ν₁} + tiny. At ξ^{ν₁}: own overlap ‖ξ^{ν₁}‖²/N → 1+2α. Other ν ∈ H: 2α+O(√ζ). Pattern 1: → √(2α)c.
Outside H: ≤ ϕ(√(1+2α)) + o(1), as above. If condensed this is √(2α(1+2α)) < 1+2α. If uncondensed it needs λ < 1, and α < α₁ = λ(1−λ/2) gives α/λ + λ(1+2α)/2 < 1 + λα < 1+2α. So ν₁ wins at ξ^{ν₁} with fixed margin, thus also in a ball of tiny radius
around it, which G maps into itself. The trajectory stays there forever, and ‖ξ^{ν₁}−ξ¹‖²/N → 2+2α−2√(2α)c > 0.

*Case D < −κ₀.* Then λ < 1 and S is uncondensed. Apply Lemma 1 to the iid patterns outside H in direction y^H: under the tilt, g has mean λa ≈ λ√(2α) < √(2α)−ζ, so the conditioning g ≤ √(2α)−ζ changes the tilted expectations by a tiny amount. The outside patterns dominate H and pattern 1,
and the next state is λy^H + tiny. The same holds at λ^jy^H: overlaps scale by λ^j, while ϕ(λ^jS) ≥ λ^jϕ(S) by (M). After finitely many steps the state is in the ball of Lemma 3 and stays there forever.

So ξ¹ is not reached w.p. ≥ 1−ε'−o(1), for every ε' > 0. ∎

## 6. Proof of Theorem 3

Take x = ρ√N x̂ independent of all P patterns, c_μ = cos∠(x,ξ^μ). Given c₁ = c, this is exactly the start in question. By symmetry P(ξ^μ reached | c_μ = c) = p(c) for all μ. For ε small (depending on α), P·P(∃ μ≠ν: ‖ξ^μ−ξ^ν‖ ≤ 4ε√N) ≤ e^{3αN}(Cε)^{N−1} ≤ 1, and otherwise
at most one pattern is reached (even with 2ε for ε). So Σ_μ P(ξ^μ reached) ≤ 2, that is

    P ∫ p(c) f_N(c) dc ≤ 2,    f_N(c) ∝ (1−c²)^{(N−3)/2} = e^{−N(I(c)+o(1))},  I(c) = −½ log(1−c²).

(In both ensembles the angle has this law.) For |c| < c*, I(c) < α.
(a) On |c| ≤ c*−ζ, ∫p ≤ e^{−3κN}, so {p > e^{−κN}} has measure ≤ e^{−κN}. This is summable in N; by Borel-Cantelli almost every c lies in only finitely many of these sets. Then ζ ↓ 0.
(b) Let p_T(c;ε) = P(‖x_T−ξ¹‖ ≤ ε√N). Keep all patterns, rotate only x from angle c to c' with |c−c'| ≤ e^{−aN}, 0 < a < α−I(c). Since G is λK²N-Lipschitz, x_T moves by ≤ (CN)^T e^{−aN}√N ≤ ε√N if T ≤ τN/log N, τ < a. So p_T(c;ε) ≤ p_T(c';2ε) + P(max‖ξ^μ‖ > K√N). Averaging over
c' ∈ [c, c+e^{−aN}] and using the integral bound, p_T(c;ε) ≤ e^{−N(α−I(c)−a−o(1))} + e^{−κN}. ∎

Theorem 2(c) is Theorem 3 for spherical patterns.

## 7. Not covered

- Spherical, λ > 1, c* < c < H(ρ): only for e^{κN} steps. The direction is marginal (Jacobian 1 along the sphere of radius s*), and where the drift ends after exponentially long times is open. Same for Gaussian λ = 1, ρ < √(2α).
- Spherical, c < c*: "never" only for almost every θ; for every θ only up to τN/log N steps.
- Ties c = h(s_t) and the exact values λ^{t+1}ρ = √(2α) are excluded.
- η < 1 or flow with a condensed state, negative direction: only Theorem 3 (cos θ < √(1−e^{−2α})). For Gaussian patterns the window √(1−e^{−2α}) < cos θ < √(2α) is then open.
- η < 1: Gaussian λ = 1, and spherical λ > 1 with c* < c < H(ρ). Flow: every negative statement beyond Theorem 3.
- Gaussian λ = √(2α)/ρ with c < √(2α), λ < 1.
- Starts that are not random are not treated.
