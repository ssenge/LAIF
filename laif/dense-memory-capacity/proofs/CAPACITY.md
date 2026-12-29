# Capacity for the retrieval of all Gaussian patterns

Equation numbers with a letter, such as (D13) and (F1), and equation (10) are those of [1] in the README.

## 0. Setting and notation

ξ^1,...,ξ^P iid N(0, I_N), P = floor(e^{αN}), α > 0 fixed. For 0 < λ < ∞

- F(x) = (1/λ) ln Σ_μ e^{λ x·ξ^μ}, E(x) = |x|²/2 - F(x), T(x) = ∇F(x) = Σ_μ w_μ(x) ξ^μ with softmax weights w.
- Gradient descent (GD) with step η in (0,1]: x_{t+1} = (1-η) x_t + η T(x_t), x_0 = ξ^μ. Gradient flow: x' = T(x) - x.
- λ = ∞: F(x) = max_μ x·ξ^μ, and T(x) is the maximizing pattern.

F is convex. Write r_μ = |ξ^μ|/√N and

- I(r) = (r²-1)/2 - ln r,
- λ φ_r = max{ λε + α - ε²/(2r²) : 0 ≤ ε ≤ r√(2α) }, i.e. φ_r = α/λ + λr²/2 if λ < √(2α)/r, and φ_r = r√(2α) otherwise (φ_r = r√(2α) at λ = ∞),
- r0 = r0(α,λ): r0² = α/(λ(1-λ/2)) if λ < 1, r0² = 2α if λ ≥ 1,
- A(α,λ) = min{ min_{r≤r0} I(r), min_{r≥r0} I(r) + r²/2 - α }, α_c^lb = sup{α : A(α,λ) > α}. These are (D12), (D13) and (10) of [1].

**Fact 0.** φ_r ≥ r√(2α). Also φ_r > r² for r < r0 and φ_r < r² for r > r0. If λ < 1 and r ≤ r0, then λ < √(2α)/r.
*Proof.* ε = r√(2α) is admissible, which gives the first claim. Let λ < 1. For r ≤ r0, √(2α)/r ≥ √(2α)/r0 = √(λ(2-λ)) > λ, and α/λ+λr²/2 > r² iff r < r0. For r > r0 the same equivalence gives the claim if λ < √(2α)/r; otherwise r ≥ √(2α)/λ > √(2α), so r√(2α) < r². Let λ ≥ 1. If r > √(2α), then λ > √(2α)/r and φ_r = r√(2α) < r². If r < √(2α), then φ_r ≥ r√(2α) > r². ∎

**Definitions of retrieval.** For fixed ε > 0, pattern μ is retrieved in the sense of

- (R1) GD from ξ^μ, for a given η in (0,1], converges to a point within ε√N of ξ^μ; or the same for gradient flow;
- (R2) T has a fixed point (E has a critical point) within ε√N of ξ^μ;
- (R3) signal beats noise at the pattern: e^{λ|ξ^μ|²} > Σ_{ν≠μ} e^{λ ξ^μ·ξ^ν}; at λ = ∞, |ξ^μ|² > ξ^μ·ξ^ν for all ν ≠ μ, which is (F1).

## 1. Results

**Theorem 1.** Let 0 < λ ≤ ∞. There is ε0 = ε0(α,λ) > 0 such that the following holds for each of (R1), (R2), (R3) and each fixed ε in (0, ε0).

(a) If α < α_c^lb(λ), then with probability → 1 all P patterns are retrieved. More precisely, there is c > 0 such that for every μ, T has exactly one fixed point in the ball of radius ε√N about ξ^μ, it lies within e^{-cN} of ξ^μ, it is a strict local minimum of E (λ < ∞), and GD and the flow converge to it from every point of the ball.

(b) If α > α_c^lb(λ), then with probability → 1 some pattern is not retrieved. For that pattern the ball of radius ε√N contains no fixed point. The trajectory from ξ^μ is in the ball for at most C(α,λ,ε)/η steps in total (counting returns), and its limit points all lie outside the ball.

Hence α_c(λ) = α_c^lb(λ) for all λ in (0,∞]. The case α = α_c is not decided for λ < ∞ (for λ = ∞ see Theorem 4). For λ < ∞, T is continuous, so with no fixed point in the ball no GD trajectory from any start converges to a point of it. So (b) also holds when retrieval is asked only from starts close to the pattern.

**Theorem 2 (closed form).** Let W0 be the principal Lambert function, x_c = -W0(-1/(e√2)) = 0.3806..., λ_c = 1 - √(1 - ln2/(2x_c)) = 0.700917... Then

    α_c(λ) = ln(2)/4                                          for λ ≥ λ_c,
    α_c(λ) = - λ(2-λ)/(2(1-λ)²) · W0( -(1-λ)²/e )              for 0 < λ < λ_c.

α_c is continuous, constant beyond λ_c, equals λ - 2λ^{3/2} + (17/6)λ² + O(λ^{5/2}) as λ → 0, and α_c(λ) < α_1(λ) for every λ, where α_1 = λ(1-λ/2) for λ < 1 and 1/2 for λ ≥ 1. So the gap to α_1 is real at every λ.

**Theorem 3 (how it fails, and the rate).** (i) Let α > ln(2)/4, and either λ ≥ 1, or λ < 1 and r0(α,λ)² = α/(λ(1-λ/2)) < 1/2. (For λ_c ≤ λ < 1 this holds for α just above ln(2)/4.) With probability → 1 there is a pattern b and another pattern ν such that GD from b, for any η in (0,1], and the flow, converge to a point within e^{-cN} of ν. If α < 1/4, then |b|²/N ≈ 1/2, |ν|²/N ≈ 3/2 and |b-ν|²/N ≈ 1, up to an arbitrarily small constant.
(ii) If λ < λ_c and α > α_c is close to α_c, exponentially many patterns of norm r√N, r < r0, fail because the typical noise exceeds their signal.
(iii) For α < α_1(λ), -(1/N) ln P(ξ^1 fails (R3)) → A(α,λ). For (R1), (R2) and every fixed ε > 0, limsup (1/N) ln P(ξ^1 fails) ≤ -A, and lim_{ε→0} liminf (1/N) ln P(ξ^1 fails) = -A.

**Theorem 4 (λ = ∞, finite N).** Let p_N = P(t_N ≥ √N) = ½ I_{1/2}(N/2, 1/2) (Student t with N degrees of freedom; I is the regularized incomplete beta function), so p_N ~ 2^{-N/2}/√(πN). For all N, P ≥ 2, with m = P(P-1) p_N,

    | P(all patterns satisfy (F1)) - e^{-m} | ≤ min(1, 1/m) ( 4 P³ p_N² + (9/4) P³ 3^{-N/2} ),
    and P(all satisfy (F1)) ≥ 1 - m.

In particular, for P = floor( √c (πN)^{1/4} 2^{N/4} ) with fixed c > 0, P(all satisfy (F1)) → e^{-c}. The threshold is P ≈ (πN)^{1/4} 2^{N/4}; on the scale of α it lies at ln(2)/4 + ln(πN)/(4N) + O(1/N). At P = floor(e^{αN}) with α = ln(2)/4 exactly, all patterns are retrieved with probability → 1.

## 2. Two lemmas

Facts on Gaussians used without further mention: r_μ has density C_N r^{N-1}e^{-Nr²/2}, C_N = e^{N/2+o(N)}, so P(r_μ in J) = e^{-N(min_J I + o(1))} for a fixed closed interval J in (0,∞) of positive length. |ξ| and ξ/|ξ| are independent and the direction is uniform. For two independent directions and fixed 0<u0<u1<1, P(cos in [u0,u1]) = (1-u0²)^{N/2} e^{o(N)}. Since I → ∞ at 0 and ∞, there are 0 < ρ0 < R with P(all r_μ in [ρ0,R]) → 1; call this event 𝓡. (Density for r → 0, ∞: direct tail bounds of chi-square.)

**Lemma 1 (noise).** Let λ < ∞, |y| = r√N with r in [ρ0,R], and let ζ^1..ζ^M be iid N(0,I_N), independent of y, M ≤ e^{αN}. Z = Σ e^{λ y·ζ^j}. For θ > 0 there is c > 0 such that for N ≥ N0, uniformly in r and in τ in [0,R²],

 (i) P( max_j y·ζ^j ≥ τN ) ≤ e^{(α - τ²/(2r²))N};
 (ii) P( max_j y·ζ^j < τN and Z > e^{(λ max(φ_r,τ)+θ)N} ) ≤ exp(-e^{cN});
 (iii) if M ≥ e^{αN}/2, then P( Z < e^{(λφ_r - θ)N} ) → 0, uniformly in r.

*Proof.* (i) Union bound with P(g ≥ s) ≤ e^{-s²/2}. (ii) Let δ > 0 with (λ+1)δ ≤ θ/2. Let N_k be the number of j with y·ζ^j/N in [kδ,(k+1)δ), 0 ≤ k, kδ < τ. N_k is binomial with mean ≤ m_k = e^{(α - (kδ)²/(2r²))N}. Since P(Bin ≥ a) ≤ (e·mean/a)^a, with a = e^{δN} max(m_k,1) we get P(N_k ≥ a) ≤ (e^{1-δN})^{e^{δN}}. There are at most R²/δ+1 layers. Outside these events, layer k contributes at most e^{λ(k+1)δN + δN} max(m_k,1). If m_k ≥ 1, then kδ ≤ r√(2α) and λkδ + α - (kδ)²/(2r²) ≤ λφ_r. If m_k < 1, then λkδ ≤ λτ. Terms with y·ζ^j < 0 add at most e^{αN} ≤ e^{λφ_r N} (take ε = 0). Summing boundedly many terms gives (ii). (iii) Let ε* be the maximizer in the definition of φ_r. Take [ε*-2δ', ε*-δ'], where 0 < δ' < ε*/2 is small. (ε* = min(λr², r√(2α)) is bounded below for r in [ρ0,R].) The number of overlaps/N in this interval is binomial with mean at least e^{(α - (ε*-δ')²/(2r²) - o(1))N}, which is exponentially large, so by Chebyshev it is at least half of its mean with probability → 1. The exponent of their contribution tends to λφ_r as δ' → 0, uniformly in r. ∎

**Lemma 2 (no return).** Let λ < ∞, all |ξ^μ| ≤ R√N, and let 𝔅 be a ball. Suppose there are a vector e with |e| ≤ 2R√N and κ > 0 with (T(x)-x)·e ≥ κN for all x in 𝔅. Then 𝔅 contains no fixed point; for x_0 = ξ^μ, GD with η in (0,1] visits 𝔅 at most C/η times in total with C = C(κ,R,α,λ), the flow spends total time at most C in 𝔅, and no limit point of either lies in the interior of 𝔅.
*Proof.* In 𝔅, |T(x)-x| ≥ κN/|e| ≥ (κ/2R)√N, so there is no fixed point. With d = x_{t+1}-x_t = η(T(x_t)-x_t) and convexity of F, F(x_{t+1}) ≥ F(x_t) + T(x_t)·d, hence E(x_{t+1})-E(x_t) ≤ x_t·d + |d|²/2 - T(x_t)·d = -(1/η - 1/2)|d|² ≤ -(η/2)|T(x_t)-x_t|². Each visit lowers E by at least (η/2)(κ/2R)²N. Finally E(x_0) ≤ |x_0|²/2 - |x_0|²  ≤ 0 and E(x) ≥ |x|²/2 - R√N|x| - αN/λ ≥ -(R²/2+α/λ)N. The flow is the same with dE/dt = -|T(x)-x|². An interior limit point would give infinitely many visits (infinite time). ∎ To exclude limit points on the boundary as well, apply the lemma to a slightly larger ball.
For λ = ∞ the same proof holds with T(x) any maximizing pattern (a subgradient of F) and α/λ = 0.

## 3. Proof of Theorem 2, and the case distinction

I(r)+r²/2 = r² - ½ - ln r has its minimum ½ln2 at r² = 1/2 and is convex; I decreases on (0,1).

*λ ≥ 1.* r0² = 2α. For α < ln2/4, 2α < 0.3466 < 1/e, so I(r0) > r0²/2 = α (this inequality is ln(2α) < -1) and the second part of A is ½ln2 - α > α. For α ≥ ln2/4, α < 1/4, the second part is ½ln2 - α ≤ α. For larger α, A ≤ α since A is non-increasing in α. So α_c^lb = ln2/4.

*λ < 1.* Put q = λ(2-λ) = 1-(1-λ)², x = r0² = 2α/q. While x < 1, the map α ↦ I(r0) - α is strictly decreasing, from +∞ at α = 0 to -q/2 at x = 1; let α_- be its zero. For α < min(α_-, ln2/4) both parts of A exceed α (the second is ≥ ½ln2-α). For α > α_- the first part is < α, or 0. For ln2/4 < α ≤ α_- we have I(r0) ≥ α > 0.1732 > I(1/√2) = 0.0966, so r0² < 1/2 and the second part is ½ln2 - α < α. So α_c^lb = min(α_-, ln2/4).
At α_-: x - 1 - ln x = qx, i.e. y e^{-y} = (1-λ)²/e for y = (1-λ)²x. Since x ≤ 1, y ≤ (1-λ)² < 1 is the smaller root, y = -W0(-(1-λ)²/e). This gives the formula for α_- = qx/2.
α_- = ln2/4 iff qx = ½ln2 and ln x = x - 1 - ½ln2, i.e. x = x_c, q = ln2/(2x_c), λ = λ_c. *Monotone:* H(α,q) = ½(2α/q - 1 - ln(2α/q)) - α has ∂H/∂α < 0 and ∂H/∂q > 0 for x < 1, so α_- increases in q, hence in λ. *Expansion:* x = 1-h, h²/2 + h³/3 + O(h⁴) = q(1-h), q = 2λ-λ², gives h = 2√λ - (10/3)λ + O(λ^{3/2}) and α_- = λ(1-λ/2)(1-h). *Gap:* x < 1 gives α_- < q/2 = α_1 for λ < 1; and ln2/4 < 1/2 = α_1 for λ ≥ 1. ∎

**Cases for α > α_c^lb** (they are exhaustive by the above):

- Case 1: λ < 1 and there is r < min(r0,1) with I(r) < α. (This holds if r0 ≥ 1, or if r0 < 1 and I(r0) < α, by continuity.)
- Case 2: r0² < 1/2 and α > ln2/4. Take r² = 1/2. (λ < 1 with I(r0) ≥ α; or λ ≥ 1 and α < 1/4.)
- Case 3: λ ≥ 1 and α ≥ 1/4. Take r² = 2α + ζ with ζ > 0 small.

In Cases 2 and 3 put s² = 1 + r². Then
 (3.1) r > r0, s > r0, r² > 2α;   (3.2) I(r) < α, I(s) < α;   (3.3) I(r) + r²/2 < 2α.
Check. Case 2: r0² ≥ 2α always (for λ < 1, r0² = 2α/q ≥ 2α), so 2α < 1/2 = r²; I(r) = 0.0966, I(s) = ½(½ - ln 1.5) = 0.0473; (3.3) is ½ln2 < 2α. Case 3 at ζ = 0: I(r) = α - ½ - ½ln(2α) < α because 2α ≥ ½ > 1/e; I(s) = α - ½ln(1+2α) < α; I(r)+r²/2 = 2α - ½ - ½ln(2α) < 2α; use continuity for ζ > 0.
Identity: I(r) + I(s) - ½ln(1 - r²/s²) = I(r) + r²/2, since I(s) = ½(r² - ln(1+r²)) and 1-r²/s² = 1/(1+r²).   (3.4)

## 4. Proof of Theorem 1(a)

Let α < α_c^lb, so α < ln2/4, r0 < 1, I(r0) > α. Take ζ > 0 with r0+ζ < 1 and I(r0+ζ) > α. The expected number of μ with r_μ ≤ r0+ζ is e^{(α - I(r0+ζ)+o(1))N} → 0. On [r0+ζ, R] Fact 0 and continuity give δ > 0 with φ_r ≤ r² - 2δ; also take δ < r0² and 2α + δ < ½ln2.

*Large overlaps.* For r_μ ≥ r0+ζ, P(ξ^μ·ξ^ν ≥ (r_μ²-δ)N | ξ^μ) ≤ e^{-(r_μ²-δ)²N/(2r_μ²)} ≤ e^{δN - |ξ^μ|²/2}. The expected number of such pairs is at most e^{(2α+δ)N} E e^{-|ξ|²/2} = e^{(2α+δ-½ln2)N} → 0.

*Sum.* For λ < ∞ apply Lemma 1(ii) conditionally on ξ^μ with τ = r_μ²-δ, θ = λδ/2, and sum over the P patterns (the bound is doubly exponential). With probability → 1, for all μ: Σ_{ν≠μ} e^{λξ^μ·ξ^ν} ≤ e^{λ|ξ^μ|² - λδN/2}. This is (R3).

*Dynamics.* On 𝓡, moving x from ξ^μ by at most ε√N changes each exponent λx·ξ^ν by at most λεRN. If 8εR < δ, the weight of the patterns ν ≠ μ is at most e^{-λδN/4} on the ball. So there |T(x)-ξ^μ| ≤ 2R√N e^{-λδN/4}, and |DT(x)| = λ|Cov_w(ξ)| ≤ 4λR²N e^{-λδN/4} → 0. T maps the ball into itself and is a contraction, so the fixed point is unique by Banach's theorem and is e^{-cN}-close to ξ^μ. The GD map (1-η)x+ηT(x) also maps the ball into itself with Lipschitz constant 1-η+o(1)·η < 1. D²E = I - DT is positive definite there; the flow converges to the fixed point. For λ = ∞, T = ξ^μ on the whole ball. ∎

## 5. Proof of Theorem 1(b), Case 1 (norm failure)

Let r < min(r0,1), I(r) < α, shrink so that [r, r+ζ] keeps these properties. The number K of μ with r_μ in [r,r+ζ] is binomial with mean ≥ e^{(α-I(r)-o(1))N} → ∞, so K ≥ EK/2 with probability → 1.

By Fact 0 the interval lies in the regime λ < √(2α)/r', φ_{r'} = α/λ + λr'²/2 > r'². Fix a small σ > 0 such that for r' in [r,r+ζ] the same is true at radius (1+σ)r' and (1+σ)r'² < φ_{(1+σ)r'}. Let θ > 0. Call b = ξ^μ good if |F(b)/N - φ_{r_b}| ≤ θ and |F((1+σ)b)/N - φ_{(1+σ)r_b}| ≤ θ. Given b, the other patterns are iid and independent of b. The upper bounds hold by Markov's inequality, since E Σ_{ν≠μ} e^{λy·ξ^ν} ≤ e^{αN+λ²|y|²/2} = e^{λNφ} and the term of b itself is smaller; the lower bounds are Lemma 1(iii). So P(b not good | b) → 0 uniformly for r_b in [r,r+ζ], the expected number of bad ones is o(EK), and with probability → 1 a good b exists.

For this b and |x-b| ≤ ε√N on 𝓡: F is R√N-Lipschitz because T is an average of patterns. Convexity gives
 F((1+σ)b) ≥ F(x) + T(x)·((1+σ)b - x) ≥ F(b) - εRN + σT(x)·b - εRN.
Hence T(x)·b ≤ [ φ_{(1+σ)r_b} - φ_{r_b} + 2θ + 2εR ] N/σ = [ λr_b²(1+σ/2) + (2θ+2εR)/σ ] N, and x·b ≥ (r_b² - εR)N. As λ < 1, choosing first σ, then θ and ε small, (T(x)-x)·(-b) ≥ ½(1-λ)r²N on the whole ball. Lemma 2 with e = -b gives (b) for (R1), (R2). (R3) fails since the noise at b has exponent at least λ(φ_{r_b}-θ')> λr_b² by Lemma 1(iii). ∎

## 6. Proof of Theorem 1(b), Cases 2 and 3, and of Theorem 3(i) (one large overlap)

Let r, s satisfy (3.1)-(3.3). For small δ > 0 put u0 = √(r²+δ)(1+δ)/s, u1 = u0+δ; u0 → r/s as δ → 0. Split the indices into halves B, C. Let 𝓗 be the set of pairs (b,ν), b in B, ν in C, with
 r_b² in [r²,r²+δ], r_ν² in [s²,s²+δ], cos(b,ν) in [u0,u1], and H = |𝓗|.
For such a pair b·ν ≥ |b| s√N u0 ≥ (1+δ)|b|².   (6.1)

*Hits exist: pairwise independence.* Let K, L be the numbers of b, ν with norms in these shells. They are independent binomials whose means → ∞ by (3.2) (take δ small), so K/EK → 1 and L/EL → 1 in probability. Condition on all norms. Directions are iid uniform, so the KL events {cos(b,ν) in [u0,u1]} have a common probability p and are pairwise independent: for disjoint pairs this is clear, and for (b,ν),(b,ν') the two cosines are independent given b with a law that does not depend on b. Hence Var(H | norms) ≤ KLp, and H/(KLp) → 1 in probability if KLp → ∞. By (3.4) and (3.3), EH = EK·EL·p = e^{(2α - I(r) - r²/2 - o_δ(1) - o(1))N} → ∞ for small δ. So H/EH → 1 in probability.

*Most hits are clean.* Call a hit (b,ν) bad if for y = b or y = ν the patterns other than b and ν have Σ e^{λ y·ξ} > e^{λ(|y|² - δ'N)} (λ = ∞: some y·ξ > |y|² - δ'N). Given (b,ν), these patterns are iid N(0,I). By (3.1) and Fact 0, for small fixed δ' (and δ small) φ_{r_y} ≤ r_y² - 3δ' and (r_y² - 2δ')²/(2r_y²) > α + δ' for r_y² in either shell. (For y = ν: s² > r² > 2α.) Lemma 1(i),(ii) with τ = r_y² - 2δ' and θ = λδ' gives P(bad | b,ν) ≤ 3e^{-δ'N}. So E#bad ≤ 3e^{-δ'N}EH, and by Markov #bad ≤ EH/2 with probability → 1. A clean hit exists with probability → 1. No condition on triples such as 3α < ... is needed: such triples can exist, but they are a negligible part of all hits.

*Dynamics at a clean hit.* Let G(x) = max( x·b, (1/λ) ln Σ_{ξ≠b,ν} e^{λx·ξ} ), a convex function. At b: b·ν - G(b) ≥ κN; at ν: |ν|² - G(ν) ≥ κN, with κ > 0. (Use (6.1), cleanness, and |ν|² - ν·b ≥ |ν|(|ν|-|b|) ≥ cN, since s² = 1+r².) As x·ν is linear and G convex, x·ν - G(x) ≥ κN on the whole segment [b,ν], and ≥ κN/2 within ε√N of it on 𝓡, for ε small. There w_ν ≥ 1 - 2e^{-λκN/2}, so |T(x)-ν| ≤ e^{-cN}.
- In the ball about b, (T(x)-x)·(ν-b) ≥ |ν-b|² - (ε√N+e^{-cN})|ν-b| ≥ c'N because |ν-b| ≥ |ν|-|b| ≥ c''√N. Lemma 2 applies with e = ν-b. This proves (b) for (R1), (R2); (R3) fails by (6.1).
- The distance d_t of x_t to the segment satisfies d_{t+1} ≤ (1-η)d_t + ηe^{-cN}, d_0 = 0, so the trajectory stays within e^{-cN} of the segment, and |x_{t+1}-ν| ≤ (1-η)|x_t-ν| + ηe^{-cN}. As T is a contraction near ν (Section 4), x_t converges to the fixed point within e^{-c'N} of ν. The flow is the same.
- |b-ν|²/N = r_b²+r_ν²-2r_b r_ν cos = r²+s²-2r² + O(δ) = 1 + O(δ).
This is Theorem 3(i): Cases 2 and 3 cover λ ≥ 1, and for λ < 1 the choice r² = 1/2 satisfies (3.1)-(3.3) whenever α > ln2/4 and r0² < 1/2. At λ = ∞ use the max version. ∎

**Theorem 3(ii)** is Section 5: for λ < λ_c, α slightly above α_- has r0 < 1, I(r0) < α, and the expected number of good b is exponentially large.

**Theorem 3(iii).** Let α < α_1, so r0 < 1. *Upper bound on the probability.* As in Section 4 for one pattern: P(fail) ≤ P(r_1 ≤ r0+ζ) + e^{αN}P(r_1 ≥ r0+ζ, ξ^1·ξ^2 ≥ (r_1²-δ)N) + doubly exponentially small; the exponents tend to I(r0) and min_{r≥r0} I(r)+r²/2-α as ζ, δ → 0. For (R1), (R2), choose R with I(R) - α > A, so that P(𝓡^c) is negligible. Failure at ε implies failure at every ε' < ε, so take ε' → 0 together with ζ, δ (Section 4 needs 8ε'R < δ). *Lower bound.* For λ < 1, P(fail) ≥ P(r_1 in [r0-2ζ, r0-ζ])(1-o(1)) by Section 5. For every λ and r > r0, given r_1 ≈ r the number of ν with r_ν² in [s²,s²+δ], cos in [u0,u1] is binomial with mean e^{-(r²/2-α+o(1))N} → 0, so it is ≥ 1 with probability of the same exponent, and given that, the pattern is clean and fails with probability → 1 (Section 6). This gives both terms of A for λ < 1. For λ ≥ 1, r0²/2 = α, so I(r0) is at least the second term, which is therefore equal to A. ∎

## 7. Proof of Theorem 4

For ordered pairs (μ,ν), μ≠ν, let X_{μν} = 1{ξ^μ·ξ^ν ≥ |ξ^μ|²}; all patterns satisfy (F1) iff W = ΣX = 0. Given ξ^μ, ξ^μ·ξ^ν/|ξ^μ| = g is N(0,1), so EX = P(g ≥ χ_N) = P(t_N ≥ √N) = p_N and EW = m. Markov gives P(W=0) ≥ 1-m. The asymptotics of p_N follow from the t density c_N(1+t²/N)^{-(N+1)/2}, c_N → (2π)^{-1/2}, by Laplace's method at the end point t = √N.

X_α is independent of the family of all X_β with β disjoint from α. By Theorem 1 of [6] in the README, |P(W=0)-e^{-m}| ≤ min(1,1/m)(b1+b2), where the dependency neighbourhood of a pair is the set of at most 4P pairs that share an index with it (b3 = 0). So b1 ≤ 4P³p_N². For b2 = ΣE X_αX_β over α ≠ β sharing an index:

- (μ,ν),(ν,μ): both events force ξ^μ·ξ^ν ≥ max(|ξ^μ|²,|ξ^ν|²), i.e. ξ^μ = ξ^ν by Cauchy-Schwarz; probability 0.
- (μ,ν),(μ,ν'): given ξ^μ independent, each of probability ≤ ½e^{-|ξ^μ|²/2}; so ≤ ¼E e^{-|ξ|²} = ¼·3^{-N/2}.
- (μ,ν),(μ',ν): given ξ^ν = z, P(ξ·z ≥ |ξ|²) ≤ E e^{½(ξ·z-|ξ|²)} = 2^{-N/2}e^{|z|²/16}; so ≤ 2^{-N}E e^{|z|²/8} = 2^{-N}(4/3)^{N/2} = 3^{-N/2}.
- (μ,ν),(ν,ρ): given z = ξ^ν, ≤ 2^{-N/2}·½E e^{|z|²/16-|z|²/2} = ½(15/4)^{-N/2}. This type occurs twice (as α,β and β,α).

There are at most P³ of each type, so b2 ≤ P³(5/4·3^{-N/2} + (15/4)^{-N/2}) ≤ (9/4)P³3^{-N/2}. For P = O(N^{1/4}2^{N/4}) we have P³p_N² → 0 and P³3^{-N/2} = O(N^{3/4}(2^{3/2}/3)^{N/2}) → 0 since 2^{3/2} < 3. For P = floor(√c(πN)^{1/4}2^{N/4}), m → c. At P = floor(2^{N/4}), m → 0. The event {W=0} is decreasing in P, so the same threshold covers all larger P. ∎
