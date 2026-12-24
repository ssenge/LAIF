# Typical starts with positive correlation: a larger range, a criterion in the whole range, and the limit equations

[E] = typical-starts-energy.md, [F] = typical-starts-full.md, [N] = typical-starts-negative.md, [P] = typical-starts-exponential.md, [CG] = convergence-general.md, [LS] = law-stability-general.md, [UG] = uniqueness-general.md. Notation of [F, Section 0], q = 1+γ,
star quantities at ν: v_*, α_*, β_* = K²α_*, z_*, k_* = β_*/z_*, a_* = 1-qk_*. σ always denotes |y|/√S, y = x-x*.

Theorem A gives convergence from starts that do not depend on G under an explicit condition (S), which is implied by the condition (H⁺) of [F]. Theorem B is a criterion for convergence in the whole range K < √2/(1+γ). Theorem C is about the one-species limit equations only: within the class of states defined in Section 4 (one clock, continuous correlations, finite nonnegative response, no species with a positive average growth rate for ever) every state is constant in time.

## 1. Condition (S)

For ν ∈ 𝒦 let ρ ~ ν, g, g' ~ N(0,1), all independent, Y = ρ+√v_* g, x = Y_+/z_*, w = Y_-, m_x = (E x²)^{1/2} = √v_*/K.
For σ > 0, c ∈ [-1,1] let h = qKσ(cg+√(1-c²)g'), and for λ > 0, μ ∈ R
 Ψ_{λ,μ}(x,w,h) = sup_{p≥0}[(p-x)(h-w+μx)-(λ/2)(p-x)²],
 𝔇(ν,σ,c;λ,μ) = -1+λ/2-μ c m_x/σ+σ^{-2}EΨ_{λ,μ}(x,w,h).
(S): for all ν ∈ 𝒦, σ > 0, c ∈ [-1,1] with m_x+cσ ≥ 0 there are λ > 0, μ ∈ R with 𝔇(ν,σ,c;λ,μ) < 0.

The supremum is attained at p = (x+t/λ)_+, t = h-w+μx. So Ψ is explicit, locally Lipschitz with a constant growing linearly, and
Ψ = [t²-(t+λx)_-²]/(2λ) if x > 0 (then w = 0), Ψ = (h-w)_+²/(2λ) if x = 0.

**Lemma 1 (both ends, whole range).** Let γ ∈ (-1,1), 0 < K < √2/q. There are 0 < σ_0 < Σ_0 and c_1 > 0, depending on (γ,K,𝒦), such that for
σ ≤ σ_0 or σ ≥ Σ_0, all ν ∈ 𝒦, all c: 𝔇(ν,σ,c;λ,0) ≤ -c_1, with λ = q√β_*(ν) for σ ≤ σ_0 and λ = qK/√2 for σ ≥ Σ_0.
*Proof.* μ = 0. Write h = qKσn, n = cg+√(1-c²)g'.
*Small σ.* Ψ ≤ h²/(2λ) if Y > 0, and Ψ ≤ h²1{w<h}/(2λ) if Y ≤ 0. With s = ρ/√v_* ≥ 0, E[g²-1; g > -s] = -sφ(s) ≤ 0, so
E[n²;Y>0] = α_*+c²E[g²-1;Y>0] ≤ α_*. And E[n²; Y ≤ 0, -Y < qKσn] ≤ N²P(|Y| ≤ qKσN)+E[n²;|n|>N], which tends to 0 uniformly if first σ → 0
and then N → ∞, as Y has a density ≤ (2πv_*)^{-1/2} and v_* is bounded below on 𝒦. So 𝔇 ≤ -1+λ/2+q²β_*/(2λ)+o(1) = -1+q√β_*+o(1), and
max_𝒦 q²β_* < 1 by [F,(0)].
*Large σ.* For x > 0, h²-(h+λx)_-² ≤ h_+²+2λx h_-, since h_-²-(h_- -λx)_+² ≤ 2λx h_-. For x = 0, Ψ ≤ h_+²/(2λ). So
EΨ ≤ E h_+²/(2λ)+E x|h| ≤ q²K²σ²/(4λ)+Cσ, and 𝔇 ≤ -1+λ/2+q²K²/(4λ)+C/σ = -1+qK/√2+C/σ. ∎

**Lemma 2.** (H⁺) of [F] implies (S). The set of K in (0,√2/q) for which (S) holds is open.
*Proof.* Take λ = 1, μ = 0. With U = x-w, U' = U+h one has Ψ_{1,0} = ½J(U',U): for x = 0 both are ½(h-w)_+², for x > 0 both are ½(h²-(h+x)_-²).
By [F, Lemma 4], which holds for every correlation of g and h, EΨ_{1,0} ≤ ½(φ(v_*)+δ(z_*))q²K²σ². So 𝔇 ≤ -½(1-q²K²Λ(ν)) < 0.
Openness: the star quantities are continuous in (K,ν), since κ_ν is strictly monotone and continuous in ν [UG, Lemma 5], so Lemma 1 is locally uniform in K. On the remaining compact set of (ν,σ,c) 𝔇 is continuous in (K,ν,σ,c) for fixed (λ,μ), and finitely many
(λ,μ) serve. ∎ (So (S) at K also gives (S) near K. The loss δ(z_*) in [F] is a pointwise bound over all h, here the Gaussian law is integrated.)

**Lemma 3 (uniform form).** Under (S) there are κ > 0 and a finite set 𝓛 of pairs (λ,μ) with min_𝓛 𝔇(ν,σ,c;·) ≤ -4κ for all ν ∈ 𝒦, σ > 0, admissible c.
Without (S) this holds for all σ ∉ (σ_0,Σ_0) (whole range).
*Proof.* Lemma 1 at the ends (finitely many λ suffice: 𝔇(·;λ,0) changes by ≤ C|λ-λ'| uniformly there, since σ^{-2}EΨ_{λ,0} ≤ C and is Lipschitz in λ),
compactness and continuity in between. ∎

## 2. Theorem A

**Proposition 4 (energy).** (a) Under (S), for fixed M, T, ε it is e.l. that for all t ≤ T
 S^{-1}(V^0(x^M))' ≤ -2κσ²+C E_M+ε and ≤ -κσ²+C, C free of M, T, ε. (1)
(b) For every 0 < K < √2/q (no further condition): S^{-1}(V^0(x^M))' ≤ -2κσ²+C_2 1{σ_0 < σ < Σ_0}+C E_M+ε, C_2 free of M, T, ε. (2)
*Proof.* As in [F, Theorem A⁺] it is enough to bound 𝖥(p) = y·(-y-w+KGy), y = p-x, for an adapted vector p ≥ 0, |p| ≤ R_M√S, under P_{x,w}, (x,w) a good
pair. By [F, (7)], 𝖥(p) ≤ Σ y_i(h_i-w_i)-|y|²+CεS with h = qKζ_y. Let c = e·y/|y|, so y·x = cσ√S|x|, and cσ+|x|/√S = e·p/√S ≥ 0.
For any (λ,μ) ∈ 𝓛, by the definition of Ψ,
 Σ y_i(h_i-w_i) ≤ ΣΨ_{λ,μ}(x_i,w_i,h_i)+(λ/2)|y|²-μ y·x.
Here x_i = (Y_i)_+/z_*, w_i = (Y_i)_-, Y_i = r_i+√v_S ĝ_i. By [F, (8)] emp(r_i,ĝ_i,(ζ_y)_i) is W_2-close to ν_S⊗N(0,Σ), Σ_11 = 1, Σ_12 = cσ, Σ_22 = σ², and this is
the law of (ρ,g,h/(qK)) in Section 1. As v_S is close to v_*, and Ψ has linearly growing local Lipschitz constants and 𝓛 is finite,
 S^{-1}𝖥(p) ≤ σ²𝔇(ν_S,σ,c;λ,μ)+η(σ), where η is as small as we like, uniformly for σ_1 ≤ σ ≤ R' for any fixed σ_1 > 0 (|μ||m_x-|x|/√S|σ is included in η).
(The constraint m_x+cσ ≥ 0 may be violated by an arbitrarily small amount; by continuity 𝔇 ≤ -3κ there still.) For σ < σ_1, 𝖥(p) ≤ |y||h|+CεS ≤ C'(σ_1²+ε)S,
which is ≤ εS-3κσ²S for small σ_1 after renaming ε. With Lemma 3, S^{-1}𝖥 ≤ -3κσ²+ε under (S), and in the whole range for σ ∉ (σ_0,Σ_0). For σ in the shell
use 𝖥 ≤ |y||h|+CεS ≤ C_2S. The transfer to x* and the step to all t ≤ T are those of [F, Theorem A⁺] ((b): the indicator is replaced by that of a
slightly larger shell; rename σ_0, Σ_0). The second bound in (1) follows from E_M ≤ 3σ+C and Young's inequality. ∎

**Theorem A.** Let γ ∈ (-1,1), 0 < K < √2/(1+γ), and assume (S). Then the conclusion of [F, Theorem 1] holds: there are ε_0, C, c > 0 depending on
(γ,K,a,b,R_0,m_0) only, such that with probability ≥ 1-Ce^{-cS} for all (B,r̃), X(0) as in [F,(1)] the solution is global, X(t) → x*(B,r̃), and
V(X(t))+∫_t^∞|X-x*(B,r̃)|² ≤ CS/log(2+t). In particular for the model S^{-1}∫_0^∞ w·x dt ≤ C on this event, one event for all times.
*Proof.* The proof of [F, Theorem 1] uses (H⁺) only through the two bounds of [F, Theorem A⁺]. Replace them by (1). The last statement is the converse
part of [E, Theorem 3]. ∎

**Range for r = 1** (𝒦 = {δ_1}; floating point evaluation of (S) on a grid, not interval arithmetic):

| γ | 0.05 | 0.1 | 0.2 | 0.3 | 0.4 | 0.5 | 0.6 | 0.7 | 0.8 | 0.9 |
|---|---|---|---|---|---|---|---|---|---|---|
| K_loc | 0.771 | 0.754 | 0.723 | 0.697 | 0.674 | 0.655 | 0.640 | 0.628 | 0.622 | 0.626 |
| K_new of [F] | 1.314 | 1.227 | 1.081 | 0.963 | 0.867 | 0.786 | 0.717 | 0.659 | 0.608 | 0.565 |
| largest K at which (S) was found to hold | 1.342 | 1.273 | 1.146 | 1.035 | 0.940 | 0.858 | 0.787 | 0.726 | 0.673 | 0.626 |
| √2/(1+γ) | 1.346 | 1.285 | 1.178 | 1.087 | 1.010 | 0.942 | 0.883 | 0.831 | 0.785 | 0.744 |

Monotonicity of (S) in K is not proved. Below K_new (S) follows from Lemma 2; above K_new it was evaluated only at the listed value and at those of its multiples by 0.98, 0.95,
0.92, 0.9, 0.88 that exceed K_new. For γ = 0.3, 0.5, 0.8 (S) fails numerically at 1.02 times the listed value, for γ = 0.1 at 1.005 times. The row on (S) is numerical and is not part of Theorem A.

## 3. Theorem B (whole range): only the shell matters

**Theorem B.** Let γ ∈ (-1,1), 0 < K < √2/(1+γ), 0 < σ_0 < Σ_0 the ends of the shell of Proposition 4(b), slightly enlarged; they depend on (γ,K,R_0,m_0) only. For each C_0 there are T_1 < ∞ and an e.l. event, depending on
(γ,K,a,b,R_0,m_0,C_0) only, on which: if Leb{s ≤ T_1 : σ_0 ≤ |X(s)-x*|/√S ≤ Σ_0} ≤ C_0, then the conclusion of [F, Theorem 1] holds, with ε_0, C, c that depend also on C_0. Also for each T, ε e.l. for all t ≤ T
 S^{-1}V^0(X(t))+κ∫_0^t|X-x*|²/S ≤ S^{-1}V^0(x(0))+C_2 Leb{s ≤ t : σ_0 ≤ |X(s)-x*|/√S ≤ Σ_0}+ε. (3)
*Proof.* Fix τ = σ_0/2, with σ_0 from (2). Given T and ε, integrate (2) for x^M. By [E, Theorem 2 and (7), (8)] (valid in the whole range) TsupE_M is small for M large, and for M large sup_{t≤T}|V^0(X)-V^0(x^M)| ≤ ϵS and ∫_0^T|X-x^M|² ≤ ϵS. So the shell time of
x^M is at most that of X for a shell enlarged by τ on both sides, plus ϵ/τ², and κ∫|X-x*|² ≤ 2κ∫|x^M-x*|²+2κϵS. Choose ϵ small, then M large, then the ε of (2) small, and rename σ_0, Σ_0 and κ. This is (3).
Now let C_0 be given. Put C_3 = C_2C_0+1+C, where S^{-1}V^0(x(0)) ≤ C e.l. Under the hypothesis, (3) with T = T_1 and ε = 1 gives [E, (9)] with η = κ and this C_3, which is free of T_1. The sufficiency proof of [E, Theorem 3] from (9) on fixes δ, then T_1 = T_1(δ,C_3,κ), and gives the conclusion.
[E, Theorem 3] is stated for γ > 0, but this part of its proof does not use the sign of γ; for γ ≤ 0 the conclusion also holds by [F, Corollary 1]. ∎

So a typical trajectory that does not converge spends an unbounded time at distances of order √S from x*, bounded below and above: for each C_0, more than C_0 before the time T_1(C_0), up to an event of exponentially small probability.

## 4. The limit equations

This section is about the one-species limit equations. That the finite system follows these equations on time scales that grow after S → ∞ is not proved here, so Theorem C says nothing about the finite system.

**Definition.** Let γ ∈ [0,1), 0 < K < √2/(1+γ), ν ≠ δ_0 a law on [0,R_0], ρ ~ ν. An *ageing state* consists of jointly measurable processes ξ_t ≥ 0, ω_t (t > 0), with E ξ_t², E ω_t² bounded, and a finite
measure r ≥ 0 on [0,∞), such that with Ξ(t) = ∫_0^tξ, W(t) = ∫_0^tω:
 (i) W(t) ≥ 0 and ξ_tW(t) = 0, for a.e. t (so ξ_tω_t = 0 for a.e. t, because W' = 0 a.e. on {W = 0});
 (ii) ξ_t-ω_t = ρ+Kζ_t+γK²∫r(dℓ)ξ_{te^{-ℓ}}; ζ is a centred Gaussian process independent of ρ with E ζ_tζ_s = E ξ_tξ_s;
 (iii) E ξ_tζ_s = K∫r(dℓ)E ξ_{te^{-ℓ}}ξ_s for all t, s > 0 (Gaussian integration by parts, r = mean response);
 (iv) E ξ_tξ_s = C(log t-log s), C continuous, and E ρξ_t = R does not depend on t.
Meaning: -ω is the averaged growth rate, W = -log x on the scale t, r ≥ 0 because for γ ≥ 0 equation (10) of [N] has a nonnegative kernel. Drift on a
logarithmic time scale, with species that become rare and return for ever, is allowed. A *stationary state* is the same for t ∈ R with te^{-ℓ} replaced by t-ℓ, C a function of t-s, and (i) replaced by

 (i') E ξ_tω_t = 0, and ω̄ ≥ 0 almost surely, where ω̄ is the limit in L² of T^{-1}∫_0^Tω_s ds.

Here -ω_t is the growth rate at time t. The limit exists: ξ and ζ have covariances that are continuous and depend on t-s only, so their time means converge in L² to some ξ̄, ζ̄ by the mean ergodic theorem. The time mean of ξ_{·-ℓ} has the same limit ξ̄ for each ℓ, and by dominated convergence in ℓ (r is finite) ω̄ = (1-γK²r([0,∞)))ξ̄-ρ-Kζ̄. The first part of (i') says that the mean abundance is constant, as ξ' = -ξω. The second part says that no species grows on average for ever; ω_t itself may change sign, also chaotically.
Both definitions are satisfied by the law of x*: ξ = (ρ+Kζ)_+/z_*, ω = (ρ+Kζ)_-, r = (α_*/z_*)δ_0, with ζ constant in time. They are restrictive in these points: one clock, t or log t; C is continuous at 0, so in the ageing case there are no additional fluctuations on time scales shorter than order t; in the stationary case (i') is an assumption for species with ξ = 0: a state seen only on a time window in which rare species are still growing back need not satisfy it; r is a finite measure, so there is no lasting response to times of smaller order; γ ≥ 0.

**Theorem C (limit equations).** Let γ ∈ [0,1), 0 < K < √2/(1+γ). In an ageing or stationary state in the sense of the definition ξ_t = ξ does not depend on t (up to a modification), ξ = (ρ+Kζ)_+/z with ζ ~ N(0,E ξ²) independent of ρ, and the law of (ρ,ξ) is the star law at ν, i.e. that of
x* in the limit.
*Proof.* Put X = K²r([0,∞)). By (ii), (iii), for all t, s with h = log(t/s) (h = t-s in the stationary case)
 -E ξ_tω_s = R-C(h)+K²∫r(dℓ)C(h-ℓ)+γK²∫r(dℓ)C(h+ℓ), (4)
as C is even. *h = 0.* By (i) and Bochner's theorem, C(h) = ∫cos(θh)F(dθ), F ≥ 0 finite and symmetric,
 R = C(0)-qK²∫r(dℓ)C(ℓ) = ∫F(dθ)(1-q r_c(θ)), r_c(θ) := K²∫cos(θℓ)r(dℓ), |r_c| ≤ X. (5)
*Mean over s.* Fix t. With s = e^τ, ∫_0^Hω_{e^τ}dτ = [W(s)/s]_{s=1}^{e^H}+∫_0^HW(e^τ)e^{-τ}dτ ≥ -W(1). As ξ_t ≥ 0, the mean over τ ∈ [0,H] of E ξ_tω_s has lim inf ≥ 0 as H → ∞. In the stationary case the mean over s ∈ [0,H] tends to E ξ_tω̄ ≥ 0. The mean of
C(h+·) tends to C_0 := F({0}). So by (4)
 μ := C_0(1-qX)-R ≥ 0. (6)
R > 0: otherwise ξ_t = 0 a.s. on {ρ > 0}; W/t = t^{-1}∫(ξ-ρ-Kζ)-γK²(…) ≤ -ρ-Kt^{-1}∫_0^tζ there, with (…) ≥ 0, and this is < 0 with positive probability, as
the Gaussian variable is symmetric and independent of ρ. In the stationary case ω̄ = -ρ-Kζ̄ on {ρ > 0}, with ζ̄ the time mean of ζ, which contradicts (i') in the same way. So (6) gives C_0 > 0 and X < 1/q. Subtract (5) from (6):
 0 ≤ μ = -∫_{θ≠0}F(dθ)(1-q r_c(θ)) ≤ -(1-qX)F(R\{0}) ≤ 0.
So F is concentrated at 0, C is constant, E(ξ_t-ξ_s)² = 0, and μ = 0. Then ζ_t = ζ, and (ii) reads zξ-ω = ρ+Kζ, z = 1-γX > 0, so ω does not depend on t; in the ageing case W = tω ≥ 0 and ξω = 0, so
ξ = (ρ+Kζ)_+/z. In the stationary case ω = ω̄ ≥ 0, and E ξω = 0 gives ξω = 0, with the same conclusion. With s² = E ξ², u = 1/(Ks), (iii) gives X s² = K E ξζ = K²s²P_ν(u)/z, so z²-z+γK²P_ν(u) = 0, and E ξ² = s² gives
z² = K²F_ν(u). So K(F_ν(u)+γP_ν(u)) = √F_ν(u), that is κ_ν(u) = K, and u = u_*(ν) by [UG, Lemma 5]. ∎

Remark. The proof does not use K < √2/(1+γ). As κ_ν(u) < κ_ν(0) = √2/(1+γ) for u > 0, it also shows that no ageing or stationary state in the sense of the definition exists for K ≥ √2/(1+γ).

## 5. Scope

- Theorem A: γ ∈ (-1,1), under (S). For r = 1 the range of K given by (S) is evaluated in floating point only. Theorem B: the whole range, with a hypothesis on the trajectory. For γ > 0 convergence in the whole range without a hypothesis is not proved.
- Theorem C: limit equations only, in the sense of the definition in Section 4. It is not proved that solutions approach such a state.
- Constants are not explicit.
- Quoted: [F, (0), (7), (8), Lemma 4, proofs of Theorems A⁺ and 1]; [E, Theorems 2 and 3]; [N, (10)]; [UG, Lemma 5].
