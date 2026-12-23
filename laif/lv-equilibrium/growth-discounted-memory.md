# Growth from typical starts at and above the limit for every correlation up to 0.175

Quoted: [V] [growth-velocity-comparison.md](growth-velocity-comparison.md), [I] [growth-memory-identity.md](growth-memory-identity.md), [S] [growth-small-correlation.md](growth-small-correlation.md), [W] [wandering-directions.md](wandering-directions.md), [M] [time-mean-bounded-solutions.md](time-mean-bounded-solutions.md), [C] [unbounded-growth-correlated.md](unbounded-growth-correlated.md), [P] [growth-positive-correlation.md](growth-positive-correlation.md), [L] [growth-lower-threshold.md](growth-lower-threshold.md).
Setting of [V], [I]: x_i' = x_i(1-x_i+K(Gx)_i), Var G_ij = 1/S, Cov(G_ij,G_ji) = γ/S, Var G_ii = (1+γ)/S, K_c = √2/(1+γ), x(0) ∈ [a,b]^S independent of G, 0 < a ≤ min(1,b). "e.l." = with probability ≥ 1-Ce^{-cS}, C, c free of S. φ_0 = (2π)^{-1/2}, φ_1 = √2φ_0, φ_2 = 2φ_1, κ = K/K_c-1, κ' = κ/(1+κ).

**Theorem 1.** Let 0 < γ ≤ 0.175 and K ≥ K_c = √2/(1+γ). For each B ≥ 1 there is T = T(B,γ,K,a,b) such that e.l. |x(t)|² > BS at some t ≤ T before the end of the interval of existence.

3-2√2 = 0.17157… lies inside the range. So the gap 1/(2√γ) ≤ K ≤ K_2(γ) for 0.163 < γ < 3-2√2 is closed too. The proof is computer-assisted at (I1), (I2), (I3) of Section 7 (`sim/growth_discounted_memory.py`).

**Theorem 2 (passage to the limit, all γ).** Let γ ∈ (0,1), K_c ≤ K ≤ √2, and suppose the conclusion of Theorem 1 fails for some B. Then there is a limit system in the sense of Section 1, with Λ = B. No bound for the kernel of the memory enters.
**Corollary.** Let γ ≤ 0.185, K ≥ K_c. If every limit system of Section 1 has the property (P) (for a.e. t no species with KZ_t < -t grows), the conclusion of Theorem 1 holds.

*Idea.* (1) The limit needs no kernel. The memory is a contraction of X, so it is bounded in L². Mass of X² that escapes to few species is harmless, because X-KγM is dominated by a Gaussian supremum, so the energy balance stays exact.
(2) The kernel does have a bounded mass if the lag is discounted by a factor (σ_v/σ_t)^a, a < 1 small. A bound D for this mass gives D ≤ KP/(1-KγD), P the discounted share of species that have grown recently. If 4K²γP < 1, a zone around 1/(2Kγ) is forbidden, and D stays below it by induction in time.
P is smaller than 1 by a definite amount: most species with a negative field have not grown for a while, because the direction turns slowly. For this a crude speed bound is enough, and it follows from the contraction property alone.
(3) So only memory from very far back could let a species with KZ < -t grow. Its effect is tiny: (P) holds up to an error in L², of order 10^{-6} after a few rounds. The inequalities of [V] have room for it.

## 1. The limit systems (all γ ∈ (0,1), K_c ≤ K ≤ √2)

Suppose the conclusion fails for B; Λ = B. As in [S, after Proposition 1] there are finite systems 𝒮_k with admissible T_k → ∞ for which the objects of [S, Proposition 1] exist on [0,T_k] with errors ε_k → 0 (chosen after T_k):
paths X (nondecreasing, X_0 = 0), Z, M on one probability space, with g_l independent N(0,1), Q_l orthonormal, X_t = Σ_lC_l(t)Q_l, Z_t = Σ_lC_l(t)g_l, M_t = Σ_lE[X_tg_l]Q_l.
(a) to (d) of [S, Proposition 1] and their proof use no condition on γ < 1. The kernel (e) is not needed in this section. M ≥ 0 and M nondecreasing, up to small errors, is [C, Lemma 4] for each grid vector.
As in [I, Proposition 1] add the vectors n_t = (ζ_X̂(t))_+ for t ∈ {1,2,…,⌊T_k⌋} at the end of the list of adapted vectors. So for these t there is ζ'_t, jointly Gaussian with Z, E ζ'_t² = ½σ_t², E Z_tζ'_t = E X_tZ_{t+}, E M_tZ_{t+} = E X_tζ'_t, up to small errors.
σ_t = ‖X_t‖ = ‖Z_t‖; c_1t ≤ σ_t for t ≥ C_Λ, ‖X_t-X_s‖ ≤ √Λ|t-s|+ε_k [S].

**(1.1) Contraction.** Let J be the isometry with Jg_l = Q_l, and 𝖯 the projection of L² on the span of the g_l. Then X_t = JZ_t, M_t = J𝖯X_t. So ‖M_t-M_s‖ ≤ ‖X_t-X_s‖.

**(1.2) Domination.** W_t := X_t-KγM_t satisfies |W_t| ≤ t+K sup_{s≤t}|Z_s|+C log(2+bt)+e_t, ‖e_t‖ ≤ C_Λ+small. Indeed X = F-log(x/x(0)) ≥ F-log_+(x/a), and by [S, (1)] X_t ≤ log(1+bt)+sup_{s≤t}F(s)_+, where F(s) = s+K(Z_s+γM_s)+small ≤ t+K sup|Z|+KγM_t+small.

*Limits.* Let λ_k → ∞, T_k/λ_k → ∞. Z^k_t = Z_{λ_kt}/λ_k, same for X, M. Covariances are equi-Lipschitz; X^k, M^k are bounded in H¹_loc by (1.1), so tight in C[0,j]. A **limit system** is a limit in law along a subsequence of (Z^k,X^k,M^k) in C[0,∞)³. By scaling, "at time t" may always be read as "at time 1" of another limit system. 𝔏 is the set of all limit systems of the fixed sequence 𝒮_k. Put σ_t = ‖Z_t‖.

**Proposition 1.** Each limit system satisfies, for all s, t, u:
 (l1) Z is centred Gaussian; X, M ≥ 0 are nondecreasing, continuous, X_0 = 0; X_t = sup_{r≤t}F(r)_+, F(t) = t+K(Z_t+γM_t); c_1t ≤ σ_t ≤ √Λt; X, Z, M are Lipschitz in L²; E Z_sZ_t ≥ 0.
 (l2) E ΔXΔ'X ≤ E ΔZΔ'Z for increments over any two intervals. In particular ‖X_t‖ ≤ σ_t.
 (l3) E Z_uZ_t = E X_u(X_t-KγM_t)+KγE X_tZ_u.
 (l4) There is ζ'_t, jointly Gaussian with Z_t, E ζ'_t² = ½σ_t², E Z_tζ'_t = E X_tZ_{t+}, E M_tZ_{t+} = E X_tζ'_t.
 (l5) With p = X_t/σ_t, Y = Z_t/σ_t, s = √2E pY_+ ∈ [0,1], τ = √(1-s²), c_0 = E pY: ‖M_t/σ_t-c_0p‖ ≤ η_t := (√3/2)τ.
*Proof.* (l1) [W, Section 10]: by [S, (1)] X^k_t = λ_k^{-1}log(1+x(0)∫_0^{λ_kt}e^F), Laplace's method and locally uniform convergence of F. E Z_sZ_t is a limit of E X^k_sX^k_t ≥ 0.
(l2) Fatou's lemma, as products of increments of X^k are ≥ 0 and E Δ X^kΔ'X^k = E ΔZ^kΔ'Z^k.
(l3) Before the limit E Z_uZ_t = E X_uX_t = E X_uW_t+KγE X_uM_t and E M_tX_u = E X_tZ_u [S, (d)]. By (1.2) (W^k_t)² is uniformly integrable (suprema of Gaussian processes, plus an error with norm → 0), X^k_u is bounded in L², so E X^k_uW^k_t converges to the value in the limit. So does E X^k_tZ^k_u.
(l4) As (l3), for times t_k → t with λ_kt_k ∈ {1,2,…} and continuity: M^k, X^k are bounded in L², the other factors are Gaussian.
(l5) Before the limit let σ = 1. 𝖯p = c_0Y+G with G Gaussian, independent of Y, so M = c_0p+JG by (1.1). ‖JG‖² = ‖G‖² = E pG = E p'G, p' = p-√2sY_+ (E Y_+G = 0). ‖p'‖² = 1-s². Let u = ‖p'1{Y<0}‖, v = ‖p'1{Y>0}‖. On {Y<0} p' = p ≥ 0, so
E p'G ≤ u‖G_+1{Y<0}‖+v‖G1{Y>0}‖ = ‖G‖(u/2+v/√2) ≤ ‖G‖(√3/2)τ. s, c_0 converge and the norm is weakly lower semicontinuous. ∎

This proves Theorem 2.

**Lemma 1 (uniformity).** For each ε > 0 there are t_1, k_0 such that for k ≥ k_0 and t ∈ [t_1,T_k/t_1] the following quantities of 𝒮_k at time t are, all together, within ε of the values that one system of 𝔏 has at time 1: ρ_t = t/σ_t, s_t, the cosines of Y_s, Y_t for σ_s ≥ e^{-H}σ_t (H fixed), E sup{(G_s)_+: s ≤ t, σ_s ≥ e^{-h}σ_t} for h ≤ H, up to "≤ value+ε", where G_s = Y_s-(E Y_sY_t)Y_t, and ‖(KγM_t-X_t)_+1{Z_t<0}‖/σ_t.
*Proof.* Otherwise there are t_k → ∞, T_k/t_k → ∞ that violate it. Take a limit system for λ_k = t_k. The first items converge. Suprema of the Gaussian processes converge in L¹, and limits of the windows lie in the closed window. For the last item use that W² is uniformly integrable by (1.2), and P(Z_t = 0) = 0. ∎

## 2. Statics
In a limit system at time t: 𝓂 = M/σ, V = X-F ≥ 0, ρ = t/σ > 0, m = E pY_-, B = 2E𝓂Y_+, B_*(s) = s²-τ√(1+τ²/2+2sτ/π) as in [I].
By (l2) ‖p‖ ≤ 1. The proof of [I, Lemma A] uses (l4), p ≥ 0, M ≥ 0 and ‖p-√2sY_+‖² ≤ 1-s² only. So
 B ≥ max(0, B_*(s), s²-√2sm-√(3/2)τ²), m ≤ τ/√2. (2.1)
Testing p ≥ ρ+K(Y+γ𝓂) with √2Y_+:
 φ_1ρ ≤ s-(1+κ)(1+γB)/(1+γ). (2.2)
As in [I, Lemma 2(b)]: if κ ≤ φ_1q̂ and c := ½-(1+φ_1q̂)(1+√(3/2))γ/(1+γ) > 0, then φ_1ρ+κ ≤ Am, A := (1+φ_1q̂)√2γ/(1+γ). (2.3)

## 3. A species with negative field that grows
Put r_t = ρ_t/K, χ_t = (Kγ𝓂_t-p_t)_+/K, δ_t = ‖χ_t1{Y_t<0}‖. As c_0 ≤ 1/√2 and Kγ/√2 < 1, (l5) gives Kγ𝓂-p ≤ Kγ(𝓂-c_0p), so
 δ_t ≤ γη_t = (√3/2)γτ_t. (3.1)
*(i)* If x_t > 0 (x = X'), then V = 0, p = ρ+K(Y+γ𝓂); so on A_t := {x_t > 0, Z_t < 0}: (|Y_t|-r_t)_+ ≤ χ_t. (3.2)
*(ii) Last growth.* Let X_t > 0 and let g ≤ t be the last time with X_g = F(g), so X_t = X_g. As M_g ≤ M_t: X_t ≤ t+KZ_g+KγM_t, that is
 -Z_g/σ_t ≤ r_t+χ_t. (3.3)

**Lemma 2 (widths).** Let Y ~ N(0,1), χ ≥ 0, and let E be an event with E ⊂ {Y<0}, c|Y| ≤ R+χ on E, ‖χ1_E‖ ≤ δ, where c ∈ (0,1], and R ≥ 0 is a random variable independent of Y.
 (a) P(E) ≤ (φ_0/c)(E R+(3cδ²/φ_0)^{1/3}).
 (b) If c = 1, R = r is constant and v_1 ~ N(0,1) is independent of Y, then E(v_1)_+²1_E ≤ ½φ_0(r+4φ_0(3δ²/(2φ_0²))^{1/3}).
*Proof.* For h ≥ 0 and θ > 0: h1_E ≤ (h-θ(c|Y|-R)_+²)_+1{Y<0}+θχ²1_E. The density of Y is ≤ φ_0. (a) h = 1, w = θ^{-1/2}: P(E) ≤ (φ_0/c)(E R+2w/3)+δ²/w², and w³ = 3cδ²/φ_0 gives the claim. (b) h = (v_1)_+², E(v_1)_+² = ½, E(v_1)_+³ = 2φ_0: the bound is ½φ_0r+(4/3)φ_0²w+δ²/w², and w³ = 3δ²/(2φ_0²). ∎
Write b(δ) = (3δ²/φ_0)^{1/3}, b'(δ) = 4φ_0(3δ²/(2φ_0²))^{1/3}.

## 4. Speed and overlap with positive widths
This is [V, Sections 3 to 5] with three changes. At a.e. t let x = X', z = Z', μ = M', a = ‖z‖ (in this section only). All statements are for a.e. t.
*Energy.* xV = xV' = 0 and V' = x-1-K(z+γμ) give E x(x-Kγμ) = E x+KE xz. (l3) for increments gives a² = E x(x-Kγμ)+KγE xz. So a² = E x+K(1+γ)E xz, and ‖x‖ ≤ a by (l2). These are [V, (3.1)] and an inequality in place of ‖x‖ = ‖z‖.
If σ' = 0, then E xX ≤ E zZ = 0 by (l2), so x = 0 and a = 0. Let z = σ'Y+v, ω = ‖v‖, N = x-√2z1{Z>0}, H = ‖N1{Z>0}‖², L = ‖x1_A‖², n = E x. As E z²1{Z>0} = a²/2:
 H+L = ‖x‖²+a²-2√2E xz1{Z>0} ≤ 2κ'a²+2(1-κ')n+2√2E xz1_A. (4.1)
*Turning speed.* [V, (3.4)] is unchanged: H ≥ (σ'²/π)J(ω/σ'), J(ξ) = (1+ξ²)arctan ξ-ξ.
*The set A.* By (3.2) and Lemma 2, with b_t = b(δ_t), b'_t = b'(δ_t): P(A) ≤ φ_0(r+b), E v_+²1_A ≤ ½ω²φ_0(r+b'), E Y²1_A ≤ (r√(φ_0(r+b))+δ)². (4.2)
Let λ ∈ (0,1), 𝓗 = H+λL, y = √𝓗/σ', κ̂ = 1/σ', ξ = ω/σ'. As in [V, (3.5)], with (4.2) in place of P(A) ≤ φ_0r:
 y² ≤ φ_2κ̂+2κ'+ŝκ̂y+c_ωξ², ŝ = √(2+4φ_0 sup(r+b)/λ), c_ω = 2κ'+φ_0 sup(r+b')/(1-λ), (4.3)
the suprema over t. Let d ∈ (0,1), 2c_ω < d, v_d = sup_ξ[ξ²-(d/c_ω)J(ξ)/π], κ_e = (2κ'+v_dc_ω)/φ_2. Then y ≤ √(φ_2(κ̂+κ_e)/(1-d))+ŝκ̂/(1-d).
In the clock ℓ = log σ let ρ_t ≤ ρ̂ for all t. ∫κ̂dℓ ≤ ρ̂(1+h) over a lag h [V, Section 4]. So ∫y dℓ over the lag h is at most
 S*(h) := √(φ_2h(ρ̂(1+h)+κ_eh)/(1-d))+ŝρ̂(1+h)/(1-d), (4.4)
and the length of the path Y on the unit sphere over the lag h is at most Θ(h) := h𝒢(S*(h)/h), 𝒢 the inverse of √(J/π), which is concave [V, Section 4]. Θ is nondecreasing.
*Overlap.* [V, Section 5] with (4.2): for Y_s, Y_t at angle θ, E(Y_t)_-²1_{A(s)} ≤ 2E Y_s²1_A+2θ²E η_-²1_A, η independent of Y_s. So m(t) ≤ 𝓜, where 𝓜 is the supremum of ∫_0^∞e^{-h}Ψ(h,S(h))dS(h) over nondecreasing absolutely continuous S ≤ S*, S(0) = 0, and with θ̄ = min(π/2,h𝒢(S/h)), j(θ) = θ-sin θcos θ,
 Ψ² = j(θ̄)/(2π)+λ^{-1}[2 sup(r√(φ_0(r+b))+δ)²+θ̄²φ_0 sup(r+b')]. (4.5)
For δ = 0 these are the bounds of [V]. This proves the Corollary: with (P) one has δ = 0 in (4.2), and the end of the proof is the one of [I, Proposition 3].

## 5. The share of species that have grown recently
Let c_h = cos Θ(h) for Θ(h) < π/2. For a limit system at time t, h > 0 let E_h = {Z_t < 0 and -Z_s/σ_t ≤ r_t+χ_t for some s ≤ t with σ_s ≥ e^{-h}σ_t}.
**Lemma 3.** P(E_h) ≤ 𝒫(h) := min{½, (φ_0/c_h) sup_t[e^hr_t+φ_0Θ(h)+(3c_he^{2h}δ_t²/φ_0)^{1/3}]}, 𝒫(h) := ½ if Θ(h) ≥ π/2.
*Proof.* Y_s = cos θ_sY_t+G_s, G independent of Y_t, θ_s ≤ Θ(h). On E_h, for the s in question, cos θ_s|Y_t|-G_s = -Y_s ≤ (σ_t/σ_s)(r_t+χ_t). So c_h|Y_t| ≤ e^hr_t+sup(G_s)_++e^hχ_t. G_t = 0, and dG_s is the projection of dY_s orthogonal to Y_t, so E sup(G_s)_+ ≤ E∫(dG_s)_- ≤ φ_0Θ(h). Use Lemma 2(a). ∎
For a ∈ (0,1) put P_a := ½+∫_0^∞ae^{-ah}𝒫(h)dh. (5.1)

## 6. The kernel
**Proposition 2 (kernel on bounded times, all γ).** Let 𝒮 be one of the finite systems on [0,T]. There are a random path f ≥ 0, ‖sup_t|∫_0^tf-X_t|‖ small, nonnegative measures R_t(·) (random) and w(t,·) = E R_t(·) on [0,t], with X^f = ∫f, π_t(s) = f(s)e^{-(X^f_t-X^f_s)} and
 R_t(A) = ∫_0^tπ_t(s)K[1_A(s)+γ∫w(s,du)R_u(A)]ds, M_t ≤ ∫w(t,dv)X_v+small. (6.1)
There is h_0 = h_0(Λ,K,γ,b) such that for every interval I of length ≤ h_0: w(s,I) ≤ 1/(4Kγ) for s ∈ I, and sup_{s∈I}R_s(I) ≤ 2Kmin(1,∫_If), E[2K∫_If] ≤ 1/(4Kγ). And all masses R_t([0,t]) are ≤ C(T), C(T) = C(T,Λ,K,γ,b) free of the cap, the grid and S.
*Proof.* f is the path of [S, proof of Proposition 1]; ‖f_s‖ ≤ C_1(Λ,b)+small by the a priori bound in [C, Section 1]. (6.1), left, is [S, (4)], a Volterra equation with bounded kernels (f ≤ C_{M_0}, M_0 the cap): the solution exists, and is continuous, as long as the masses stay bounded. ∫_0^tπ_t ≤ 1 and π_t ≤ f.
*One cell.* I = [α,α+h_0], h_0 = 1/(8K²γC_1)(1-small). As long as sup_{s'≤s,s'∈I}w(s',I) ≤ 1/(2Kγ): sup_{u≤s}R_u(I) ≤ K∫_αsf∧1·[1+½K^{-1}sup_{u≤s}R_u(I)], so sup_{u≤s}R_u(I) ≤ 2Kmin(1,∫_If), and w(s,I) ≤ 2KC_1h_0 ≤ 1/(4Kγ). By continuity this holds on all of I.
*Several cells.* Divide [0,T] into cells I_1 < I_2 < … of length ≤ h_0. We show by induction on i-j that A_{ij} := ess sup sup_{s∈I_i}R_s(I_j) is bounded by constants. For i = j it is ≤ 2K. Let i > j, s ∈ I_i, 𝒴 = sup_{u≤s}R_u(I_j), w̄ = sup_{r≤s,r∈I_i}w(r,I_j). The parts u ∈ I_l, j < l < i, in (6.1) are bounded by Σ_lA_{il}A_{lj} ≤ C, the part u ∈ I_i by 𝒴/(4Kγ), the part u ∈ I_j by w̄·2Kmin(1,∫_{I_j}f). Times s before I_i contribute ≤ C. So 𝒴 ≤ C+K+KγC+¼𝒴+Kγw̄·2Kmin(1,∫_{I_j}f). Take E: w̄ ≤ E𝒴 ≤ (4/3)(C'+w̄/4), so w̄ ≤ 2C', and then 𝒴 ≤ C''.
*Comparison with the capped pulses.* Let P^j(t) = δ_jX^f(t), β(t,l) be as in [S]. There M_t = ϑΣ_lβ(t,l)x̂_l+small, β(t,l) = E P^l(t)+O(C_Mϑ), δ_jf ≥ 0, and, as 0 ≤ c' ≤ 1, P^j(t) ≤ ∫_{t_j}^tπ_t(s)[K+KγϑΣ_lβ(s,l)δ_jf(t_l)]ds+C_Mϑ. Put R^j(t) = R_t([t_j,t]) and let ȳ(s) be the supremum of (P^j(u)-R^j(u))_+ over j, u ≤ s and the probability space.
By Fubini ∫_0^sw(s,[v,s])dP^j_v = ∫w(s,du)P^j(u). So ϑΣ_lβ(s,l)δ_jf(t_l)-∫w(s,du)R^j(u) ≤ ȳ(s)P^j(s)+C(T)ȳ(s)+C_Mϑ, with P^j ≤ C(T)+ȳ. Hence ȳ(t) ≤ C_M∫_0^t(ȳ²+C(T)ȳ)ds+C_Mϑ, as long as ȳ ≤ 1, and ȳ ≤ C(T,M_0)ϑ, which confirms ȳ ≤ 1 for small ϑ (ϑ is chosen after M_0). So β(t,l) ≤ w(t,[t_l,t])+small, and M_t ≤ ∫_0^tw(t,[v,t])x̂_vdv+small = ∫w(t,dv)X_v+small. ∎

**Proposition 3.** Suppose that for all systems in 𝔏 and all t the bounds that enter (5.1) hold (that is ρ̂, the pairs (r_t,δ_t), Θ), let a ∈ (0,1) and
 4K²γP_a < 1. (6.2)
Let D be the smaller root of D(1-KγD) = KP_a, h* = a^{-1}log(1/(KγD)), ψ(h) = e^{-(1-a)h}(1-e^{-a(h-h*)})_+. Then for all systems in 𝔏 and all t
 δ_t ≤ γD sup_{h≥h*}ψ(h)𝒩(h), 𝒩(h) = min{1, (j(min(Θ(h),π/2))/π)^{1/2}+sup τ}. (6.3)
*Proof.* Let ε > 0 be small, D_ε ∈ (D,1/(2Kγ)) with K(P_a+ε) < D_ε(1-KγD_ε), and t_1, k_0 large. Consider 𝒮_k, k ≥ k_0, t ∈ [t_1,T_k/t_1].
*Recent share.* Let Π_a(t) = E∫_{t_1}^tπ_t(s)(σ_s/σ_t)^ads. As e^{-aℓ} = ∫_ℓ^∞ae^{-ah}dh, Π_a(t) ≤ ∫_0^∞ae^{-ah}E[1-exp(-(X^f_t-X^f_{s_h}))]dh, s_h the first time with σ_s ≥ e^{-h}σ_t. On {Z_t > 0} (probability ½) use 1. On {Z_t < 0} the bracket is ≤ ε/4+1{X^f_t-X^f_{s_h} ≥ ε/4}.
If X_t-X_{s_h} ≥ ε/8, then by [S, (1)] e^{X_t}(1-e^{-ε/8}) ≤ bt exp(sup_{[s_h,t]}F), so F(s) ≥ X_t-C_ε log(2+t) for some s ∈ [s_h,t], and as in (3.3) -Z_s/σ_t ≤ r_t+χ_t+(an error with norm → 0 as t → ∞). By Lemma 1 the bounds for ρ_t, δ_t, the angles and E sup(G)_+ hold up to small errors, and the proof of Lemma 3 gives probability ≤ 𝒫(h)+small for h ≤ H; for h > H use ½. So Π_a(t) ≤ P_a+ε if H, t_1, k_0 are large.
*Discounted mass.* Let D(t) = ∫_{v≥t_1}w(t,dv)(σ_v/σ_t)^a and R^a_t = ∫_{v≥t_1}R_t(dv)(σ_v/σ_t)^a. By (6.1), as R_u([t_1,∞)) = 0 for u < t_1,
 R^a_t = ∫_{t_1}^tπ_t(s)(σ_s/σ_t)^aK[1+γ∫_{u≥t_1}w(s,du)(σ_u/σ_s)^aR^a_u]ds.
D is continuous, D(t_1) = 0. As long as D ≤ D_ε on [t_1,t): sup_{u<t}R^a_u ≤ K+KγD_ε sup_{u<t}R^a_u, so R^a ≤ K/(1-KγD_ε), and D(t) = E R^a_t ≤ KΠ_a(t)/(1-KγD_ε) < D_ε. So D ≤ D_ε on [t_1,T_k/t_1].
*Memory from before t_1.* Divide [0,t_1] into cells I_1 < … < I_n as in Proposition 2 and put U_j(t) = (σ_{t_1}/σ_t)^aR_t(I_j), Ū_j its supremum over [t_1,t], v̄_j = sup E U_j. From (6.1), with the parts u ≥ t_1, u ∈ I_l (l > j) and u ∈ I_j: Ū_j ≤ C(t_1)+KγD_εŪ_j+KγΣ_{l>j}v̄_lA_{lj}+Kγv̄_j·2Kmin(1,∫_{I_j}f).
KγD_ε ≤ ½, so E gives v̄_j ≤ 2C(t_1)+2KγΣ_{l>j}v̄_lA_{lj}+½v̄_j. By induction from j = n down all v̄_j are ≤ C'(t_1), free of k. So w(t,[0,t_1]) ≤ C''(t_1)(σ_t/σ_{t_1})^a, and ‖∫_{v<t_1}w(t,dv)X_v‖/σ_t ≤ C''(t_1)(σ_{t_1}/σ_t)^{1-a} → 0 as t/t_1 → ∞, uniformly in k.
*Conclusion.* Let t/t_1 be large, h_v = log(σ_t/σ_v), p_v = X_v/σ_v. Up to a small error in L², Kγ𝓂_t ≤ Kγ∫_{v≥t_1}w(t,dv)e^{-h_v}p_v. And p_t ≥ D_ε^{-1}∫_{v≥t_1}w(t,dv)e^{-ah_v}p_t ≥ D_ε^{-1}∫w(t,dv)e^{-ah_v}e^{-h_v}p_v, as X_t ≥ X_v. So
 (Kγ𝓂_t-p_t)_+ ≤ Kγ∫_{v≥t_1}w(t,dv)e^{-ah_v}ψ_ε(h_v)p_v+small, ψ_ε = ψ with D_ε for D.
The weights are deterministic, so the norm on {Y_t<0} is ≤ KγD_ε sup ψ_ε(h)‖p_v1{Y_t<0}‖. ‖p_v‖ = 1, and ‖p_v1{Y_t<0}‖ ≤ √2‖Y_{v+}1{Y_t<0}‖+τ_v, E Y_{v+}²1{Y_t<0} = j(θ)/(2π), θ ≤ Θ(h)+small for h ≤ H. For h > H ψ_ε ≤ e^{-(1-a)h}. By Lemma 1 (last item, applied to each limit system at time 1; the convergence there is an equality of limits) the bound passes to 𝔏. Let ε → 0. ∎

## 7. The numerical inequalities and the end of the proof
Put γ̄ = 0.175. For fixed κ all bounds used are nondecreasing in γ ≤ γ̄: the right side of (2.2), 1/K = (1+γ)/(√2(1+κ)), 4K²γ = 8γ(1+κ)²/(1+γ)², (√3/2)γτ, A. So they are evaluated at γ̄, for all γ ≤ γ̄.
*Stage.* Given bounds m ≤ m̂, δ ≤ δ̂ in 𝔏 for κ in a cell [κ_1,κ_2]: (2.2) with (2.1) gives a finite list of pairs that dominate all (ρ_t,τ_t), and δ_t ≤ min(δ̂,(√3/2)γτ_t). Section 4 gives new bounds S*, Θ, m̂; Lemma 3 and Proposition 3 a new δ̂. The parameters λ, d, a may differ from use to use. The first stage has no bound m̂, δ̂.
**(I1)** (2.2) with B ≥ max(0,B_*) excludes κ ≥ 0.01905 for all γ ≤ γ̄.
**(I2)** For each of 60 cells that cover [0,0.01905], after at most 8 stages either no pair satisfies (2.2), or ρ̂+κ_2/φ_1 ≤ q_0 := 0.01 and δ̂ ≤ δ_0 := 3·10^{-6}.
**(I3)** Put q = q_0, δ = δ_0 in the following forms of the bounds. r̂ = q/K_c, b = b(δ), b' = b'(δ), c_ω = max(2φ_1,φ_0/(K_c(1-λ)))q+φ_0b'/(1-λ), E = 1+v_dmax(1,φ_0/(K_cφ_2(1-λ)))+v_dφ_0b'/(φ_2(1-λ)q), S*_q(h) = √(φ_2Eqh(1+h)/(1-d))+ŝq(1+h)/(1-d).
 (a) With λ = 0.7, d = 0.09, and 𝓜' the functional 𝓜 with (2/3)θ̃³ for j(θ̄), θ̃ = h𝒢(S/h): A𝓜'(q_0) ≤ 0.947φ_1q_0, and c > 0 in (2.3).
 (b) With λ = 0.2, d = 0.09, a_0 = 0.07, H_0 = 3, and 𝒫_0(h) the bound of Lemma 3 with Θ_{q_0}(h) := h𝒢(S*_{q_0}(h)/h) for Θ: 4K²γ(1-∫_0^{H_0}a_0e^{-a_0h}(½-𝒫_0(h))dh) ≤ 0.976 for K ≤ K_c(1+φ_1q_0); and (a_0/K_c)2^{-1/a_0} ≤ 2.92·10^{-6} < δ_0.

*Proof of Theorem 1.* For K > √2 use [C, Theorem] (K_+(γ) < √2). Let K_c ≤ K ≤ √2 and suppose the conclusion fails for B. Section 1 gives 𝔏 ≠ ∅. By (I1) κ < 0.01905. By (I2) either there is no pair, a contradiction, or in all of 𝔏
 q̂ := sup(ρ_t+κ/φ_1) ≤ q_0, δ̂ := sup δ_t ≤ δ_0 (true suprema over 𝔏 and t). q̂ > 0, as ρ_t ≥ Λ^{-1/2}.
Put q_* = max(q̂,(δ̂/δ_0)^{2/3}q_0) ≤ q_0. So q̂ ≤ q_*, δ̂ ≤ δ_* := δ_0(q_*/q_0)^{3/2}. The bounds of Section 4 hold with S*_{q_*}, as ρ̂(1+h)+κ_eh ≤ E q_*(1+h) (as in [V, (3.6)]; κ' ≤ κ).
*Overlap.* b(δ_*)/q_* and b'(δ_*)/q_* do not depend on q_*. So for S = √q_*S̃: S*_{q_*}/√q_*, r̂, v_d, ŝ, and Ψ'²/q_* for fixed (h,S̃) are nondecreasing in q_* ([V, Section 6, Small q]; the new term (r̂√(φ_0(r̂+b))+δ_*)²/q_* is a multiple of q_*²). Hence 𝓜'(q_*)/q_* ≤ 𝓜'(q_0)/q_0, and (2.3), (I3)(a) give φ_1q̂ ≤ A𝓜'(q_*) ≤ 0.947φ_1q_*. (7.1)
*Width.* Let χ_* = log(q_0/q_*) ≥ 0, β = 2.2, 1/a = 1/a_0+βχ_*. For h = h'(1+a_0βχ_*), h' ≤ H_0, we have e^h ≤ e^{h'}e^{χ_*/2}, as H_0a_0β = 0.462 ≤ ½. So e^hr̂(q_*) ≤ e^{h'}r̂(q_0) and e^{2h/3}δ_*^{2/3} ≤ e^{2h'/3}δ_0^{2/3}. Put ε = q_*/q_0 ≤ 1 and ν = 1+a_0βχ_* ≤ e^{a_0βχ_*} = ε^{-0.154}. As h(1+h) ≤ ν²h'(1+h'), S*_{q_*}(h) ≤ ε^{1/2}νS*_{q_0}(h'), so S*_{q_*}(h)/h ≤ ε^{1/2}S*_{q_0}(h')/h'. 𝒢(y)³/y² is nondecreasing [V, Section 6, Small q], so 𝒢(cy) ≤ c^{2/3}𝒢(y) for c ≤ 1. Hence Θ_{q_*}(h) = h𝒢(S*_{q_*}(h)/h) ≤ νε^{1/3}Θ_{q_0}(h') ≤ Θ_{q_0}(h'), as 0.154 < 1/3. Therefore 𝒫(h) ≤ 𝒫_0(h').
As a dh = a_0dh' and ah = a_0h', 1-P_a ≥ ∫_0^{H_0}a_0e^{-a_0h'}(½-𝒫_0(h'))dh', and (I3)(b) gives (6.2). In (6.3) KγD ≤ ½, h* ≥ (log 2)/a, and max_{u≥0}e^{-(1-a)u}(1-e^{-au}) ≤ a, so
 δ̂ ≤ (1/(2K))e^{-(1-a)h*}a ≤ (a/K)2^{-1/a} ≤ (a_0/K_c)2^{-1/a_0}e^{-β(log 2)χ_*} ≤ 0.98δ_0(q_*/q_0)^{3/2}, as β log 2 > 3/2. (7.2)
If q_* = q̂, (7.1) says q̂ ≤ 0.947q̂. If q_* > q̂, then δ_* = δ̂ > 0, and (7.2) says δ̂ ≤ 0.98δ̂. Both are impossible. ∎

*The program* `sim/growth_discounted_memory.py`. J, j are tabulated in ball arithmetic and rounded outward. (2.2) is evaluated on 400000 cells in the angle arccos s, which are grouped into 400 pairs. v_d, the integral in (5.1), sup ψ𝒩 are bounded with one-sided grids (𝒫 is nondecreasing), 𝓜 as in [V, Section 6], with a tail bound for h > 14. The remaining operations, among them exp, cos, log, are in double precision with outward margins of 10^{-10}. The values λ, d, a are found by a search inside the program; each value used is evaluated with the one-sided formulas.

## 8. Scope
- Not covered: K_c ≤ K ≤ K_2(γ) for 0.175 < γ < 1.
- Sections 1 to 6 hold for every γ ∈ (0,1), K_c ≤ K ≤ √2. Only (2.3) and Section 7 use that γ is small.
- (P) itself is not proved. It is replaced by δ_t ≤ δ̂, which is as small as the stages make it.
- T is not explicit. K = K_c is included.
- Quoted: [S, Proposition 1 (a) to (d), (1), (2), (4)], [C, Theorem, Lemmas 3, 4], [C, Section 1] (bound for the grid vectors), [W, Section 10] (Laplace step), [V, Sections 3 to 6], [I, Lemma A, Lemma 2, Proposition 3].
- Computer-assisted: (I1), (I2), (I3).
