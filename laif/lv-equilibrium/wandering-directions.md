# At and above the limit the direction of the time integral does not stay near its fixed-point shape

Quoted: [C] [unbounded-growth-correlated.md](unbounded-growth-correlated.md), [T] [growth-in-bounded-time.md](growth-in-bounded-time.md), [P] [growth-positive-correlation.md](growth-positive-correlation.md), [S] [growth-small-correlation.md](growth-small-correlation.md). Setting, "e.l.", "admissible" as there.
q = 1+γ, K_c = √2/q, φ_0 = (2π)^{-1/2}. Note K_cγ/√2 = γ/q < ½, K_c(1+γ) = √2. ‖·‖ = L²(E). C, c > 0 depend on γ only; o(1) → 0 as η → 0, for fixed γ.

## 0. Results

For X (integral of x), Z, σ_t = ‖X(t)‖, p = X/σ, Y = Z/σ, ρ = t/σ: e = 1-√2E pY_+ ≥ 0, so ‖p-√2Y_+‖² = 2e; m = E pY_-.

**Limit system** (LS). K > 0, Λ ≥ 1. On t ∈ (0,∞): a centred Gaussian Z, random paths X, M, numbers β(t,v), random variables R_t^v (v < t), with
 (L1) E X_sX_t = E Z_sZ_t; X_t = sup_{r≤t}F(r)_+, F(t) = t+K(Z_t+γM_t); c_1t ≤ σ_t, ‖X_t-X_s‖ ≤ √Λ|t-s|, X_0 = 0;
 (L2) E M_uX_t = E X_uZ_t for all u, t; M nondecreasing in t; ‖M_t-M_s‖ ≤ C‖X_t-X_s‖;
 (L3) M_t = ∫_0^tβ(t,v)x_vdv, x = X'; β(t,v) = E R_t^v; 0 ≤ R bounded; R_t^v nonincreasing in v, nondecreasing in t. So M_t = ∫w(t,dv)X_v, w(t,(v,t]) = β(t,v);
 (L4) for u < v_0 < u' < t: R_t^u ≥ K1{X_t > X_{u'}}(1+γβ(u',v_0)R_{v_0}^u).

**Theorem 1.** For every γ ∈ (0,1) there is η = η(γ) > 0 such that for all K ≥ K_c and Λ no (LS) has e(t) ≤ η for all t > 0.

**Theorem 2.** For every γ ∈ (0,1) there are κ_0, u_0 > 0, depending on γ only, such that for K_c ≤ K ≤ K_c(1+κ_0) and all Λ no (LS) has σ_t/t ≥ u_0 for all t > 0.

**Theorem 3 (finite systems).** Let 0 < γ < 3-2√2 = 0.1715..., x(0) ∈ [a,b]^S independent of G. For all K ≥ K_c, Λ, t_1 there is T such that e.l., if T is admissible (|x|² ≤ ΛS on [0,T]):
 (i) e(t) > η(γ) for some t ∈ [t_1,T] (e formed with X̂, Z of [S, Proposition 1]);
 (ii) if K ≤ K_c(1+κ_0): the time mean satisfies |X(t)|/(t√S) < u_0(γ) for some t ∈ [t_1,T].

Theorems 1 and 2 are statements on the limit system, for every γ ∈ (0,1). Theorem 3 transfers them to finite systems for γ < 3-2√2. u_0 is free of Λ. Theorem 3 is not a growth theorem: for growth near K_c, γ < 3-2√2, one would need in addition the bound "|X(t)|/(t√S) ≥ u_0 for all late t"; see Section 9. For γ ≤ 0.163, for γ < 3-2√2 and K_c ≤ K < 1/(2√γ) ([growth-memory-identity.md](growth-memory-identity.md)), and for K > K_2(γ) ([L] [growth-lower-threshold.md](growth-lower-threshold.md)) growth is proved, so there no large T is admissible.

*Idea.* (1) The relation ‖ṗ‖ = ‖Ẏ‖ together with x·V' = 0 gives an exact integrated identity for the speed. It bounds the speed ω of the direction by ∫ω³ ≤ Ce. (2) So there is a limit of the boundary layer |Y| ~ e^{1/3}, a process U in log σ. (3) In the layer the identity becomes ∫(ṙ²+(2/q)P(P-Y)-2Y_-P) ≤ boundary terms. (4) A pathwise inequality for the functional sup_h e^{-h}(y+U_{s-h}), proved with concave hulls and an explicit potential, makes the left side ≥ (1-γ)/q·∫(ṙ²+2r²+2Y_+r). No stationarity is used, so bursts and wandering are covered.

## 1. Preliminaries on (LS)

Suppose e ≤ η for all t. V = X-F ≥ 0, V̂ = V/σ = p-ρ-K(Y+γ𝓂), 𝓂 = M/σ. All objects are functions of ℓ = log σ except t (if σ is constant on an interval so are X, Z, M). "s-h" is the time with σ = e^{-h}σ_s.
X, Z, M are Lipschitz in L², so x, z = Z', M' exist a.e. X increases only where V = 0, and V' = 0 a.e. on {V = 0}. So xV = 0 and xV' = 0 a.e. (1.1)

**(a) Exact relations.** E𝓂p = E pY = (1-e)/√2-m. (1.2)
 E V̂p = 1-ρE p-KqE pY = e+√2m-(K/K_c-1)√2E pY-ρE p, and E V̂p ≥ 0. (1.3)
So for η small, with m ≤ ‖p-√2Y_+‖ ≤ √(2η), E pY ≥ ½, E p ≥ c: K/K_c-1 ≤ C(e+m), ρ ≤ C(e+m) at every time. (1.4)
For K > K_c(1+C√η) Theorem 1 is therefore immediate; let K be below this.

**(b) Two-time bound.** ‖p_s-p_t‖ = ‖Y_s-Y_t‖. Let θ be the angle of Y_s, Y_t, S = sinθ-θcosθ ≥ cθ³ on [0,π]. 2E Y_{s+}Y_{t+} = cosθ+S/π. With d = 2-2cosθ and b = 2√(2ē), ē = sup e: √d ≤ √(d-2S/π)+b, so 2S/π ≤ 2b√d+b² and
 θ(s,t) ≤ C ē^{1/4} for ALL s, t. (1.5)
**(c) Short times.** [S, Lemmas 3, 4] use only that X is nondecreasing, (1.1)'s covariance identity and ‖p-√2Y_+‖² = 2e; they hold here for all γ: θ(s,s-h) ≤ C max(√ē,(ēh)^{1/3}) for h ≤ log 2, and, adding windows,
 ‖sup_{h≤j}|Y_{s-h}-Y_s|‖_{L³} ≤ C(j+1)ē^{1/3}. (1.6)
**(d) Energy at velocity level.** a_t = ‖x_t‖ = ‖z_t‖ (a.e., from (L1)). From (L2), E ΔXΔM = E ΔXΔZ for increments over the same interval, so E xM' = E xz a.e. With x V' = 0:
 a² = E x+KqE xz. So x̂ = x/a, ẑ = z/a satisfy ‖x̂-√2ẑ_+‖² = 2e_x, e_x ≤ K/K_c-1+1/a_t. (1.7)
Where x = 0 and ẑ > 0 one loses ẑ²: E ẑ²1{x=0,ẑ>0} ≤ e_x, hence P(x > 0) ≥ ½-Ce_x^{1/3}. (1.8)

## 2. The memory sits near lag 0

Let ε̃³ = ē+sup m, so ε̃ → 0 as η → 0; ρ* = sup ρ, κ* = K/K_c-1 ≤ Cε̃³. w̃_s(dh) = image of w(s,dv)σ_v/σ_s, h the lag. 𝓂_s = ∫w̃_s(dh)p_{s-h}. By (1.2), (1.5): w̃_s(total) ≤ (1/√2)(1+Cē^{1/2}). (2.1)
Let D_s(h) = E1{Y_s>0}(√2-R_s^{s-h})_+, u' = s-h/4, v_0 = s-h/2. As E1{Y_s>0}√2 = 1/√2, β(s,s-h) ≥ 1/√2-D_s(h).
On {X_s > X_{u'}}, (L4), K ≥ K_c, √2 = K_c(1+γ), and 1-n'R' ≤ √2(1/√2-n')+(√2-R')/√2 for n' = min(β(u',v_0),1/√2), R' = min(R_{v_0},√2) give
 D_s(h) ≤ √2P(X_s = X_{u'},Y_s>0)+(γ/q)[D_{u'}(h/4)+D_{v_0}(h/2)+√2P(Y_s>0>Y_{v_0})]. (2.2)
2γ/q < 1. The events: P(Y_s>0>Y_v) ≤ Cθ(s,v), and for each v ∈ (u',s): P(X_s = X_{u'},Y_v>0) ≤ P(x_v = 0,Y_v>0) ≤ Ce_x(v)^{1/3}+P(x_v>0,Y_v≤0). (2.3)
*x_v > 0, Y_v ≤ 0.* Then V = 0: p = ρ+K(Y+γ𝓂), and 𝓂 ≤ N p+𝓂^{old}, 𝓂^{old} = ∫_{h>1}w̃p_{s-h}, N = w(lags ≤ 1).
*Time integral of 1/a.* In the clock ℓ, κ̂ = dt/(σdℓ) satisfies ρ' = κ̂-ρ, so ∫κ̂dℓ ≤ Cρ* over unit intervals (as a measure). Also dσ/dt = E xp ≤ a, so 1/a_t ≤ dt/dσ = κ̂. (2.4)
*Pointwise, o(1).* First P(x_v>0,Y_v≤0) = o(1): by (2.1), (1.5) ‖𝓂_v1{Y_v<0}‖ ≤ C sup_u‖p_u1{Y_v<0}‖ ≤ Cē^{3/8}, as ‖p_u1{Y_v<0}‖² ≤ C(θ³+ē) ≤ Cē^{3/4}; and x>0, Y<0 forces V = 0, and p ≥ 0 then gives K|Y| ≤ ρ+Kγ𝓂. In each interval (u',s) there is v with 1/a_v ≤ Cρ*/h. So for fixed h (2.2) has the form D*(h) ≤ o(1)+(γ/q)(D*(h/4)+D*(h/2)), D* = sup_s; iterate J times and let η → 0, then J → ∞: sup_sD_s(h) = o(1) for each h.
With (2.1): w̃_s(lags > h) ≤ D_s(h)+h+Cē^{1/2}, so w̃_s(lags > 1) =: O_s = o(1), and N ≤ 1/√2+o(1). (2.5)
*In the mean.* By (2.5) 1-KγN ≥ c, so x>0, Y<0 forces |Y| ≤ C(ρ+𝓂^{old}); ‖𝓂^{old}1{Y<0}‖ ≤ CO_sē^{3/8}; Chebyshev and the bounded density of Y give
 P(x_s>0,Y_s<0) ≤ C(ρ+O_s^{2/3}ē^{1/4}). (2.6)
Let bars be suprema over unit ℓ-intervals of integrals. In (2.2), (2.3) average v over (u',s) and s over a unit interval (κ̂-singular parts have ℓ-measure 0), with Jensen: D̄(h) ≤ C[(κ*+ρ*)^{1/3}+ē^{1/3}+Ō^{2/3}ē^{1/4}]+(γ/q)(D̄(h/4)+D̄(h/2)). So D̄(h) ≤ C[…] for all h ∈ (0,1], and w̃_s(lags > h') ≤ D_s(h')+h'+Cē^{1/2} with h' = ē^{1/3}. As Ō^{2/3}ē^{1/4} ≤ δŌ+C_δē^{3/4}:
 mean of w̃_s(lags > ē^{1/3}) ≤ C[(κ*+ρ*)^{1/3}+ē^{1/3}], also Ō. (2.7)

## 3. The overlap m

If Y_s < 0 and p_s > 0, X_s = F(r), r = s-j ≤ s. M_r ≤ M_s ≤ NX_s+M_s^{old}. So with (2.5)
 p_s ≤ C[ρ_re^{-j}+sup_he^{-h}(Y_{s-h})_++𝓂_s^{old}]. (3.1)
Multiply by Y_{s-} and take E.
- Second term: Y_{s-h} ≤ -|Y_s|+|Y_{s-h}-Y_s|; the difference has, up to terms of relative order θ², a part independent of Y_s. By (1.6) and Σ_je^{-j}(j+1)³ < ∞ the contribution is ≤ Cē (as in [S, Lemma 5(B)]).
- First term: ≤ o(1)ρ*. For |Y_s| ≤ a it is ≤ Caρ*. For |Y_s| > a, F(r) ≥ 0 forces |Y_r-Y_s| ≥ a/3 or γ𝓂_r ≥ a/3; for j ≤ J both have probability o(1) ((1.6); e^{-J}𝓂_r ≤ 𝓂_s and ‖𝓂_s1{Y_s<0}‖ = o(1)), for j > J there is the factor e^{-J}.
- Third: ≤ O_s sup_vE Y_{s-}p_v ≤ O_s(sup m+Cē^{3/4}), because Y_{s-} ≤ Y_{v-}+|Y_s-Y_v|1{Y_s<0} and E|Y_s-Y_v|1{Y_s<0}(√2Y_{v+}+|p_v-√2Y_{v+}|) ≤ C(θ³+θ√ē).
With (1.4) ρ* ≤ C(ē+sup m), so sup m ≤ Cē+o(1)(sup m+ē^{3/4}), i.e. sup m = O(ē^{3/4}).
*In the mean.* σρ = t is nondecreasing, so ρ_s ≤ Cρ_{s'} for s' ∈ [s,s+1]; with (1.4) ρ*+κ* ≤ C(ē+m̄). Then m̄ ≤ Cē+o(1)(ē+m̄)+CŌē^{3/4}, and (2.7) gives Ōē^{3/4} ≤ C(ē+m̄)^{1/3}ē^{3/4} ≤ δm̄+C_δē. Hence, with **ε³ := ē**,
 m̄ ≤ Cε³, ρ*+κ* ≤ Cε³, Ō ≤ Cε, mean of w̃(lags > ε) ≤ Cε. (3.2)

If ε = 0: p = √2Y_+ always, m = 0, and (1.4) gives ρ = 0, impossible as ρ ≥ Λ^{-1/2}. So ε > 0.

## 4. The upper bound of e by m

ξ = p-√2Y_+. Test p ≥ ρ+K(Y+γ𝓂) with Y_+. E𝓂Y_+ = (E𝓂p-E𝓂ξ)/√2, and E𝓂_sξ_s = ∫w̃_s(dh)E p_{s-h}ξ_s, E p_sξ_s = e, |E(p_s-p_{s-h})ξ_s| ≤ θ(s,s-h)√(2e). With K ≥ K_c and (1.2)
 φ_0ρ+((1-γ)/(√2q)-o(1))e_s ≤ (γ/q)m_s+C ε^{3/2}∫w̃_s(dh)θ(s,s-h). (4.1)
(K_c/2+K_cγ/2 = 1/√2 and 1/√2-K_cγ = (1-γ)/(√2q).) This is the exact one-time identity up to the dropped term E V̂Y_+ ≥ 0.

## 5. Speed bound

**Clock.** Let A_1 = ε^{-1/4}, Sl = {t: a_t < A_1}, dτ = dℓ+ε^{-1}1_{Sl}dt/σ. Dots are d/dτ; g = dℓ/dτ ≤ 1, g = 1 off Sl. κ̂ = dt/(σdτ), ρ̇ = κ̂-gρ, ∫κ̂dτ ≤ Cε³ per unit of ℓ, so Sl has τ-length ≤ Cε² per unit of ℓ. v = Ẏ, ω = ‖v‖ = ‖ṗ‖; v and Y are independent (Gaussian, E Yv = 0). x-velocity: x_τ = gp+ṗ ≥ 0, z_τ = gY+v.
On Sl: g, ω ≤ ‖x_τ‖ ≤ A_1ε. Off Sl: E x_τp = 1 = E z_τY, so ẑ·Y = x̂·p = (1+ω²)^{-1/2}, and as x̂, p are within √(2e_x), √(2e) of √2ẑ_+, √2Y_+, the argument of (1.5) bounds the angle by C(e_x+ē)^{1/4}: ω ≤ Cε^{1/16}. So sup ω = o(1). (5.1)

**Identity.** Put ψ = ṗ-√2v1{Y>0}, Ψ = Eψ². From V̂ = p-ρ-K(Y+γ𝓂), E Δ𝓂Δp = E ΔpΔY and derivatives:
 ω² = ρ̇Eṗ+KqEṗv+E V̂̇ṗ. Since V̂̇ = 0 a.e. on {V=0} and ṗ = -gp on {V>0}: E V̂̇ṗ = -gE V̂̇p.
As E v²1{Y>0} = ω²/2, expanding ω² = ‖√2v1{Y>0}+ψ‖² and eliminating Eψv:
 0 = Ψ-2√2E vṗ1{Y<0}+2(K_c/K)[-(K/K_c-1)ω²-ρ̇Eṗ+gE V̂̇p]. (5.2)
*Integrate over [S_1,S_2], length n (fixed; o(1) below may depend on n).*
- κ*ω² and ρ̇Eṗ: ≤ Cε³ sup ω·n = o(ε³).
- (Bounds on Sl.) f := E V̂p, E V̂̇p = f'+gf. f = f_1-ρE p, f_1 = 1-KqE pY. E pv = Eξv (E Y_+v = 0); √2EṗY_+ = -Eṗξ (‖p‖ = 1); EṗY_- = E x_τY_--gm; so |f_1'| ≤ C(ω√ē+gm+E x_τY_-). On Sl the last term is E Y_-x_τ ≤ C(ε³+O_sε^{9/8})‖x_τ‖ (next but one item) with ‖x_τ‖ ≤ ε^{3/4}, and Sl has length ≤ Cε², so ∫_{Sl}|f_1'| = o(ε³). So ∫g f' = [f]-∫_{Sl}(1-g)f' ≥ [f]-o(ε³), since -f' = -f_1'+κ̂E p-gρE p+ρEṗ and κ̂E p ≥ 0. Hence ∫gE V̂̇p ≥ [f]+∫g²f-o(ε³).
- Y < 0, x = 0: ṗ = -gp. x > 0, Y < 0 (set A_-): 2√2|vṗ| ≤ δψ²+C_δv² there. By (2.6) and (3.2) P(A_-) ≤ C(ε³+O_s^{2/3}ε^{3/4}), and by Gaussian moments E v²1_{A_-} ≤ Cω²P(A_-)^{0.9}, so by Hölder ∫E v²1_{A_-} ≤ C(∫ω³)^{2/3}(∫P(A_-)^{2.7})^{1/3}, ∫P^{2.7} ≤ C(ε^{8.1}+ε^{2.025}∫O_s^{1.8}) ≤ Cε^{3.02}. So this is ≤ o(1)(∫ω³+ε³). Below -E vp1{Y<0} is also completed on A_-: there V = 0, |v|p ≤ v²+p² and p ≤ C(ρ+𝓂^{old}), so ∫E p²1_{A_-} ≤ C(ε^6+ε^{9/4}∫O_s²) ≤ Cε^{3.25} = o(ε³), and the v² part was just bounded.
- (E Y_-p)' = -E vp1{Y<0}+E Y_-ṗ = -E vp1{Y<0}-gm+E Y_-x_τ, and E Y_-x_τ ≤ C‖(ρ+𝓂^{old})1{Y<0}‖‖x_τ1{Y<0}‖ ≤ C(ε³+O_sε^{9/8})(ε^{3/2}+Ψ^{1/2}), whose integral is ≤ o(1)(ε³+∫Ψ) (∫O_s² ≤ Cε). The change from g to 1 on Sl costs o(ε³).
Together (K_c/K = 1+O(ε³), f = O(ε^{9/4})):
 (1-o(1))∫Ψ+2∫f+2f(S_2)+2√2m(S_1) ≤ 2√2∫m+2√2m(S_2)+2f(S_1)+o(1)(ε³+∫ω³). (5.3)
Here f ≥ 0, f ≤ e+√2m.

**Lemma 5.** ∫ω³dτ ≤ Cε³ and ∫Ψ ≤ Cε³ over unit intervals.
*Proof.* Choose S_1, S_2 in the unit intervals before and after with m ≤ Cε³ there (3.2): ∫Ψ ≤ Cε³+o(1)∫_{[S_1,S_2]}ω³. Lower bound: on v<0, 0<Y<|v|/4: ψ = ṗ+√2|v| ≥ √2|v|-p. If p ≤ |v|/√2 then ψ ≥ |v|/√2, otherwise p-√2Y ≥ c|v|. So by independence cω³ ≤ E v²1{v<0,0<Y<|v|/4} ≤ C(Ψ+e). Take the supremum over unit intervals and absorb. ∎
Consequences: θ(s,s-h) ≤ Cε h^{2/3}+o(ε^{2}) for h ≤ 1. In (4.1), integrated: lags ≤ ε give ε^{3/2}·ε^{5/3}; lags in (ε,1] have mean mass ≤ Cε and θ ≤ Cε; lags > 1 mean mass ≤ Cε and θ ≤ Cε^{3/4}. All are o(ε³):
 ∫_{I}e ≤ C∫_Im+o(ε³), I of unit length. (5.4)
Also ξ̇ = ψ (as (Y_+)' = v1{Y>0}) and ‖ξ‖² = 2e: |√(2e(s))-√(2e(s'))| ≤ |∫_s^{s'}Ψ^{1/2}|. (5.5)

## 6. The layer limit

Suppose Theorem 1 fails for γ: there are (LS)_k with η_k → 0, so ε_k → 0. Choose times s_k with e(s_k) ≥ ½ε_k³ and shift τ so that s_k = 0. (dτ and dℓ agree up to o(1) on bounded intervals.) Put U^k_s = (Y_s-Y_0)/ε, y = Y_0/ε; under E, ε^{-1}dP(Y_0) → φ_0dy, and U is asymptotically independent of Y_0. By Lemma 5 a subsequence of U^k converges in law in C(R) to a centred Gaussian U with U_0 = 0, ∫_I‖U̇‖³ ≤ C for unit intervals I. Let v = U̇, Y_s = y+U_s from now on in the limit, with the measure dy⊗P.

**P.** p/(√2ε), restricted to |y| ≤ L, is bounded in L² (as ‖ξ‖² ≤ 2ε³); let P be a weak limit. p ≥ 0 and σp is nondecreasing, so e^sP_s is nondecreasing.
*Upper bound.* As (3.1), with sharp constants: p_s ≤ (1-KγN)^{-1}[ρ*+K sup_he^{-h}(Y_{s-h})_++Kγ𝓂^{old}], K/(1-KγN) → √2. ρ*/ε → 0, and E𝓂^{old}1{|Y_0|≤Lε} ≤ O_s·C_L ε^{1+3/4}, in the mean ≤ Cε^{2.75} = o(ε²). So P_s ≤ sup_{h≥0}e^{-h}(Y_{s-h})_+ (a.e. s, then all by monotonicity and continuity).
*Lower bound.* p_s ≥ K(Y_s+γβ(s,s-h)e^{-h}p_{s-h}) and β(s,s-h) ≥ 1/√2-D_s(h), D → 0 in the mean. So P_s ≥ (Y_s+γe^{-h}P_{s-h})/q; h → 0 along almost every s: P_s ≥ (Y_s+γP_s)/q, i.e. P_s ≥ Y_s. With monotonicity of e^sP: P_s ≥ sup_he^{-h}(Y_{s-h})_+.
So **P_s(y) = sup_{h≥0}e^{-h}(y+U_{s-h})_+**, and since the upper bounds converge strongly, p/(√2ε) → P strongly in L¹_loc, and in L² on |y| ≤ L (the upper bounds are uniformly square integrable).
Let r = P-Y_+ ≥ 0, a = ∫E Y_+r dy, m_L = ∫E Y_-r dy.

**Limits of the terms, divided by 2φ_0ε³.**
- ∫m → ∫√2φ_0m_L·ε³ (domination by (3.1), (1.6)): 2√2m ↦ 2m_L.
- liminf ∫Ψ ↦ ≥ ∫∫E ṙ² (ξ/(√2ε) → r on |y| ≤ L, weak lower semicontinuity).
- V̂ ≥ p(1-KγN)-ρ-KY-Kγ𝓂^{old} and V̂ ≥ 0. On |y| ≤ L: V̂/ε ≥ √2(P-Y)/q-o(1). So liminf ∫2f ↦ ≥ (2/q)∫∫E P(P-Y) (L → ∞; P(P-Y) ≥ 0).
- Ends: m(S_2) ↦ m_L(S_2) for a.e. S_2 along a subsequence; f(S_1): averaged over a unit interval J_1, f ≤ e+√2m and (5.4) give ∫_{J_1}f/ε³ ≤ C∫_{J_1}m_L+o(1).
Average (5.3) over S_1 ∈ J_1, S_2 ∈ J_2 (unit intervals). With ∫P(P-Y)dy = ∫(r²+Y_+r+Y_-r):
 Avg ∫_{S_1}^{S_2}{∫E ṙ²+(2/q)[∫E r²+a+m_L]-2m_L}ds ≤ C∫_{J_1∪J_2}m_L. (6.1)

## 7. A pathwise inequality

U a fixed path in W^{1,3}_loc, v = U̇, 𝕄(s) = sup_{h>0}h^{-1}∫_{s-h}^s|v| (assumed finite), P, r as above, 𝓡(s) = ∫r dy.

**Proposition 7.** For a.e. S_1 < S_2: ∫_{S_1}^{S_2}∫(r²+ṙ²+Yr)dy ds ≥ -C(𝕄(S_1)³+𝕄(S_2)³), C absolute.

*Step 1: ∫(r²+ṙ²+Yr)dy = -v𝓡̇+d/ds∫(P|Y|-P²)dy.* Where P = Y nothing contributes. Where P > Y > 0: Ṗ = -P, ṙ = -P-v, and r²+ṙ²+Yr+vṙ = P(P+v)+rP = (PY-P²)'. Where Y < 0 < P: ṙ = -P and r²+ṙ²+Yr+vṙ = 2P²+PY-vP = (P|Y|-P²)'. P|Y|-P² is continuous and 0 where P = Y or P = 0. With d_h = U_{s-h}-U_s, |d_h| ≤ h𝕄(s), P > Y_+ only for y < sup_he^{-h}d_h/(1-e^{-h}) ≤ 𝕄, and P ≤ sup_he^{-h}(y+h𝕄)_+; so |∫(P|Y|-P²)| ≤ C𝕄³.

*Step 2: hull.* By continuity it suffices to have c := U+v continuous, piecewise linear in s, and U constant before some time (approximate c in L³; U' = c-U. Then v_n → v in L³, 𝓡_n → 𝓡 uniformly on compacts, |𝓡̇| ≤ ∫_{P>Y}P+|v|·|{P>Y>0}| ≤ C𝕄², bounded in L^{3/2} by the maximal inequality, so ∫v𝓡̇ converges; the end bounds converge a.e.).
Let m = e^{-h} ∈ (0,1], B_s = least concave majorant on [0,1] of m ↦ mU_{s+log m} and 0 at 0 (the value P = 0 is the point m = 0). Then P_s(y) = max_m(m y+B_s(m)-mU_s), 𝓡 = ½∫_0^1(B_s'-U_s)²dm. Slopes b(m) = B_s'(m), nonincreasing. Lowest slope b_- = b(1^-), p = U_s-b_- ≥ 0 = |{y: P>Y>0}|.
In time ds the graph is scaled by e^{-ds} towards 0 and the point (1,U) is added with slope c = U+v. So either
 (A) *append*: c nonincreasing, b_- = c, p = -v; or
 (M) *merge*: c > b_-; the last linear piece has length k and slope b_-, with ḃ_- = (c-b_-)/k = (v+p)/k ≥ 0, v+p ≥ 0. It begins at a point u = s+log(1-k), tangent there: b_- = U_u+v_u. (If p = 0 then P = Y_+ and all terms below vanish.)
As U_s = B_s(1) = (1-k)U_u+kb_-, p = (1-k)(U_u-b_-) = -(1-k)v_u. (7.1)
*Step 3: the density.* The maximizer for y = U_s-b(m) is h = -log m. By the envelope theorem 𝓡̇ = ∫_0^1m(v_{s+log m}-v_s)|db(m)|, and ∫_0^1m|db| = ∫_{y<p}P'(y)dy = P(p) = p. With Q := ∫_0^1m v_{s+log m}²|db(m)|:
 -2v𝓡̇ = ∫m[(v_s-v_{s+log m})²+v_s²-v²_{s+log m}]|db| ≥ v²p-Q. (7.2)
*Step 4: Q̇.* Scaling gives -Q. (A) adds v²|ċ| = p²|ċ|. (M) removes (1-k)v_u²ḃ_- = p²ḃ_-/(1-k) by (7.1). So
 (A): Q̇ = -Q+p²|ċ|, ṗ = v+|ċ| = -p+|ċ|; v²p-Q = p³+Q̇-p²(ṗ+p) = Q̇-(p³/3)˙.
 (M): Q̇ = -Q-p²ḃ_-/(1-k), ṗ = v-ḃ_-; v²p-Q-Q̇+(p³/3)˙ = v²p+p²v+p²ḃ_-(1/(1-k)-1) = v²p+p²v+p²(v+p)/(1-k) ≥ p(v+p)² ≥ 0.
So **-v𝓡̇ ≥ Φ̇, Φ = ½(Q-p³/3)**.
*Step 5: size of Φ.* p ≤ sup_he^{-h}|d_h|/(1-e^{-h}) ≤ 𝕄. At a hull point v_u = b-U_u = (b-U_s)-d_h, so v_u² ≤ 2y²+2h²𝕄², y = U_s-b, and Q ≤ 2∫_{y≤p}P'(y)(y²+h(y)²𝕄²)dy. For y > 0: ≤ C𝕄³ since P' = e^{-h}. For y < 0, y ≥ -h𝕄 and P' = e^{-h}: P'(y) ≤ e^{-|y|/𝕄}, h²e^{-h} ≤ Ce^{-h/2}, again ≤ C𝕄³. ∎

## 8. End of the proof of Theorem 1

Apply Proposition 7 to the paths of U, take E, multiply by 2γ/q and combine with (6.1). As ∫Yr = a-m_L, the terms in m_L cancel: 2/q-2+2γ/q = 0, and
 ((1-γ)/q) Avg ∫_{S_1}^{S_2}∫E[ṙ²+2r²+2Y_+r]dy ds ≤ C∫_{J_1∪J_2}(m_L+E𝕄³)ds. (8.1)
m_L ≤ CE𝕄³ by the formula for P. By the maximal inequality with the weights in Section 7, for a truncation: 𝕄 may be replaced by 𝕄_1(s) = sup_hh^{-1}e^{-h/8}∫_{s-h}^s|v| (each use above carries a factor e^{-h} or e^{-h/2}), and
 ∫_JE𝕄_1³ ≤ CΣ_{i≥0}e^{-ci}∫_{J-i}E|v|³. (8.2)
The right side is ≤ C by Lemma 5. So the left side of (8.1) is bounded, uniformly in J_1, J_2: ∫_R∫E[ṙ²+2r²+2Y_+r] < ∞. On {0<Y<p}, ṙ = -P-v, r = P-Y, so |ṙ|+|r| ≥ |Y+v|, and ∫_0^p(y+v)²dy ≥ p³/12, p ≥ v_-. So ∫_RE v_-³ < ∞, and by symmetry of the Gaussian v, ∫_RE|v|³ds < ∞. Then the right side of (8.2) tends to 0 for J → ±∞, and (8.1) gives r = 0, so p = 0, v_- = 0, v = 0: U is constant and m_L ≡ 0.
So ∫_Im = o(ε³) on each bounded interval I. (5.4): ∫_Ie = o(ε³). (5.3) with ends chosen where e+m = o(ε³): ∫_IΨ = o(ε³). But e(0) ≥ ½ε³ and (5.5) give ∫_0^1(e+Ψ) ≥ cε³. Contradiction. ∎

## 9. Proof of Theorem 2

Suppose σ_t ≥ u_0t for all t, K ≤ K_c(1+κ_0). Let A = √u_0, G_A = {t: a_t ≥ A}. By (1.7) e_x ≤ ϖ := κ_0+1/A on G_A. ‖x_s-x_t‖ = ‖z_s-z_t‖ and more generally E x_sx_t = E z_sz_t for a.e. (s,t). So E x̂_sx̂_t = E ẑ_sẑ_t, and the argument of (1.5) (it uses only this identity and closeness to √2(·)_+) gives angles ≤ Cϖ^{1/4} between all ẑ_s, ẑ_t, s,t ∈ G_A. Let N = ẑ_{t_0} for one t_0 ∈ G_A.
Then ‖x_t-√2a_tN_+‖, ‖z_t-a_tN‖ ≤ Cϖ^{1/4}a_t on G_A. Off G_A, ∫_0^ta_s1{a_s<A}ds ≤ At ≤ σ_t/√u_0. Integrating, ∫_{G_A∩[0,t]}a ≤ 2σ_t for ϖ, 1/u_0 small and ‖p-√2N_+‖+‖Y-N‖ ≤ C(ϖ^{1/4}+u_0^{-1/2}) (norms are 1). So e(t) ≤ ½‖p-√2Y_+‖² ≤ C(ϖ^{1/2}+1/u_0) ≤ η(γ) for all t if κ_0, 1/u_0 are small. Theorem 1 applies. ∎

So near K_c "e and m are small at late times" follows in the limit system from one bound: the time mean σ_t/t stays above u_0(γ) at late times.

## 10. Proof of Theorem 3

For K > √2 T is not admissible e.l. by [C, Theorem]; let K_c ≤ K ≤ √2. In (ii) take κ_0 ≤ C√η, with the constant of (1.4), and so small that 4K_c²(1+κ_0)²γ < 1.
γ < 3-2√2 is 8γ < (1+γ)², i.e. 4K_c²γ < 1. For K > K_c(1+C√η), (i) follows from (1.3) for X̂, Z ([S, Prop. 1 (a)-(d)] without the kernel; V̂p ≥ -small). Let K be smaller, η so small that 4K²γ < 1. In [S, Proposition 1] the number ε is chosen after T.
[S, Proposition 1] and its proof hold with 4K²γ < 1 in place of 4K²γ ≤ 2/5: the induction needs K(1+4K²γ) < 2K, the comparison P-P^w needs 4K²γ < 1. So w has mass ≤ 2K, and R_t(A) of [S, (4)] is ≤ K/(1-2K²γ).
- R_t((u,t]) is nondecreasing in t: solve [S, (4)] by Picard iteration. If R_v((u,v]) is nondecreasing in v and β(s,v) = w(s,(v,s]) is nondecreasing in s, then ∫w(s,dv)R_v = ∫β(s,v)dR_v is nondecreasing in s, so the total perturbation of the rates is nondecreasing, and [S, (2)] gives δf ≥ 0. The limit inherits this. In [S, (4)] the weight π_t has mass 1-e^{-(X_t-X_{u'})} on (u',t]. Keeping only r ∈ (u',t] and v ∈ (v_0,r], and using monotonicity: R_t((u,t]) ≥ K(1-e^{-(X_t-X_{u'})})(1+γw(u',(v_0,u'])R_{v_0}((u,v_0])). (10.1)
- ‖mem_p‖ ≤ C‖p‖ since γmem_p = Gp-ζ_p; mem_x ≥ 0.
*Scaling.* If (i) or (ii) fails, there are T_k → ∞ and systems with e ≤ η (or σ_t ≥ u_0t) on [t_1,T_k], errors ε'_k → 0. Let λ_k = √(t_1T_k), X^k(t) = X̂(λ_kt)/λ_k, likewise Z, M. Covariances are equi-Lipschitz; X^k is bounded in H¹_loc; M^k is Lipschitz in L² and nondecreasing up to small errors. X^k ≤ 2(t+K sup_{s≤t}Z^k_+)+o(1) because M ≤ 2KX and 2K²γ < ½, so |X^k|² is uniformly integrable, and M^k too. Take a limit in law of (Z,X,M) and of R at rational times, with x^k → x weakly and β^k → β at rationals (monotone, so a.e.). (L1): by [S, (1)] from time 0, X^k(t) = λ^{-1}log(1+x(0)∫_0^{λt}e^F), which tends to sup_{r≤t}F(r)_+ by Laplace's method, as F^k is equicontinuous and x(0) ∈ [a,b]. (L2), (L3) pass. (L4): on {X_t > X_{u'}} the exponential in (10.1) tends to 0, which gives (L4) at rational times. Define R_t^u as the supremum of R_{t'}^{u''} over rational u'' > u, t' < t. By the monotonicity of β, R and X and the continuity of X, (L4) holds at all times, and M_t = ∫β(t,v)x_vdv remains true by the continuity of M. e passes to the limit, so e ≤ η (or σ_t ≥ u_0t) for all t > 0. This contradicts Theorem 1 (or 2). The event is not exponentially small along the sequence, as in [S, after Proposition 1]. ∎

## 11. Scope
- Theorems 1, 2 are for (LS) for all γ ∈ (0,1). Theorem 3 needs γ < 3-2√2, only to bound the kernel mass and to know that memory of a bounded initial period is negligible after scaling (w(t,[0,t_1])/σ_t → 0). For larger γ this one step is open.
- η, κ_0, u_0 are not computed (compactness in Section 6).
- Growth for K > K_c is not proved here for new γ. K = K_c is included in Theorems 1 to 3.
- No number in the proof is floating point. 
