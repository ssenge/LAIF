# Typical starts: an energy inequality in the whole range of a unique equilibrium

[F] = typical-starts-full.md, [N] = typical-starts-negative.md, [P] = typical-starts-exponential.md, [CG] = convergence-general.md, [LS] = law-stability-general.md.

## 0. Statement

Setting and notation of [F, Section 0]: γ ∈ (-1,1), q = 1+γ, 0 < K < √2/q, r ∈ [0,R_0]^S with |r|² ≥ m_0S, x(0) ∈ [a,b]^S fixed independently of G, X the solution of the model (KG,r), x^M the capped solution, y = x-x*, w ≥ 0 the vector with KGx* = x*-r-w, so w·x* = 0. "E.l.": with probability ≥ 1-Ce^{-cS}. Star quantities at ν_S: v_*, α_*, β_* = K²α_*, z_*, a_*. Put
 k_* = β_*/z_*, so z_* = 1-γk_*, a_* = 1-qk_*, and D_* = ½(1-γ)a_*.
By [F, (0)] min_𝒦 a_* > 0, so D_* ≥ c > 0 on the whole range. w_i > 0 exactly for the species outside the support of x*.

**Theorem 1 (energy inequality, whole range).** Let γ ∈ (-1,1), 0 < K < √2/(1+γ). For fixed M, T, ε it is e.l. that for all t ≤ T, with C free of M, T, ε,
 S^{-1}(V^0(x^M))' ≤ -D_*|y|²/S+γ w·x^M/S+C E_M+ε(1+|y|²/S).   (1)
For γ ≤ 0 the second term is ≤ 0, and this is again the whole range result of [F, Corollary 1]. For γ > 0 the only term of the wrong sign is the mass on the species that are extinct in x*.

**Theorem 2 (a priori bounds, whole range).** Let γ ∈ (-1,1), 0 < K < √2/(1+γ). There is C, depending on (γ,K,a,b,R_0,m_0) only, such that for each T ≥ 1 e.l. X exists on [0,T] and
 ∫_0^T|X|²dt ≤ C(1+T)S, V^0(X(t)) ≤ C(1+t)S for t ≤ T.   (2)
The tail bound [N, Theorem 2] and the comparison [P, Lemma 10] (in the form of [N, Section 6], on [0,T] for each fixed T) hold.
Moreover for each T, ε e.l. for all t ≤ T
 S^{-1}V^0(X(t))+D_*∫_0^t|X-x*|²/S ds ≤ S^{-1}V^0(x(0))+γ∫_0^tw·X/S ds+ε.   (3)

**Corollary 1 (no persistent oscillation around x*).** Let x̄_T = T^{-1}∫_0^TX dt, γ > 0. For each T, ε e.l.
 T^{-1}∫_0^T|X-x*|²dt ≤ (γ/D_*)w·x̄_T+(C/T+ε)S ≤ C'√S|x̄_T-x*|+(C/T+ε)S.
So if the time average of the trajectory is close to x*, the trajectory itself is close to x* in time mean square.

**Theorem 3 (criterion at a finite time, whole range).** Let γ ∈ (0,1), 0 < K < √2/(1+γ), η ∈ (0,min_𝒦D_*), C_0 > 0. There are T_1 < ∞ and ε_0, C, c > 0, depending on (γ,K,a,b,R_0,m_0,η,C_0) only, and an event of probability ≥ 1-Ce^{-cS} on which: if
 γ∫_0^tw·X ds ≤ (D_*-η)∫_0^t|X-x*|²ds+C_0S for all t ≤ T_1,   (W)
then the conclusion of [F, Theorem 1] holds, without its condition (H⁺) (all systems (B,r̃) and starts within ε_0 of (KG,r,x(0)): global solutions, convergence to x*(B,r̃), and (2) of [F]).
Conversely, if [F, (2)] holds for X with constant C, then (W) holds for every T_1 and η, with some C_0 = C_0(C,γ,K,a,b,R_0,m_0), on an e.l. event.

In terms of ∫_0^∞w·X dt: for each C_0 there are C' and an e.l. event, both depending on C_0 and the parameters only, on which ∫_0^∞w·X dt ≤ C_0S implies [F, (2)] with the constant C'. Conversely, on an e.l. event [F, (2)] with a constant C implies ∫_0^∞w·X dt ≤ C_0S with C_0 = C_0(C).

**Proposition 4 (an exact identity for time averages)** is in Section 4.

## 1. Proof of Theorem 1

As in [F, Theorem A⁺], by [F, (10)] it is enough to bound 𝖥(p) = y·(-y-w+KGy), y = p-x, for adapted vectors p ≥ 0 under P_{x,w}, (x,w) a good pair; the transfer to (x*,w) and the passage to all t ≤ T are the same (𝖥 and w·p are Lipschitz as there, |w| ≤ C√S). Let ζ_y be the vector of [F, Proposition 3] and P = K y·ζ_y. Up to CεS, by [F, (7)],
 𝖥(p) = -|y|²-w·y+qP, w·y = w·p.   (4)
*Upper bound for P.* Let Y_i = z_*x_i-w_i, Y'_i = Y_i+Kζ_{y,i}, X_i = z_*p_i ≥ 0. Then (Y_i)_+ = z_*x_i, y_i = (X_i-(Y_i)_+)/z_* and Kζ_{y,i}-w_i-z_*y_i = Y'_i-X_i. By [P, Lemma 6(a)]
 P-w·y-z_*|y|² = z_*^{-1}Σ(X_i-(Y_i)_+)(Y'_i-X_i) ≤ z_*^{-1}[-½z_*²|y|²+½ΣJ(Y'_i,Y_i)].
By [F, (8)] and [P, Lemma 6(b)] with Y = ρ+√v_S g, ΣJ ≤ K²φ(v_S)|y|²+εS, and K²φ(v_S) is close to β_* on good pairs. So
 P ≤ w·y+½(z_*+k_*)|y|²+ε(S+|y|²).   (5)
*Conclusion.* Insert (5) in (4). The coefficient of w·y is q-1 = γ. That of |y|² is, by z_* = 1-γk_*,
 -1+½q(z_*+k_*) = -1+½q+½q(1-γ)k_* = -½(1-γ)(1-qk_*) = -D_*. ∎

(In [F] the shape of the response was compared with slope 1, which costs δ(z_*). Here the slope is z_*, there is no loss in the quadratic term, and the cost is exactly γ w·y.)

**Addendum (total abundance).** E.l. for all t ≤ T, with x = x^M and an error at most ε(1+|y|²/S),
 S^{-1}(Σx_i)' ≤ -D_*(|x|²-|x*|²)/S-γ r·(x-x*)/S+errors.   (6)
*Proof.* For adapted p, y = p-x under P_{x,w}. With n = -w-y+KGy one has p·n = 𝖥(p)+x·n and x·n = -x·y+K x·Gy. In the notation of [F, Proposition 3], x = |x|e = |x|q^0 and Gy = ζ_y+γ[c_0(θ^0·e)e+Σ_{i≥1}c_iΣ_{l<i}(θ^l·q^i)q^l], so x·Gy = x·ζ_y+γ|x|Σ_{i≥0}c_iθ^0·q^i = x·ζ_y+γ y·ζ_x, ζ_x := |x|θ^0. By [F, (6)] θ^l·e ≈ 0 for l ≥ 1, so x·ζ_y ≈ (x·y/|x|²)x·ζ_x. By [F, Lemma 1] Kζ_x ≈ √v_S ĝ = z_*x-w-r. With x·w = 0, x·r ≈ a_*|x|² and z_*-a_* = k_*:
 K x·ζ_y ≈ k_* x·y, γK y·ζ_x ≈ γ(z_* x·y-w·y-r·y).
So x·n ≈ -(1-k_*-γz_*)x·y-γw·y-γr·y, and 1-k_*-γz_* = (1-γ)(1-qk_*) = 2D_*. Add 𝖥(p) ≤ -D_*|y|²+γw·y: the terms with w cancel, and |y|²+2x·y = |p|²-|x|². The approximations are up to small multiples of S+|y|². The cap contributes -KΣx_i((Gx)_i-M)_+ ≤ 0. ∎

Averaged over [0,T], (6) says: for a typical trajectory D_*·(time mean of |x|²)+γ r·x̄_T is at most its value at x*, up to (C/T+ε)S.

## 2. Proof of Theorem 2 and Corollary 1

*(E) of [N].* E.l. |w| ≤ C√S, and w·x^M = w·y ≤ C√S|y|. Also E_M ≤ 3|x^M|/√S ≤ 3|y|/√S+C. Take ε ≤ ½min D_* small in (1). By Young's inequality S^{-1}(V^0(x^M))' ≤ -¼D_*|y|²/S+C, C free of M, T. This is hypothesis (E) of [N, Theorem 2], which is stated for all γ ∈ (-1,1), 0 < K < √2/(1+γ). So for T, λ ≥ 1 and each M, e.l. sup_{t≤T}E_M² ≤ C(T,λ)e^{-λM}, C(T,λ) free of M.   (7)
Integration gives (2) for x^M, with C free of M, T.
*Comparison.* [P, Lemma 10] in the form of [N, Section 6] uses, for a fixed T, only: ‖G‖ ≤ 3 and ‖KG_JJ‖ ≤ 1/8 for |J| ≤ ηS (e.l. for all γ, [F, end of Section 3]), (7) with λ = 2C_3T+1, and Σx^M_i ≤ C_TS, which follows from the bound for V^0. So for each T and ϵ > 0 there are M_1 such that for each M ≥ M_1 there is ε_0 > 0 with: e.l. for all data [F, (1)] the solution X of (B,r̃) exists on [0,T], and
 sup_{t≤T}|V^0(X)-V^0(x^M)| ≤ ϵS, ∫_0^T|X-x^M|² ≤ ϵS, |log X(t)|² ≤ C_TS, ΣX_i(t) ≤ C_TS.   (8)
With (B,r̃) = (KG,r) this gives (2).
*(3).* Integrate (1) for x^M over [0,t], t ≤ T. By (2) the error is ≤ ε'(1+T)C, by (7) T sup E_M is small for M large, and by (8) and (2) replacing x^M by X changes the integrals of w·x/S and |x-x*|²/S by ≤ C(ϵ(1+T))^{1/2}. Choose M large, then ε', ϵ small. ∎
*Corollary 1.* (3) at t = T, V^0 ≥ 0, V^0(x(0)) ≤ CS, w·x* = 0 and |w| ≤ C√S. ∎

## 3. Proof of Theorem 3

*Sufficiency.* On the e.l. event of Theorem 2 for T = T_1 (to be chosen) with ε = 1, (3) and (W) give for t ≤ T_1
 V^0(X(t))+η∫_0^t|X-x*|²ds ≤ C_3S, C_3 = C_3(C_0) free of T_1.   (9)
Let δ > 0. The upper bound of V^0 and the dyadic choice in the proof of [P, Lemma 9] use only V^0_i = |y_i| off A, (log X_i)' = -((I-KG)y)_i on A, the bounds of the start, and ∫_0^{T_1}|y|² ≤ (C_3/η)S. They give T_1 = T_1(δ,C_3,η), and a time t_♯ ≤ T_1 with V^0(X(t_♯)) ≤ δS. Here t_♯ may depend on G. By (8), applied to X and to the solutions for the data [F, (1)] with the same x^M, and by the change of the reference point in [P, Section 5], uniform for t ≤ T_1, for δ = r_1/4 and ε_0 small all these solutions satisfy V ≤ r_1S at t_♯. [CG, Theorem 2] from t_♯ on gives global existence and convergence, and the derivation of [F, (2)] is that of [P, Section 5] with T_1 there. δ is fixed by (γ,K,a,b,R_0,m_0), so T_1 depends on the stated quantities only.
*Necessity.* For the model (V^0)' = -|y|²-w·X+K y·Gy ≤ (3K-1)|y|²-w·X on ‖G‖ ≤ 3. So ∫_0^tw·X ≤ V^0(x(0))+3K∫_0^∞|y|² ≤ C'S. As D_*-η > 0, (W) holds with C_0 = γC'. ∎

## 4. An exact identity for time averages

**Proposition 4.** Let B be any real matrix, X a solution of x_i' = x_i(r_i-x_i+(Bx)_i) in (0,∞)^S, X̄_t = t^{-1}∫_0^tX, L(t) = log X(t)-log X(0), δ_t = X(t)-X̄_t. Then for t > 0
 d/dt[ΣX_i-X̄_t·L(t)] = -δ_t·(I-B)δ_t.   (10)
*Proof.* n = L' satisfies n = r-X+BX, and averaging, L/t = r-X̄+BX̄. So n-L/t = -(I-B)δ. As X̄' = δ/t, the left side is X·n-δ·L/t-X̄·n = δ·(n-L/t). ∎

So the time average itself serves as the reference point, with no use of x*, and δ_t is adapted. For B = KG and typical starts δ·KGδ = (1+γ)K δ·ζ_δ+o(S) by the proof of [F, Proposition 3].

## 5. Scope

- Theorems 1 and 2 and Corollary 1 hold for all γ ∈ (-1,1) and 0 < K < √2/(1+γ) (Corollary 1 for γ > 0; for γ ≤ 0 (3) gives more). They concern starts that do not depend on G, and a time span [0,T] that is fixed before S.
- For γ > 0 Theorem 3 gives convergence under (W). Convergence without (W) is proved under (H⁺) of [F]. Between (H⁺) and √2/(1+γ) condition (W) is not proved here.
- Constants are not explicit. D_* tends to 0 as K → √2/(1+γ).
- Quoted: [F, (0), Lemma 1, Proposition 3, proofs of Theorems A⁺ and 1]; [N, Theorem 2, Section 6]; [P, Lemmas 6, 9, 10, Section 5]; [CG, Theorem 2]; [LS, Theorem 1].
