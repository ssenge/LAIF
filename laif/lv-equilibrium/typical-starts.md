# Global convergence from independent starts, independent interactions (γ = 0), whole range 0 < K < √2

## 0. Setting and statements

x_i' = x_i(1-x_i+K(Gx)_i), i ≤ S, G_ij iid N(0,1/S), 0 < K < √2. [LS0] = [local-stability.md](local-stability.md) (section "Law and local stability", and "Invertibility along the iteration").
x* is the unique uninvadable equilibrium, x* = (1+KGx*)_+, u* = 1+KGx*, A = {x*_i > 0}, w_i = (u*_i)_- , so w = 0 on A and w_i > 0 off A.
y = x-x*. For x ∈ (0,∞)^S
  V(x) = Σ_{i∈A}(x_i-x*_i-x*_i log(x_i/x*_i)) + Σ_{i∉A}x_i ≥ 0, V_i its i-th term.
"Whp": probability → 1 as S → ∞, all other parameters fixed. C, c depend on K (and a, b); further dependence is a subscript. On a whp event ‖G‖ ≤ 3.

F(v) = E(1+√v N)_+², φ(v) = Φ(1/√v). [LS0, Lemma 2]: F' = φ, F is concave, v* = K²F(v*), K²φ(v*) < 1. κ := (1-K²φ(v*))/4 > 0. Whp K²|x*|²/S is as close to v* as we like.

**Theorem 1.** Let 0 < a ≤ b < ∞ and let x(0) ∈ [a,b]^S be independent of G. With probability → 1, uniformly over the law of x(0): the solution is global and x(t) → x*. Moreover for each ε > 0 there is T_0 = T_0(ε,K,a,b), not depending on S, with
 (i) P( V(x(t)) ≤ εS for ALL t ≥ T_0, and ∫_{T_0}^∞|x(t)-x*|²dt ≤ εS ) → 1;
 (ii) for each fixed T ≥ T_0, P( sup_{T_0≤t≤T}|x(t)-x*| ≤ ε√S ) → 1.

**Theorem 2 (basin).** There are r, C > 0 depending on K only such that whp, for ALL x(0) ∈ (0,∞)^S with V(x(0)) ≤ rS at once (also depending on G): the solution is global, ∫_0^∞|x-x*|²dt ≤ C V(x(0)), V(x(t)) ≤ C V(x(0)) for t ≥ 0, and x(t) → x*.
 The hypothesis holds if |x(0)-x*| ≤ (r/2)√S and Σ_{i∈A}x*_i|log(x_i(0)/x*_i)| ≤ (r/2)S.

By [global-convergence.md](global-convergence.md), Theorem 4, V is not nonincreasing near x* for K > K_loc. No contradiction: Theorem 2 has a constant C, and Section 1 uses that x(t) is typical relative to G.

**Theorem 1 from Theorem 2 and Proposition 3.**

**Proposition 3.** For each ε there is T_0(ε,K,a,b) such that for each fixed T ≥ T_0, uniformly over deterministic x(0) ∈ [a,b]^S, whp the solution exists on [0,T] and sup_{[T_0,T]}V(x(t)) ≤ εS, sup_{[T_0,T]}|x(t)-x*|² ≤ εS.

Given these, condition on x(0). Use Proposition 3 with ε' = min(ε,ε²,r,ε/C) and T = T_0(ε'), then Theorem 2 from time T_0(ε') on; it applies at the point x(T_0), which depends on G, because it holds for all starts on one event. This gives global existence, convergence and (i). (ii) is Proposition 3. ∎

## 1. The key inequality

**Lemma 1.** (a) For X ≥ 0, a' ≥ 0, U' ∈ R:
 (X-a')(U'-X) ≤ -½(X-a')²+½J, J = (U'_+)²+a'²-2U'a'.
(b) Let (U,U') be jointly Gaussian with means 1, variances v > 0, v' ≥ 0 and covariance q, and a' = U_+. Then
 E J = F(v')-F(v)+2φ(v)(v-q) ≤ φ(v)(v+v'-2q) = φ(v)E(U-U')².
(c) Let U' = 1+Kζ, U'_M = 1+K min(ζ,M), M ≥ 0, and J_M the J of U'_M, U. With P = E(ζ-M)_+²
 E J_M ≤ E J-K²P+2K√(P F(v)) ≤ E J+F(v).

*Proof.* (a) ½(X-a')²+½J-(X-a')(U'-a') = ½[X²+U'_+²-2XU'] ≥ ½(X-U'_+)² ≥ 0, and (X-a')(U'-X) = (X-a')(U'-a')-(X-a')².
(b) Gaussian integration by parts: E U'U_+ = E U_++qφ(v), and F(v) = E U U_+ = E U_++vφ(v). So E J = F(v')+F(v)-2E U'U_+ = F(v')-F(v)+2φ(v)(v-q). Concavity: F(v')-F(v) ≤ φ(v)(v'-v).
(c) For ζ > M ≥ 0, (1+Kζ)²-(1+KM)² ≥ K²(ζ-M)²; so E(U'_M)_+² ≤ E U'_+²-K²P. And -2E U'_MU_+ = -2E U'U_++2K E(ζ-M)_+U_+; Cauchy-Schwarz. Maximize over √P. ∎

Meaning: with U = u*_i, U' = 1+K(Gx)_i, summing (a) over i gives V' ≤ -½|y|²+½ΣJ_i, and if the pairs ((Gx)_i,(Gx*)_i) are asymptotically Gaussian with the Gram matrix of (x,x*)/S, then ΣJ_i ≤ K²φ(v)|y|²+o(S), so V' ≤ -κ|y|²+o(S).

## 2. Gaussian pairs for the capped system

**Lemma 2 (state evolution with side information).** Let ϑ_i ∈ R^m be deterministic with empirical law converging in W_2 to law(ϑ). Let x^s = f_s(ϑ,z^1,…,z^s) (coordinatewise), z^{s+1} = Gx^s, s ≥ 0, f_s Lipschitz. Then the empirical law of (ϑ_i,z_i^1,…,z_i^n) converges in probability in W_2 to law(ϑ,Z_1,…,Z_n), Z centred Gaussian independent of ϑ, E Z_{r+1}Z_{s+1} = E x_rx_s, x_s = f_s(ϑ,Z_1,…,Z_s).

*Proof.* Let n^0,n^1,… be iid standard Gaussian vectors independent of G, and run the iteration with f_s+ε n^s. Given the n^s, these are side information. Since f_s does not depend on the n^r, the limit Gram matrix of the perturbed iterates is that of the f_s(ϑ,Z) plus ε²I. The vectors (ϑ_i,n^0_i,…,n^n_i) are treated as the row data of [LS0, Lemma 3′]. The proof of [LS0, Lemma 3/3′(b)] uses only invertibility of the Gram matrices, quadratic growth and continuity of the f_s, and the conditioning lemma [LS0, Lemma 4]. The induction is the same when f_s depends on ϑ and on all earlier z^1,…,z^s, since these are measurable with respect to the past.
As the f_s are Lipschitz and ‖G‖ ≤ 3, the perturbed iterates differ from the original ones by ≤ C_nε√S whp, and the limit covariances depend continuously on ε. Let ε → 0. ∎

**Capped system.** For M ≥ 1 let x^M solve x_i' = x_i(1-x_i+K min((Gx)_i,M)), x^M(0) = x(0) ∈ [a,b]^S. Then 0 < x^M_i ≤ R_M := b+1+KM. In h = log x the drift 1-e^h+K min(Ge^h,M) is Lipschitz in Euclidean norm on {h ≤ log R_M}, so x^M is global.
For M ≥ 1, |(x^M)'| ≤ C_M√S.

**Lemma 3.** Fix M, T, ε. Uniformly in x(0) ∈ [a,b]^S (the supremum over x(0) of the failure probability tends to 0), whp for all t ≤ T: the empirical law of ((Gx^M(t))_i,(Gx*)_i) is ε-close in W_2 to N(0,Γ(t)), Γ(t) the Gram matrix of (x^M(t),x*) divided by S. The same holds for ((Gx̄)_i), x̄ = ∫_0^T k(u)x^M(u)du, in place of x^M(t), uniformly over the kernels k = k_t, t ≤ T, of Section 3.

*Proof.* If uniformity fails there is a sequence of starts along which the failure probability stays ≥ c; pass to a subsequence along which the empirical laws of x(0) converge (weakly on [a,b], so in W_2). So assume convergence, ϑ_i = x_i(0).
Let x̂ solve the capped system with the input (Gx̂)_i frozen at the grid times nϑ_0. Over one step x̂_i is the logistic flow with constant rate c_i = 1+K min((Gx̂(nϑ_0))_i,M) ≤ 1+KM. The flow map (x,c) ↦ x(ϑ_0) is Lipschitz on [0,R_M] x (-∞,1+KM]: ∂/∂x is ≤ e^{(1+KM)ϑ_0}, and ∂/∂c lies in [0,R_Mϑ_0].
So x̂(nϑ_0) is a coordinatewise Lipschitz function of ϑ and z = Gx̂(mϑ_0), m < n. By Gronwall for h, sup_{t≤T}|x^M-x̂| ≤ C_{M,T}ϑ_0√S.
x* is approximated by the iterates x^{*,0} = 1, x^{*,s+1} = (1+KGx^{*,s})_+: by [LS0, Step 3], |x*-x^{*,s}| ≤ ε_s√S whp for fixed large s, ε_s → 0. Apply Lemma 2 to both families together, written as one sequence in which each f_s uses only the z-vectors of its own family. The z-vectors of finitely many iterates, and their finite linear combinations (Riemann sums of x̄), have asymptotically Gaussian empirical laws, with the asymptotic Gram matrix. Replacing a vector by one at distance ε'√S moves the empirical law of its image under G by ≤ 3ε' in W_2 and Γ^{1/2} by a small amount.
Finally t runs over a finite grid, since |x^M(t)-x^M(s)| ≤ C_M|t-s|√S; the kernels k_t depend continuously on t in L² on [0,1) and on [1,T], and both families are precompact in L². ∎

## 3. Decay of V for the capped system

Whp V(x(0)) ≤ C_1S, C_1 = C_1(K,a,b), since V_i ≤ b+x*_i²+x*_i|log a|+x*_i and |x*|² ≤ CS.

**Lemma 4.** (a) For fixed M, T, ε: whp for t ≤ T, d/dt V(x^M) ≤ -κ|x^M-x*|²+S(e_M(t)+ε), e_M(t) = K√(F P_M(t)), F = F(v*)+1, P_M(t) = E(ζ-M)_+², ζ ~ N(0,|x^M(t)|²/S). Also, whp for t ≤ T, d/dt V(x^M) ≤ -κ|x^M-x*|²+C S with C independent of M and T.
(b) There is Y_T, not depending on M, with whp |x^M(t)|² ≤ Y_TS for t ≤ T (for each fixed M).
(c) So e_M(t) ≤ K√(F Y_T)e^{-M²/(4Y_T)} for t ≤ T, and whp for t ≤ T |(Gx^M(t)-M)_+|² ≤ 2Y_Te^{-M²/(2Y_T)}S.

*Proof.* (a) d/dt V = Σ(x_i-x*_i)(U'_i-x_i), U'_i = 1+K min((Gx^M)_i,M). Lemma 1(a) with a' = x*_i = (u*_i)_+ gives ≤ -½|y|²+½ΣJ_i. J is a continuous function of the pair ((Gx^M)_i,(Gx*)_i) with increments ≤ C(1+|p|+|p'|)|p-p'|, so by Lemma 3 S^{-1}ΣJ_i is within ε of its Gaussian expectation (second moments are bounded for fixed M).
By Lemma 1(b),(c), with v = K²|x*|²/S → v*, it is ≤ φ(v)K²|y|²/S+2K√(P_MF)+ε, or with F(v) in place of the second term. ½(1-K²φ(v)) ≥ κ whp, as κ is half its limit.
(b) The constants C below do not depend on M; only the size of S from which the bounds hold does. Integrate the second bound of (a): ∫_0^T|x^M-x*|² ≤ (C_1+CT)S/κ, so ∫_0^T|x^M|² ≤ C(1+T)S. The logistic equation with input 1+K g_i, g_i = min((Gx)_i,M), has the solution
 1/x_i(t) = e^{-A(t)}/x_i(0)+∫_0^te^{-(A(t)-A(s))}ds, A(t) = ∫_0^t(1+Kg_i).
For t ≥ 1 restrict to s ∈ [t-1,t] and use Jensen; for t < 1 keep the first term. As g_i ≤ (Gx)_i,
 x_i(t) ≤ exp(½+K(Gx̄_t)_i), x̄_t = ∫_{t-1}^t(u-t+1)x(u)du (t ≥ 1); x_i(t) ≤ b exp(1+K(Gx̄_t)_i), x̄_t = ∫_0^tx (t < 1).   (1)
These define the kernels k_t; |x̄_t|² ≤ ∫_{max(t-1,0)}^t|x|². So x_i(t)² ≤ min(R_M,Ce^{K(Gx̄_t)_i})², a bounded continuous function of (Gx̄_t)_i, and by Lemma 3 S^{-1}|x^M(t)|² ≤ C E e^{2Kζ'}+1 with Var ζ' ≤ C(1+T).
(c) E(ζ-M)_+² ≤ ½σ²e^{-M²/(2σ²)} for ζ ~ N(0,σ²) (shift the integral), increasing in σ; and Lemma 3 with ε small. ∎

**Lemma 5.** For δ > 0 there is T_1(δ) = T_1(δ,K,a,b) such that for each T ≥ T_1 there is M_0(T,δ) with: for each fixed M ≥ M_0, whp V(x^M(t)) ≤ δS for t ∈ [T_1,T], and ∫_{T_1}^T|x^M-x*|² ≤ 2δS/κ.

*Proof.* Given T let M_0 be so large and ε so small that e_M+ε ≤ ε_1, and the bound of Lemma 4(c) is ≤ ε_1, with ε_1T ≤ min(δ/4,1). So V(t) ≤ V(s)+δS/4 for s ≤ t ≤ T, and ∫_0^T|y|² ≤ C_2S with C_2 = (C_1+1)/κ, free of T.
For i ∈ A: d/dt log x_i = -y_i+K(Gy)_i-Kr_i, r = (Gx^M-M)_+, so Σ_{i∈A}(log x_i(t)-log x_i(0))² ≤ Ct(C_2+1)S. As log x_i(0) ∈ [log a,log b], the computation in global-convergence.md, Section 1(ii) ("Upper bound of V") gives V(x^M(t)) ≤ C|y(t)|√S(1+t)^{1/2}.
The dyadic choice there gives, for each j_0 ≥ 1 with 2^{j_0+1} ≤ T, some t ≤ 2^{j_0+1} with V(x^M(t)) ≤ C'j_0^{-1/2}S. Take j_0 with C'j_0^{-1/2} ≤ δ/2 and T_1 = 2^{j_0+1}. Then V ≤ (3/4)δS on [T_1,T], and Lemma 4(a) integrated from T_1 gives the second claim. ∎

## 4. From the capped to the true system

Let Λ = Λ_S = (log S)^{2/3} and X = x^Λ (S large, Λ ≥ M). Compare X with x̃ = x^M, M fixed: e = X-x̃, ℓ_i = log(X_i/x̃_i), B_i = X_i-x̃_i-x̃_iℓ_i = x̃_i(e^{ℓ_i}-1-ℓ_i) ≥ 0, B = ΣB_i.

**Lemma 6.** For T, ε there is M_1(T,ε) such that for each fixed M ≥ M_1, whp ∫_0^T|e|² ≤ εS and, for t ≤ T, B ≤ εS, Σℓ_i² ≤ εS, Σ|e_i| ≤ C_T√ε S, |V(X(t))-V(x̃(t))| ≤ C_T√ε S.

*Proof.* min(GX,Λ)-min(Gx̃,M) = D(t)Ge+r', D(t) diagonal with entries in [0,1], 0 ≤ r'_i ≤ r_i := ((Gx̃)_i-M)_+. So ℓ' = -e+K(DGe+r'). With g̃ = x̃'/x̃ ≤ 1+KM one computes
 B_i' = e_iℓ_i'+g̃_iB_i.   (2)
Whp ‖G_JJ‖ ≤ 1/(8K) for all J with |J| ≤ ηS, η = η(K) (for fixed J, E‖G_JJ‖ ≤ 2√(|J|/S), concentration e^{-cS}, union bound over e^{H(η)S+o(S)} sets).
Fix t ≤ T, J = J(t) = {i: sup_{s≤t}ℓ_i(s) ≥ 1}, and suppose |J| ≤ ηS. For s ≤ t, by (2),
 B_J' ≤ -|e_J|²+K e_J·D(G_JJe_J+G_{J,J^c}e_{J^c})+K e_J·r'_J+(1+KM)B_J ≤ -½|e_J|²+C|e_{J^c}|²+C|r|²+CM B_J,
 B_{J^c}' ≤ ⅛|e_J|²+C|e_{J^c}|²+C|r|²+CM B_{J^c}.
Off J ℓ_i < 1, and (e^ℓ-1)² ≤ 5(e^ℓ-1-ℓ) for ℓ ≤ 1, so |e_{J^c}|² ≤ 5R_MB. Hence B' ≤ -¼|e_J|²+C_3M B+C_3|r|², B(0) = 0, and
 sup_{s≤t}B+∫_0^t|e|² ≤ 𝒫 := C(1+T)M e^{C_3MT}∫_0^T|r|².   (3)
By Lemma 4(c) 𝒫 ≤ C(1+T)²M e^{C_3MT}Y_Te^{-M²/(2Y_T)}S =: ε_MS, and ε_M → 0 as M → ∞ (T fixed).
*Closing.* While ℓ_i > 0, ℓ_i' ≤ K(|(Ge)_i|+r_i). So Σ_i sup_{s≤t}(ℓ_i^+)² ≤ CT(∫_0^t|e|²+∫_0^T|r|²) ≤ C_Tε_MS, and #{i: sup_{s≤t}ℓ_i ≥ ½} ≤ 4C_Tε_MS < ηS for M large. Since J(0) = ∅ and ℓ is continuous, the supremum θ of the t ≤ T with |J(t)| ≤ ηS is positive; for t < θ (3) is used with J = J(t), and its constants do not depend on t. The last bound holds for all t < θ. If sup_{s≤θ}ℓ_i > ½ then, by continuity, sup_{s≤t}ℓ_i ≥ ½ for some t < θ;
the sets increase with t, so #{i: sup_{s≤θ}ℓ_i > ½} < ηS. Coordinates outside this set are ≤ ½ up to θ, so < 1 shortly after θ. So |J(t)| ≤ ηS up to T, and (3) holds for t = T.
Also |ℓ(t)|² ≤ T∫|ℓ'|² ≤ CT(∫|e|²+∫|r|²). B ≤ εS and Σx̃_i ≤ C_TS give Σ|e_i| ≤ C_T√ε S as in global-convergence.md, Section 1 (s² ≤ 2B(s+Σx̃_i)). Last, V(X)-V(x̃) = Σe_i-Σ_{A}x*_iℓ_i, |x*| ≤ C√S. ∎

So whp ∫_0^T|X|² ≤ C_TS. It remains to see that the cap Λ is never reached, and to control large abundances.

**Lemma 7 (removal of one row).** Fix T. Let G_i be the i-th row of G. For a path c:[0,T] → [0,R_Λ] let X^{[c]} be the solution of the system capped at Λ for the coordinates j ≠ i, with the i-th coordinate replaced by c. Let c_0 solve c' = c(1-c), c(0) = x_i(0), and x^{(i)} = (X^{[c_0]},c_0). x^{(i)} is independent of G_i. With probability ≥ 1-Ce^{-S^{1/2}} for S ≥ S_T: for all i and t ≤ T
 |(GX(t))_i-G_i·x^{(i)}(t)| ≤ 1, and |X(t)-x^{(i)}(t)| ≤ S^{1/8}.

*Proof.* X^{[c]} depends on (G_jl)_{j≠i} and c only, and X_{≠i} = X^{[X_i]}. For two paths, with δh the difference of the logarithms, |δh(t)| ≤ C∫_0^t(|δX|+|c-c'|), |δX| ≤ CΛ|δh|. So
 |X^{[c]}(t)-X^{[c']}(t)| ≤ CΛe^{CΛT}‖c-c'‖_{L¹[0,T]}, and Λe^{CΛT} = S^{o(1)} because Λ = (log S)^{2/3}.   (4)
X_i and c_0 lie in the class 𝒞 of absolutely continuous c with values in [0,R_Λ] and c' ≤ L := (R_Λ+1)(1+KΛ). Lt-c(t) is nondecreasing with range of length ≤ LT+R_Λ, so 𝒞 has an L¹-net of accuracy ρ with at most exp(C_TΛ²ρ^{-1}log(Λ/ρ)) elements of 𝒞. Take ρ = S^{-1/10}; the net has ≤ exp(S^{1/5}) elements for S large.
In (4) ‖G‖ ≤ 3 is used only for G without its i-th row, an event independent of G_i. For fixed c, c_0 and t, G_{i,≠i}·(X^{[c]}(t)-X^{[c_0]}(t)) is Gaussian given the other rows, with variance ≤ S^{-1+o(1)}. So it is ≤ ¼ in modulus for all net elements and all t in a grid of spacing S^{-1}, except with probability exp(-S^{1-o(1)}+S^{1/5}+C log S). By (4) and |G_i| ≤ 3 passing from c to the net costs S^{o(1)-1/10}, and passing from t to the grid costs C S^{-1}Λ²√S.
G_ii(X_i-c_0) is small since |G_ii| ≤ S^{-1/5} with probability ≥ 1-e^{-cS^{3/5}}. The second claim is (4) and |X_i-c_0| ≤ R_Λ. Union over i. ∎

**Lemma 8.** For fixed T whp X = x^Λ is the solution x of the original system on [0,T], and there is C_T with P(S^{-1}Σ_i sup_{t≤T}x_i(t)⁴ > λ) ≤ C_T/λ+o(1) for λ > 0.

*Proof.* Let Ω be the event of Lemma 7, ‖G‖ ≤ 3 and ∫_0^T|X|² ≤ C_TS. On Ω, ∫_0^T|x^{(i)}|² ≤ 3C_TS, an event 𝒴_i ⊃ Ω not depending on G_i. (1) holds for X (its input is ≤ (GX)_i). By Lemma 7 applied under the integral, |(GX̄_t)_i-G_i·x̄^{(i)}_t| ≤ 1. Given the other rows, on 𝒴_i, t ↦ G_i·x̄^{(i)}_t is a centred Gaussian process on [0,1) and on [1,T] with variance ≤ 3C_T and increments of variance
 S^{-1}|x̄_t^{(i)}-x̄_s^{(i)}|² ≤ ‖k_t-k_s‖²_{L²}S^{-1}∫|x^{(i)}|² ≤ C_T|t-s|.
By Dudley's bound and Gaussian concentration of the supremum E[exp(4K sup_tG_i·x̄_t^{(i)});𝒴_i] ≤ C_T. So E[1_ΩS^{-1}Σ_i sup_{t≤T}X_i⁴] ≤ C_T. This is the moment bound for X.
So, as sup_tS^{-1}|X|² ≤ (S^{-1}Σ_i sup_tX_i⁴)^{1/2}, whp |X(t)|² ≤ S log log S for all t ≤ T, hence |x^{(i)}(t)|² ≤ 3S log log S (all i,t). For fixed i, t, given the other rows and on this event for x^{(i)}(t), P(G_i·x^{(i)}(t) > Λ/2) ≤ exp(-cΛ²/log log S) = exp(-c(log S)^{4/3}/log log S). Sum over i and over a time grid of spacing S^{-1} (X and x^{(i)} have speed ≤ CΛ²√S): with Lemma 7, whp (GX(t))_i < Λ for all i, t ≤ T. Then the cap is inactive and X = x. ∎

**Proof of Proposition 3.** Given ε let δ ≤ ε/2 be small (to be fixed, depending on ε,K,a,b), T_0 = T_1(δ)+1, T ≥ T_0. Take M ≥ M_0(T,δ), M_1(T,ε_2) with ε_2 = ε_2(T,δ) small. By Lemmas 5, 6, 8 whp x = X exists on [0,T], V(x(t)) ≤ 2δS on [T_1,T], and ∫_{T_1}^T|x-x*|² ≤ C_4δS, C_4 = C_4(K).
Then Σ|y_i| ≤ C√δ S on [T_1,T] (as in Lemma 6). For the ℓ² bound let 1 < N < N'.
 S^{-1}|y|² ≤ N S^{-1}Σ|y_i|+4S^{-1}Σ x*_i²1{2x*_i > N}+4S^{-1}Σx_i²1{N/2 < x_i ≤ N'}+4S^{-1}Σx_i²1{x_i > N'},
since |y_i| ≤ max(x_i,x*_i), so |y_i| > N implies max(x_i,x*_i) > N and y_i² ≤ x_i²1{x_i > N}+x*_i²1{x*_i > N}. The second term is small for N large, whp, by the law of x*. For the third, t ≥ T_0, (1) gives x_i ≤ exp(½+K(Gx̄_t)_i) with |x̄_t|² ≤ ∫_{t-1}^t|x|² ≤ C_6S, C_6 = C_6(K) (since t-1 ≥ T_1),
and |x̄_t-x̄^M_t|² ≤ ∫|e|² ≤ ε_2S. The summand is ≤ ψ((Gx̄_t)_i), ψ(p) = min(N',e^{½+Kp})²χ(e^{½+Kp}) with χ Lipschitz, 0 below N/4 and 1 above N/2; ψ is bounded and Lipschitz with constants depending on N', and it is dominated by e^{1+2Kζ}1{e^{½+Kζ} > N/4}; by Lemma 3 and ε_2 small (given N') the third term is, whp and for all t ∈ [T_0,T], at most 4E[e^{1+2Kζ}1{e^{½+Kζ} > N/4}]+ε/16 with Var ζ ≤ C_6+1, so ≤ ε/8 for N = N(ε,K).
The fourth is ≤ 4N'^{-2}S^{-1}Σx_i⁴ ≤ ε/8 with probability ≥ 1-p-o(1) if N' = N'(T,p,ε), Lemma 8; the failure event of the proposition does not depend on p, and p > 0 is arbitrary, so its probability tends to 0. The first is ≤ CN√δ ≤ ε/8 for δ = δ(N,ε). So N, δ, T_0 do not depend on T; N', ε_2, M do. ∎

## 5. The passive block lemma

This section and the next prove Theorem 2. t is now the index of the iteration of [LS0]; 𝓕_t, V_t = span(x^0,…,x^{t-1}) (V in [LS0]), its projection P, D_t, A_t, u^t, G̃, Π, 𝒟(t,x,δ,η), c_0, c, C_R, θ_1, t_0 are as there. The profile is x = (u^t_i)_{i∈A_t}.

**Lemma 9.** For each s > 0 there are δ,η ∈ (0,1) depending on (K,s) only, such that for each fixed t ≥ t_0 there is η_2 = η_2(t,K,s) > 0 with: whp, for all D' ∈ 𝒟(t,x,δ,η) and all J ⊂ [S], |J| ≤ η_2S,
 s_min(I-KD'G) ≥ c and ‖1_JG(I-KD'G)^{-1}1_J‖ ≤ s.

*Proof.* The first claim is Theorem A of [LS0]; it stays true if δ, η are decreased, with the same c, t_0. Let D'' be an element of the net 𝒩 of [LS0, Section 7, Step 2] (𝓕_t-measurable), T = KD''G̃, R = (I-T)^{-1}, and work on 𝓔_t∩𝒢(D'')∩{‖G̃‖,‖G‖ ≤ 3}. Let s' = s'(K,s) be small. Choose L_1 = L_1(K,s) with ‖R-Σ_{j<L_1}T^j‖ ≤ s' on this event ([LS0, (4)]).
*Step 1, three small blocks for fixed D'', J.* (α) ‖P1_J‖ ≤ s' for all |J| ≤ η_2S, whp, if η_2 = η_2(t,s') is small: for p = Σa_sx^s with |p|² = S, |a| ≤ C_t whp as the limit Gram matrix is positive definite, and S^{-1}Σ_{i∈J}|x^s_i|² is small uniformly in J by convergence of the empirical laws with second moments.
(β) Q = Σ_{1≤j<L_1}(KD''Π(G̃))^j: ‖PQ1_J‖ ≤ s'. (γ) Q' = Σ_{0≤j<L_1}Π(G̃)(KD''Π(G̃))^j: ‖1_JQ'1_J‖ ≤ s'.
For unit vectors a ∈ V_t or C^J, and v ∈ C^J, fixed given 𝓕_t, the functions G̃ ↦ a*Qv, a*Q'v have Lipschitz constants L'(K,s) in ‖·‖_F, and their means are ≤ C/S+Ce^{-cS}, by the claim in [LS0, Lemma 7]: E(D''G̃)^j and E G̃(D''G̃)^j are diagonal with entries O(1/S) (same walk count; the missing first factor D'' plays no role). So each exceeds s'/8 with probability ≤ 4e^{-c_6S}, c_6 = c_6(K,s) > 0 not depending on δ, η, t. With ¼-nets of the unit spheres of V_t (complexified) and C^J, of size ≤ C^{t+η_2S}, (β), (γ) hold except with probability ≤ C^{t+η_2S}e^{-c_6S}.
*Step 2, algebra.* Let v ∈ C^J, |v| = 1, y = (I-KD''G)^{-1}v, p = Py, Δ = KD''Gp-p. By [LS0, (7)] y = p+Rv+RΔ and PΔ = -PRv-P(R-I)Δ. As there, |PΔ| ≥ (1-θ_1)|p|, |Δ| ≤ 2|p|, |P(R-I)Δ| ≤ ¼(1-θ_1)·2|p|. So ½(1-θ_1)|p| ≤ |PRv| ≤ ‖P1_J‖+‖PQ1_J‖+s' ≤ 3s'.
Since G = GP+G̃(I-P), GRv = G̃Rv+(G-G̃)PRv, and
 |1_JGy| ≤ |1_JG̃Rv|+6|PRv|+3|p|+3C_R·2|p| ≤ (s'+3s')+18s'+(3+6C_R)·6s'/(1-θ_1) ≤ s/2 for s' small.
*Step 3, union.* The number of pairs (D'',J) is ≤ C_δS²e^{S(H(η)+η log(16/δ²))}·Se^{H(η_2)S}. Choose first δ with 18Kδ/c² ≤ s/2 (δ also ≤ the value in [LS0]), then η with H(η)+η log(16/δ²) ≤ min(c_1,c_6)/8, both depending on (K,s) only, and for given t finally η_2 with H(η_2)+Cη_2 ≤ c_6/8. The union bound holds.
For D' ∈ 𝒟 there is D'' ∈ 𝒩 with ‖D'-D''‖ ≤ 2δ, and ‖G(I-KD'G)^{-1}-G(I-KD''G)^{-1}‖ ≤ 3·c^{-1}·K·2δ·3·c^{-1} = 18Kδ/c² ≤ s/2. ∎

**Lemma 10.** There are c, η_3 > 0 depending on K only such that whp for all J ⊂ [S], |J| ≤ η_3S, N = A\J, D = diag(x*_N), and all z ∈ C, Re z ≥ 0:
 s_min(I+zD^{-1}-KG_NN) ≥ c, and 𝒮(z) := KG_JJ+KG_JN(I+zD^{-1}-KG_NN)^{-1}KG_NJ has ‖𝒮(z)‖ ≤ ½.

*Proof.* Use Lemma 9 with s = 1/(2K); this fixes δ, η. By [LS0, proof of the theorem, Step 5] with η/2 for η, there is a fixed t = t(K) ≥ t_0 with whp |A△A_t|+#{i∈A∩A_t: |log(x*_i/u^t_i)| > δ} ≤ ηS/2. Let η_3 = min(η_2(t),η/2). Let E = (I+zD^{-1})^{-1} on N and 0 elsewhere. By the proof of Corollary C in [LS0], E ∈ 𝒟(t,x,δ,η), with the exceptional set J∪(A△A_t)∪{…}, and s_min(I+zD^{-1}-KG_NN) ≥ s_min(I-KEG) ≥ c.
As I+zD^{-1}-KG_NN = E_N^{-1}(I-KE_NG_NN) and E lives on N, (I-KEG)^{-1} = I+(I-KEG)^{-1}KEG gives 𝒮(z) = K 1_JG(I-KEG)^{-1}1_J: for v ∈ C^J the vector y = (I-KEG)^{-1}v is v on J, 0 off J∪N, and on N it solves y_N = KE_N(G_NNy_N+G_NJv), i.e. y_N = (I+zD^{-1}-KG_NN)^{-1}KG_NJv. ∎

## 6. Proof of Theorem 2

Let ψ_i = log(x_i/x*_i) for i ∈ A, f = K Gy. Then
 ψ_i' = -y_i+f_i (i ∈ A), x_i' = x_i(-w_i-x_i+f_i), y_i = x_i (i ∉ A), V_i' = y_i(-y_i+f_i)-w_iy_i ≤ -y_i²+y_if_i for all i.   (5)
Let V_0 = V(x(0)) ≤ rS, let t_0 (a time from here on) be less than the existence time, Y² = ∫_0^{t_0}|y|², and suppose Y² ≤ 2C_5rS, C_5 = C_5(K) to be found. ‖·‖ is the norm of L²([0,t_0]).
C denotes constants depending on K only, C_a constants depending also on a_1 below. Constants are chosen in the order δ_1 (K), a_1 (δ_1,K), C_5 (a_1,K), r.

**Exceptional set** J: the i ∈ A with x*_i ≤ a_1 or x*_i ≥ 1/a_1, or |ψ_i(0)| > δ_1, or ‖f_i‖ > δ_1√a_1; the i ∉ A with w_i ≤ a_1, or x_i(0) > 1, or ‖f_i‖ > δ_1√a_1.
The indices with u*_i ∈ [-a_1,a_1] or u*_i ≥ 1/a_1 are ≤ η_3S/4 whp for a_1 small (law of u*, no atoms). If x*_i > a_1 and |ψ_i(0)| > δ_1 ≤ 1 then V_i(0) ≥ a_1δ_1²/4, so there are ≤ 4V_0/(a_1δ_1²) of these. If i ∉ A and x_i(0) > 1 then V_i(0) > 1, so there are ≤ V_0 of these. ‖f‖ ≤ 3KY gives ≤ 9K²Y²/(δ_1²a_1) of the last kind. So |J| ≤ η_3S if r is small enough, depending on K, a_1, δ_1, C_5.
Let N = A\J, Q = A^c\J. J depends on t_0, x(0) and G; for given t_0 it is a fixed subset of [S]. Lemma 10 holds for all such sets on one event, and the bound Y² ≤ C_5V_0 below does not involve J, so J may differ for different t_0.

*Q.* For i ∈ Q, x_i(s) ≤ x_i(0)exp(-a_1s+√s δ_1√a_1) ≤ 2x_i(0)e^{-a_1s/2} (δ_1 ≤ ½). As x_i(0)² ≤ x_i(0) = V_i(0), ‖y_Q‖² ≤ C_aV_0.
*N.* (ψ_i²)' = -2x*_iψ_i(e^{ψ_i}-1)+2ψ_if_i ≤ -a_1ψ_i²+2ψ_if_i ≤ f_i²/a_1 as long as |ψ_i| ≤ 1 (there ψ(e^ψ-1) ≥ ψ²/2). So ψ_i² ≤ δ_1²+δ_1² and |ψ_i| ≤ √2δ_1 < 1, and the condition |ψ_i| ≤ 1 persists by continuity on [0,t_0]. With y_i = x*_i(e^{ψ_i}-1)
 y_i'/x*_i = e^{ψ_i}ψ_i' = -y_i+f_i+g_i, g_i = (e^{ψ_i}-1)ψ_i', |g_i| ≤ 4δ_1|ψ_i'|, ‖g_N‖ ≤ 4δ_1(1+3K)Y (δ_1 ≤ ¼), with no dependence on a_1.   (6)
And |y_N(0)|² ≤ 5a_1^{-1}V_0, as y_i² ≤ 5x*_iV_i for |ψ_i| ≤ 1.
*Laplace transform.* Extend y_J, y_Q, g_N by 0 beyond t_0 (call them p_J, p_Q, g). Let ỹ_N solve on [0,∞) D^{-1}ỹ_N' = -ỹ_N+KG_NNỹ_N+KG_NJp_J+KG_NQp_Q+g, ỹ_N(0) = y_N(0). ỹ_N = y_N on [0,t_0]. If -D(I-KG_NN)v = zv with v ≠ 0 and Re z ≥ 0, then (I+zD^{-1}-KG_NN)v = 0, which Lemma 10 excludes. After t_0 the equation is homogeneous, so ỹ_N decays exponentially, ỹ_N ∈ L², and at z = iω
 ŷ_N = 𝓡(ω)[KG_NJp̂_J+KG_NQp̂_Q+ĝ+D^{-1}y_N(0)], 𝓡(ω) = (I+iωD^{-1}-KG_NN)^{-1}, ‖𝓡(ω)‖ ≤ 1/c.
As D^{-1} ≥ a_1, ‖𝓡(ω)‖ ≤ (a_1|ω|-1-3K)^{-1} for large |ω|, and ‖D^{-1}‖ ≤ 1/a_1; so the last term has L²(dω) norm ≤ C_a|y_N(0)| ≤ C_a√V_0.
*J.* Integrate (5) over i ∈ J, V ≥ 0: ‖y_J‖² ≤ V_0+∫_0^{t_0}y_J·f_J = V_0+∫_0^∞p_J·K(G_JJp_J+G_JNỹ_N+G_JQp_Q). Here y_N may be replaced by ỹ_N, since p_J vanishes beyond t_0. By Plancherel the operator acting on p̂_J is 𝒮(iω), of norm ≤ ½. So
 ‖y_J‖² ≤ V_0+½‖y_J‖²+‖y_J‖(Cδ_1Y+C_a√V_0), so ‖y_J‖ ≤ Cδ_1Y+C_a√V_0.
Then ‖y_N‖ ≤ ‖ỹ_N‖ ≤ C(‖y_J‖+‖y_Q‖+‖g‖)+C_a√V_0, and together Y ≤ C_7δ_1Y+C_a√V_0, C_7 = C_7(K), since a_1 enters only through factors of √V_0. Fix δ_1 = min(¼,1/(2C_7)). Then Y² ≤ C_5V_0 with C_5 = C_5(K).

*Conclusion.* Y² ≤ C_5rS is stricter than the assumption Y² ≤ 2C_5rS (if V_0 = 0 then x = x*). Y is continuous in t_0, so the bound holds up to the existence time. By (5) V(x(t)) ≤ V_0+3K Y² ≤ C V_0, so x stays bounded and the solution is global, ∫_0^∞|y|² ≤ C_5V_0. ẏ is bounded, so y → 0. All events used (Lemma 10, ‖G‖ ≤ 3, law of u*) do not depend on x(0). The last sentence of Theorem 2: V = Σy_i-Σ_Ax*_iψ_i ≤ √S|y|+Σ_Ax*_i|ψ_i|. ∎

## 7. Scope

- γ = 0, equal rates, Gaussian entries. Probability → 1, no rate. T_0, r, C are not explicit and degenerate as K → √2.
- Starts in [a,b]^S independent of G (Theorem 1), or V(x(0)) ≤ rS (Theorem 2). Theorem 2 does not cover all starts with |x(0)-x*| ≤ r√S: a small fraction of the survivors may start at abundances so small that V is not ≤ rS.
- Not claimed: convergence of every positive start for K_loc ≤ K < √2, or |x(t)-x*| ≤ ε√S simultaneously for all t ≥ T_0 (V ≤ εS holds for all t ≥ T_0, the ℓ² bound on each fixed [T_0,T]).
- Quoted: [LS0] (uniqueness from uniqueness.md), Gaussian concentration, Dudley's bound, computations of global-convergence.md, Section 1.
