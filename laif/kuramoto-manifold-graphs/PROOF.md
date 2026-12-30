# Which closed manifolds synchronise? The Kuramoto model on random geometric graphs

Numbers in square brackets refer to the list at the end. Labels: PROVED (written proof here, using the standard theorems named in Section 8), COMPUTED (floating point, no part of a proof), OPEN.

| Statement | Status |
|---|---|
| Theorem 1: null-homotopic limit data synchronise, with a formula for the common phase | PROVED (Part I) |
| Corollary 2: for b_1(M) = 0 all continuous limit data synchronise; the conjecture of [1] in the form of its Theorem 2.4 | PROVED (Part I) |
| Theorem 3: for b_1(M) > 0 there are stable twisted equilibria, each attracting a set of positive measure | PROVED (Part II) |
| Theorem 4: the heat-flow limit is uniform for all times, in every homotopy class | PROVED (Part II) |
| Synchronisation for almost all initial data when b_1(M) = 0, the sphere S^2 included | OPEN |

Part I (Sections 2 to 4) uses compact time intervals only. The Poincaré, Nash and mixing estimates of Section 5 are needed for Part II only.

## 0. Setting

- **Manifold and points.** M is a closed connected smooth Riemannian manifold of dimension d >= 1, with distance ρ and volume dx. p is a smooth positive probability density. x_1, x_2, ... are independent with density p. (Uniform points: p = 1/vol M.)
- **Kernel (K).** η(s) = K(s²) is nonnegative, supported in [0,1], of bounded variation, and η >= η_0 > 0 on [0,1/2]. This contains both cases of [1] (K with bounded derivative, or the indicator of [0,1], with K > 0 on [0,1)).
- **Distance.** q is a symmetric measurable function on M × M with |q − ρ| <= Cρ³ for small ρ and q >= ρ/C. Examples: q = ρ, or q = chord length for an isometric embedding, as in [1] for S² ⊂ R³.
- **Graph.** a_ij = η(q(x_i,x_j)/h) for i ≠ j, with radius h = h_n (h² = ε in [1]).
- **Scaling (H).** h → 0 and n h^{d+2}/log n → ∞. For d = 2 this is exactly (1.3) of [1].
- **System.** S¹ = R/2πZ with arc distance dist, and

  u_i' = A_n(u)_i := (1/(n h^{d+2})) Σ_j a_ij sin(u_j − u_i),  u_i ∈ S¹.  (1)

- **Limit operator.** σ := (1/2d) ∫_{R^d} |z|² K(|z|²) dz and

  Lv := σ(p Δv + 2⟨∇p,∇v⟩) = (σ/p) div(p²∇v).  (2)

  For uniform p this is (σ/vol M)Δ. L is elliptic and symmetric in L²(p dx), and ∫ p Lv dx = 0. For F: M → S¹, LF is defined through local real lifts.

**On the normalisation.** The factor 1/(n h^{d+2}) is the normalisation chosen here. It does not depend on i, so (1) is a change of time of the plain system u_i' = Σ_j a_ij sin(u_j − u_i), which is (1.1) of [1]. The scaled system (2.1) of [1] divides by εE(N_i), N_i being the number of j ≠ i with q(x_i,x_j) < h (the neighbours in [1]). The points are identically distributed, so E(N_i) is the same number for all i, on every M and for every p; [1] calls it a deterministic constant independent of i. So again only time changes, and all theorems below hold for the system normalised as in [1], with L in (3) divided by lim E(N_i)/(n h^d) = ω_d ∫ p² dx (ω_d: volume of the unit ball of R^d). If E(N_i) is read as the conditional expectation given x_i, it is still constant for uniform points on a homogeneous M with q invariant under the isometries, such as S² with chord length; in general it depends on x_i. Theorem 1 and Corollary 2 then remain true with a weighted mean, see the remark at the end of Section 4.

**Topology used (standard).** [M,S¹] = H¹(M;Z) = Hom(π_1 M, Z) is a free abelian group of rank b_1(M). A continuous f: M → S¹ has a continuous real lift if and only if it is null-homotopic. Hence every f lifts if and only if b_1(M) = 0. Two maps at uniform distance < π are homotopic.

**Limit flow.** Let f: M → S¹ be continuous. Its class contains a smooth map g. As ∫ p Lg dx = 0, there is a smooth real φ_1 with Lφ_1 = −Lg. Then Φ = g + φ_1 is smooth, lies in the class of f, and LΦ = 0 ("weighted harmonic"). Φ is unique up to rotation: the difference of two such maps is a real function in ker L, a constant. Φ is constant if and only if f is null-homotopic. Write f = Φ + φ_0 with φ_0 real and continuous, and let φ solve φ_t = Lφ, φ(0) = φ_0. The flow of f is

F(t,x) = Φ(x) + φ(t,x),  F_t = LF,  F(0) = f,  and φ(t) → c_f := ∫ p φ_0 dx uniformly.  (3)

## 1. Results

"A.s. for large n" means: with probability one there is a random n_0 such that the statement holds for all n >= n_0. The map f is deterministic (for random f see the remark at the end of this section). The initial data u_i(0) may be random and may depend on the points. For a number 0 <= δ < π/2 the hypothesis on the data is: a.s.

limsup_n max_i dist(u_i(0), f(x_i)) <= δ.  (4)

The case δ = 0 is uniform convergence to f.

**Theorem 1 (null-homotopic data synchronise).** Assume (K), (H) and (4) with f continuous and null-homotopic. Then a.s. for large n all u_i(t) converge to one common phase. If θ is a real lift of f and θ_i(0) is the lift of u_i(0) nearest to θ(x_i), this phase is exactly (1/n) Σ_i θ_i(0) mod 2π. For δ = 0 it converges to ∫ p θ dx mod 2π as n → ∞.

**Corollary 2 (b_1 = 0).** If b_1(M) = 0, the conclusion of Theorem 1 holds for every continuous f. This includes every simply connected closed M, in every dimension. It therefore proves the conjecture of [1], read as the analogue of its Theorem 2.4: initial data that converge to a smooth function synchronise. It also includes every M with finite fundamental group, such as the real projective spaces RP^m (m >= 2), SO(3) and the lens spaces.

**Theorem 3 (b_1 > 0: twisted states).** Assume (K), (H).
(a) Under (4) with f continuous and not null-homotopic, a.s. for large n the solution does not synchronise. It converges to an equilibrium u* that is asymptotically stable modulo rotation, is close to Φ + constant in the sense of (5) below, and satisfies |(1/n) Σ_j exp(i u*_j)| → |∫ p exp(iΦ) dx| < 1.
(b) If b_1(M) > 0, then for each N, a.s. for large n, (1) has at least N such equilibria, pairwise distinct modulo rotation and not synchronous. For fixed δ < π/2 and n large, the basin of the one near Φ contains all data with max_i dist(u_i(0), Φ(x_i)) <= δ, a set of positive measure.

So on every closed M with b_1(M) > 0, synchronisation for almost all initial data fails a.s. for all large n.

*How large is this basin?* The guaranteed set has relative measure (δ/π)^n. With all its rotations it has relative measure n(δ/π)^{n−1}, the probability that n uniform points of the circle lie in an arc of length 2δ. Both tend to 0. Theorem 3 says nothing about the probability of reaching a twisted state from independent uniformly random phases.

**Theorem 4 (heat-flow limit for all times).** Assume (K), (H) and (4) with f continuous, in any homotopy class. Then a.s.
(a) limsup_n sup_{t>=0} max_i dist(u_i(t), F(t,x_i)) <= δ. For δ = 0, u → F uniformly in t ∈ [0,∞) and i.
(b) For large n, u(t) converges exponentially to an equilibrium u* whose neighbour differences are all < π/3 in absolute value, and u* is asymptotically stable modulo rotation. There are rotations c_n with

max_i dist(u*_i, Φ(x_i) + c_n) <= C(h + (log n/(n h^{d+2}))^{1/2}).  (5)

**In-probability version.** If (4) is replaced by P(max_i dist(u_i(0), f(x_i)) > δ'') → 0 for every δ'' > δ, the conclusions hold in probability, or with probability tending to 1. Each subsequence has a further subsequence along which Borel–Cantelli gives (4) almost surely, and the events on the points used below occur a.s. for all large n.

**Remark (random f).** In the proofs f enters only through smooth initial maps close to it. Take these from a fixed countable dense subset of C(M,S¹). Then one event of probability one serves all continuous f at once, so f may also be random; n_0 depends on f and δ.

**Not simply connected manifolds.** [1] expects global synchronisation to fail when M is not simply connected. For b_1(M) > 0 Theorem 3 proves this. For b_1(M) = 0 and π_1(M) ≠ 0 (RP^m, SO(3), lens spaces) it is neither proved nor refuted here. Corollary 2 only shows that no initial data close to a continuous map give a counterexample.

# Part I. Compact time intervals and synchronisation

## 2. Consistency

C, c > 0 are constants that depend only on M, p, K, q, and on the smooth data where this is said. They may change from line to line. n is large, so h is small. Then a_ij > 0 implies ρ(x_i,x_j) <= 2h, and ρ(x_i,x_j) <= h/4 implies a_ij >= η_0.

**Bernstein's inequality.** For independent centred Y_j with |Y_j| <= B and sum of variances V: P(|Σ Y_j| > s) <= 2 exp(−(s²/2)/(V + Bs/3)).

**Lemma 1 (degrees, connectedness).** A.s. for large n, for all x ∈ M: #{j : ρ(x,x_j) <= h/32} >= c n h^d and #{j : ρ(x,x_j) <= 2h} <= C n h^d. On this event the graph is connected.

*Proof.* Cover M by at most Ch^{−d} <= Cn balls of radius h/64. Bernstein's inequality for the number of points in the balls of radius h/64 and 3h about the centres gives failure probability <= Cn exp(−c n h^d) <= n^{−2} for large n, since n h^d/log n → ∞. Use Borel–Cantelli. For connectedness take x_i, x_k and points y_0 = x_i, y_1, ..., y_m = x_k on a geodesic with steps <= h/32. Near each y_l there is a sample point within h/32 (x_i and x_k at the ends). Consecutive ones have distance <= 3h/32 < h/4, so they are equal or joined by an edge. ∎

For F: M → S¹ smooth and ρ(x,y) small, let b_F(x,y) be the integral of dF along the minimal geodesic from x to y. Then b_F(x,y) = F(y) − F(x) mod 2π, b_F(y,x) = −b_F(x,y) and |b_F| <= Cρ, with C depending on dF.

**Lemma 2 (operator).** For smooth F: M → S¹, |h^{−d−2} ∫ η(q(x,y)/h) b_F(x,y) p(y) dy − LF(x)| <= Ch, with C depending on finitely many C^k norms of dF.

*Proof.* First replace q by ρ. On a geodesic ray put s = ρ/h <= 2. Then q/h lies in [s(1−Ch²), s(1+Ch²)]. With V the variation function of η,

∫_0^2 |η(q/h) − η(s)| s^{d−1} ds <= C ∫_0^2 [V(s(1+Ch²)) − V(s(1−Ch²))] ds <= Ch² Var(η).

As |b_F| <= Ch, the replacement costs at most C h^{−d−2} h^d h² h = Ch. Now use normal coordinates z at x: the volume density is 1 + O(|z|²), p = p(x) + ⟨∇p,z⟩ + O(|z|²) and b_F = ⟨dF,z⟩ + ½D²F(z,z) + O(|z|³). Without η the integrand is

p⟨dF,z⟩ + ⟨∇p,z⟩⟨dF,z⟩ + (p/2)D²F(z,z) + O(|z|³).

The first term is odd and integrates to 0. As ∫ z_k z_l K(|z|²/h²) dz = 2σh^{d+2} δ_kl, the next two give h^{d+2}σ(2⟨∇p,dF⟩ + pΔF) = h^{d+2}LF. The rest is O(h^{d+3}). ∎

**Lemma 3 (uniform consistency).** Let F be the flow (3) with smooth F(0), b_ij(t) = b_{F(t)}(x_i,x_j), and

r_i(t) := (1/(n h^{d+2})) Σ_j a_ij sin b_ij(t) − LF(t,x_i).

A.s. for large n, sup_{t>=0} max_i |r_i(t)| <= e_n := C(h + (log n/(n h^{d+2}))^{1/2}) → 0, with C depending on F(0).

*Proof.* φ(0) is smooth, so the eigenfunction expansion of L and elliptic estimates give ‖φ(t) − c_f‖_{C^k} <= C_k e^{−λt} for t >= 0, with the spectral gap λ > 0. So all C^k norms of dF(t) are bounded in t.
(i) sin b − b = O(h³). By Lemma 1, replacing sin b by b costs at most Ch³/h² = Ch.
(ii) Fix t and i. Given x_i, the variables a_ij b_ij/h (j ≠ i) are independent and identically distributed, bounded by C, with variance <= Ch^d. Take ϑ = C_0(log n/(n h^{d+2}))^{1/2} <= 1 and s = n h^{d+1}ϑ <= n h^d in Bernstein's inequality. The sum (1/(n h^{d+2})) Σ_j a_ij b_ij deviates from (n−1)/n times the integral in Lemma 2 by more than ϑ with probability <= 2 exp(−cϑ² n h^{d+2}) <= 2n^{−4} for C_0 large.
(iii) Take t ∈ {0, h², 2h², ..., T_n} with T_n = C log(1/h). These are at most h^{−3} <= h^{−(d+2)} <= n times. The union over times and i has failure probability <= 2n^{−2}. For other t <= T_n, dF changes by <= Ch² to the nearest grid time, so b_ij by <= Ch³, the sum by <= Ch and LF by <= Ch². For t >= T_n, ‖φ(t) − φ(T_n)‖_{C²} <= Ch² if the constant in T_n is large, with the same effect. Use Borel–Cantelli. ∎

Part I needs this for t in a fixed interval [0,T] only.

## 3. The comparison equation

Let (4) hold with 0 <= δ < π/2. Take ε > 0 with δ' := δ + 3ε < π/2. Choose a smooth map F^ε(0) with dist(F^ε(0), f) <= ε everywhere. It lies in the class of f. Its flow is F^ε = Φ + φ^ε with ‖φ^ε(t) − φ(t)‖_∞ <= ε for all t, by the maximum principle for L. From now on b_ij, r_i and e_n belong to F^ε.

For large n, dist(u_i(0), F^ε(0,x_i)) <= δ + 2ε < π/2. Let w_i(0) ∈ (−π/2,π/2) represent u_i(0) − F^ε(0,x_i), and continue it to a continuous real function w_i(t) = u_i(t) − F^ε(t,x_i) mod 2π. Only the difference w is lifted, vertex by vertex; no global lift of u or F^ε is needed. For a_ij > 0 we have u_j − u_i = b_ij + w_j − w_i mod 2π. By F_t = LF and sin(b+y) − sin b = 2cos(b + y/2) sin(y/2),

w_i' = (1/(n h^{d+2})) Σ_j a_ij [sin(b_ij + w_j − w_i) − sin b_ij] + r_i = (1/(n h^{d+2})) Σ_j a_ij c_ij (w_j − w_i) + r_i,  (6)

c_ij = cos(b_ij + (w_j − w_i)/2) · sinc((w_j − w_i)/2),  sinc x = sin x/x.

c_ij = c_ji because b_ij = −b_ji. Let osc w = max w − min w. As long as osc w <= 2δ' we have |w_j − w_i|/2 <= δ' and |b_ij| <= Ch, so for large n

c_0 <= c_ij <= 1 with c_0 := ½ cos(δ') sin(δ')/δ' > 0.  (7)

**Proposition 5 (compact times, every class).** For each T < ∞, a.s. limsup_n sup_{0<=t<=T} max_i dist(u_i(t), F(t,x_i)) <= δ. Moreover, for large n, osc w(t) <= 2δ + 4ε + 2Te_n < 2δ' on [0,T].

*Proof.* As long as osc w <= 2δ', all conductances in (6) are positive. At an index where w is maximal the sum in (6) is <= 0, and at a minimal one it is >= 0. So max w grows at rate at most e_n and min w falls at rate at most e_n:

osc w(t) <= osc w(0) + 2te_n <= 2δ + 4ε + 2Te_n,  max_i|w_i(t)| <= δ + 2ε + Te_n.

For n large the first bound is < 2δ' = 2δ + 6ε, so osc w cannot reach 2δ' on [0,T], and both bounds hold there. Hence dist(u_i(t), F(t,x_i)) <= δ + 3ε + Te_n. Let n → ∞, then ε → 0 through a sequence. ∎

## 4. Proof of Theorem 1 and Corollary 2

**Lemma 6 (phases in an arc).** Let the graph be connected and let real numbers v_i(t) solve v_i' = (1/(n h^{d+2})) Σ_j a_ij sin(v_j − v_i) with osc v(0) <= ℓ < π. Then all v_i(t) converge to (1/n) Σ_i v_i(0).

*Proof.* While osc v < π, sin(v_j − v_i) has the sign of v_j − v_i. So max v does not increase, min v does not decrease, and osc v(t) <= ℓ for all t. Then sin(v_j − v_i) = s_ij(v_j − v_i) with s_ij = s_ji >= sin(ℓ)/ℓ > 0 (for ℓ = 0 there is nothing to prove). The mean v̄ is conserved because sine is odd and a_ij = a_ji, and

d/dt Σ_i (v_i − v̄)² = −(1/(n h^{d+2})) Σ_{ij} a_ij s_ij (v_i − v_j)² <= −κ Σ_i (v_i − v̄)²

with some κ > 0 for the given connected graph. ∎

**Proof of Theorem 1.** f is null-homotopic, so Φ is constant. Let θ = Φ + φ_0 be the given real lift of f, with a real number Φ. Use Section 3 with ε as there. The map F^ε has the real lift Φ + φ^ε, with |φ^ε(0) − φ_0| <= ε. Choose T, depending on F^ε only, with osc φ^ε(T) <= ε; this is possible as φ^ε(t) tends to a constant. Then

θ_i(t) := Φ + φ^ε(t,x_i) + w_i(t)

is a continuous real lift of u_i(t), so θ solves the system of Lemma 6. By Proposition 5, for large n,

osc θ(T) <= osc φ^ε(T) + osc w(T) <= ε + 2δ + 4ε + 2Te_n < 2δ' < π.

The graph is connected by Lemma 1. Lemma 6, started at time T, shows that all θ_i(t) converge to (1/n) Σ θ_i(T). The sum Σ θ_i(t) is conserved from time 0 on, because sine is odd and a_ij = a_ji. So the limit is (1/n) Σ θ_i(0).

At t = 0, |θ_i(0) − θ(x_i)| <= ε + δ + 2ε = δ' < π/2 for large n, so θ_i(0) is the lift of u_i(0) nearest to θ(x_i). If δ = 0, then max_i|θ_i(0) − θ(x_i)| → 0, and the law of large numbers gives (1/n) Σ θ_i(0) → ∫ p θ dx. ∎

**Proof of Corollary 2.** If b_1(M) = 0, then Hom(π_1 M, Z) = 0, so every continuous f is null-homotopic. If π_1(M) is finite, Hom(π_1 M, Z) = 0. ∎

**Remark (rates that depend on the vertex).** Let μ_i > 0 satisfy max_i |μ_i − ϖ(x_i)| → 0 almost surely with ϖ smooth and positive, and consider u_i' = A_n(u)_i/μ_i, where A_n(u)_i is the right side of (1). Then almost surely for large n the data of Theorem 1 synchronise, and Corollary 2 holds. The common phase is Σμ_iθ_i(0)/Σμ_i mod 2π; for δ = 0 it tends to ∫ϖpθ dx/∫ϖp dx.

*Proof.* Replace L by L̃ = ϖ^{−1}L. It is elliptic, symmetric in L²(ϖp dx), and has the same weighted harmonic maps and a maximum principle; its flow tends to a constant when f is null-homotopic. The proof of Lemma 3 on [0,T] applies to the flow of L̃ and bounds the new residual by C(e_n + max_i|μ_i − ϖ(x_i)|) → 0. In (6) the sum is divided by μ_i > 0. Proposition 5 uses only that the rates are nonnegative, not that they are symmetric, so it holds. In Lemma 6, Σμ_iv_i is conserved, and with v̄ = Σμ_iv_i/Σμ_i the sum Σμ_i(v_i − v̄)² decays exponentially by the same identity. The rest of the proof is unchanged. ∎

This covers division by h²E(N_i | x_i) and by h²N_i: take μ_i = E(N_i | x_i)/(nh^d) or N_i/(nh^d) and ϖ = ω_d p, with ω_d the volume of the unit ball of R^d; for N_i use Bernstein's inequality and a union over i. Here N_i = #{j ≠ i : q(x_i,x_j) < h}, as in [1], also when η vanishes on part of [0,1]. For division by h² times the weighted degree Σ_j a_ij take instead ϖ = p·∫_{R^d} K(|z|²) dz. The equilibria and their stability do not depend on μ, so the stable twisted equilibria of Theorem 3(b) remain, each with an open basin. Theorem 4 and the explicit basin of Theorem 3(b) are not claimed for non-constant μ.

The strategy (scaling limit on a compact time interval, then the arc argument) is that of [1]. What replaces its integral equation is the comparison (6), which works on any M.

# Part II. All times and twisted states

## 5. Mixing on the graph, uniform in the conductances

On R^n use ‖g‖_m^m = (1/n) Σ |g_i|^m and the corresponding inner product ⟨·,·⟩. Let

E(g) = (1/(2n²h^{d+2})) Σ_{ij} a_ij (g_i − g_j)².

**Lemma 7 (Poincaré and Nash).** On the event of Lemma 1:
(P) ‖g − mean g‖_2² <= C E(g).
(N) If ‖g‖_1 <= 1, there is a number S >= 0 with ‖g‖_2² <= C(S + h²E(g)), S^{1+2/d} <= C(E(g) + S) and S <= C‖g‖_2².

*Proof.* Let s = h/16 and ψ smooth with 0 <= ψ <= 1, ψ = 1 on [0,1/2] and ψ = 0 outside [0,1]. Let π_j(x) = ψ(ρ(x,x_j)/s)/Σ_l ψ(ρ(x,x_l)/s). By Lemma 1 the denominator lies in [c n s^d, C n s^d]. Put G(x) = Σ_j π_j(x) g_j, a smooth function on M. Write j ~ x if ρ(x,x_j) <= s. If j ~ x and l ~ x, then ρ(x_j,x_l) <= h/8, so a_jl >= η_0 or j = l.
(a) ‖G‖_{L¹(M)} <= C‖g‖_1, and ‖G‖_{L²(M)}² <= C‖g‖_2² by Jensen's inequality.
(b) Σ_j ∇π_j = 0 and |∇π_j| <= C/(n s^{d+1}), nonzero only for j ~ x. So ∇G = Σ_{j,l} π_l ∇π_j (g_j − g_l), and by Cauchy–Schwarz |∇G(x)|² <= C s^{−2}(n s^d)^{−2} Σ_{j,l ~ x} (g_j − g_l)². Each pair counts on a set of volume <= Cs^d, so ‖∇G‖_{L²}² <= C n^{−2}s^{−d−2} Σ a_jl (g_j − g_l)² <= C E(g).
(c) For x ∈ B(x_j,s/2): g_j² <= 2G(x)² + 2Σ_l π_l(x)(g_j − g_l)². Average over this ball, whose volume is >= cs^d, and over j: ‖g‖_2² <= C‖G‖_{L²}² + Ch²E(g).
(P): apply (c) to g minus the mean of G over M, then the Poincaré inequality of M and (b), with h <= 1. (N): take S = ‖G‖_{L²}². The Nash inequality on closed M, ‖G‖_2^{2+4/d} <= C(‖∇G‖_2² + ‖G‖_2²)‖G‖_1^{4/d}, with (a), (b) and (c) gives the claim. ∎

**Lemma 8 (uniform contraction).** Let c_0 ∈ (0,1] and let c_ij(t) = c_ji(t) ∈ [c_0,1] be continuous in t. Let P_{s,t} be the propagator of g' = L_t g, (L_t g)_i = (1/(n h^{d+2})) Σ_j a_ij c_ij(t)(g_j − g_i). On the event of Lemma 1, for large n,

osc(P_{s,t} g) <= min(1, C e^{−γ(t−s)}) osc g,

with C, γ > 0 depending only on c_0, M, p, K, q.

*Proof.* P_{s,t} is a positive matrix and preserves constants. It preserves the mean because L_t is symmetric. So it contracts osc, the sup norm and ‖·‖_1. Its adjoint is the propagator of the time-reversed family, which is of the same class. So it is enough to find T_0, independent of n and of the family, such that for every i the solution m of m' = L_t m, m(0) = n e_i (nonnegative, ‖m‖_1 = 1) satisfies ‖m(T_0) − 1‖_1 <= 1/2. Then |(Pg)_i − (Pg)_k| = |⟨m^i − m^k, g⟩| <= ½‖m^i − m^k‖_1 osc g <= ½ osc g, and this is iterated.

*Splitting off the atom.* Let D_i(t) = −(L_t)_ii. By Lemma 1, D_i(t) >= c h^{−2}. Split m = κ(t) n e_i + z with κ' = −D_i(t)κ, κ(0) = 1. Then z(0) = 0 and z' = L_t z + κn(L_t e_i + D_i(t)e_i), where the source lies between 0 and Cκh^{−d−2}. Hence z >= 0, ‖z‖_1 <= 1 and ‖z‖_∞ <= Ch^{−d−2} ∫κ <= Ch^{−d}. Let t_1 = h, so κ(t_1) <= exp(−c/h). For t >= t_1, m = κ(t_1)P_{t_1,t}(n e_i) + v with v = P_{t_1,t} z(t_1). The first part has ‖·‖_1 norm <= exp(−c/h).

*Decay of the rest.* Let y = ‖v‖_2². Then ‖v‖_1 <= 1, y <= ‖v‖_∞‖v‖_1 <= Ch^{−d}, and y' <= −2c_0 E(v). By (N) one of two cases holds. Either h²E(v) >= cy; then E(v) >= cyh^{−2} >= cy^{1+2/d}, as y^{2/d} <= Ch^{−2}. Or S >= cy; then y^{1+2/d} <= C(E(v) + y). So there is Y_0 with E(v) >= cy^{1+2/d} whenever y >= Y_0. Integrating y' <= −cy^{1+2/d} gives y(t_1 + 1) <= C, whatever the start. After that (P) gives ‖v − mean v‖_2² <= C exp(−c(t − t_1 − 1)), which is <= 1/64 at some fixed T_0. As mean v = 1 − κ(t_1),

‖m(T_0) − 1‖_1 <= 2exp(−c/h) + 1/8 <= 1/2. ∎

**Lemma 9 (Duhamel).** If w' = L_t w + r on [0,τ] with |r| <= e, then for t <= τ

osc w(t) <= osc w(0) + Ce,  osc w(t) <= Ce^{−γt} osc w(0) + Ce,
‖w(t)‖_∞ <= ‖w(0)‖_∞ + sup_{t'<=τ} |∫_0^{t'} mean r| + Ce.

*Proof.* w(t) = P_{0,t}w(0) + ∫_0^t P_{s,t}r(s) ds and osc r <= 2e; use Lemma 8. For the last bound split r = mean r + r°. The vector P_{s,t}r° has mean 0, so its sup norm is at most its osc. ∎

**Lemma 10.** For F as in Lemma 3, a.s. sup_{t>=0} |(1/n) Σ_i (φ(t,x_i) − φ(0,x_i))| → 0.

*Proof.* The set {φ(t) − φ(0) : t >= 0} is precompact in C(M), so the law of large numbers is uniform over it. The mean under p is 0, because ∫ p φ(t) dx is conserved. ∎

## 6. Proof of Theorem 4

Use the notation of Section 3. Let τ be the first time with osc w > 2δ'. On [0,τ], (7) holds and Lemma 9 gives osc w <= 2δ + 4ε + Ce_n < 2δ' for large n. So τ = ∞, and (6), (7) hold for all t >= 0. This is not circular: c_0 depends on δ' only, and the constant of Lemma 9 on c_0 only.

(a) Sine is odd, b is antisymmetric and a is symmetric, so mean r(t) = −(1/n) Σ_i Lφ^ε(t,x_i) = −(d/dt)(1/n) Σ_i φ^ε(t,x_i). By Lemma 10, ∫_0^t mean r → 0 uniformly in t. Lemma 9 gives ‖w(t)‖_∞ <= δ + 2ε + o(1) uniformly in t. So dist(u_i(t), F(t,x_i)) <= δ + 3ε + o(1). Let ε → 0 through a sequence.

(b) Fix n large. By Lemma 9, limsup_t osc w(t) <= Ce_n. So for t >= T, with T depending on n, all neighbour differences of u are at most Ch + Ce_n < π/3 in absolute value, as elements of S¹. Then y = u' satisfies y' = L_t y with conductances cos(u_j − u_i) ∈ [1/2,1], and mean y = 0. By (P), ‖y‖_2 decays exponentially. So u(t) → u* exponentially, and u* is an equilibrium. The second variation of the energy ½Σ a_ij(1 − cos(u_i − u_j)) at u* is a positive multiple of Σ a_ij cos(u*_i − u*_j)(g_i − g_j)² >= ½Σ a_ij(g_i − g_j)², which is positive modulo constants by connectedness. So u* is asymptotically stable modulo rotation.

For (5) compare u* with the constant flow Φ. Since φ^ε(t) tends to a constant c^ε, w_i(t) converges, and w*_i := lim w_i(t) + c^ε represents u*_i − Φ(x_i). Its osc is at most Ce_n, hence small. The equilibrium equation gives 0 = L^* w* + r^Φ, where r^Φ is the residual of Lemma 3 for F(0) = Φ and L^* has the conductances (7) built from b_Φ and w*. For large n these are >= 1/2. Apply Lemma 9 to the constant function w* and let t → ∞: osc w* <= Ce_n(Φ), which is (5). ∎

## 7. Proof of Theorem 3

(a) Convergence and stability are Theorem 4(b). By (5) and the law of large numbers the order parameter of u* tends to |∫ p exp(iΦ) dx|. This is < 1 because p > 0 and Φ is continuous and not constant. So u* is not synchronous.

(b) If b_1(M) > 0 there are infinitely many homotopy classes. Take N nonzero ones with weighted harmonic maps Φ_1, ..., Φ_N, and apply (a) to f = Φ_k with u_i(0) = Φ_k(x_i). Suppose the equilibria near Φ_1 and Φ_2 differed by a rotation for infinitely many n. By (5), Φ_1 − Φ_2 would then be constant on the set {x_i}, which is a.s. dense, so everywhere. But a rotation does not change the homotopy class.

*Basin.* For f = Φ take F^ε(0) = Φ in Section 3. The events of Lemmas 1, 3 and 10 then depend only on the points and on Φ, not on the initial data. So one n_0 serves all u(0) with max_i dist(u_i(0), Φ(x_i)) <= δ. This set has non-empty interior. Each solution started in it converges to an equilibrium satisfying (5) with neighbour differences < π/3. This equilibrium is unique modulo rotation. Indeed, the difference g of two of them, with a real representative of small osc, satisfies Σ_j a_ij c_ij (g_j − g_i) = 0 with symmetric positive c_ij, so g is constant on the connected graph.

*Size.* The set is a product of n arcs of length 2δ, of relative measure (δ/π)^n. Its rotations together consist of the u for which the n phases u_i − Φ(x_i) lie in one arc of length 2δ < π. The relative measure of that set is n(δ/π)^{n−1}. ∎

**Why the winding persists.** Along a closed edge path the sum of the differences b_ij + w_j − w_i is 2π times the degree of f on that loop. It cannot change as long as every single difference stays in (−π,π). In the proofs above this holds for all t >= 0, since |b_ij| + osc w <= Ch + 2δ' < π.

## 8. Standard theorems used

Bernstein's inequality; Borel–Cantelli; law of large numbers; density of smooth maps in C(M,S¹); [M,S¹] = H¹(M;Z). On closed connected M with smooth positive p: spectral theorem, elliptic regularity, maximum principle and solvability for L; Poincaré and Nash inequalities on H¹(M), for every d >= 1.

Lemmas 1 to 3 are standard in the theory of graph Laplacians on point clouds, see the literature cited in [1]. Lemma 7 is the usual smoothing argument, and Lemma 8 is Nash's method with the atom split off. A sup-norm bound for the inverse graph Laplacian on flat tori, uniform over conductances above a bounded backbone, is announced in the abstract of [2]; Lemmas 8 and 9 serve the same purpose.

## 9. Finite n, and computed examples (support only)

**A condition for finite n.** The theorems give no explicit n_0. The argument needs every conductance in (6) to be positive. At time 0 this is guaranteed by

δ + ½ max|b_ij| < π/2, the maximum taken over the edges.  (8)

For fixed smooth f this holds once h is small, but for steep f it can fail at moderate n. Condition (8) is not sufficient by itself, since the consistency error e_n must be small too.

**Computed.** `sim/check.py`, d = 2, uniform points, indicator kernel, under a minute on one core. D is the left side of (8).
- RP², n = 4000, h = 0.3, small data: decay rate of z² − 1/3 is 0.342; the limit value from (2) is 0.375.
- RP², n = 5000, h = 0.2, f = exp(7i z²) with noise up to 0.8 (D = 1.49), and f = exp(2i z²) with noise up to 1.3 (D = 1.50). At t = 40 the lifted phases, spread over 8.55 and 4.51 at the start, agree up to 1.0·10^{−5} and 2.9·10^{−6}, and equal the mean of the initial lifts to the same accuracy.
- Flat Klein bottle (b_1 = 1), class of the angle x, noise up to 1.3. At t = 700 the state is twisted, with order parameter 0.032 (n = 4000, h = 0.5, D = 1.55) and 0.007 (n = 12000, h = 0.4, D = 1.50); the limit is 0. The deviation max|u − Φ − c| is 0.250 and 0.111, and the smallest cos(u_i − u_j) on the edges is 0.60 and 0.86.

## 10. Open

1. Synchronisation for almost all initial data (n large) when b_1(M) = 0. This is open even for S². Theorem 1 covers only data within δ < π/2 of a continuous map. Discontinuous limits and independent random phases are not covered.
2. In particular, whether synchronisation for almost all data holds or fails on RP^m, SO(3) and the lens spaces.
3. A sharp or explicit condition on n, h and f for finite n.
4. The range log n << n h^d in which n h^{d+2}/log n does not tend to infinity.
5. For b_1(M) > 0: the probability of a twisted state from independent uniformly random phases, and classes that grow with n on a general M.

## References

- [1] Phase synchronization in random geometric graphs on the two-dimensional sphere. SIAM J. Appl. Dyn. Syst. (2026). doi 10.1137/25m1748202; arXiv 2504.01151v2. Section and equation numbers refer to the arXiv version.
- [2] Stable twisted equilibria on random geometric tori in every fixed dimension. Zenodo (2026). doi 10.5281/zenodo.23934299.
- [3] Scaling limit of the Kuramoto model on random geometric graphs. SIAM J. Appl. Math. 85, 1719 (2025). doi 10.1137/24m1641518.
- [4] The energy landscape of the Kuramoto model in random geometric graphs in a circle. SIAM J. Appl. Dyn. Syst. 24, 1 (2025). doi 10.1137/24m1642111.
