# Explosion of every positive start for symmetric interactions, and time averages of bounded solutions

Setting. x_i' = x_i(ρ+(Mx)_i), M = KG-I, ρ ≥ 0 equal rates, G as in [E] = [explosion.md](explosion.md):
Var G_ij = 1/S, Cov(G_ij,G_ji) = γ/S, Var G_ii = (1+γ)/S. "e.l." = with probability ≥ 1-Ce^{-cS}, C, c depending on γ, K.
"Positive start": x_i(0) > 0 for all i. Δ = simplex, θ = Σx_i, y = x/θ, dσ = θdt, Q = y·My. For equal rates
  dy_i/dσ = y_i((My)_i-Q),  d log θ/dσ = ρ/θ+Q.   (1)
So y solves the replicator equation of M exactly, whatever ρ and θ are. Nash point p, value λ: (Mp)_i ≤ λ for all i, with equality on supp p.
(F0) If a solution is global, then σ → ∞: θ' ≥ -Cθ², so θ ≥ 1/(1/θ_0+Ct).
(F1) If a positive start has y → p in Δ along σ → ∞ and all Nash points have value > 0, then x ends in finite time. Proof: p is a rest point, and
 (Mp)_i > p·Mp with p_i = 0 is impossible, since then y_i would grow exponentially. So p is a Nash point and Q → λ > 0. If the solution were global,
 θ ≥ ce^{λσ/2} and t = ∫dσ/θ < ∞, a contradiction. ∎
Quoted: [E, Theorem 1] (γ ∈ (-1,1], K > √2/(1+γ)): e.l. all Nash points of M have value ≥ μ/S, μ = μ(γ,K) > 0. For γ = 1 its proof uses an inequality that is computer assisted in exact arithmetic.
The convergence of symmetric replicator equations ([16, 17] in the [README](README.md)), the averaging of replicator orbits, attracting cycles of three species and the theorem of the alternative are classical; they are proved or recalled here where they are used.

## Theorem 1 (γ = 1: every positive start explodes)
Let γ = 1, K > 1/√2. E.l. EVERY positive start, for every ρ ≥ 0, ceases to exist in finite time.
In particular this holds for starts that do not depend on G. [E, Proposition 8] gives a nonempty open set of exploding positive starts also for unequal rates, which Theorem 1 does not cover.

Proof. M is symmetric, so by (1) dQ/dσ = 2Σy_i((My)_i-Q)² ≥ 0, with equality only at rest points. A.s. all principal minors of M are nonzero.
A rest point with support J satisfies M_JJ p_J = Q1, so p_J is proportional to M_JJ^{-1}1 (Q = 0 is impossible): at most one per J, at most 2^S in all.
If the solution is not global, we are done. Otherwise σ → ∞ by (F0); the ω-limit set of y is connected and consists of rest points (LaSalle), so it is one point. Apply (F1). ∎

## Theorem 2 (nearly symmetric interactions, S fixed)
For S ≥ 2 and K > 0 let 𝒪_S be the set of real S x S matrices M for which every positive start explodes for every ρ ≥ 0.
(a) Let M_0 be symmetric, all Nash points of value > 0, all principal minors nonzero, and (M_0p)_j ≠ p·M_0p for every rest point p and j ∉ supp p. Then 𝒪_S contains a neighbourhood of M_0.
(b) Let K > 1/√2, with C, c the constants of Theorem 1. For every S there is γ_S < 1 such that for γ ∈ [γ_S,1]
  P(every positive start explodes) ≥ 1-2Ce^{-cS}.
γ_S is not explicit and could tend to 1 very fast. This is not a statement for fixed γ < 1 and S → ∞.

Proof. (a) *Rest points are hyperbolic.* Let p be a rest point of (1) for M_0, support J. The transversal eigenvalues (M_0p)_j-Q(p), j ∉ J, are nonzero. The linearization inside the face is
similar, by the scaling diag(p)^{1/2}, to the symmetric form of M_0 on T_J = {v ∈ R^J: Σv = 0}. A kernel vector v has M_JJv = κ1, v = κM_JJ^{-1}1, proportional to p_J, whose sum is not 0: v = 0.
So there are finitely many rest points p_1..p_m, all hyperbolic in the hyperplane Σy = 1. *Isolation.* There are disjoint balls B_i around p_i and a neighbourhood U_1 of M_0 such that for M ∈ U_1 the only full orbit of (1) that stays in B_i∩Δ is one rest point
p_i(M), if any (a hyperbolic rest point and its isolation persist under C¹-small perturbation; the faces are invariant).
*Lyapunov function.* Let V = y·M_0y and V' its derivative along (1) for M. For M = M_0, V' > 0 off the rest points. Let ½B_i be the ball with half the radius. For M near M_0, V' ≥ κ_1 > 0 on Δ∖∪½B_i.
A crossing from ½B_i to ∂B_i takes at least a fixed time, so V gains at least g > 0 on it. Choose balls B_i' ⊂ ½B_i with osc_{B_i'}V ≤ g/4, and then a neighbourhood U ⊂ U_1 of M_0 such that for M ∈ U
V' ≥ κ > 0 on Δ∖∪B_i', and all Nash points of M have value > 0 (the set of pairs (M, Nash point) is closed and Δ is compact).
Let M ∈ U and let y(σ), σ ≥ 0, be an orbit in Δ. As V is bounded, y cannot stay outside ∪B_i' for ever. Look at a visit: from the first entry into B_i' to the exit from B_i. Up to the last time in B_i' the net change of V is ≥ -g/4, after it V increases by ≥ g.
Between visits V increases. So each completed visit gains ≥ 3g/4, and there are finitely many. After the last one y enters some B_i' and stays in B_i for ever. Its ω-limit set consists of full orbits in the closure of B_i (take the isolation on a slightly larger ball), so y → p_i(M). By (F1) every positive start explodes. ∎
(b) By Theorem 1's sources, the matrices M = KG-I at γ = 1 satisfy the assumptions of (a) with probability ≥ 1-Ce^{-cS} (the condition (M_0p)_j ≠ Q(p) holds a.s.: given G_JJ, (G_jJp_J) is a nondegenerate Gaussian independent of G_JJ).
So P_1(int 𝒪_S) ≥ 1-Ce^{-cS}. The laws P_γ converge weakly to P_1 as γ → 1, and liminf P_γ(int 𝒪_S) ≥ P_1(int 𝒪_S) as the interior is open. If 1-Ce^{-cS} ≤ 0 nothing is claimed. ∎

## Theorem 3 (γ < 1: a solution that lives for ever has no time average)
Let γ ∈ (-1,1), K > √2/(1+γ), ρ > 0. E.l., for all positive starts at once: the solution ends in finite time, or it is global and neither the averages
ȳ(σ) = σ^{-1}∫_0^σ y nor the averages X(t)/t, X(t) = ∫_0^t x ds, converge. In particular every bounded solution with a positive start has averages X(t)/t that oscillate for ever.
Without any assumption on M, for a positive start, with W(y) = max_i(My)_i:
  log θ = log θ(0)+ρt+σW(ȳ(σ))+E, |E| ≤ log S+max_i|log y_i(0)|,   (2)
and the solution explodes in finite time if and only if ∫_0^∞ dσ/θ < ∞.

Proof. dθ/dσ = ρ+Qθ ≤ ρ+Cθ, so θ is finite at each finite σ. Hence σ → ∞ also at an explosion, the life time is ∫_0^∞dσ/θ, and the criterion follows.
By (1) log y_i(σ) = log y_i(0)+σ((Mȳ)_i-Q̄), Q̄ = σ^{-1}∫_0^σQ. As max_i log y_i(σ) ∈ [-log S,0], σQ̄ = σW(ȳ)+E. With d log θ = ρdt+Qdσ this is (2).
Let the solution be global, so σ → ∞. If ȳ → p, then Q̄ → W(p) and σ^{-1}log y_i → (Mp)_i-W(p) ≤ 0. If this is < 0 then y_i → 0, so p_i = 0. So p is a Nash point of value W(p) ≥ μ/S, and by (2) θ ≥ ce^{σμ/(2S)}, t = ∫dσ/θ < ∞: contradiction.
If X(t)/t → z: z = 0 would give t^{-1}log x_i → ρ > 0, contradicting z = 0. So z ≠ 0 and ȳ = X/ΣX_i converges, which was excluded. ∎
Remark. The statement for ȳ also follows from [E, Proposition 7]. Whether θ stays bounded depends only on the averages ȳ: with ρ > 0,
θ(σ) = e^{σQ̄(σ)}(θ(0)+ρ∫_0^σe^{-sQ̄(s)}ds) and σQ̄ = σW(ȳ)+O(1), so θ is bounded if and only if e^{σW(ȳ(σ))}(1+ρ∫_0^σe^{-sW(ȳ(s))}ds) is.
A solution that lives for ever and is unbounded is not excluded.

## Theorem 4 (bounded and exploding communities for one matrix, with no uninvadable equilibrium)
For every S ≥ 5, K > 0, γ ∈ (-1,1) there is a nonempty open set of matrices G, so of positive probability, such that for M = KG-I and ρ = 1:
(i) every Nash point of M has value > 0; so there is no uninvadable equilibrium, and exploding positive starts exist too, for almost all such M (the deterministic part of [E, Theorem 2]);
(ii) there is a nonempty open set of starts with all species present whose solutions exist for ever and stay bounded.
So the absence of an uninvadable equilibrium does not by itself imply that almost every start is unbounded.
For S fixed the probability in Theorem 4 is positive only; nothing is claimed about its size as S → ∞.

Example, S = 5 (all M_ii = -1):
  M = [[-1,-5,0,-1,-1],[0,-1,-5,-1,-1],[-5,0,-1,-1,-1],[-3/2,-3/2,-3/2,-1,3],[-3/2,-3/2,-3/2,3,-1]].
Species 1,2,3 form an attracting cycle (2 replaces 1, 3 replaces 2, 1 replaces 3). Species 4,5 are mutualists.
For S > 5 add species j > 5 with M_jj = -1, M_ji = -10 (i ≠ j), and M_ij = 5 for i ≤ 5 < j.

(i) *j > 5:* row 4 is larger than row j in every entry (-1.5, -1, 3, 5, and 5 against -10, -10, -10, -1, -10). A strictly dominated strategy is in no Nash support. So S = 5.
Let p be a Nash point of value λ ≤ 0, a = p_1+p_2+p_3, b = 1-a. The mean of the payoffs of 4 and 5 is -1.5a+b = 1-2.5a ≤ λ ≤ 0, so a > 0. If only 4 (only 5) is present, the payoff of 5 (4) is larger: impossible. So p_4 = p_5 = b/2.
The payoffs of 1,2,3 are -p_i-5p_{i+1}-b (indices mod 3). If only i is present among them, i+1 has the payoff -b > -p_i-b: impossible. If only i-1 and i are present, i has -p_i-b and i-1 has -p_{i-1}-5p_i-b < it: impossible.
So all three are present with equal payoffs, and p_1 = p_2 = p_3 = a/3 (the circulant has eigenvalues -1-5ω ≠ 0 on sum zero), payoff -2a-b = -1-a. If b = 0, the payoff is -2 and 4 has -1.5: impossible.
If b > 0: -1-a = 1-2.5a, a = 4/3 > 1: impossible. So all values are > 0. By compactness this is an open condition on M. (For S = 5 the only Nash point is (0,0,0,½,½), with value 1; `sim/cycle_example.py`, exact.)

(ii) Let s = x_1+x_2+x_3, P = x_1x_2x_3, and let Z be the vector of the other species. With e = x_1x_2+x_1x_3+x_2x_3, for Z = 0: s' = s-s²-3e, (log P)' = 3-6s.
K_0 = {Z = 0, P = 0, 1/10 ≤ s ≤ 2}. s²+3e ≤ 2s², so for |Z| small s' > 0 at s = 1/10 and s' < 0 at s = 2 (S = 5; for S > 5 the terms 5sx_j are small too). K_0 is forward invariant.
On K_0 each orbit converges to one of the unit vectors e_1, e_2, e_3: with x_i, x_{i-1} > 0 only, x_i' = x_i(1-x_i) → x_i → 1, and then x_{i-1}'/x_{i-1} = 1-x_{i-1}-5x_i < -3 eventually.
At e_1, e_2, e_3 the rate of log P is -3, that of x_4, x_5 is 1-1.5 = -½, that of x_j (j > 5) is -9. The rate of log P extends continuously to all points. So for each z ∈ K_0 there is τ(z) ≥ 1 such that the averages
over [0,τ(z)] of the rates of P and of all Z_j are < -¼. By continuity this holds with the same τ in a neighbourhood of z, so by compactness there are T_0 and η > 0 with: each point of N_η = {1/10 ≤ s ≤ 2, P ≤ η, Z_j ≤ η} has such a τ ∈ [1,T_0].
Rates are bounded by some C on N_η (η ≤ 1). Start in N_{η'} with η' = ηe^{-2CT_0}. During [0,τ] the solution stays in N_η, and at τ P and all Z_j are smaller than at 0, by the factor e^{-τ/4}. Iterate: the solution stays in N_η for ever.
N_{η'} contains an open set of positive starts. *Open in M.* Let M̃ be near M. The planes and faces stay invariant. In the plane (i-1,i): x_i' = x_i(1-(1+o(1))x_i+o(1)x_{i-1}), so x_i is eventually near 1, then x_{i-1} → 0 at a rate < -3 and x_i converges to its one-species equilibrium.
There the rates are near -3, -½, -9. The rest is unchanged. The law of G has a positive density for |γ| < 1. ∎
As in Theorem 3, the time averages of these solutions do not converge: the solutions follow the cycle with epochs of growing length.

## Proposition 5 (large K at fixed S)
If w ≥ 0, w ≠ 0 has Mᵀw > 0 entrywise, then for all r ∈ [0,∞)^S every positive start explodes: L = Σw_ilog x_i, Σw_i = 1, has L' ≥ λθ ≥ λe^L, λ = min_i(Mᵀw)_i.
By Ville's theorem of the alternative such w exists if and only if no y ≥ 0, y ≠ 0 has My ≤ 0.
For S fixed, γ ∈ (-1,1): liminf_{K→∞} P(every positive start explodes) ≥ ½.
Proof. Let A = {∃w ≥ 0, w ≠ 0: Gᵀw > 0}, B = {∃y ≥ 0, y ≠ 0: Gy < 0}. -Gᵀ has the law of G, so P(A) = P(B), and A, B are disjoint. If neither holds, Ville's theorem gives y, w ≥ 0, nonzero, with Gy ≤ 0, Gᵀw ≥ 0. Then w·Gy = 0,
so with I = supp y, L = supp w: G_LIy_I = 0, G_LIᵀw_L = 0. This needs rank G_LI < |I| and < |L|, which has probability 0. So P(A) = ½. On A, (G-1/K)ᵀw > 0 for K large. ∎

## Proposition 6 (small communities stay bounded)
For fixed K, γ there is c_1 > 0 with, e.l.: for every J with |J| ≤ c_1S every solution of the community restricted to J is global and bounded.
Proof. E.l. ‖G_JJ‖ ≤ 1/(2K) for all |J| ≤ c_1S (small-set estimate, as in [E, proof of Theorem 3]). Then θ' = ρθ+x·Mx ≤ ρθ-|x|²/2 ≤ ρθ-θ²/(2S). ∎
The same computation with the full matrix: the ω-limit set of y of every exploding positive start contains a point with more than c_1S species. Otherwise Q ≤ -1/(2S) on this compact set, so Q ≤ -1/(4S) from some σ on, and θ stays bounded.
A pair with KG_ii, KG_jj < 1 and G_ij, G_ji > 0 needs K²G_ijG_ji > (1-KG_ii)(1-KG_jj), so K of order √(S/log S). Conversely, a Nash point p of value λ > 0 with (Mp)_j < λ off the support J whose linearization inside the face has only eigenvalues of negative real part is asymptotically stable for (1), so by (1) an open set of positive starts explodes.

## Scope
- Theorem 1 is for γ = 1 and equal rates. For fixed γ < 1 and S → ∞ explosion from starts that do not depend on G is not covered.
- Theorem 2 is for fixed S, and γ_S is not explicit. The limit K → ∞ in Proposition 5 is also taken at fixed S.
- Theorem 4: the probability is positive for each S; its size as S → ∞ is not determined.
- Theorems 1 and 2(b) depend on the computer-assisted inequality of [E, Theorem 1] at γ = 1. For γ < 1 [E] has a proof without it.
