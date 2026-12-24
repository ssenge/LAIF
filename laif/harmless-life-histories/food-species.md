# When is constant culling optimal for every timing? Food species that limit the cull

This page continues [two-year-pulses.md](two-year-pulses.md) and uses its model and notation. Overview: [README.md](README.md).

## Results in words

The test of [two-year-pulses.md](two-year-pulses.md) compares constant culling with V, the best value of an explicit function of the births in two alternating years. V can be too large when a species serves as food: the best pulse may then need more parents of the prey than were born, so no cull produces it. This page gives a smaller bound W that takes the births of the prey into account. The setting is that of [two-year-pulses.md](two-year-pulses.md): each species breeds at one age, is culled selectively just before breeding, and not before the last age at which it acts, and is acted on by at most one species; the contest is linear, prices are fixed, no costs, and in loops of gains the product of the gains is below the product of the self-limitations. "Every timing" means every distribution of the lags and every breeding age that this allows.

- **A sharper bound (Theorem 1).** Give each recruit of a species, besides its market price, a value that depends on the size of its year class and does not fall with it. For every choice of such convex functions the two-year test with these values bounds the average yield of every cull, for every timing. W is the best of these bounds.
- **What W is (Theorem 2).** For a predator and its prey, W is the largest average yield of mixtures of two-year pulses in which the parents needed by the prey are dominated by its births in the increasing convex order.
- **When W is exact (Theorem 3).** Suppose, for a predator and its prey, that a single pulse attains the maximum in Theorem 2, and that this pulse is constant, or has a year without births of the prey, or a year without births of the predator, or needs no more parents of the prey than were born. Then W is the exact supremum over all timings and culls. Constant culling is then optimal for every timing if and only if W is the yield of the best constant cull.
- **A fixed value per recruit is not enough (Proposition 4).** If a pulse that needs no more parents than were born has the yield W, leaves the prey unculled in one year and culls it in the other, the bounds with a value per recruit that does not depend on the year class are strictly larger than W, whenever V itself is.
- **W is not always exact (Theorem 5).** A necessary condition for exactness is given. In a computed example it fails at the burden at which the best constant cull and the best pulse yield the same.
- **A simple test that needs no search over pulses.** If the prey can live alone, one number that does not depend on the burden decides in one direction: if it exceeds the yield of the best constant cull, a pulse is better for some timing (last section).

Status: Proof.paper; the numbers of the examples: Empirical.computed. Script: `sim/food_species.py` (W, the best constant cull and the best admissible two-year pulse for the table).

Relation to known results. The relation to optimal cycles of period two, to periodic harvesting of one population and to dynamic programming for a predator and its prey is described in [two-year-pulses.md](two-year-pulses.md). That the cull of a food species should count its value for its predators is a familiar idea of multispecies harvesting. The contribution here is, to our knowledge, the bound with values that depend on the year class, valid for all timings at once, and the cases in which it is exact.

## Setting

Model, notation, admissible culls, hypotheses (single links, one breeding age, (C1), (B)) and J as in [two-year-pulses.md](two-year-pulses.md). "Every timing" includes all lag distributions and all allowed breeding ages. As there, A ≥ 2 is assumed in yearly time wherever W is called exact or a pulse is said to be better for some timing; in continuous time A/2 can be taken as the unit of time. J\* is the supremum of J over all timings, admissible culls and bounded solutions. Y\* is the best constant yield.

**Multipliers.** 𝒦 = convex nondecreasing Lipschitz functions f: [0,∞) → R with f(0) = 0. For f = (f_i), f_i ∈ 𝒦, put

  s_i(t) = x_i(t)E_i(t) (parents needed),  Φ_f(x) = ½ Σ_i Σ_{t=0,1} [p_i(x_i(t) - s_i(t)) + f_i(x_i(t)) - f_i(s_i(t))],  V(f) = max_{x≥0} Φ_f(x).

f = 0 gives V. Linear f_i(b) = (κ_i-p_i)b gives V(κ) of Corollary 4 of two-year-pulses.md.
**W := inf_f V(f).**

## Theorem 1 (upper bound; all webs with single links and (B))
J ≤ V(f) for every timing, admissible cull, bounded solution and every f. So J\* ≤ W ≤ inf_{κ≥p} V(κ) ≤ V. In particular constant culling is optimal for every timing if W = Y\*.

*Proof.* Admissibility is s_i(t) ≤ b_i(t-T_i), so f_i(s_i(t)) ≤ f_i(b_i(t-T_i)) and

 ∫_0^T yield ≤ ∫_0^T Σ_i G_i(b_i,Y_i) dt + O(1),  G_i(x,y) = p_ix + f_i(x) - F_i(c_ih_i(x)e^{-ε_ig_iy}),  F_i(s) = p_is + f_i(s).   (1)

It remains to rerun the proof of Theorem 1 of two-year-pulses.md with these G_i. We may take f_i ∈ C¹: the averages f_n(x) = n∫_x^{x+1/n}f - const are in 𝒦, C¹, and uniformly within ℓ/n of f (ℓ = Lipschitz constant), so V(f_n) → V(f). F is convex, increasing, with slopes in [p,p+ℓ], and F∘exp is strictly convex, because its derivative is S(s) = sF'(s) at s = e^u, strictly increasing in s.

**Lemma 1'.** Let φ be convex with slopes in [-ℓ',L], L ≥ 0. Then ψ(y) = max_{x≥0}[G(x,y)+φ(x)] is attained and convex, with slopes in [0, g(p+ℓ+L)/q] for a gain and [-g(p+ℓ+L)/q, 0] for a burden. Every maximizer has qx ≤ max(0, r+εgy+log((p+ℓ+L)/p)).
*Proof.* Let A(x) = px+f(x)+φ(x) (convex), z = e^{-εgy}, B_z(x) = F(zch(x)) (convex, C¹). F(s) ≥ ps, so A - B_z → -∞ and a maximizer x exists. If x > 0, then A'(x-) ≥ B_z'(x) ≥ A'(x+) ≥ A'(x-). So equality holds, and with s = zch(x), h' = h(1+qx)/x:

  A'(x) = S(s)(1+qx)/x, i.e. S(s) = A'(x)·x/(1+qx) > 0.   (2)

So 0 ≤ S ≤ (p+ℓ+L)/q (S = 0 if x = 0), and pc(1+qx)e^{qx}z ≤ p+ℓ+L gives the bound on x. Let z > z' with maximizers x, x'. Adding the optimality inequalities, B_z(x)+B_{z'}(x') ≤ B_z(x')+B_{z'}(x). B_z(x) = (F∘exp)(log z + log(ch(x))) and F∘exp is strictly convex and increasing, so x' < x would give the reverse strict inequality. Hence x' ≥ x. By (2) S' ≥ S, since 0 < A'(x) ≤ A'(x') and x/(1+qx) increases (clear if x = 0). As a function of ζ = log z, ψ is locally a maximum over a compact set of x of C¹ functions, so it is locally Lipschitz, with derivative -S at points of differentiability. As ζ = -εgy, ψ'(y) = εgS. For a gain y ↑ means z ↓ and S does not decrease; for a burden y ↑ means z ↑ and -S does not decrease. So ψ' is nondecreasing a.e. and ψ is convex. ∎

*Steps 1 to 4 of the original proof.* They use of G only the following, with p replaced by p+ℓ in slope bounds.
(i) Lemma 1, now Lemma 1'. The slope recursion is L_{i+1} ≤ (g_i/q_i)(p_i+ℓ_i+const+L_i) for a gain and 0 for a burden, so it is still a contraction by (B) around a loop of gains, or is reset.
(ii) The sign of G_i: G_i(x,y) contains x and y jointly only in -(F∘exp)(log(ch(x)) - εgy), and convexity of F∘exp gives sign +1 for ε = 1 and -1 for ε = -1. If x = 0 is one of the points this is the monotonicity of F.
(iii) For fixed x, G_i(x,·) ≤ (p_i+ℓ_i)x, for attained maxima in Lemma 2.
(iv) Φ_f is bounded with bounded maximizers: ∂Φ_f/∂x_i(t) = 0 reads S_i(t)(1/x_i(t)+q_i) = p_i+f_i'(x_i(t))+D_i(t) with D_i(t) ≤ Σ_{k gains from i}g_kS_k(t), so S_i ≤ (p_i+ℓ_i+Σg_kS_k)/q_i, bounded by (B); then x is bounded as before.
The conclusion of these steps is that the average of the right side of (1) is at most max Φ_f = V(f). ∎

*Why convex f.* s ≤ b∘T gives E f(s) ≤ E f(b) for every nondecreasing f. Convexity of f is what keeps F∘exp and ψ convex, i.e. what makes period two and single lags best for the penalized problem.

## Predator (1) and prey (2)
From here on: gain P of 1 from 2, burden M of 2 from 1, and f only on the prey (f_1 = 0; W is the infimum over these f, which is ≥ the one above, and J\* ≤ W still; the two are equal, see the remark after Theorem 2). Put K = max(r_2,0)/q_2. Then s_2(t) = c_2h_2(x_2(t))e^{Mx_1(t+1)} ≥ x_2(t)e^{q_2x_2(t)-r_2}, so

  **s_2 ≥ x_2 if x_2 ≥ K, with > if x_2 > K; and s_2 ≤ x_2 in a year t with x_2(t) ≤ K and x_1(t+1) = 0.**   (3)

## Theorem 2 (duality)
W = max of ∫Φ dμ over the probability measures μ on two-year pulses x ≥ 0 with bounded support and

  ∫Σ_t (s_2(t)-θ)^+ dμ ≤ ∫Σ_t (x_2(t)-θ)^+ dμ for all θ ≥ 0.   (4)

Here Φ = Φ_0 is the yield. Every such μ has x_2 ≤ K, s_2 ≤ K a.s.
(So the parents needed are dominated by the births in the increasing convex order, a weakening of the true pointwise constraint.)

*Proof.* (4) says ∫Σf(s_2) ≤ ∫Σf(x_2) for all f ∈ 𝒦, since each f ∈ 𝒦 is on bounded sets a mixture of functions (·-θ)^+, θ ≥ 0. So ∫Φdμ ≤ ∫Φ_fdμ ≤ V(f): "≥". If μ satisfies (4), θ = K and (3) give x_2 ≤ K a.s., and then s_2 ≤ K.
*Box.* Fix δ > 0, K' = K+δ, X_1 = max(r_1+PK',0)/q_1, 𝓑 = [0,X_1]²×[0,K']². Let f ∈ 𝒦 with constant ℓ, f̃ = f+N(·-K)^+. By (3) (x_2-K)^+ ≤ (s_2-K)^+ always, so Φ_f̃ ≤ Φ_f. If some x_2(t) > K', then: the predator yields at most p_1max_x x(1-e^{q_1x-r_1-Py}) ≤ p_1(|r_1|+Py)/q_1 in a year with prey y; the prey terms with f are at most (p_2+ℓ)K for x_2 ≤ K and ≤ 0 for x_2 > K; the new term is at most -N(e^{q_2δ}-1)x_2 for x_2 > K'. For N large the sum is negative, below Φ_f̃(0) = 0. So maximizers of Φ_f̃ have x_2 ≤ K'. They have x_1 ≤ X_1, since otherwise setting x_1(t) = 0 raises the predator term (from a negative value) and lowers s_2. Hence V(f̃) ≤ max_𝓑Φ_f, and W = inf_f max_𝓑 Φ_f = inf_f max_{μ∈P(𝓑)}∫Φ_fdμ.
*Minimax.* P(𝓑) is convex and weak* compact, 𝒦 is a convex cone, ∫Φ_fdμ is linear and continuous in μ and affine in f. By Sion's theorem W = max_μ inf_f∫Φ_fdμ. The inner infimum is ∫Φdμ if (4) holds and -∞ otherwise. ∎

*Remark (a multiplier for the predator does not help).* Let μ be a maximizer. Then s_1(t) ≤ x_1(t) μ-a.s.: on the set where x_1(t) > 0 and E_1(t) ≥ 1 replace x_1(t) by (1-ε)x_1(t). This lowers s_2 and keeps (4), and the derivative of the yield at ε = 0 is at least ½∫p_1q_1x_1(t)² over this set, so the set has measure 0. Hence V(f_1,f_2) ≥ ∫Φ_fdμ ≥ ∫Φdμ = W for all f_1, f_2 ∈ 𝒦, and W is also the infimum over all pairs.

## Theorem 3 (exactness)
Suppose the maximum in Theorem 2 is attained by a single pulse x (μ = δ_x) such that

 (i) x is constant, or (ii) there is a year without prey births, or (iii) there is a year without predator births, or (iv) s_2(t) ≤ x_2(t) for t = 0,1.

Then (iv) holds in every case, x is admissible (gain at lag 2, burden at lag 1, even breeding ages), and **J\* = W = Φ(x)**. In particular, under this hypothesis, **constant culling is optimal for every timing ⇔ W = Y\***, i.e. ⇔ for each η > 0 some f ∈ 𝒦 has Φ_f(x') ≤ Y\*+η for all two-year pulses x'.

*Proof.* *Predator.* Lowering x_1(t) lowers s_2, so (4) is kept. By optimality the derivative of Φ in x_1(t) > 0 is ≥ 0: p_1 - p_1E_1(1+q_1x_1) - p_2M s_2(t+1) ≥ 0, so E_1 ≤ 1/(1+q_1x_1) < 1.
*Prey.* (i): θ = 0 in (4) gives 2s_2 ≤ 2x_2. (ii): if x_2(1) = 0 then s_2(1) = 0 and θ = 0 gives s_2(0) ≤ x_2(0). (iii): let x_1(1) = 0. In year 0 the prey has no burden and x_2(0) ≤ K, so s_2(0) ≤ x_2(0) by (3). Suppose s_2(1) > x_2(1) > 0. Since s_2(0) ≤ x_2(0), the pulse with x_2(1) replaced by 0 satisfies (4). The predators do not use the prey of year 1, as x_1(1) = 0, so its yield is larger by ½p_2(s_2(1)-x_2(1)) > 0, a contradiction.
So all shares are ≤ 1 and Step 5(d) of two-year-pulses.md gives the yield Φ(x) = W. With J\* ≤ W, J\* = W. The best constant cull is optimal for every timing iff J\* = Y\*. ∎

*Certificate form.* If x satisfies (iv) and some f ∈ 𝒦 has V(f) = Φ(x), then J\* = Φ(x). Indeed Φ(x) ≤ Φ_f(x) ≤ V(f), so x maximizes Φ_f, and the derivative in x_1(t) gives E_1 < 1 as above. This needs no hypothesis on W. In all webs of Theorem 1 the same holds for f = (f_i) if s_i(t) ≤ x_i(t) for every species i and t = 0,1.

## Proposition 4 (constant shadow prices are not enough)
Let x satisfy (iv), J\* = W = Φ(x), V > W, and let the total prey births exceed the total prey parents, x_2(0)+x_2(1) > s_2(0)+s_2(1). Then min_{κ_2≥p_2}V(p_1,κ_2) > W = J\*.
*Proof.* V(κ) ≥ Φ_κ(x) = W + ½(κ_2-p_2)(Σx_2-Σs_2) > W for κ_2 > p_2, and it tends to ∞; at κ_2 = p_2 it is V > W. V(κ) is continuous. ∎
A price κ_1 > p_1 for the predator does not help. Let z be a maximizer of Φ_{(p_1,κ_2)}. No species gains from the predator, so z_1(t) > s_1(t) where z_1(t) > 0 (Theorem 1(c) of two-year-pulses.md, with the prices (p_1,κ_2)). Hence V(κ_1,κ_2) ≥ Φ_{(κ_1,κ_2)}(z) ≥ Φ_{(p_1,κ_2)}(z) = V(p_1,κ_2), and the infimum of V(κ) over all κ ≥ p is the minimum above, which is > W.
Typical case: the prey is unculled in the year in which it feeds the predators, and partly culled in the other year. The multiplier must then vanish on small year classes and be positive on large ones, which a hinge (b-θ)^+ does and a constant cannot.

## Theorem 5 (a necessary condition for J\* = W)
**Lemma 2' (the infimum is attained).** If r_2 > 0, then W = V(f) for some f ∈ 𝒦.
*Proof.* Let s⁰ = (K/2)e^{-r_2/2} < K/2 and C = (W+1)/(K/2-s⁰). If V(f) ≤ W+1, the pulse with x_1 = 0, x_2 = K/2 in both years gives f(K/2) - f(s⁰) ≤ W+1, so f' ≤ C on [0,s⁰). Choose L > C with L ≥ p_1/(Ms⁰) and L ≥ Pp_1/(q_1r_2), and let f^c(b) = ∫\_0^b min(f'(u),L)du ∈ 𝒦. Then f^c = f on [0,a] for some a ≥ s⁰, f^c has slope L beyond a, and f - f^c is nondecreasing.
Let x maximize Φ_{f^c}. Claim: f^c(x_2(t)) - f^c(s_2(t)) ≤ f(x_2(t)) - f(s_2(t)) for t = 0,1. This is clear if s_2(t) ≤ x_2(t) or x_2(t) < s_2(t) ≤ a. Suppose s_2(t) > max(x_2(t),a). If x_1(t+1) > 0, the left derivative of Φ_{f^c} in x_1(t+1) is ≥ 0, so Ms_2(t)(p_2+L) ≤ p_1, against s_2(t) > s⁰ and the choice of L. So x_1(t+1) = 0, and x_2(t) > K by (3). The left derivative in x_2(t) is ≥ 0, and p_1x_1(t)E_1(t) ≤ p_1/q_1, so (p_2+L)(1+q_2x_2)e^{q_2x_2-r_2} ≤ p_2+L+Pp_1/q_1 at x_2 = x_2(t). The left side is > (p_2+L)(1+r_2), so Lr_2 < Pp_1/q_1, a contradiction.
Hence V(f^c) = Φ_{f^c}(x) ≤ Φ_f(x) ≤ V(f). So W is the infimum over f ∈ 𝒦 with slopes ≤ L. A minimizing sequence of these has a locally uniform limit f ∈ 𝒦, and V(f) ≤ liminf V(f_n) = W, since V is a supremum of the continuous maps f → Φ_f(x). ∎
(If r_2 ≤ 0, then K = 0, every μ in Theorem 2 has x_2 = s_2 = 0, J\* = W = Y\*, and (5) below is trivial.)

If J\* = W, then some maximizer μ in Theorem 2 has the parents dominated by the births in the usual stochastic order: with t drawn uniformly from {0,1},

  P(s_2 > λ) ≤ P(x_2 > λ) for all λ ≥ 0.   (5)

So if no maximizer satisfies (5), then J\* < W.

*Proof.* Let r_2 > 0 and f as in Lemma 2'. **Potentials.** Let G_1, G_2 be as in (1) (G_1 without f), R(x,x') = max_y[G_1(x,y)+G_2(y,x')], φ^0 = 0, φ^{N+1}(x') = max_x[φ^N(x)+R(x,x')]. By Steps 3, 4, φ^N ≤ (N+1)W+C on bounded sets. So φ_1 = sup_{N≥0}(φ^N-NW) is finite, convex (Lemma 1'; for f with kinks as a limit of the C¹ case), as is φ_2(y) = max_x[G_1(x,y)+φ_1(x)]. Put φ̃_1(x') = max_y[G_2(y,x')+φ_2(y)]. Interchanging sup and max, φ̃_1 = sup_N(φ^{N+1}-NW) ≤ φ_1+W.
**Strictness.** *Let ψ be φ_2 or φ̃_1, affine on an open interval I. Then at every point of I the only maximizer is 0.* Write ψ(y) = max_x[A(x)-F(ch(x)e^{-εgy})], A convex, and let x be a maximizer at y ∈ I and m the slope. The function l(y') = A(x)-F(ch(x)e^{-εgy'}) touches ψ from below at y. If x > 0, then εm/g lies in [sF'(s-), sF'(s+)], s = ch(x)e^{-εgy}, so εm/g > 0. These intervals are disjoint for different s, so s is the same for all y ∈ I (0 is not a maximizer at any point of I, since then l is constant and m = 0). Then qx+log x - εgy is constant on I, so x runs through an interval, and A(x) = ψ(y)+F(s) = const+(εm/g)(qx+log x) is strictly concave there. This contradicts the convexity of A.
**Limit law.** Take timings and solutions with J_n → W. From s_i(t) ≤ b_i(t-T_i): b_2e^{q_2b_2-r_2} ≤ b_2(t-T_2) gives limsup b_2 ≤ K, and then limsup b_1 ≤ max(r_1+PK,0)/q_1. So the time averages of the law of (b_1(t), Y_1(t), b_2(t-σ_1), b_2(t), Y_2(t), b_1(t-σ_2), s_2(t)), with σ_i drawn from the lag distribution k_i, have limit points on a fixed compact set. Let T → ∞ along sequences realizing J_n, then n → ∞. We get (b_1,Y_1,b̂_2) and (b_2,Y_2,b̂_1,s_2) with b̂_i distributed as b_i, E[b̂_2|b_1,Y_1] = Y_1, E[b̂_1|b_2,Y_2] = Y_2, s_2 = c_2h_2(b_2)e^{MY_2}, and P(s_2 > λ) ≤ P(b_2 > λ), because s_2(t) ≤ b_2(t-T_2). Moreover

 W = E[p_1(b_1-s_1)+p_2(b_2-s_2)] ≤ E G_1(b_1,Y_1)+E G_2(b_2,Y_2) ≤ E[φ_2(Y_1)-φ_1(b_1)]+E[φ̃_1(Y_2)-φ_2(b_2)]

  ≤ E[φ_2(b̂_2)-φ_1(b_1)]+E[φ̃_1(b̂_1)-φ_2(b_2)] = E[φ̃_1(b_1)-φ_1(b_1)] ≤ W.

All are equalities. So E f(s_2) = E f(b_2), almost surely b_1 is a maximizer in φ_2(Y_1) and b_2 one in φ̃_1(Y_2), and Jensen is an equality: given (b_1,Y_1), b̂_2 = Y_1, or b̂_2 lives on an interval where φ_2 is affine with Y_1 in its interior. In the second case b_1 = 0 by strictness. Then G_1(b_1,·) = 0 and φ_2 is constant on the interval. The same holds for (b_2,Y_2,b̂_1). In all cases G_1(b_1,Y_1) = G_1(b_1,b̂_2), G_2(b_2,Y_2) = G_2(b_2,b̂_1), s_2 = c_2h_2(b_2)e^{Mb̂_1}. So E G_1(b_1,b̂_2)+E G_2(b_2,b̂_1) = W.
**Rearrangement.** Let Q_1, Q_2 be the quantile functions of b_1, b_2, and x^u = (Q_1(u),Q_1(1-u); Q_2(u),Q_2(1-u)) for u uniform on (0,½). G_1 has sign +1 and G_2 has sign -1, so with the given marginals E G_1(b_1,b̂_2) is largest for the comonotone and E G_2(b_2,b̂_1) for the antitone coupling, and with both couplings the sum is E_uΦ_f(x^u) ≤ V(f) = W. So the given couplings are optimal. The signs are strict (F∘exp is strictly convex, h strictly increasing), so (b_2,b̂_1) is the antitone coupling: otherwise two independent copies would be in the wrong order with positive probability and exchanging them would increase the value. Hence (b_2,s_2) has the law of (x^u_2(t),s^u_2(t)), t uniform on {0,1}, and μ = law of x^u satisfies (5), hence (4), and ∫Φdμ = ∫Φ_fdμ = W. ∎

## Computed cases (numerical maximization, not interval arithmetic)
P = 1, p = (6,1), q = (1,1), r = (2,3), burden M varied. W: linear programming over pulses with column generation.

| M | best constant (births) | best admissible two-year pulse | W |
|---|---|---|---|
| 0.90 | 8.5865 (1.840, 1.344), prey unculled | the same | 8.5865 |
| 0.98 | 8.2395 (1.766, 1.269), prey unculled | the same | 8.2395 |
| 0.98783 | 8.20709 | 8.20710 (tie) | 8.20839 |
| 1.00 | 8.1572 | 8.1986, births (3.258, 2.706), (0.294, 0) | 8.1986 |
| 1.10 | 7.7687 | 8.1577, births (3.460, 2.956), (0.040, 0), +5.0 % | 8.1577 |
| 1.50 | 6.5257 | 8.1572, births (3.497, 3), (0, 0), +25 % | 8.1572 |

Constant culling is optimal for every timing up to M ≈ 0.986 (W = Y\*), and not optimal from M ≈ 0.98783 on. Between them the question is open.
*The bound W is not always exact.* At the tie the computed maximizer is a mixture of a constant (weight 0.527, prey births 1.274, parents needed 1.307) and pulses (weight 0.473, prey births 2.676 and 0, parents 2.604 and 0). P(s_2 > 1.28) = 0.76, P(x_2 > 1.28) = 0.24, so (5) fails and Theorem 5 gives J\* < W there if this maximizer is the only one. Numerically it is: f(b) = 0.778b has V(f) = W, every maximizer μ lives on the maximizers of Φ_f, and the only ones found are these two pulses, up to a shift by one year. W exceeds the best known yield by 0.016 %.
*Proposition 4.* P = 1.867, M = 0.805, p = (7.22,1), q = (0.868,1.683), r = (-0.103,2.43): J\* = W = 4.2423, births (1.855, 1.444), (0, 0.308), prey shares 1 and 0.658; the best constant shadow price gives only 4.374 (κ_2 ≈ 3.25). For the strict inequality, in floating point: V(f) = 4.2423 for f(b) = 2.851(b-1.023)^+ by numerical maximization, and V(κ) ≥ 4.373 for all κ ≥ p from the two pulses with births (1.868, 1.481), (0, 0.304) and (1.874, 1.484), (0, 0.303).

## In words
At a best constant cull with x_1 > 0 and unculled prey (E_2 = 1), the first-order condition in x_2 gives the value of one more prey recruit as food and breeder, κ_2 = Pp_1x_1E_1/(q_2x_2). Leaving the prey unculled needs κ_2 ≥ p_2, its price. A pulse can still win: keep predators mainly in every second year class, let the prey of the same year grow up unculled, and let the predators' burden fall on the year in which there is little or no prey. The pulse ½p_1 max_a a(1-e^{q_1a-r_1-PK}) (prey births K in one year, none in the other, prey never culled) is admissible for every M (r_2 > 0), and its yield does not depend on M, while the yield of the best constant cull does not increase with M, and falls if this cull keeps predators and prey. So constant culling is not optimal for every timing as soon as this number exceeds Y\*.

## Not covered

The exact supremum where W is not attained by a single pulse with one of the properties (i) to (iv) of Theorem 3, a criterion in terms of the parameters for the hypothesis of Theorem 3, and Theorems 2, 3 and 5 for webs with more than one predator and one prey. For prescribed breeding ages that are odd, W is still an upper bound; exactness is not claimed.
