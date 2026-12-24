# When is constant culling optimal for every timing? Webs in which each species is acted on by at most one species

This page continues [culling.md](culling.md) and uses its model and notation. Overview: [README.md](README.md). Numbers in brackets refer to its reference list.

## Results in words

The question of [culling.md](culling.md) is whether a cull that varies in time can have a larger long-run average yield than the best constant cull at its equilibrium, for some timing of the interactions. There, a sufficient condition and a local converse are given. Here a test with finitely many real variables is given for a class of webs. It is always sufficient, and exact under a condition on species that serve as food. The setting: each species breeds at one age and is culled selectively just before breeding, and not before the last age at which it acts on others or on its own cohorts; the contest is linear; prices, no costs; each species is acted on by at most one species, possibly by its own cohorts, while it may act on any number of species. In loops that consist of gains only, the product of the gains is below the product of the self-limitations. "Every timing" means every distribution of the lags and every breeding age that this allows.

- **Two years suffice (Theorem 1).** No cull, whatever its period or feedback, yields more on average than V, the largest value of an explicit function of the births in two alternating years, in which gains have lag 2 and burdens lag 1. So constant culling is optimal for every timing if no two-year pulse has a larger value of this function than the yield of the best constant cull.
- **When the test is exact.** V is the exact supremum if some best pulse needs no more parents than were born. This always holds if no species gains from another one or from its own cohorts. It can fail for a species from which another one, or its own cohorts, gain; then the test is still sufficient, but V is only shown to be an upper bound.
- **Loops with an even number of burdens, or no loop.** Then V is attained by a constant, and constant culling is optimal for every timing if this constant needs no more parents than were born. For two competitors without effects between cohorts of the same species the best constant cull is optimal for every timing, whatever the parameters.
- **Predator and prey (Corollary 2).** The test is an inequality in two real numbers, the births of the predator in two alternating years. It is evaluated numerically. In the example below constant culling is optimal for every timing up to a burden of 1.894. The sufficient condition (D) of [culling.md](culling.md) ends at 1.469, so (D) is not necessary, and small pulses lose up to 1.985. Beyond 1.894 the best cull keeps predators only in every second year class.
- **Burdens in a ring (Corollary 3).** Let each species be burdened by the next one in the ring and by nothing else. With an even number of species constant culling is optimal for every timing, whatever the parameters; with an odd number it is so exactly if no two-year pulse has a larger value than the best constant cull.

Status: Proof.paper; the thresholds and yields of the examples: Empirical.computed. Scripts: `sim/two_year_pulses.py` (the pair of culling.md, and random predator-prey pairs with free births of period 2 to 6) and `sim/two_year_examples.py` (thresholds, a check that the model with the shares of the best pulse returns this pulse, and rings of one to four burdens).

Relation to known results. In optimal growth theory it is known that optimal paths of some two-sector models converge to a stationary point or to a cycle of period two [31]. The last step of the proof has the same cause: the sign of the effect of one period on the next. Constant and periodic harvesting of a single fish population are compared in [32], and optimal harvesting of a predator and its prey by dynamic programming in [33]. The contribution here is, to our knowledge, the reduction to two years for all lags, periods and feedback rules at once, and the tests that follow from it.

## Setting
Model, admissible culls and J as in Section 0 of [culling.md](culling.md), standard case: species i breeds at one age T_i, is culled just before breeding, price p_i > 0; there is no culling before the last age at which the animals act (C1), while culling at that age, after the action, is allowed. c_i = e^{-r_i}, h_i(x) = x e^{q_i x}, q_i > 0. Prices, r, q and the lifetime totals are fixed. *Every timing* means every lag distribution on (0,A] with these totals and every breeding age allowed by (C1). In yearly time A ≥ 2 is assumed wherever V is called exact or a condition is called necessary; in continuous time A/2 can be taken as the unit of time.

**Webs with single links.** Every species i is acted on by at most one species j(i) (j(i) = i allowed), by a gain (ε_i = +1) or a burden (ε_i = -1) of total g_i > 0. A species may act on any number of species. So
  Y_i(t) = ∫ b_{j(i)}(t-σ) k_i(dσ),  s_i(t) = c_i h_i(b_i(t)) exp(-ε_i g_i Y_i(t)),   (1)
where s_i(t) is the number of parents that the births at t need, s_i(t) = b_i(t-T_i) S_{i,t-T_i}. Admissible means 0 ≤ s_i(t) ≤ b_i(t-T_i).
Each connected component of the web contains at most one directed loop i → j(i) → ... . Assume
 **(B)** in a loop that consists of gains only, Π g_i < Π q_i.
(If such a loop is absent, nothing is assumed.) For two species with one link in each direction: predator and prey (one gain, one burden), competitors (two burdens), mutualists (two gains, P₁₂P₂₁ < q₁q₂).

**Two-year pulses.** x = (x_i(0), x_i(1))_i ≥ 0, years mod 2. Put δ_i = 0 for a gain, δ_i = 1 for a burden, and
  Φ(x) = ½ Σ_i Σ_{t=0,1} p_i x_i(t) [1 - E_i(t)],  E_i(t) = exp(q_i x_i(t) - r_i - ε_i g_i x_{j(i)}(t+δ_i)).   (2)
This is the yield of the births x of period 2 if all gains have lag 2, all burdens lag 1. If all T_i are even, the pulse is admissible iff E_i(t) ≤ 1 whenever x_i(t) > 0, and E_i(t) is then the share left to breed. Constants x_i(0) = x_i(1) give Y(x). Y* is the best constant yield, that is, the maximum of Y over constants with E_i ≤ 1 where x_i > 0.
  V := max over all x ≥ 0 of Φ(x) (no restriction on E).

## Results

**Theorem 1.** Assume single links and (B).
(a) V is attained, and J ≤ V for every timing, every admissible cull and every bounded solution.
(b) If every loop contains an even number of burdens (0 included), or there is no loop, V is attained at a constant.
(c) At a maximizer of Φ, x_i(t) > 0 implies E_i(t) = (1 + D_i(t)/p_i)/(1 + q_i x_i(t)), D_i(t) = Σ_{k: j(k)=i} ε_k g_k p_k x_k(t+δ_k)E_k(t+δ_k). In particular E_i(t) < 1 if no species, i included, gains from i.
(d) If some maximizer of Φ has E_i(t) ≤ 1 wherever x_i(t) > 0, then V is the exact supremum of J over all timings, culls and histories, it is attained by a two-year pulse (or a constant), and
   **no time-varying cull beats the best constant cull for any timing  ⇔  Φ(x) ≤ Y* for all two-year pulses x ≥ 0.**
 The direction ⇐ holds without the condition on E. "Attained" means: for a suitable history and even breeding ages, with gains at lag 2 and burdens at lag 1. A year class with x_i(t) = 0 is absent from the history. If the breeding ages are prescribed and some are odd, Φ ≤ Y* is still sufficient; its necessity is not claimed.

**Corollary 2 (two species, one link in each direction).**
(a) *Competitors* that burden each other and have no effects between cohorts of the same species. The best constant cull is optimal for every timing, whatever q, r, p and the two burdens. (Constants with an absent species are included. With burdens between cohorts of one species the statement fails already for one species, if r > 0 and q < g.) *Mutualists* with P₁₂P₂₁ < q₁q₂: the same if the unrestricted maximum of Y is attained at a point with E_i ≤ 1 for every species with x_i > 0.
(b) *Predator (1) and prey (2).* Gain P, burden M. Let
  R(x,x') = max_{y≥0} { p₁x(1 - e^{q₁x-r₁-Py}) + p₂y(1 - e^{q₂y-r₂+Mx'}) }.   (3)
 If some maximizing pulse has E₂ ≤ 1 in every year with prey births (E₁ < 1 is automatic in years with predator births), constant culling is optimal for every timing iff
  **R(x,x') + R(x',x) ≤ 2Y* for all x, x' ≥ 0**
 (Y* = max_z R(z,z) if that maximum is taken at a point with y = 0 or E₂ ≤ 1),
 an inequality in two real numbers, the predator births in two alternating years. For given (x,x') the maximizer y in (3) is 0 or the unique root of
  (1+q₂y) e^{q₂y-r₂+Mx'} = 1 + (Pp₁/p₂) x e^{q₁x-r₁-Py}
 (left side increasing, right side decreasing in y).
 Under the condition on E₂ a best timing is: gains at lag 2, burdens at lag 1, all breeding ages even. Period two suffices, and kernels that spread the effect do not give more.

**Corollary 3 (loops without gains).** In a loop of n species in which each is burdened by the next, constant culling is optimal for every timing if n is even. If n is odd, it is optimal for every timing iff no two-year pulse has Φ > Y*. No side condition is needed, by (c). (n = 1 is the case of one species with burdens between its cohorts, n = 3 cyclic competition.)

**Corollary 4 (food species that are not culled).** Let κ_i ≥ p_i, and let V(κ) be V with p replaced by κ. Then J ≤ V(κ) for every timing. So constant culling is optimal for every timing if V(κ) = Y* for some κ ≥ p.

## Proof

Write a_i = p_ic_i and G_i(x,y) = p_ix - a_ih_i(x)e^{-ε_ig_iy} (without the exponential if i has no source). In Lemma 1, in the last paragraph of Step 4 and in Step 5 (c) the letter S stands for price times the number of parents needed; elsewhere it is the share left to breed.

**Lemma 1 (convexity is preserved).** Let φ: [0,∞) → R be convex with slopes in [-ℓ, L], L ≥ 0. Drop the index i. Then ψ(y) = max_{x≥0}[G(x,y) + φ(x)], y ≥ 0, is attained and convex. Its slopes lie in [0, g(p+L)/q] for a gain and in [-g(p+L)/q, 0] for a burden. Every maximizer satisfies q x ≤ max(0, r + εgy + log(1+L/p)).
*Proof.* Let z = e^{-εgy}. The function f(x) = px + φ(x) - zah(x) tends to -∞, so a maximizer x exists. If x > 0, then p + φ'(x-) ≥ zah'(x) ≥ p + φ'(x+). Convexity gives φ'(x-) ≤ φ'(x+), so equality holds, φ is differentiable at x, and with h'(x) = h(x)(1+qx)/x
  p + φ'(x) = zah'(x) > 0,  S := zah(x) = (p + φ'(x)) x/(1+qx).   (4)
The first equation is c(1+qx)e^{qx-εgy} = 1 + φ'(x)/p ≤ 1 + L/p, which gives the bound on x. The second gives 0 ≤ S ≤ (p+L)/q; for x = 0, S = 0.
Let z > z' with maximizers x, x'. Adding the two optimality inequalities gives (z-z')(h(x')-h(x)) ≥ 0, so x' ≥ x. By (4) S' ≥ S: this is clear if x = 0, and otherwise 0 < p+φ'(x) ≤ p+φ'(x') and x/(1+qx) is increasing. So S does not increase when z increases.
As a function of z, ψ is a maximum of affine functions, so it is convex in z, hence locally Lipschitz in y, and -ah(x) is a subgradient in z. At points of differentiability ψ'(y) = -ah(x)·dz/dy = εgS. For a gain, z falls and S does not decrease as y grows; for a burden, z grows and -S does not decrease. In both cases ψ' is nondecreasing a.e., and a locally Lipschitz function with this property is convex. ∎

**Step 1 (removing the species outside loops).** Call i a *tree species* if it is not on a loop. For every species j define, from the outermost species inwards,
 τ_j(y) = Σ_{tree species i with j(i)=j} max_x [G_i(x,y) + τ_i(x)],
an empty sum being 0. By Lemma 1 every τ_j is convex with bounded slopes. Let b be a bounded solution, 0 ≤ b ≤ B. For a tree species i with source j, by definition and by Jensen (k_i is a probability measure, the summand ψ_i of τ_j is convex)
 ∫_0^T [G_i(b_i,Y_i) + τ_i(b_i)]dt ≤ ∫_0^T ψ_i(Y_i)dt ≤ ∫_0^T∫ψ_i(b_j(t-σ))k_i(dσ)dt = ∫_0^T ψ_i(b_j)dt + O(1).
Summing from the outermost species inwards, the tree species on j contribute at most ∫_0^Tτ_j(b_j)dt + O(1). By s_i(t) = b_i(t-T_i)S and one breeding age (a cohort yields at most p_i(1-S) per recruit), ∫_0^T yield ≤ ∫_0^TΣ_iG_i(b_i,Y_i)dt + O(1). Components can be treated separately, since Φ and the bounds are sums over components.
*Component without a loop.* It has one species ρ without a source, and the average is at most max_x[G_ρ(x)+τ_ρ(x)] = max over constants of Y, since all maxima in the definition of τ are attained by single numbers. The same bound holds for Φ(x) of a two-year pulse: sum over the tree species from the outermost inwards, in each of the two years. So here V is attained at a constant.

**Step 2 (one loop).** Number the loop species 1..m with j(i) = i+1, indices mod m. Put Ĝ_i(x,y) = G_i(x,y) + τ_i(x), φ_i^0 = 0 and
 φ_{i+1}^{k+1}(y) = max_{x≥0}[Ĝ_i(x,y) + φ_i^k(x)].
By Lemma 1, with τ_i + φ_i^k in place of φ, all φ_i^k are convex. *Their slopes are bounded uniformly in k:* the largest positive slopes satisfy L_{i+1}^{k+1} ≤ (g_i/q_i)(p_i + max(0, sup τ_i') + L_i^k) for a gain and L_{i+1}^{k+1} = 0 for a burden. Going once around, this is a contraction, by (B), or it is reset to 0. The negative slopes are then bounded by Lemma 1.
As in Step 1, ∫_0^T[Ĝ_i(b_i,Y_i) + φ_i^k(b_i)]dt ≤ ∫_0^Tφ_{i+1}^{k+1}(Y_i)dt ≤ ∫_0^Tφ_{i+1}^{k+1}(b_{i+1})dt + O(1). Sum over i and over k = 0..K-1. The potentials cancel except at the ends:
  K ∫_0^T yield dt ≤ Σ_{i=1}^m ∫_0^T φ_i^K(b_i)dt + O_K(1).
Divide by KT and let T → ∞ with K fixed:
  J ≤ (1/K) Σ_{i=1}^m max_{[0,B]} φ_i^K  for every K.   (5)

**Step 3 (chains).** Let R(x,x') = max of Σ_{i=1}^mĜ_i(x_i,x_{i+1}) over x_2,...,x_m ≥ 0 with x_1 = x, x_{m+1} = x' (no maximum if m = 1). Unrolling the recursion, for K = mN,
  φ_1^{mN}(z_N) = max over z_0,...,z_{N-1} ≥ 0 of Σ_{l=1}^N R(z_{l-1}, z_l).   (6)
For z_N ∈ [0,B] all maximizers in the chain, those inside R included, lie in a box [0,X] with X independent of N: by Lemma 1 q_ix_i ≤ max(0, r_i + ε_ig_ix_{i+1} + const). For a burden this is a constant bound, and in a loop of gains it is a contraction by (B).

**Lemma 2 (signs).** Say that a function F(x,y) has sign +1 (-1) if F(x,y)+F(x̂,ŷ)-F(x,ŷ)-F(x̂,y) is ≥ 0 (≤ 0) for x < x̂, y < ŷ. Ĝ_i has sign ε_i, and R has sign ε := Π_{i≤m}ε_i.
*Proof.* For Ĝ_i the expression is -a_i(h_i(x̂)-h_i(x))(e^{-ε_ig_iŷ} - e^{-ε_ig_iy}). For R it is enough that C(x,w) = max_y[A(x,y)+D(y,w)] has the product of the signs of A and D. Replacing y by -y and w by -w where needed, both signs are +1. Let x < x̂, w < ŵ, and let y, y' be maximizers at (x,ŵ) and (x̂,w). If y ≤ y', then D(y,ŵ)+D(y',w) ≤ D(y,w)+D(y',ŵ), so C(x,ŵ)+C(x̂,w) ≤ [A(x,y)+D(y,w)]+[A(x̂,y')+D(y',ŵ)] ≤ C(x,w)+C(x̂,ŵ). If y > y', then A(x,y)+A(x̂,y') ≤ A(x,y')+A(x̂,y), with the same conclusion. The maxima in R and C are finite and attained: for fixed x the function Ĝ_1(x,·) is bounded above by p_1x + τ_1(x). If a continuous function A(y) is at most α + βy with β ≥ 0, then A(y) + Ĝ_i(y,w) tends to -∞ as y → ∞, uniformly for bounded w, because τ_i grows at most linearly. So its maximum over y is attained and continuous in w, and by Lemma 1 with a linear φ it is at most α' + β'w with β' ≥ 0. Apply this for i = 2, ..., m in turn. ∎

**Step 4 (cycles have length at most two).** Let z_0 = z_N, ..., be a closed chain of N numbers, z_(1) ≤ ... ≤ z_(N) in order. The rearrangement inequality for functions with a sign gives
 ε = +1: Σ_l R(z_{l-1},z_l) ≤ Σ_l R(z_(l),z_(l)) ≤ N max_z R(z,z);
 ε = -1: Σ_l R(z_{l-1},z_l) ≤ Σ_l R(z_(l),z_(N+1-l)) = ½Σ_l[R(z_(l),z_(N+1-l)) + R(z_(N+1-l),z_(l))] ≤ N max_{z,z'} ½[R(z,z')+R(z',z)].
Call the last maximum V₀ in both cases (max_zR(z,z) for ε = +1). It is finite: V₀ ≤ sup Φ by the identity below, and the last paragraph of this step, which does not use V₀, shows that sup Φ is finite and attained. A chain in (6) becomes closed by adding R(z_N,z_0), which is bounded below on [0,X]² (take x_2 = ... = x_m = 0). So φ_1^{mN} ≤ (N+1)V₀ + const on [0,B].
**V₀ = max of Φ on this component.** For ε = +1, R(z,z) is the yield of a constant. For ε = -1, R(z,z')+R(z',z) is the sum of the Ĝ_i over a chain x_1 = z, x_2, ..., x_m, x_1' = z', x_2', ..., x_m', then z again. Start with x_1 in year 0 and go from x_i to its source, staying in the year for a gain and changing the year for a burden. The number of burdens is odd, so x_1' is reached in year 1, each species gets two values in two different years, and x_1 is reached again in year 0. The tree species take the maximizing values that belong to the value of their source. So half the sum is a value of Φ. Hence V₀ ≤ sup Φ. Conversely let x be a pulse, z = x_1(0) and z' = x_1(1). Summing over the tree species from the outermost inwards, Φ(x) ≤ ½Σ_{i≤m}Σ_tĜ_i(x_i(t), x_{i+1}(t+δ_i)) on this component. For ε = -1 the 2m terms form one closed chain from x_1(0) through x_1(1) back to x_1(0), so Φ(x) ≤ ½[R(z,z')+R(z',z)] ≤ V₀. For ε = +1 they form two closed chains, one from x_1(0) and one from x_1(1), each back to its start, so Φ(x) ≤ ½[R(z,z)+R(z',z')] ≤ V₀. If x is a maximizer of Φ and ε = +1, equality holds, so R(z,z) = V₀ and V₀ is attained at a constant.
V₀ does not depend on the species at which the chain starts, as it equals sup Φ, so the bound holds for every φ_i^{mN}. By (5), J ≤ (1/(mN))·m·[(N+1)V₀+const] → V₀.
The sup is attained: maximize Φ over a box [0,X']^{2n}. At a maximizer, with S_k(t) = p_kx_k(t)E_k(t), x_i(t) > 0 implies S_i(t)(1/x_i(t)+q_i) ≤ p_i + D_i(t), D_i(t) ≤ Σ_{k gains from i}g_kS_k(t). So S_i ≤ (p_i + Σ g_kS_k)/q_i; by (B) the nonnegative matrix of this system has spectral radius < 1, and S and D are bounded independently of X'. Then (1+q_ix_i)c_ie^{q_ix_i-ε_ig_ix_{j(i)}} ≤ 1 + const bounds x independently of X', as in Step 3. This proves (a) and (b).

**Step 5 (c), (d).** (c) is ∂Φ/∂x_i(t) = 0, i.e. S_i(t)(1/x_i(t)+q_i) = p_i + D_i(t), divided by p_i. If no species gains from i, D_i ≤ 0. (d) Take the maximizer, gains at lag 2, burdens at lag 1, all T_i = 2, culls just before breeding at age 2 (allowed by (C1)) with share S = E_i(t) for cohorts of the years ≡ t with x_i(t) > 0, and history equal to the cycle. Year classes with x_i(t) = 0 stay absent. Then (1) holds, the yield is V, and J ≤ V always. If Φ ≤ Y* for all x, then J ≤ V ≤ Y*. If Φ(x) > Y* for some x, then V > Y*, and the pulse just described wins. In continuous time use births that are constant on [2k,2k+1) and [2k+1,2k+2), with the same atoms as kernels. ∎

*Corollary 2.* (a) is Theorem 1(b) with ε = (-1)² and (c): for competitors E < 1 at the maximizer, so V = Y*. (b) ε = -1, m = 2; the derivative of the bracket in (3) with respect to y is p₂ times (right side - left side), which is strictly decreasing in y. *Corollary 3* is (b), (c), (d). *Corollary 4.* A cohort yields at most p_i(1-S) ≤ κ_i(1-S) per recruit; the rest of the proof is for the prices κ. ∎

## Remarks
1. *Consistency with condition (N) of culling.md.* Let the matrix K' from the proof of Theorem 2 there be a nonsingular M-matrix. For two competitors or two mutualists (N) is then the second-order condition for a maximum of Y itself. For predator and prey it is the second-order condition for two-year pulses with gains at lag 2 and burdens at lag 1.
2. *Spreading.* For prescribed births a spread kernel can be better than every single lag (constant b_i and varying food: by Jensen the averaged exposure needs fewer parents). Lemma 1 shows that this gain disappears once the births are chosen best.
3. *Where E ≤ 1 can fail.* Only for a species from which another one, or its own cohorts, gain: for example, feeding the predator can be worth more than the prey can replace. Then V is an upper bound, and the exact value depends on s_i(t) ≤ b_i(t-T_i), which links different years. For this case a sharper bound, exact in some cases for a predator and its prey, is given in [food-species.md](food-species.md).
4. *Not covered:* species acted on by two or more species, or by another species and their own cohorts, or by a gain and a burden on the same link. There ψ depends on a sum of exposures and does not split into one convex function per source. These cases are treated by another method in [all-webs.md](all-webs.md).

## Numbers (numerical maximization)
Births of a pulse are listed by year: (x₁(0), x₂(0)) and (x₁(1), x₂(1)). Species 1 is the predator.
- Pair of culling.md, Section 6: Y* = 5.4369, V = 5.5215 (+1.56 %), births (2.541, 2.589) and (0, 0.251), shares at most 0.72, so V is the exact supremum over all timings. The pulse given there (5.520) is within 0.03 % of it.
- Predator and prey, P = 1/3, q = (1.4,1.6), p = (1,1), r = (4.5,5.5), burden M varied: (D) holds up to M = 1.469, constant culling is optimal for every timing up to M = 1.894, small pulses lose up to M = 1.985 (rounded values). Up to the exact switch both species are partly culled at the best constant cull (shares 0.08 and 0.41 at the switch), so the only weights allowed in (D) are w_i = p_iE_i, and between 1.469 and 1.894 Theorem 1 of culling.md does not apply although constant culling is optimal. At the exact switch the best cull jumps from constant births (1.613, 0.968) to a pulse with births (2.362, 2.495) and (0, 0.358): predators are kept only in every second year class, and the prey is abundant in the same years. At M = 2 the pulse yields 2.1 % more.
- Harmless pair of culling.md, Section 6 (P = 1.2, M = 0.6, p = (1,3), q = (1,1), r = (4,2)): Y* = 2.2815, V = 2.5758 with births (4.061, 1.402) and (0, 0). So keeping only every second year class of both species is the exact optimum over all timings and culls. The shares left to breed in the classes that are kept are constant (0.198 and 0.550): the gain comes from the absent year classes.
- Tests: free births of period 2 to 6 with free spread kernels never exceeded V in the pair of culling.md and 23 random predator-prey pairs, nor in 16 random loops of 1 to 4 burdens (period 4). For the pair of culling.md, one-year steps of the model with the shares of the pulse return the births of the pulse and the yield V. The births are reset to the pulse after each step, so this run does not test stability; that this pulse attracts is shown in [best-culls-attract.md](best-culls-attract.md).
