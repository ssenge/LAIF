# When is constant culling optimal for every timing? Any number of influences per species

This page continues [two-year-pulses.md](two-year-pulses.md) and uses the model and notation of [culling.md](culling.md). Overview: [README.md](README.md). Numbers in brackets refer to its reference list.

## Results in words

The question of [culling.md](culling.md) is whether a cull that varies in time can have a larger long-run average yield than the best constant cull at its equilibrium, for some timing of the interactions. The test of [two-year-pulses.md](two-year-pulses.md) looks at births that alternate between two years, and covers webs in which each species is acted on by at most one species. Here this restriction is removed: any number of species may act on a species, its own cohorts may act on it in addition, and one species may both help and harm another. The rest of the setting stays: each species breeds at one age and is culled selectively just before breeding, and not before the last age at which it acts on others or on its own cohorts; the contest is linear; prices are positive and fixed, no costs. "Every timing" means every distribution of the lags and every breeding age that this allows, with fixed lifetime totals of the effects. Where the test is called exact, lags and breeding ages of two years must be allowed.

- **Two-year bound (Theorem, (a)).** Let V be the largest value of an explicit function of the births in two alternating years, in which gains have lag 2 and burdens lag 1. If the gains are not too strong compared with the self-limitations (condition (B)), no cull, whatever its period or feedback, yields more on average than V, for any timing. So constant culling is optimal for every timing if V is the yield of the best constant cull.
- **When the test is exact (Theorem, (c)).** V is the exact supremum if some best pulse needs no more parents than were born. Otherwise V is only shown to be an upper bound.
- **Burdens only (Corollary 1).** If no species gains from another one or from its own cohorts, as for any number of competitors, V is always the exact supremum. Constant culling is then optimal for every timing if and only if no two-year pulse has a value above the best constant yield, a condition on 2n real numbers for n species.
- **Two camps (Corollary 2).** If the species split into two groups, with gains only within a group and burdens only between the groups, and (B) holds, V is attained by a constant. The best constant cull is then optimal for every timing if this constant needs no more parents than were born.
- **The condition on the gains is needed.** If the gains are above the limit in (B), there is a timing for which the average yield can be made as large as one likes by the choice of the cull and the history. At the limit itself this holds if all r_i are positive.

For a given timing the test is sufficient only. The gain of a best pulse can come from year classes that are absent from the start. What its shares yield from other starts is treated in [holding-the-cull.md](holding-the-cull.md).

Status: Proof.paper; the numbers of the examples: Empirical.computed. Script: `sim/all_webs.py` (births of period 3 to 6 in the examples, and of period 2 to 8 in random webs of one to four species, with all lags free, against V).

Relation to known results. The proof uses classical facts on majorization and rearrangements. The relation to optimal cycles of period two, to periodic harvesting of one population and to dynamic programming for a predator and its prey is described in [two-year-pulses.md](two-year-pulses.md). The contribution here is, to our knowledge, the bound for all webs at once and the exact test for webs of burdens.

## Setting

Model, admissible culls and J as in Section 0 of [culling.md](culling.md), standard case: n species, species i breeds at one age T_i and is culled just before breeding, price p_i > 0, and there is no culling before the last age at which the animals act (C1), while culling at that age, after the action, is allowed. c_i = e^{-r_i}, q_i > 0, h_i(x) = x e^{q_i x}. The totals P_ij ≥ 0 (gain of i from j) and M_ij ≥ 0 (burden of i from j) are fixed; i = j is allowed, and P_ij and M_ij may both be positive. The parents needed at time t are

 s_i(t) = c_i h_i(b_i(t)) e^{L_i(t)},  L_i = Σ_j [ M_ij (k⁻_ij * b_j) - P_ij (k⁺_ij * b_j) ],   (1)

with probability measures k⁺_ij, k⁻_ij on (0,A]. *Every timing* means all these measures and all breeding ages allowed by (C1). Admissible means 0 ≤ s_i(t) ≤ b_i(t-T_i). Births are bounded. With Q = diag(q), assume

 **(B)** Q - P is a nonsingular M-matrix, that is, the spectral radius of Q⁻¹P is below 1.

Without gains nothing is assumed. For webs with single links this is condition (B) of [two-year-pulses.md](two-year-pulses.md).

**Two-year pulses.** For x = (x_i(0), x_i(1))_i ≥ 0, years mod 2, put

 E_i(t) = exp( q_i x_i(t) - r_i - Σ_j P_ij x_j(t) + Σ_j M_ij x_j(t+1) ),  Φ(x) = ½ Σ_{t=0,1} Σ_i p_i x_i(t)(1 - E_i(t)),   (2)

and let V be the supremum of Φ over all x ≥ 0. With gains at lag 2, burdens at lag 1 and breeding age 2, E_i(t) is the number of parents needed divided by the number of animals born. The pulse is admissible if E_i(t) ≤ 1 wherever x_i(t) > 0, and E_i(t) is then the share left to breed. Constants x_i(0) = x_i(1) give Y(x). Y\* is the best constant yield, that is, the maximum of Y over constants with E_i ≤ 1 where x_i > 0.

## Results

**Theorem.** Assume (B).
(a) V is finite and attained, and J ≤ V for every timing, every admissible cull and every bounded solution.
(b) At a maximizer of Φ, x_i(t) > 0 implies E_i(t) = (1 + D_i(t)/p_i)/(1 + q_i x_i(t)) with D_i(t) = Σ_k p_k [ P_ki x_k(t)E_k(t) - M_ki x_k(t+1)E_k(t+1) ]. So E_i(t) < 1 if no species, i included, gains from i.
(c) If some maximizer has E_i(t) ≤ 1 wherever x_i(t) > 0, V is the exact supremum of J over all timings, culls and histories. It is attained with breeding age 2, gains at lag 2 and burdens at lag 1 (in yearly time this needs A ≥ 2; in continuous time take A/2 as the unit of time), with the pulse as history. Then

  **no time-varying cull beats the best constant cull for any timing  ⇔  Φ(x) ≤ Y\* for all x ≥ 0.**

The direction ⇐ holds without the condition on E. "Beats" means that some admissible cull and some history have a larger average than Y\*.

**Corollary 1 (burdens only).** If P = 0 (and A ≥ 2 in yearly time), then V is the exact supremum for all q, r, p, M, and constant culling is optimal for every timing if and only if Φ ≤ Y\*.

**Corollary 2 (two camps).** Suppose the species split into two groups, one of which may be empty, with gains only within a group and burdens only between the groups. (So no species burdens its own cohorts, and every cycle of the undirected signed graph has an even number of burdens.) Assume (B). Then V is the maximum of Y over all constants. The best constant cull is optimal for every timing if this maximum is taken at a point with E_i ≤ 1 where x_i > 0.

**Remark ((B) cannot be dropped).** If the spectral radius ρ of Q⁻¹P is above 1, or ρ = 1 and all r_i > 0, the supremum of J over culls and histories is infinite for the timing in (c). Take v ≥ 0, v ≠ 0, with Pv = ρQv, and the pulse x(0) = λv, x(1) = 0. On the support of v, E_i(0) = exp(-r_i - λ(ρ-1)q_i v_i), which for large λ is below 1 and stays away from 1. So the pulse is admissible as in (c), and its yield grows linearly in λ.

## Examples

All prices are 1. The values are results of numerical maximization, not of interval arithmetic.

| Web | Best constant yield | V | A best pulse |
|---|---|---|---|
| Three species, each burdened by both others with M = 0.45; q = 1, r = 3 | 2.002 | 2.002 | constant |
| The same with M = 0.55 | 1.811 | 1.902 | all births in every second year |
| The same with M = 0.7 | 1.585 | 1.902 | all births in every second year |
| One species, burden 4 between its cohorts; q = 1, r = 4 | 0.393 | 0.982 | births in every second year |
| Predator (1) and prey (2), gain 0.4, burden 1, the prey also burdened by its own cohorts with 0.8; q = (1.4, 1), r = (3, 4) | 1.626 | 1.718 | predator births 1.932 and 0.391, prey births 2.535 and 0 in the two years |

In each row the largest share left to breed under the best pulse is below 1, so V is the exact supremum. For the three species the change comes at M = 1/2. There 2M equals q, and the constant births x and the pulse with births 2x in every second year have the same yield; for larger M all three species do best when they breed in the same year and are absent in the other, so that no burden is felt.

## Proof

**Majorization.** For bounded measurable f, g on [0,1] write f ≺ g if ∫f = ∫g and ∫_0^a f^dec ≤ ∫_0^a g^dec for all a, where f^dec and f^inc are the nonincreasing and nondecreasing rearrangements. The following facts are classical.

- (M1) f ≺ g iff ∫φ(f) ≤ ∫φ(g) for all convex φ, iff ∫f = ∫g and ∫(f-c)⁺ ≤ ∫(g-c)⁺ for all c, iff f = Dg for a doubly stochastic operator D (D positive, D1 = 1, ∫Dg = ∫g). Moreover ∫_0^a f^dec = max_{|A|=a} ∫_A f and ∫(f-c)⁺ = max_a [∫_0^a f^dec - ca].
- (M2) If f_j ≺ g_j for all j, then Σf_j ≺ Σg_j^dec, because the maximum over A of a sum is at most the sum of the maxima.
- (M3) If f is nonincreasing and u nondecreasing on an interval and ∫u = 0, then ∫fu ≤ 0 (Chebyshev). The sign is reversed for f nondecreasing.

**The relaxed problem.** For measurable x_i: [0,1] → [0,X] put

 w_i(s) = Σ_j M_ij x_j^inc(1-s) - Σ_j P_ij x_j^inc(s)  (nonincreasing in s),
 F(x,L) = ∫_0^1 Σ_i [ p_i x_i - S_i ] ds,  S_i = p_i c_i h_i(x_i) e^{L_i},  subject to L_i ≺ w_i for all i.   (3)

All sources of species i have become one constraint.

**Step 1: J ≤ sup F.** Let 0 ≤ b ≤ X and T > A. A cohort of species i yields p_i(b_i(t-T_i) - s_i(t)), so ∫_0^T yield ≤ ∫_0^T Σ_i p_i(b_i - s_i)dt + O(1). Replace b by the T-periodic function that agrees with b on [0,T). This changes L_i only for t in [0,A], so the integral by O(1). Now k * b_j is an average of translates of b_j on the circle, so k * b_j ≺ b_j by Jensen and (M1), and -(k * b_j) ≺ -b_j. By (M2) L_i ≺ w_i, after rescaling [0,T) to [0,1] (in yearly time the functions are step functions). So the average over [0,T] is at most sup F + O(1/T).

**Step 2: a maximizer of (3) exists, with x_i nondecreasing and L_i nonincreasing.** Let (x,L) be feasible. There is a measure preserving map m with x_i = x_i^inc ∘ m. Define L'_i by L'_i ∘ m = E[L_i | m]. Then L'_i ≺ L_i, and ∫S_i does not increase, by Jensen. Replacing L'_i by its nonincreasing rearrangement does not increase ∫h_i(x_i^inc)e^{L'_i} (Hardy-Littlewood). The functions w_i depend only on the laws of the x_j. So one may restrict to monotone functions, which are uniformly bounded for given X. By Helly's theorem a maximizing sequence converges a.e. along a subsequence, and constraint and F pass to the limit by dominated convergence. Fix such a maximizer (x,L) for the cap X, and let the number M_X be the maximum of F (not one of the burdens M_ij).

**Step 3: bounds independent of X.** Let σ_i = ess sup S_i. Claim: q_iσ_i ≤ p_i + Σ_k P_ki σ_k.
Let σ_i > 0, 0 < δ < σ_i, A = {S_i > σ_i - δ}. L_i is bounded, so x_i ≥ x_0 > 0 on A. Lower x_i by ε < x_0/2 on A and call the new births x̃ (perhaps not monotone). Let D_k be doubly stochastic with L_k = D_k w_k, and put

 w'_k(s) = Σ_j M_kj x̃_j(1-s) - Σ_j P_kj x̃_j(s),  L̃_k = D_k w'_k.

By (M2) w'_k ≺ w̃_k, where w̃_k belongs to x̃ as w_k to x, so L̃_k ≺ w̃_k: feasible. Also w'_k ≤ w_k + εP_ki 1_A, so L̃_k ≤ L_k + εP_ki D_k1_A, where 0 ≤ D_k1_A ≤ 1 has integral |A|. So

 0 ≥ F(x̃,L̃) - F(x,L) ≥ ε{ -p_i|A| + ∫_A S_i(1/x_i + q_i) - Σ_k P_ki σ_k|A| } - O(ε²).

Divide by ε|A|, let ε → 0 and then δ → 0. This proves the claim. As Q - Pᵀ is a nonsingular M-matrix, σ ≤ (Q - Pᵀ)⁻¹p, independent of X.
Let ξ_i = ess sup x_i. If ξ_i ≥ 1, use p_ic_ix_ie^{q_ix_i+L_i} ≤ σ_i and L_i ≥ -Σ_j P_ij ξ_j at points with x_i → ξ_i: q_iξ_i ≤ max(0, log(σ_i/(p_ic_i))) + Σ_j P_ij ξ_j. If ξ_i < 1, q_iξ_i ≤ q_i. So Qξ ≤ C + Pξ with C independent of X, and ξ ≤ (Q-P)⁻¹C < X_0 for a constant X_0. Hence M_X = M_{X_0} for X ≥ X_0. From now on X > X_0, so small changes of x_i, upwards and downwards, are allowed wherever x_i is bounded away from 0.

**Step 4: slack and small changes.** Fix i. Let Λ(a) = ∫_0^a L_i and Θ(a) = ∫_0^a w_i. Then Λ ≤ Θ with equality at 0 and 1. Let I be a component of the open set {Λ < Θ}, and [α,β] ⊂ I.

*Lemma.* There is η > 0 such that L_i + l ≺ w_i for every l with |l| ≤ η, l = 0 outside [α,β] and ∫l = 0.
*Proof.* Let m = min over [α,β] of Θ - Λ, so m > 0, K = [L_i(β-), L_i(α+)] and g(c) = ∫(w_i-c)⁺ - ∫(L_i-c)⁺ ≥ 0. For c in K there is a in [α,β] with L_i ≥ c on (0,a) and L_i ≤ c on (a,1). So ∫(L_i-c)⁺ = Λ(a) - ca ≤ Θ(a) - ca - m ≤ ∫(w_i-c)⁺ - m, that is, g(c) ≥ m. Both integrals are 1-Lipschitz in c, so g ≥ m - 2η at distance at most η from K. Adding l changes ∫(L_i-c)⁺ by at most η, and not at all if c has distance more than η from K. With η < m/3 the inequalities of (M1) persist. ∎

**Step 5: S_i is constant on I.** Otherwise there are [α,β] ⊂ I, numbers k and δ > 0, and sets A, A' ⊂ [α,β] of equal positive measure with S_i > k + δ on A and S_i < k - δ on A'. Take l = -ε on A and +ε on A'. By the Lemma L_i + l is feasible for small ε, and ∫S_i changes by at most -2εδ|A| + O(ε²) < 0, a contradiction.

**Step 6: the constant is 0.** Suppose S_i = S > 0 on I. As L_i is bounded, x_i ≥ x_0 > 0 on I. Take [α,β] ⊂ I, d = -ε on its left half, +ε on its right half, 0 elsewhere, and

 x̃_i = x_i + d,  Δ = log h_i(x_i+d) - log h_i(x_i),  L̃_i = L_i - Δ + mean of Δ over [α,β] (on [α,β]).

Nothing else changes.

- *Feasible for i.* |Δ| = O(ε) and the change of L_i has integral 0, so L̃_i ≺ w_i by the Lemma.
- *All constraints are relaxed.* For convex φ, ∫φ(x̃_i) - ∫φ(x_i) ≥ ∫φ'(x_i)d ≥ 0 by (M3), since φ'(x_i) and d are nondecreasing on [α,β]. So x_i ≺ x̃_i. By (M2) w_k ≺ w̃_k for every k, since each term of w_k is a nonincreasing function that is replaced by one that majorizes it. This holds for gains and burdens, and for k = i. So L_k ≺ w_k ≺ w̃_k for k ≠ i, and L̃_i ≺ w_i ≺ w̃_i.
- *The value rises.* ∫x̃_i = ∫x_i, and the new S_i is again constant on [α,β], equal to S times the exponential of the mean of Δ. Since (log h_i)'' = -1/x², Taylor's formula gives Δ ≤ (1/x_i + q_i)d - cε² with c > 0. The factor 1/x_i + q_i is nonincreasing and d is nondecreasing with mean 0, so the mean of Δ is at most -cε² < 0.

So F has increased strictly, a contradiction. Hence S_i = 0 and x_i = 0 a.e. on I.

**Step 7: conclusion of (a).** On each component I of {Λ < Θ} we have x_i = 0, and Λ = Θ at the ends of I. Replace L_i by w_i on all these I. Then S_i = 0 there as before, so F is unchanged, and L_i = w_i a.e. (on the closed set {Λ = Θ} the derivatives agree a.e.). Do this for every i. With x_i nondecreasing, w_i(s) = Σ_j M_ij x_j(1-s) - Σ_j P_ij x_j(s), so

 M_X = ∫_0^1 Σ_i p_i x_i(s)[1 - c_i exp(q_i x_i(s) - Σ_j P_ij x_j(s) + Σ_j M_ij x_j(1-s))] ds = ∫_0^{1/2} 2Φ(x(s), x(1-s)) ds.   (4)

So M_X is at most the maximum of Φ over [0,X_0]^{2n}, hence at most V. Conversely, every pulse with entries at most X is feasible in (3) with the same value: put x_i = x_i(0) on [0,1/2) and x_i(1) on [1/2,1], let L_i be the sum of the terms with P and M in (2), and use (M2). So V = M_{X_0} is finite and attained, and J ≤ V by Step 1.

**Part (b)** is 2∂Φ/∂x_i(t) = 0, that is, p_i - p_iE_i(t)(1 + q_ix_i(t)) + D_i(t) = 0. If P_ki = 0 for all k, then D_i ≤ 0.

**Part (c).** Take T_i = 2, gains at lag 2, burdens at lag 1, the share E_i(t) left to breed for the cohorts born in years ≡ t mod 2, and the pulse as history. Then (1) returns the pulse, and the yield is Φ(x) = V. Culling at age 2 takes place after the action at age 2, as (C1) allows. Year classes with x_i(t) = 0 stay absent. In continuous time take births constant on [k,k+1) and the same lags. If Φ ≤ Y\*, then J ≤ V ≤ Y\*. If Φ > Y\* somewhere, then V > Y\*, and the pulse given by the maximizer has the average V. ∎

**Corollary 1.** By (b) E < 1 where births are positive, so (c) applies.

**Corollary 2.** Put u_i(t) = x_i(t) in the first group and u_i(t) = x_i(t+1) in the second. Gains stay within a year, burdens change year and group, so in terms of u each E_i contains one year only, and Φ(x) = ½[Y(u(0)) + Y(u(1))] ≤ max Y. ∎

## Remarks

1. *Where several influences matter.* For fixed births, the arrangement in which every burden is as opposite as possible to the births of the species it acts on need not be best. Let a species and the two species that burden it have births 1, 1, 0 of period 3, with total M for each burden. If both burdens are absent in the same year with births, the parents needed in the two years with births are proportional to 1 + e^{2M}. If each of these two years feels exactly one burden, they are proportional to 2e^M, which is less. Step 6 shows that such splitting does not survive the optimization of the births.
2. *Other contest curves.* Step 6 uses only that log h_i is strictly concave. Part (a) and the exactness in (c) hold, with h_i(x)/x in place of e^{q_i x} in (2), for every continuous increasing h_i on [0,∞) with h_i(0) = 0 that is C² with (log h_i)'' < 0 on (0,∞), has a finite limit of h_i(x)/x at 0, and allows bounds as in Step 3.
3. *Species that are not culled.* As in Corollary 4 of [two-year-pulses.md](two-year-pulses.md), J ≤ V(κ) for all κ_i ≥ p_i, where V(κ) is V with p replaced by κ.
4. *Computing V.* Φ can have several local maxima, so a search from finitely many starts gives a lower estimate of V. Given Y\*, or an upper bound for it, such a search can show that a pulse wins, namely if Φ exceeds this value at a pulse with E_i(t) ≤ 1 wherever x_i(t) > 0, but it cannot prove that none does.

## Not covered

Several breeding ages and culls at other ages (see [several-ages.md](several-ages.md)), costs of effort, effects that enter the exponent nonlinearly, gains exactly at the limit in (B) when some r_i ≤ 0, and the exact supremum when every maximizer of Φ needs E_i > 1 for a species from which others or its own cohorts gain (for a predator and its prey see [food-species.md](food-species.md)).
