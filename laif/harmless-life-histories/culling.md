# When does a time-varying cull beat the best constant cull?

This page extends [proof.md](proof.md) (model, Theorem A) and [coexistence.md](coexistence.md) (time averages). Overview: [README.md](README.md). Numbers in brackets such as [27] refer to its reference list.

## Results in words

A web of species with age classes is culled for yield. Every species has a price per animal, there is no cost of effort, and any age-specific cull is allowed as long as the culled animals no longer act on other species or cohorts. The contest is linear, and the effects on a species do not depend on the age of the mother. The question is whether a cull that changes over time (pulses, rotation between species, feedback rules) can have a larger long-run average yield than the best constant cull at its equilibrium.

Let q_i be the limitation within a cohort of species i, G the gross effects between cohorts and species, H = diag(q) - G, and w_i the price times the share of animals left to breed under the best constant cull. This is for one breeding age per species and species that are partly culled; in the other cases Theorem 1 uses a shadow price in place of the price.

- **Upper bound (Theorem 1).** If diag(w)H + Hᵀdiag(w) is positive semidefinite and the first-order conditions hold, no time-varying cull has a larger average yield, whatever the lags of the interactions.
- **Converse (Theorem 2).** Near an interior best constant cull, in yearly time and with one breeding age per species, there is a condition (N), slightly weaker than the one above, that is exact for small pulses up to its boundary case. If it holds strictly, all small pulses lose. If it fails, some timing and some small two-year pulse give a strictly larger yield.
- **One species (Theorem 3).** With one breeding age, r > 0 and limitation within a cohort above the net effect between cohorts, constant culling is optimal for every timing exactly if limitation within a cohort is at least as strong as the gross effect between cohorts.
- **Weak growth and Lotka-Volterra equations (Theorems 4 and 5).** Here the condition is that diag(p)H + Hᵀdiag(p) is positive semidefinite, with p the prices. For the Lotka-Volterra equations this is exact at an optimum with all efforts positive; for weak growth, with an interior optimum and sym(diag(p)M̂) positive definite, it is exact up to the singular case, which is not decided.
- **Prices matter.** A web can be harmless, that is, stable for every life history, and still yield more under a time-varying cull. In one harmless pair, removing every second year class once and then culling at constant shares yields 13 % more than the best constant cull at its equilibrium, for one timing of the interactions.
- **Small and large pulses differ.** In another pair all sufficiently small pulses lose, but a large one wins. For webs in which each species breeds at one age and is acted on by at most one species, and in which the gains are not too strong compared with the self-limitations, a sufficient two-year test, exact under a further condition, is given in [two-year-pulses.md](two-year-pulses.md). The test for any number of influences per species, with the same kind of condition on the gains, is in [all-webs.md](all-webs.md); it is exact for webs of burdens only and, in general, if a best pulse needs no more parents than were born. For a predator and its prey a sharper bound, exact in further cases, is given in [food-species.md](food-species.md). With two or more species at strong growth, the exact global condition is open outside the cases settled on these three pages, in [several-ages.md](several-ages.md) (several breeding ages) and by Theorem 1.

Status: Proof.paper. Empirical.simulated: `sim/culling_check.py` (upper bound and converse on random webs of one to three species). Empirical.computed: `sim/culling_pairs.py` (the two pairs of Section 6, and the hypotheses of the example in Corollary 2). The best constant culls of the two pairs come from a grid search.

Relation to known results. The proof of the upper bound is a supporting-line argument of the kind used for optimal steady states, and the second variation is the usual test of optimal periodic control. For single species with a concave stock-recruitment curve, policies with a constant escapement (harvest whatever exceeds a fixed level) are optimal in classical models, also in random environments [27]; without randomness they keep the stock constant. For age-structured fisheries with gear that cannot select ages, pulse fishing can be optimal [28], and when only fish of prescribed sizes are caught a periodic fishing effort can be better than a constant one [34]. The contribution here is, to our knowledge, the condition on H and the prices that holds for every timing, its converse, and the comparison with the harmless criterion.

Notation: C = P - M (net totals), G = P + M (gross), H = diag(q) - G, M̂ = diag(q) - C. sym(A) = (A + Aᵀ)/2; A ≽ 0 means positive semidefinite.

## 0. Model and class of culls
Recruits b_i(t) ≥ 0, bounded, time continuous or yearly, all ages and lags ≤ A < ∞, history on [-A,0] given:

  b_i(t) e^{q_i b_i(t)} = e^{r_i} e^{Λ_i(t)} ∫φ_i(da) b_i(t-a) S_{i,t-a}(a),  Λ_i(t) = Σ_j ∫ b_j(t-σ)[p_ij k⁺_ij(dσ) - m_ij k⁻_ij(dσ)],  (1)

q_i > 0, φ_i and k^± probability measures on (0,A]. **Admissible (selective) cull:** for the cohort of species i born at t, any nonincreasing S_{i,t}: [0,A] → [0,1], the share not yet culled. It may depend on species, birth time and age in any way, open loop or feedback, with two restrictions:
- (C1) no culling before the last age at which the species acts on anything (being food counts as acting), so Λ depends on b only;
- (C2) Λ_i does not depend on the age of the mother. This is no restriction if species i breeds at one age.

An animal killed at age a brings π_i(a) ≥ 0 per recruit (price times natural survival, bounded). Culling just before and just after breeding at the same age count as two different ages. Per recruit a cohort gives offspring weight o = ∫φ_i S ∈ [0,1] and yield y = ∫π_i(a)(-dS(a)). J = limsup (1/T)∫_0^T (total yield) dt.

**Supporting line.** α_i, κ_i ≥ 0 satisfy (L) if y ≤ α_i - κ_i o for every allowed S. Since o and y are linear in S and every S is a mixture of "kill all at age c" and "kill none", (L) only says π_i(c) + κ_i φ_i(ages at which breeding precedes the kill) ≤ α_i for all allowed c, and κ_i ≤ α_i.
*Standard case:* one breeding age T_i, culling only just before breeding, price p_i. Then (L) holds if and only if α_i ≥ max(κ_i, p_i). For a species that is partly culled (0 < o < 1), equality in (L) forces α_i = κ_i = p_i; for an unculled species (o = 1) it allows any α_i = κ_i ≥ p_i (a shadow price).

**Constant culls.** A constant cull is a schedule S_i that does not depend on the birth time. Its yield means the yield at an equilibrium x ≥ 0 of (1) under S, i.e. Σ_i x_i y_i. In the standard case this is Y(x) = Σ_i p_i x_i(1 - E_i) with E_i = exp((M̂x)_i - r_i), over all x ≥ 0 with E_i ≤ 1 whenever x_i > 0. The best constant cull maximizes this equilibrium yield. "For every timing" means for all lag distributions k^± with the given totals and all breeding ages allowed by (C1). If H is a nonsingular M-matrix, every positive solution under a constant cull with an equilibrium x > 0 converges to x (Theorem A), so the equilibrium yield is its long-run yield. Otherwise the equilibrium can be unstable, and the same constant shares can have another yield on a cycle. "A time-varying cull wins" therefore means: some admissible cull and history have a larger average than the best equilibrium yield.

## 1. Theorem 1 (global upper bound, every timing)
Let x ≥ 0, E_i = exp((M̂x)_i - r_i), let (α_i, κ_i) satisfy (L), and put **w_i = κ_i E_i**. Assume

  (F) α_k - w_k ≤ Σ_i w_i x_i M̂_ik for all k, with equality if x_k > 0;
  (D) **diag(w) H + Hᵀ diag(w) ≽ 0.**

Then J ≤ Y* := Σ_i x_i(α_i - w_i) for every admissible cull, every k^± with the given totals, and every bounded solution of (1) with b ≥ 0, for the φ_i and π_i for which (L) holds. In the standard case (L) does not contain the breeding ages, so the bound holds for all of them. If for each i with x_i > 0 some allowed S_i has o = E_i and equality in (L), the constant cull S_i, with the history b = x, yields exactly Y*. Then x is a best constant cull, and no admissible cull has a larger long-run average, whatever its history. (Time-varying culls can tie, for example if they differ from S only for a finite time and the births return to x.)

*Proof.* Lags are bounded and b is bounded, so shifting time changes ∫_0^T by O(1). By (L) and (1),
∫_0^T yield ≤ ∫_0^T Σ_i [α_i b_i(t) - κ_i b_i(t) o_{i,t}] dt + O(1) = ∫_0^T Σ_i b_i[α_i - κ_i e^{q_ib_i - Λ_i - r_i}] dt + O(1).
Let u = b - x and λ_i = Λ_i - (Cx)_i. The exponential is E_i e^{q_iu_i-λ_i} ≥ E_i(1 + q_iu_i - λ_i), and κ_ib_i ≥ 0. So the integrand is at most
Y* + { Σ_i u_i(α_i-w_i) - Σ_i w_ix_i(q_iu_i-λ_i) } - Σ_i w_iu_i(q_iu_i-λ_i).
Kernels have mass one, so ∫(q_iu_i-λ_i) = ∫(M̂u)_i + O(1). The braces integrate to ∫Σ_k u_k[α_k - w_k - Σ_iw_ix_iM̂_ik] + O(1) ≤ O(1) by (F), because u_k = b_k ≥ 0 when x_k = 0. Let U_i = (∫_0^T u_i²)^{1/2} = O(√T). By Cauchy-Schwarz |∫u_i(t)u_j(t-σ)dt| ≤ U_i(U_j² + O(1))^{1/2} = U_iU_j + O(√T), uniformly in σ. So the last term contributes at most -Uᵀdiag(w)HU + O(√T) ≤ O(√T). Divide by T. ∎

*Corners* are included: a species culled to extinction or unable to live (x_k = 0) needs only the inequality in (F); an unculled one may use a shadow price. If w_k = 0 for an absent species, (D) forces w_i g_ik = 0 for all i. So an absent species that acts on some species i with w_i > 0 needs a shadow price κ_k > 0, which must also satisfy (F).

*Fixed timing.* The proof gives the same for one given timing if (D) is replaced by: the Hermitian part of diag(w)(diag(q) - Ĉ(ω)) is ≽ 0 for all real ω, where Ĉ_ij(ω) = p_ij k̂⁺_ij(ω) - m_ij k̂⁻_ij(ω) (Parseval for u cut off outside [0,T]).

**Corollary 1 (non-selective culls).** Culling at a rate that hits all ages alike, at any calendar times, is an admissible cull if it hits no class that still acts. So under all hypotheses of Theorem 1, including that Y* is attained, the best *selective* constant cull bounds every pulsed non-selective one of this kind. But the best *non-selective* constant cull is in general below that bound, and pulses can lie between.
*Exact example.* One species, no interactions, breeds at age 1. After that breeding, ages 1 and 2 are culled at a common rate h(t); value 1 at age 1 and 3 at age 2; no older animals. With r > 0 births converge to r/q whatever the cull, since all culling comes after breeding. Per recruit, a constant h gives h + 3h(1-h) ≤ 4/3; h = 1 every second year and h = 0 in between gives (1+3)/2 = 2; the selective constant cull (age 2 only) gives 3. Pulsing helps because it lets half of the cohorts grow, i.e. it imitates selectivity.

## 2. Theorem 2 (converse, local)
Standard case, yearly time, all p_i > 0. Let x > 0 with 0 < E_i < 1 and p_k(1-E_k) = Σ_iw_ix_iM̂_ik, w_i = p_iE_i (these are the first-order conditions of an interior best constant cull). (x need not be a maximizer; if it is not, another constant cull may do better.) Let K = diag(1/x) + H and consider

  (N) K is a nonsingular M-matrix and **diag(w)H + Hᵀdiag(w) + Hᵀdiag(w_ix_i)H ≽ 0.**

(a) If (N) fails, there are lags (each effect spread over lags 1 and 2; all species breeding at age 3) for which a two-year periodic cull with 0 < S < 1 has a strictly larger yield than the constant cull at x.
(b) If (N) holds, the second variation of the average yield at x is ≤ 0 for every timing and all periodic (or bounded) perturbations of the births. If (N) holds strictly (the matrix in (N) is positive definite), it is negative definite, and all periodic births b ≠ x with sup|log(b_i/x_i)| small enough yield less than the constant cull at x.
(c) (N) implies that H is an M-matrix.

*Proof.* Let a_i = w_ix_i, v_i = log(b_i/x_i), σ_i = q_iu_i - λ_i + v_i, φ(y) = e^y-1-y (a function, not to be confused with the breeding schedules φ_i). The escapement that produces b_i(t) is x_iE_ie^{σ_i(t)}. Inserting the first-order conditions gives, for periodic b, the **exact identity**
  (average yield) - Y* = average of Σ_i a_i[φ(v_i) - φ(σ_i)].  (2)
Indeed p_iu_i = w_iu_i + p_i(1-E_i)u_i, Σp_i(1-E_i)u_i averages to Σa_i(q_iu_i-λ_i) = Σa_i(σ_i-v_i), and w_iu_i = a_i(e^{v_i}-1), p_ix_iE_i(e^{σ_i}-1) = a_i(e^{σ_i}-1).
(a) Put b_i(t) = x_i(1+ε(-1)^t z_i). At period 2 the mass of a kernel on even minus odd lags is any number in [-1,1]. For θ ∈ [0,1] let it be θ for gains and -θ for burdens. With N = (g_ijx_j) and s_i = q_ix_i, (2) becomes ½ε²Σa_i[z_i² - ((1+s_i)z_i - θ(Nz)_i)²] + O(ε³). Let K' = Kdiag(x) = I + diag(s) - N.
If K' is not a nonsingular M-matrix, ρ = spectral radius of diag(1+s)^{-1}N is ≥ 1; take θ = 1/ρ and z ≥ 0 its Perron vector: the bracket is z_i² and the sum is positive.
If K' is a nonsingular M-matrix and the matrix in (N) is not ≽ 0, then with A = diag(a) K'ᵀAK' - A is not ≽ 0 (it is diag(x) times that matrix times diag(x)). So B = A^{1/2}K'^{-1}A^{-1/2} ≥ 0 has norm > 1, with a top right singular vector y ≥ 0. Take θ = 1, z = A^{-1/2}By: Σa_iz_i² = |By|² > |y|² = Σa_i(K'z)_i².
With breeding age 3 the prescribed births define the shares S_i of the cohort born at t by S_i(t) = x_iE_ie^{σ_i(t+3)}/b_i(t) = E_i(1+O(ε)) ∈ (0,1). The history may be the cycle itself or the constant x: put b = x for t ≤ 0 and the cycle for t > 0. The shares are again E_i(1+O(ε)), and the transient changes the total yield by O(1).
(b) Let V_i, R_i be the root mean squares of v_i and of the linear part of σ_i. Then R_i ≥ (K'V)_i, K'^{-1} ≥ 0 gives V ≤ K'^{-1}R, and the norm of B is ≤ 1, so Σ_i a_iV_i² ≤ Σ_i a_iR_i².
(c) The norm of B is ≤ 1, so the spectral radius of K'^{-1} ≥ 0 is ≤ 1; for a nonsingular M-matrix K' this is 1 over its smallest real eigenvalue. So K' - I = H diag(x) is an M-matrix, and hence H. ∎

(D) implies (N): for a Z-matrix H and w > 0, (D) makes all principal minors of H nonnegative, so H is an M-matrix, and K = H + diag(1/x) is a nonsingular one. (D) and (N) differ by the term Hᵀdiag(wx)H. The gap closes for one species (Theorem 3) and for weak growth (Theorem 4, up to the semidefinite boundary). In the Lotka-Volterra equations the extra term is absent (Theorem 5).

## 3. Theorem 3 (one species, exact and global)
Standard case, n = 1, price p > 0, r > 0, q > c (net effect of other cohorts c = p₁₁-m₁₁, gross g = p₁₁+m₁₁). The best constant cull is interior and unique. No time-varying admissible cull has a larger average yield, for any timing, **if and only if q ≥ g**. If q < g, a two-year pulse has a strictly larger yield for some timing.
*Proof.* Y(x) = p x(1-e^{(q-c)x-r}) is maximal at a unique x > 0 with 0 < E < 1. Let h = q-g. The first-order condition is (F) with equality, and α = κ = p satisfies (L) with equality. (D) is wh ≥ 0. (N) is 1+xh > 0 and h(2+xh) ≥ 0, i.e. h ≥ 0. ∎
So competition within a cohort favours a constant stock, effects between cohorts, burdens and gains alike, favour fluctuating stocks, and equality is the switch. Example: q = 0.5, burden 1 at lag 1, breeding age 2, price 1, r = 1.5+log 2.5: the best equilibrium yield is 0.6 per year, with S = 0.4. Keeping only every second year class (b = 3, 0, 3, 0, ...) gives 0.9, with the same share S = 0.4 in the classes that are present. The equilibrium is unstable here, so the gain comes from the cycle and not from a change of the share. With breeding age 3, a true pulse of the cull around x = 1 (births 1.1, 0.9) gives 0.6015.

## 4. Theorem 4 (webs with weak growth, exact up to the boundary)
Standard case, prices p_i > 0, r = ερ. Assume Q = sym(diag(p)M̂) is positive definite and that x̃ = ½Q^{-1}diag(p)ρ satisfies x̃ > 0 and ρ - M̂x̃ > 0. There is ε₀ > 0, depending on ρ, p, q, P, M, such that for 0 < ε < ε₀:
- if sym(diag(p)H) is positive definite, no time-varying cull has a larger yield than the best constant cull, for any timing;
- if sym(diag(p)H) has a negative eigenvalue, a two-year pulse is strictly better for some timing.

If sym(diag(p)H) is singular and positive semidefinite, the first order in ε does not decide.

*Proof.* Constants satisfy x ≥ 0 and (M̂x)_i ≤ r_i whenever x_i > 0, so xᵀQx ≤ εΣp_iρ_ix_i and x = εy with y in a fixed compact set. Y(εy)/ε² = Σp_iy_i(1-e^{ε(M̂y-ρ)_i})/ε → Σp_iy_i(ρ-M̂y)_i in C², strictly concave with unconstrained maximum x̃, which is interior. So for small ε the best constant cull is unique and interior, x(ε) = εx̃+o(ε), E_i → 1 and w → p. Definiteness is stable, so (D) holds in the first case. In the second, (N) fails since Hᵀdiag(wx)H = O(ε). ∎

*Size of the gain.* In the second case, with z and the lags 1 and 2 chosen as in Theorem 2 (a), if all species breed at age 4, the amplitude need not shrink with ε. For b = x(1±δz) with a small fixed δ, log S_i = (M̂x)_i - r_i + q_iu_i - λ_i = ε[(M̂x̃-ρ)_i + O(δ) + o(1)] < 0. The gain is -Σ_ip_i avg u_i(q_iu_i-λ_i) + O(ε³), which is of the same order ε² as the yield itself.

**Corollary 2 (harmless is necessary, not sufficient).** In the setting of Theorem 2 (standard case, yearly time, all prices positive, 0 < E_i < 1): if no small pulse beats the constant cull at x for any timing, then H is an M-matrix (the harmless criterion of Theorem A, boundary included). The converse fails: prices matter. Predator (species 2) and prey, q = 1, burden m = 0.5, gain 1, p = (1,4), r = ερ with ρ = (1.3,-0.475): x̃ = (1,0.2), all hypotheses hold, H is a nonsingular M-matrix (0.5 < 1) and r₂ < 0 (the predator needs the prey), but (0.5·1+1·4)² = 20.25 > 16 = 4p₁p₂, so for r = ερ with ε small, a two-year pulse beats the best constant cull for some timing (numerically, small pulses win up to ε about 0.64). At ε = 1 condition (N) holds, and small pulses lose.
In the other direction, if (D) holds strictly with w > 0, then H is a nonsingular M-matrix. By Theorem A every positive solution under the constant cull converges to x, provided that S_k has offspring weight o_k with 0 < o_k ≤ E_k for every species with x_k = 0 (a constant cull changes only r_i to r_i + log o_i, and φ_i).

## 5. Theorem 5 (Lotka-Volterra equations with lags, exact and global at an interior optimum)
x_i' = x_i(r_i - q_ix_i + Σ_j∫x_j(t-σ)[p_ijk⁺_ij - m_ijk⁻_ij]\(dσ) - e_i(t)), all lags bounded, effort e_i(t) ≥ 0 bounded, solutions x_i > 0 bounded, yield Σp_ie_ix_i, p > 0. Let x* > 0 be a best constant state with all efforts e* = r - M̂x* > 0.
(a) Without lags no effort e(t) ≥ 0 gives more than e* on any bounded solution.
(b) No effort does better than e* for any timing with the same totals **if and only if diag(p)H + Hᵀdiag(p) ≽ 0**.
*Proof.* ∫x_i' = O(1), so the average yield is the average of Σp_ix_i(r_i - q_ix_i + Λ_i).
(a) This is a quadratic function Y(x). An interior maximum forces its Hessian to be ≼ 0, so Y is concave, x* is its maximum over R^n, and the average is ≤ Y(x*).
(b) If: with u = x-x* the linear terms vanish by stationarity and the quadratic rest is -Σp_iu_i(q_iu_i-λ_i), estimated as in Theorem 1 (here with equality in place of e^y ≥ 1+y). Only if: some u has uᵀdiag(p)Hu < 0; replacing u by |u| does not increase the form, since the off-diagonal entries of H are ≤ 0, so take u ≥ 0. Prescribe x_i = x_i*+εu_i cos ωt, lags 2π/ω for gains and π/ω for burdens. The effort is e*+O(ε) > 0 and the average yield is Y* - ½ε²uᵀdiag(p)Hu > Y*. ∎
So in this model, if a best constant state exists, a cull that varies in time can win only through lags, or if some species is unculled or absent at that state. Whether it does win in the latter case is not decided here.

## 6. Pulses of finite size
**Proposition 6 (rotation of year classes).** Standard case, diag(q) - P a nonsingular M-matrix, yearly time, all species breed at age 2, gains have lag 2, burdens lag 1. Culling all odd year classes once and then holding the even ones constant yields ½Y*_P, where Y*_P is the best constant yield of the web without burdens (C replaced by P). So if Y*_P > 2Y*_C, where Y*_C is the best constant yield of the full web, constant culling is not optimal for every timing.
*Proof.* Y*_P exists because equilibria satisfy ((diag(q)-P)x)_i ≤ r_i on their support. With b = 0 in odd years no burden is ever felt in even years, and each even cohort meets the equation of the web P. ∎
After the first two years the shares are constant in this rotation. The gain is measured against the best equilibrium yield.
Numerical examples (`sim/culling_pairs.py`):
- Harmless pair, q = (1,1), species 1 gains 1.2 from species 2 and burdens it with 0.6 (product 0.72 < 1), p = (1,3), r = (4,2): best constant yield 2.282, rotation 2.576 (+13 %).
- (N) is not sufficient for a global statement: q = (1.4,1.6), species 1 gains 0.33 from and burdens 1.94 on species 2, p = (2.55,2.61), r = (4.66,5.67). The best constant cull is interior with yield 5.437 and (N) holds strictly, so all small pulses lose, but the two-year births (2.6,2.57), (0,0.21), with breeding age 2, gains at lag 2 and burdens at lag 1, yield 5.520. So at an interior best constant cull (N) is necessary but not sufficient for optimality for every timing, and (D) is sufficient. For n ≥ 2 at strong growth (D) is not necessary in general (example in [two-year-pulses.md](two-year-pulses.md)); for weak growth see Theorem 4.

## 7. Two species, chains
Let w₁, w₂ > 0 and g₁₂, g₂₁ > 0. With τ = w₁g₁₂/(w₂g₂₁), y = g₁₂g₂₁/(q₁q₂) and g_ii = 0, (D) reads **y (1+τ)²/(4τ) ≤ 1**. This is the harmless bound y ≤ 1 exactly when τ = 1 (the two links have equal value) and is stricter otherwise. For given w the signs of the links do not matter. They enter only through x and hence through w.
- *Predator without price.* If the best constant cull removes the predator (x₂ = 0), any κ₂ ≥ p₂ may be used as long as (F) holds for k = 2, i.e. κ₂(1-E₂) ≤ w₁x₁M̂₁₂. If some such κ₂ > 0 gives y(1+τ)²/(4τ) ≤ 1 with w₂ = κ₂E₂, E₂ = exp((M̂x)₂-r₂), and the prey satisfies (F) with equality, then no pulsed control of predator and prey yields more than permanent removal of the predator with the best constant cull of the prey.
- *Tree, browser, predator* (g_ii = 0, no direct link between tree and predator): with X_k = y_k(1+τ_k)²/(4τ_k) for the two links, (D) is X₁+X₂ ≤ 1, against y₁+y₂ ≤ 1 for harmlessness.

## 8. Constant effort in a cycling web, and equal mean mortality
**Proposition 7.** Let each species breed at one age, det M̂ ≠ 0, and let S_i(t) ∈ (0,1] be the share of a cohort that survives the cull before breeding, log S_i bounded. For solutions bounded and bounded away from 0, the averages of births converge to M̂^{-1}(r+ℓ) whenever the averages of log S_i converge to ℓ_i.
*Proof.* Take logarithms in (1): log b_i(t) - log b_i(t-T_i) + q_ib_i(t) - Λ_i(t) = r_i + log S_i(t-T_i). Average over [0,T]: the first difference and the shifts are O(1/T), so M̂⟨b⟩_T = r + ⟨log S⟩_T + O(1/T). ∎
- *Constant S:* if det M̂ ≠ 0, all species breed at one age and all births stay bounded away from 0, a web that cycles under constant shares has exactly the average yield of its (possibly unstable) equilibrium at the same shares. The condition is needed: in the example of Section 3 the cycle 3, 0, 3, 0 at S = 0.4 yields 0.9 against 0.6. For positive solutions with several breeding ages, or with year classes that decline to 0, and det M̂ ≠ 0, every limit point of the average yield differs from the equilibrium yield by Σ_i y_i(M̂^{-1}J)_i with some J ≥ 0 ([coexistence.md](coexistence.md), Theorem 1), y_i the yield per recruit; for a single species with q > c this is ≥ 0. For year classes that are missing from the start J can have either sign.
- *Equal mean log survival:* average births are the same for every schedule, for all schedules and solutions as in Proposition 7, so a pulsed cull changes the yield only through the escapement: it yields more than the constant cull with shares e^{ℓ_i} (which need not be the best constant cull) if and only if Σp_i avg(b_iS_i) < Σp_ie^{ℓ_i}avg(b_i), for the same solutions. Since avg S_i ≥ e^{ℓ_i} (Jensen), this needs hard culls on large cohorts, and a covariance of b_i and S_i that is negative enough to outweigh the variation of S_i.

## 9. Not covered
Culls that hit classes which still act; fertility pressures that depend on the age of mothers when a species breeds at several ages; other contest curves; the exact global condition between (D) and (N) for n ≥ 2 at strong growth, outside the cases settled in [two-year-pulses.md](two-year-pulses.md), [all-webs.md](all-webs.md), [food-species.md](food-species.md) and [several-ages.md](several-ages.md); costs of effort.
