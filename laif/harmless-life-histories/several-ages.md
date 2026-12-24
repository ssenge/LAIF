# When is constant culling optimal for every timing? Species that breed at several ages

This page continues [culling.md](culling.md) and [all-webs.md](all-webs.md) and uses their model and notation. Overview: [README.md](README.md). Numbers in brackets refer to its reference list.

## Results in words

The question of [culling.md](culling.md) is whether a cull that varies in time can have a larger long-run average yield than the best constant cull at its equilibrium, for some timing of the interactions. The two-year tests of [two-year-pulses.md](two-year-pulses.md) and [all-webs.md](all-webs.md) are for species that breed at one age. Here species may breed at several ages, as deer or trees do. The share of its lifetime births that a species has at each age is fixed. "Every timing" means every distribution of the lags of the interactions for which the culls considered hit no animal that still acts on others or on its own cohorts. The contest is linear, births are bounded, the effects on a species do not depend on the age of the mother, prices may depend on the age at the cull, and there are no costs.

A cohort can be culled before, between or after its breedings. The best yield per recruit is a concave, piecewise linear function of the offspring that the cohort leaves. Its corners (kinks) belong to culls that take every animal at one point of life.

- **Two-year bound (Theorem 1).** The bound by births in two alternating years holds for any number of species and any breeding ages if the gains are not too strong compared with the self-limitations (condition (B) of [all-webs.md](all-webs.md)), with a price and a shadow price of offspring for each species. It is exact under the conditions of Theorem 2, among them that all breeding ages in use are even.
- **Converse (Theorem 3).** In yearly time, with lags of one and two years allowed, and at a constant cull away from the kinks that satisfies the first-order conditions, the local condition of [culling.md](culling.md) stays necessary whatever the fixed breeding ages: if it fails, some timing and some small periodic cull yield more than the constant cull. The winning period may be long and odd, since period two need not be possible.
- **One species away from the corners (Theorem 4 (a), (b)).** Let limitation within a cohort be above the net effect between cohorts, and let the best constant yield be positive. If limitation within a cohort is at least the gross effect between cohorts, q ≥ g, constant culling is optimal for every timing. The converse holds in yearly time, with lags of one and two years allowed, if the best constant cull lies strictly between two neighbouring corners of the curve, its two ends counted as corners: if q < g, some timing and some small periodic cull yield more. The breeding ages do not matter.
- **One species at a kink after the first breeding (Theorem 4 (c), (d)).** Suppose that the best constant cull takes every animal just after its first breeding. Then no cull whose births stay in an explicit window around the constant births yields more, however strong the effects between cohorts. Outside the window this can fail: if q < g, the first breeding age is even and lags of one and two years are allowed, keeping every second year class empty yields more for some timing.
- **A case in which constant culling is best although q < g (Theorem 5).** For one species that burdens its own cohorts, breeds first at age 1 and keeps its price through this breeding, two explicit inequalities guarantee that no cull and no history yield more than the best constant cull. In the example below pulses win if the same animals lose value at the first breeding.

Status: Proof.paper; the numbers of the examples: Empirical.computed. Script: `sim/several_ages.py`.

Relation to known results. In age-structured fisheries without interactions, pulse and periodic fishing can be better than constant fishing when the gear or the prescribed sizes limit the choice of ages [28, 34]. Here the cull may select ages, and the reason for pulses is the interaction between cohorts and species. The contribution here is, to our knowledge, the comparison for all timings of the interactions at fixed breeding ages, and the role of the kinks.

## Setting

Model, admissible culls, (C1), (C2), J, (L), Y\* as in culling.md, Section 0; M̂ = diag(q) - C, H = diag(q) - G, C = P - M, G = P + M. All maternity schedules φ_i are fixed; in yearly time the breeding ages lie in {1,...,A}. "Timing" means the lag distributions of the interactions allowed by (C1).

**Yield per recruit.** A cohort of species i is killed at some allowed point c (or never). Let o_i(c) = φ_i(breedings before c), π_i(c) = value (0 if never killed), and let ĝ_i on [min o_i(c), 1] be the least concave majorant of the points (o_i(c), π_i(c)). Every S is a mixture of kill points, so ĝ_i(o) is exactly the best yield per recruit for offspring weight o. The set of allowed kill points is fixed first, and "every timing" means all lags for which (C1) allows these points. We assume that the best price between two consecutive breedings is attained. (L) says ĝ_i(o) ≤ α_i - κ_i o. So the yield is concave piecewise linear in the offspring supplied. o_i(c) is nondecreasing in c. A **kink** is an interior vertex of ĝ_i.

## Theorem 1 (two-year bound for every maternity schedule; webs)
Assume (B) of all-webs.md (spectral radius of diag(q)^{-1}P below 1). Let α_i, κ_i > 0 satisfy (L), and

 Φ_{α,κ}(x) = ½ Σ_{t=0,1} Σ_i x_i(t)(α_i - κ_iE_i(t)),  E_i(t) = exp(q_ix_i(t) - r_i - Σ_jP_ijx_j(t) + Σ_jM_ijx_j(t+1)).

Then V(α,κ) = max_{x≥0} Φ_{α,κ} is finite and J ≤ V(α,κ) for every timing, admissible cull and bounded solution. Hence constant culling is optimal for every timing if V(α,κ) = Y\* for one such pair.

*Proof.* Let s_i(t) = b_i(t)e^{q_ib_i(t)-Λ_i(t)-r_i} be the offspring weight needed. By (1) of culling.md, ∫\_0^T s_i = ∫\_0^T b_i o_i dt + O(1), because lags are at most A. With (L), ∫\_0^T yield ≤ ∫\_0^T Σ_i(α_ib_i - κ_is_i)dt + O(1). Now κ_ie^{-r_i} = α_ie^{-r̃_i} with r̃_i = r_i + log(α_i/κ_i). So the right side is the relaxed integral of all-webs.md, Step 1, for the web with prices α_i and growth r̃_i. Steps 1 (from periodization on) to 7 there use only this integral, not that s_i ≤ b_i(·-T_i), and bound its average by the maximum of the two-year function of that web, which is Φ_{α,κ}. ∎

## Theorem 2 (exactness when the breeding ages in use are even)
Yearly time. Assume the hypotheses of Theorem 1, and for each i let kill points c_i < c_i' give equality in (L), with all breeding ages of i before c_i' even. Let the lags 1 (burdens) and 2 (gains) be allowed by (C1). If a maximizer x of Φ_{α,κ} has o_i(c_i) ≤ E_i(t) ≤ o_i(c_i') wherever x_i(t) > 0, then V(α,κ) is the exact supremum of J over timings and culls. So constant culling is optimal for every timing iff Φ_{α,κ} ≤ Y\*.

*Proof.* Cull the cohorts born in years ≡ t mod 2 by the mixture of c_i, c_i' with o = E_i(t). All its breeding is at even ages, so its offspring weight falls in years ≡ t. The supply in year t is x_i(t)E_i(t) = s_i(t), so the pulse solves (1). Equality in (L) makes its yield Φ_{α,κ}(x). ∎
(In continuous time it is enough that these ages are multiples of one d > 0: take births constant on [kd/2,(k+1)d/2), burdens at lag d/2, gains at lag d.)
If odd and even ages are both used, no cull keeps every second year class empty, since an odd age moves offspring from the even to the odd years. (Other patterns can persist: with ages 3 and 6, two of three year classes can stay empty.)

## Theorem 3 (converse for every maternity schedule; webs)
Yearly time, lags 1 and 2 allowed. Let x > 0, and let S_i = (1-θ_i)·[kill at c_i] + θ_i·[kill at c_i'], 0 < θ_i < 1, o_i(c_i) < o_i(c_i'), have offspring weight E_i = exp((M̂x)_i - r_i), with equality in (L) at both points, κ_i > 0. Put w_i = κ_iE_i, let Y(x) = Σ_ix_i(α_i - w_i) be the yield of this constant cull, and assume α_k - w_k = Σ_iw_ix_iM̂_ik for all k. Let (N) be the condition of culling.md, Theorem 2, with this w.
(a) If (N) fails, some timing and some small periodic cull yield strictly more than the constant cull at x, whatever the maternity schedules.
(b) If (N) holds strictly, all periodic births b ≠ x close enough to x yield less than Y(x), for every timing.

*Proof.* With mixtures of c_i and c_i' the yield is exactly the average of Σ(α_ib_i - κ_is_i); for other culls it is at most that. As in culling.md (2), with a_i = w_ix_i, v_i = log(b_i/x_i), u_i = b_i - x_i, λ_i = Λ_i - (Cx)_i, σ_i = q_iu_i - λ_i + v_i, ϕ(y) = e^y-1-y (a function, not a breeding schedule φ_i),

 average of Σ(α_ib_i - κ_is_i) = Y(x) + average of Σa_i[ϕ(v_i) - ϕ(σ_i)].  (*)

(b) follows from (*) by the proof of Theorem 2 (b) there.
(a) That proof gives z ≥ 0 and θ ∈ [0,1] with Σa_i{z_i² - [(1+q_ix_i)z_i - θΣ_jg_ijx_jz_j]²} > 0. Give gains the mass (1+θ)/2 at lag 2 and (1-θ)/2 at lag 1, and burdens the reverse. At frequency ω the multipliers of gains and of minus the burdens tend to θ as ω → π. So for ω near π

 Σa_i{z_i² - |(1+q_ix_i)z_i - Σ_jĈ_ij(ω)x_jz_j|²} > 0,  (**)

where Ĉ(ω) is the transform of the net effects. Let ψ_i(a) = φ_i(a) for the breeding ages a between c_i and c_i'. Its total is o_i(c_i') - o_i(c_i) > 0, so the polynomial Σ_aψ_i(a)ζ^a is not zero at ζ = 1 and has finitely many zeros. Take a prime N > 2 larger than the order of every zero that is a root of unity, for every i, and so large that (\*\*) holds for ω = π(1-1/N) = 2π((N-1)/2)/N. No N-th root of unity is a zero.
Prescribe b_i(t) = x_i(1+εz_i cos ωt), which has period N. By (\*) the relaxed yield exceeds Y(x) by ¼ε² times the left side of (\*\*), up to O(ε³). It remains to find shares θ_i(t) ∈ (0,1), for the cohort born at t, with

 Σ_aφ_i(a)b_i(t-a)1{a before c_i} + Σ_aψ_i(a)b_i(t-a)θ_i(t-a) = s_i(t) for all t mod N.

In the unknowns b_iθ_i this is a circulant system on Z/N with eigenvalues Σ_aψ_i(a)e^{-2πika/N} ≠ 0. So the solution is unique and continuous in ε, and equals x_iθ_i at ε = 0. For small ε all shares are in (0,1). With the cycle as history the births are the cycle, and the yield is the relaxed one. ∎

*Remark.* Period two itself need not work: if a species breeds at ages 2 and 3 with weights ½ and ½, and c_i lies before and c_i' after both breedings, the system is singular for N = 2, and the proof uses an odd period.

## Theorem 4 (one species: maternity does not matter, except at kinks and ends of ĝ)
One species, q > c = P - M, g = P + M. Let x > 0 maximize xĝ(E(x)), E(x) = e^{(q-c)x-r}, over the x with E(x) in the domain of ĝ, and let y\* = ĝ(E) > 0, Y\* = xy\*.
(a) If q ≥ g, constant culling is optimal for every maternity schedule, every timing and all prices π(·).
(b) Let E lie in the interior of a linear piece of ĝ. Yearly time, lags 1 and 2 allowed. Then constant culling is optimal for every timing **if and only if q ≥ g**. (For P = 0 and only lag 1 allowed, the same holds if x(g-q) < 2.)
(c) Let T be the first breeding age, E = φ(T) < 1, and let ĝ have a kink at E, with slope -κ₋ to the left and -κ₊ to the right, 0 ≤ κ₋ < κ₊. Put β = y\*/(q-c). Then for every g, every timing and every admissible cull, every bounded solution whose births eventually stay in the window

  **β/(κ₊E) ≤ b(t) ≤ β/(κ₋E)**  (no upper limit if κ₋ = 0)

has J ≤ Y\*. The same holds with 0 in place of κ₋ if κ₋ < 0 (the price rises at the first breeding), or if no kill before the breeding at T is allowed, so that E is the left end of the domain of ĝ. The window contains x, in its interior if κ₋ < κ\* < κ₊, where κ\* = β/(xE). So in the latter case no cull whose births stay close to x wins, however strong the effects between cohorts. This is a statement about births, not about shares or histories: if the constant cull is unstable, a small disturbance can lead out of the window, and the yield can then exceed Y\*, as on the cycle in (d).
(d) In (c), yearly time, let T be even, the lags 1 and 2 allowed, and q < g. Then for some timing the same constant shares, with every second year class empty, yield strictly more than Y\*.

*Proof.* (a) One-sided derivatives at the maximizer give κ > 0 with -κ a supergradient of ĝ at E and y\* = κxE(q-c): at an interior vertex κ₋ ≤ κ\* ≤ κ₊, at the right end of the domain κ\* ≥ κ₋, at the left end κ\* ≤ κ₊. With α = y\* + κE, (L) holds with equality for the best schedule, and (F) holds. As (D) is wH ≥ 0, i.e. q ≥ g, Theorem 1 of culling.md applies; it allows any φ.
(b) y\* > 0 and q > c give κ > 0. If q < g, (N) fails: with h = q-g it asks for 1+xh > 0 and h(2+xh) ≥ 0. Use Theorem 3. For P = 0 and lag 1 only, take θ = 1: (**) with z = 1 is |1+xh| < 1 in the limit, true for -2 < xh < 0.
(c) *Accounts of a cohort.* Let S(T) be its share left to breed at T, and ρ its offspring weight from later ages. Then its yield is at most y\* + κ₋E(1-S(T)) - κ₊ρ. This is linear in S, so check kill points: before breeding at T, o = 0 and π ≤ ĝ(0) = y\* + κ₋E; later (or never), o = E+ρ and π ≤ y\* - κ₊ρ by concavity. If κ₋ < 0, or if S(T) = 1 for every allowed cull, the bound holds with 0 in place of κ₋, and so does the rest of the proof (κ₊ ≥ κ\* > 0 by maximality).
In year t let u(t) = Eb(t-T)S_{t-T}(T) be the supply from age T and R(t) ≥ 0 the rest, so s = u + R, u ≤ Eb(t-T). Summing over cohorts and moving terms by at most A years,

 Σ_t yield ≤ Σ_t [y\*b(t-T) + κ₋(Eb(t-T) - u(t)) - κ₊R(t)] + O(1).

Put o(t) = s(t)/b(t-T). If o ≤ E the last two terms are ≤ -κ₋b(t-T)(o-E), since κ₋ < κ₊. If o ≥ E then R ≥ s - Eb(t-T), and they equal κ₋(Eb(t-T) - s) - (κ₊-κ₋)R ≤ -κ₊b(t-T)(o-E).
The births stay above a positive constant, so the logarithm of the renewal equation can be averaged. Write ⟨·⟩ for the average over the years up to a horizon that tends to infinity: log b(t) + qb(t) - Λ(t) = r + log o(t) + log b(t-T) gives (q-c)⟨b⟩ = r + ⟨log o⟩ = (q-c)x + ⟨log(o/E)⟩, up to o(1). So y\*⟨b⟩ = Y\* + β⟨log(o/E)⟩, and

 ⟨yield⟩ ≤ Y\* + ⟨β log(o/E) - κ_±b(t-T)(o-E)⟩ + o(1),  κ_± = κ₊ if o ≥ E, κ₋ if o < E.

By log(o/E) ≤ (o-E)/E the bracket is at most (o-E)(β/E - κ_±b(t-T)), which is ≤ 0 in the window. Maximality of x gives κ₋ ≤ κ\* ≤ κ₊, so x = β/(κ\*E) is in the window. In continuous time replace sums by integrals.
(d) The best constant schedule kills all animals just after breeding at T. Choose P' ∈ [0,P] with P' < q and 2(q-P') < q-c. (If P < q take P' = P: 2(q-P) < q-P+M is q < g. If P ≥ q take P' < q close to q.) Give gains the mass P' at lag 2 and P-P' at lag 1, burdens lag 1. The births z = (r+log E)/(q-P') in even years and 0 in odd years solve (1), because T is even and all offspring are born at age T. The average yield is ½zy\* > y\*(r+log E)/(q-c) = Y\*. ∎

## Theorem 5 (a kink can make constant culling globally optimal although q < g)
Yearly time, one species that burdens its own cohorts with total m > 0, no gains. It breeds at age 1 with weight E < 1 and at any later ages with total weight 1-E. An animal is worth at most 1 before breeding at age 1 and exactly 1 just after it, and the later kill points (never killed: o = 1, π = 0) satisfy π(c) ≤ 1 - κ₊(o(c)-E), κ₊ > 0. Killing just after breeding at age 1 is among the allowed kill points, so by (C1) all burdens have lag 1. Put x = (r+log E)/(q+m), β = 1/(q+m), l = β/(κ₊E), B = r/q, and assume

 (i) 0 < l ≤ x,  (ii) E e^r B e^{-mB} > l e^{ql}.

Then every admissible cull and every history have J ≤ x, and killing everything after the first breeding, with births x, yields x. (Here (C1) leaves only one timing, lag 1.)

*Proof.* By the accounts in (c) (y\* = 1, κ₋ = 0, T = 1) the total yield is at most Σ_t[b - κ₊(s-Eb)⁺] + O(1), where b = b(t), s = s(t+1), b' = b(t+1), b'e^{qb'} = e^{r-mb}s. Since b(t)e^{qb(t)} ≤ e^r max_{a≤A} b(t-a), L = limsup b satisfies Le^{qL} ≤ e^rL, so L ≤ B. Hence b ≤ B+δ eventually, with δ > 0 so small that (ii) holds for B+δ as well. Put

 W(b) = β(log b + qb) + β(log(l/b))⁺, W(0) = β log l. W is continuous and bounded on [0,B+δ].

*Claim:* b - κ₊(s-Eb)⁺ + W(b') - W(b) ≤ x for 0 ≤ b ≤ B+δ, s ≥ 0. Summing over t gives J ≤ x.
Both sides are continuous in (b,s), so let b, s > 0, o = s/b. From log b' + qb' = r + log o + log b - mb, the claim reads

 D(b,o) := β log(o/E) - κ₊b(o-E)⁺ ≤ ω(b) - ω(b'),  ω(b) = β(log(l/b))⁺.  (3)

*Two facts.* (I) If b, b' ≤ l, then log b' - log b = (q+m)x - qb' - mb + log(o/E) ≥ log(o/E), by l ≤ x. (II) If l ≤ b ≤ B+δ and o ≥ E, then b' ≥ l; if o < E, then b' ≥ l·o/E. Indeed for o = E, b'e^{qb'} = Ee^r be^{-mb}. The function be^{-mb} is increasing, then decreasing, so its minimum on [l,B+δ] is at an end. At l it gives Ee^rle^{-ml} ≥ le^{ql} by (i), and at B+δ use (ii). b' increases with o; and for o < E, b' decreases while b'e^{qb'} is proportional to o, so b' falls at most by the factor o/E.
*Case b < l, b' ≤ l:* D ≤ β log(o/E) ≤ β(log b' - log b) = ω(b) - ω(b').
*Case b < l, b' > l:* the maximum over o ≥ E of D is at o = β/(κ₊b) = El/b, with value β(log(l/b) - 1 + b/l) ≤ β log(l/b) = ω(b); for o < E, D < 0.
*Case b ≥ l, o ≥ E:* D ≤ β(o-E)/E - κ₊b(o-E) ≤ 0 since b ≥ l, and ω(b) = ω(b') = 0.
*Case b ≥ l, o < E:* ω(b') ≤ β log(E/o) = -D by (II), and ω(b) = 0. ∎

**Example for Theorem 5.** q = 1, m = 1.5, r = 2, maternity weights 0.6 and 0.4 at ages 1 and 2.
- *Price 1 until just after the first breeding, 0 after the second* (κ₊ = 2.5). Then l = 4/15 ≤ x = (2+log 0.6)/2.5 = 0.59567, and (ii) reads 1.2e^{-1} = 0.4415 > (4/15)e^{4/15} = 0.3482. Constant culling is globally optimal with yield 0.59567, although g/q = 1.5.
- *The same animals, but worth at most 0.4 after the first breeding.* Then ĝ(o) = 1-o. The best constant cull is interior, with yield 0.26434, x(g-q) < 2, and by Theorem 4 (b) a small pulse wins.
- *Breeding once, at age 1 with weight 1, worth 1 before and 0 after.* The best constant yield is the same 0.26434, and the two-year births 0.285, 0.687 (shares left to breed 0.2092 and 0.9944) yield 0.2724.

So with the same q, m and r, the price after the first breeding decides whether pulses pay.

**Example for Theorem 4 (c), (d): a cull that leaves the window.** q = 1, gain 0.4 at lag 2, burden 1.2 at lag 1, r = 2.5, breeding at age 2 with weight 0.6 and later with weight 0.4, price 1 up to just after age 2 and 0 at the end (κ₋ = 0, κ₊ = 2.5). The best constant cull takes every animal just after age 2 and yields Y\* = 1.105. It is unstable: from births 0.1 % above and below the constant in alternate years, the same shares lead to births 3.315 and 0 in alternate years, with yield 1.658.

## Scope

Theorem 1 is a corollary of [all-webs.md](all-webs.md), and Theorem 4 (a) follows from Theorem 1 of [culling.md](culling.md).

Not covered: for q < g, best constant culls at an end of the domain of ĝ, outside Theorems 4 (c), (d) and 5, and kinks at vertices reached after two or more breedings (then log Σ_aφ(a)b(t-a) is not linear in the logs, and Jensen's inequality goes the wrong way for the bound in (c)); in (d), odd T; the exact supremum when odd and even ages are both used, outside Theorems 4 (a) and 5; fertility pressures depending on the mother's age.
