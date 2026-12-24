# Holding a best cull: a rule that reaches the target, and the average under fixed shares

This page continues [culling.md](culling.md) and [all-webs.md](all-webs.md) and uses their model. Overview: [README.md](README.md). Numbers in brackets refer to its reference list.

## Results in words

The pages [two-year-pulses.md](two-year-pulses.md) and [all-webs.md](all-webs.md) find culls with the largest long-run average yield, constant ones or pulses with period two. Such a cull is a solution of the model that may be unstable, and a population seldom starts on it. This page asks whether the yield is still obtained from other starts. The setting is yearly time, n species that each breed at one age, linear contest within a year class, exponential effects of earlier year classes (gains and burdens), and gains that are not too strong compared with the self-limitations (condition (B) below).

- **A rule that reaches the target (Theorem 1).** Leave as many parents as are needed to produce the target births under the interactions of the year; if there are fewer animals, cull none. For every timing of the interactions, and for every periodic target in which no share left to breed exceeds one, the births converge to the target from exactly those starts in which the year classes used by the target are present. If every share is below one by a fixed factor, the target is reached exactly after a finite number of years with an explicit bound.
- **Errors do not accumulate (Theorems 1 and 2).** If every share is below one by a fixed factor, then under small errors in applying the rule and small random changes of the births, the births come within a distance of the target proportional to the errors after finitely many years, and stay there. If the target satisfies the first-order conditions, the average loss from errors in applying the rule is of second order.
- **Fixed shares (Theorem 3).** Suppose that the target is a best pulse of [all-webs.md](all-webs.md) with shares of at most one, for the timing given there, or a best constant cull, for any timing. Then repeating its shares, with no reaction to the state, and culling completely the year classes it does not use, already gives at least its average yield in the long run, from every start in which the year classes used are present, whether or not the target is stable. For the best pulse, with the timing for which it is exact, the average is exactly the largest possible one.

Theorem 3 is about averages only. The births need not approach the target (when they do is treated in [best-culls-attract.md](best-culls-attract.md)), and they can fall to levels at which a real population would be lost. It assumes exact shares and no random changes. The rule needs the parameters, the recent births and the effects on this year's births.

Status: Proof.paper; the numbers of the examples: Empirical.computed. Script: `sim/holding.py`.

Relation to known results. Policies that leave a fixed number of parents are classical for single stocks [27]. Steering interacting stocks to a target state within a chosen time is studied in [35], and stabilization of structured populations by moving the state towards a target in [36]. That a population that persists under constant shares averages its equilibrium is a known property of exponential models, see also Section 8 of [culling.md](culling.md). The contribution here is, to our knowledge, the exact set of starts, the explicit bounds for webs with year classes for every timing, and the average under fixed shares without persistence or stability.

## 0. Setting

Model of [all-webs.md](all-webs.md), yearly time. n species, breeding ages T_i ≥ 1, all lags in {1,...,A}, T_i ≤ A, q_i > 0, P_ij, M_ij ≥ 0
(i = j allowed), prices p_i > 0, k^±_ij probability measures on {1,...,A}, h_i(b) = b e^{q_i b}. With s_i(t) animals left to breed at t,

  h_i(b_i(t)) = s_i(t) e^{r_i - L_i(t)},  0 ≤ s_i(t) ≤ b_i(t-T_i),  L_i(t) = Σ_j [M_ij (k⁻_ij * b_j)(t) - P_ij (k⁺_ij * b_j)(t)].  (1)

The yield is counted when animals are culled: p_i(b_i(t-T_i) - s_i(t)) in year t. L_i(t) depends only on births before t. (C1) holds as in [all-webs.md](all-webs.md). Q = diag(q). Φ, V, Y and Y\* are defined in the sections "Setting" and "Results" of that page, and J, the upper limit of the average yield, in Section 0 of [culling.md](culling.md).
The history is b(s) ≥ 0, -A ≤ s < 0. **(B)**: the spectral radius of Q⁻¹P is < 1. Then Q-P and all its principal submatrices are nonsingular
M-matrices and (Q-P)⁻¹ ≥ 0. (B) holds automatically if the gain graph has no directed cycle, in particular if P = 0.

**Target.** Bounded births y_i(t) ≥ 0, t ≥ -A, that solve (1) for t ≥ 0 with parents ŝ_i(t) ≤ y_i(t-T_i). L\*_i is L_i for the births y. If y_i(t) > 0,
then y_i(t-T_i) > 0 and E_i(t) = ŝ_i(t)/y_i(t-T_i) ∈ (0,1] is the share left to breed. Put λ_i = inf{-log E_i(t): t ≥ 0, y_i(t) > 0} ≥ 0 (the slack), with λ_i = ∞ and n_i = 0 below if y_i(t) = 0 for all t ≥ 0. "Steered to y" means b(t) - y(t) → 0.
Examples: constant culls (y = x, E_i ≤ 1), two-year pulses, any other admissible periodic solution, any timing.

**Rule.**  s_i(t) = min( b_i(t-T_i), c_i h_i(y_i(t)) e^{L_i(t)} ),  c_i = e^{-r_i}.  (R)
In words: leave the number of parents that gives the target births under the interactions just observed; if there are fewer animals, cull none.
If y_i(t) = 0, all are culled. So under (R)  b_i(t) = min( y_i(t), births without a cull in year t ).

**Errors.** Let the second entry of the minimum in (R) be multiplied by e^{η_i(t)} (errors of parameters or of the census in computing the rule)
and the right side of (1) by e^{ξ_i(t)} (random births), |η_i(t)| + |ξ_i(t)| ≤ ε. ε = 0 is the exact rule. Put

  G_i = 1 + Σ_j (P_ij + M_ij)/q_j,  μ_i = λ_i - ε(1 + G_i).

**Good starts.** b_i(s) > 0 for all s ∈ [-T_i,0) with y_i(s+T_i) > 0. ("The year classes that are used are present." Other classes may be present or not.)
Year t is *off target* for i if y_i(t) > 0 and (log(y_i(t)/b_i(t)) > ε or q_i(y_i(t)-b_i(t)) > ε). For ε = 0 this means b_i(t) < y_i(t).

Constants of the start: with z⁺ = max(z,0),

  C_i = Σ\_{s=-T_i}^{-1} (log(y_i(s)/b_i(s)) - ε)⁺ [only s with y_i(s+T_i) > 0] +

  Σ_j P_ij Σ\_{s=-A}^{-1} (y_j(s) - b_j(s) - ε/q_j)⁺ + Σ_j M_ij Σ\_{s=-A}^{-1} (b_j(s) - y_j(s) - ε/q_j)⁺.

## 1. The rule

**Theorem 1.** Assume (B), μ_i ≥ 0 for all i, and a good start. Then under (R), for every timing:
(a) b_i(t) ≤ y_i(t) + ε/q_i for all t ≥ 0, and Σ\_{t≥0} (y_i(t) - b_i(t) - ε/q_i)⁺ ≤ [(Q-P)⁻¹C]\_i.
(b) If μ_i > 0, species i is off target in at most  n_i := [Q(Q-P)⁻¹C]\_i / μ_i  years.
(c) If all μ_i > 0, all species are on target in all years t ≥ A Σ_i n_i. For ε = 0: b = y exactly from then on.
(d) If ε = 0 and y is periodic (all λ_i ≥ 0 allowed, also λ_i = 0), then b(t) - y(t) → 0, and the average yield is that of the target.
(e) *Exact basin.* If ε = 0 and y is periodic, a start is steered to y by some cull if and only if it is good.

No separate condition on growth from small numbers is needed: (B) and E ≤ 1 are enough.

*Proof.* Let y_i(t) > 0, t ≥ 0. Good starts give b_i(t) > 0 by induction. Write v = log(y_i/b_i), u_i = y_i - b_i (same sign). There are two cases.
*Capped:* s_i(t) is the second entry of the minimum. Then h_i(b_i(t)) = h_i(y_i(t))e^{η+ξ}, so v(t) + q_iu_i(t) = -(η+ξ), |v(t)| ≤ ε, q_i|u_i(t)| ≤ ε: on target.
*Starved:* s_i(t) = b_i(t-T_i) < c_ih_i(y_i(t))e^{L_i(t)+η}. Then h_i(b_i(t)) < h_i(y_i(t))e^{η+ξ}, so again v(t) + q_iu_i(t) ≥ -ε. This proves the first part of (a).
Dividing the logarithms of (1) for b and y gives, when starved,

  v(t) + q_iu_i(t) = v(t-T_i) + log E_i(t) + L_i(t) - L\*_i(t) - ξ_i(t).  (2)

Put w_i = (v-ε)⁺ and z_j = (u_j - ε/q_j)⁺ (w_i(t) = 0 if y_i(t) = 0, and for s < 0 also w_i(s) = 0 if y_i(s+T_i) = 0), and o_j = (b_j - y_j - ε/q_j)⁺, which vanishes for t ≥ 0. Then
L_i - L\*_i ≤ Σ_j [P_ij k⁺_ij\*(z_j + ε/q_j) + M_ij k⁻_ij\*(o_j + ε/q_j)]. Claim: with 1_i(t) = 1 if i is off target at t, else 0,

  w_i(t) - w_i(t-T_i) + q_iz_i(t) + μ_i1_i(t) ≤ Σ_j [P_ij k⁺_ij\*z_j + M_ij k⁻_ij\*o_j]\(t)  for all t ≥ 0.  (3)

On target (or y_i(t) = 0): w_i(t) = z_i(t) = 0 and the left side is ≤ 0. Off target: the year is starved and v(t), u_i(t) > 0, so w_i + q_iz_i ≤ v + q_iu_i,
and (2) with v(t-T_i) ≤ w_i(t-T_i) + ε and |ξ| ≤ ε gives (3), since λ_i - 2ε - ε(G_i-1) = μ_i. (For t < T_i, w_i(t-T_i) is a term of C_i.)

**Sum (3) over t = 0,...,N.** The w-terms telescope: their sum is ≥ -Σ\_{s=-T_i}^{-1}w_i(s) (each lineage s, s+T_i, s+2T_i, ... separately; if y_i becomes 0 on it, w_i stays 0).
Kernels have mass one, so Σ\_{t=0}^N (k\*z_j)(t) ≤ Σ\_{s=-A}^{N} z_j(s), and the same for o_j. With U_i(N) = Σ\_{t=0}^N z_i(t) and n_i(N) the number of off-target years up to N,

  q_iU_i(N) + μ_in_i(N) ≤ C_i + Σ_j P_ijU_j(N).  (4)

So (Q-P)U(N) ≤ C, U(N) ≤ (Q-P)⁻¹C for all N, which is (a). Then μ_in_i ≤ [C + P(Q-P)⁻¹C]\_i = [Q(Q-P)⁻¹C]\_i, which is (b).

(c) Suppose no species is off target in A consecutive years t-A,...,t-1 ≥ 0. If year t were starved for i, the inequality that defines this case gives v(t-T_i) > -log E_i(t) - (L_i-L\*_i)(t) - η
≥ λ_i - ε(G_i - 1) - ε = μ_i + ε > ε, but v(t-T_i) ≤ ε. So all species are on target in year t and, by induction, for ever. Hence between two off-target years, and before the first,
there are fewer than A years on target, and the last off-target year is at most A Σn_i - 1. For ε = 0, starved or capped, on target means b = y.
(d) By (a) Σ u_i < ∞, u_i ≥ 0. So b - y → 0, L - L\* → 0, hence s_i - ŝ_i → 0 by (1), and the yields converge.
(e) Good starts are steered to y by (d). If b_i(s) = 0 for an s with y_i(s+T_i) > 0, then b_i(s+mT_i) = 0 for all m ≥ 0 and every cull, while y_i(s+mT_i) > 0 for all
m ≥ 1 with s+mT_i ≡ s+T_i modulo the period of y. ∎

**Corollary 1 (V and Y\* are held).** Assume (B) and the timing in part (c) of the Theorem of [all-webs.md](all-webs.md). If a maximizer x of Φ has E_i(t) ≤ 1 where x_i(t) > 0,
the exact supremum V over all timings, culls and histories is attained by the rule (R) with target x from every start in which the classes used by x are present; if E_i(t) < 1 there,
b = x after at most A Σn_i years (A = 2). Likewise the best constant yield Y\* is held for every timing, from every start with all year classes of the species with x_i > 0 present, also if the equilibrium is unstable under constant shares.

**Corollary 2 (burdens only).** Let P = 0. Then every maximizer x of Φ has slack λ_i ≥ log(1 + q_i min{x_i(t): x_i(t) > 0}) > 0, so, for the timing of Corollary 1, V is held exactly after finitely many years from every good start, with no condition on the parameters.
If the history is below the target, C_i = Σ\_{s=-T_i}^{-1} log(x_i(s)/b_i(s)), species i is off target in at most C_i/λ_i years (sums here and in (5) over s with x_i(s) > 0 only), and the whole yield lost compared with the target, over all future years together, is at most

  Σ_i p_i Σ\_{s=-T_i}^{-1} [ x_i(s) - b_i(s) + (1/q_i) log(x_i(s)/b_i(s)) ].  (5)

*Proof.* E_i = (1+D_i/p_i)/(1+q_ix_i) with D_i ≤ 0. For (5): b ≤ y for all t, so L ≤ L\* and s_i ≤ ŝ_i; the loss up to year N is Σ_iΣ_t p_i[u_i(t-T_i) + s_i(t) - ŝ_i(t)] ≤ Σ_ip_i[Σ\_{s<0}u_i(s) + Σ\_{t≥0}u_i(t)], and (a) applies. ∎
The time grows like log(1/b). This is the right order, since births grow per breeding age at most by a bounded factor.

**Remark 1 ((B) is needed for all starts).** One species, q = 1, gain 2 from its own births of the year before, r = -1, T = 1. The target y = 2 has E = e^{-1} < 1. Starts with 0 < b(-1) < 1 die out
under every cull (without cull log b(t) - log b(t-1) = -1 + 2b(t-1) - b(t); b(t) ≥ b(t-1) would give b(t) ≤ 2b(t-1) - 1 < b(t-1); births increase with the parents left). Without (B) the correction is still immediate near the target:
if ε = 0, λ_i > 0 and, with maxima over the A years before 0 (for v_i over years with y_i > 0), max v_i⁺ + Σ_jP_ij max u_j⁺ + Σ_jM_ij max(-u_j)⁺ ≤ λ_i, then b = y for all t ≥ 0 (no year is starved, by (2)).

**Remark 2 (errors of parameters).** If the rule uses r+δr, q+δq, P+δP, M+δM with the true lag distributions, and all b_i and y_i are at most K, then |η_i| ≤ |δr_i| + |δq_i|K + Σ_j(|δP_ij| + |δM_ij|)K. By Theorem 1 the errors never add up over time: from a good start, in the end
|b_i - y_i| ≤ ε/q_i, if the errors are at most ε as in Section 0 and ε < min_i λ_i/(1+G_i). Here y is any bounded sequence with E_i ≤ 1 for the true parameters, and λ_i is its true slack. If y itself is computed from wrong parameters, it is still held in this sense, but its own yield can be below V; that loss is not part of Theorem 2.

## 2. An exact identity: the loss is of second order, and fixed shares lose nothing on average

Let y be periodic with period Π, and S_i(t) = p_iŝ_i(t). Call y **stationary** (for its timing) if for all i, t with y_i(t) > 0

  p_i - S_i(t)(1/y_i(t) + q_i) + Σ_k Σ_a [P_ki k⁺_ki(a) - M_ki k⁻_ki(a)] S_k(t+a) = 0.  (6)

Examples: a maximizer of Φ with E ≤ 1 (timing: T_i even, gains at even lags, burdens at odd lags, any spread; (6) is part (b) of the Theorem in all-webs.md), and a constant x that maximizes Y and has E_i < 1 wherever x_i > 0 (any timing).
Let φ(a) = e^a - 1 - a ≥ 0.

**Lemma (identity).** Let y be stationary, b a bounded solution of (1) with noise ξ, b_i(t) > 0 iff y_i(t) > 0 for t ≥ 0. Put ν_i = log(b_i/y_i) and σ_i(t) = log(s_i(t)/ŝ_i(t)). Then, sums over i, t with y_i(t) > 0,

  Σ\_{t<N} yield(b) - Σ\_{t<N} yield(y) = Σ\_{t<N} Σ_i S_i(t)[ φ(ν_i(t)) - φ(σ_i(t)) + ξ_i(t) ] + O(1), uniformly in N.  (7)

*Proof.* Let d = b - y. Regrouping by year of birth, the left side is Σ_tΣ_i [p_id_i(t) - S_i(t)(e^{σ_i(t)}-1)] + O(1). By (1) σ_i = ν_i + q_id_i + (L_i-L\*_i) - ξ_i. Multiply by S_i(t), sum, shift the lags (d bounded, lags ≤ A), and use (6):
Σ S_iσ_i = Σ [S_iν_i - S_iξ_i + d_i(p_i - S_i/y_i)] + O(1). Here d_i/y_i = e^{ν_i}-1, so Σ p_id_i = Σ S_i[σ_i + ξ_i + φ(ν_i)] + O(1). Insert this. ∎

**Theorem 2 (loss under errors).** Let (B) hold, y be stationary, μ_i > 0 for all i, and the start be good. Under (R) with errors ≤ ε,

  average yield of y - average yield of b ≤ avg_t Σ_i S_i(t) φ(εG_i) - liminf avg_t Σ_i S_i(t)ξ_i(t).

Here the average yield of b is the lower limit of the averages. So without noise in births (ξ = 0), or if the averages of Σ_i S_i(t)ξ_i(t) tend to 0, the loss is at most avg ΣS_iφ(εG_i) ≈ ½ε² avg ΣS_iG_i². For ξ = 0 and y a maximizer of Φ: V - avg ΣS_iφ(εG_i) ≤ J ≤ V.
*Proof.* By Theorem 1(c) and its proof, from some year on all years are capped (starved is excluded) and |b_j - y_j| ≤ ε/q_j. So σ_i = η_i + L_i - L\*_i and |σ_i| ≤ ε + ε(G_i-1) = εG_i. As φ(-a) ≤ φ(a) for a ≥ 0, (7) gives the claim. ∎

**Theorem 3 (fixed shares).** Let y be stationary, let every T_i be a multiple of the period Π (nothing is required for constants), and assume (B). Leave the fixed shares E_i(t) of the target where y_i(t) > 0, and cull all where y_i(t) = 0. Then from **every** good start the solution is bounded and

  liminf (1/N) Σ\_{t<N} yield(b) ≥ average yield of y,

with total shortfall bounded by a constant of the start for all N. This holds whether or not y is stable. Hence:
(i) If y is a maximizer of Φ with E ≤ 1 (timing of [all-webs.md](all-webs.md) (c)), the average yield exists and equals V from every start in which the classes used are present. For which timings the births themselves converge is treated in [best-culls-attract.md](best-culls-attract.md).
(ii) For every timing, a best constant cull (E_i ≤ 1 where x_i > 0, species with x_i = 0 culled completely) yields on average at least Y\* from every positive start, also if its equilibrium is unstable; exactly Y\* if constant culling is optimal for that timing.
*Proof.* Bounded: let β_i be the maximum of b_i on [-A,N]. If it is not attained in the history, take the first t ≥ 0 that attains it; then b_i(t) ≥ b_i(t-T_i), and (1) with s_i ≤ b_i(t-T_i) gives q_iβ_i ≤ r_i⁺ + Σ_jP_ijβ_j. So Qβ ≤ C' + Pβ with C' independent of N, and β ≤ (Q-P)⁻¹C'.
Identity: s_i(t) = E_i(t)b_i(t-T_i) and ŝ_i(t) = E_i(t)y_i(t-T_i), so σ_i(t) = ν_i(t-T_i). As Π divides T_i, S_i(t) = S_i(t-T_i), and (7) with ξ = 0 telescopes:
Σ\_{t<N} S_i(t)[φ(ν_i(t)) - φ(ν_i(t-T_i))] = Σ\_{last T_i years} S_iφ(ν_i) - Σ\_{s=-T_i}^{-1} S_iφ(ν_i(s)) ≥ -const(start). (i), (ii): J ≤ V by the Theorem of [all-webs.md](all-webs.md), resp. by assumption.
In (ii) some E_i may be 1. On the support of x, x maximizes Y under the linear constraints (Hx)\_i ≤ r_i, where H is the part of Q + M - P on the support (M̂ in [culling.md](culling.md), not H there), so there are θ_i ≥ 0 with ∇Y = Hᵀθ and θ_i = 0 where E_i < 1. Put κ_i = p_i + θ_i/x_i if x_i > 0, and κ_i = p_i otherwise. As κ_i ≠ p_i only where E_i = 1, the gradient of Σκ_ix_i(1-E_i) at x is Hᵀθ - Hᵀθ = 0, so x is stationary for the prices κ. Under the fixed shares a species with E_i = 1 yields nothing at any price, so the yields of b and of x are the same for κ and for p, and the bound for κ is the bound for p. ∎

If b also stays bounded away from 0 in the classes used, the average is exactly that of y. More precisely, if the average up to year N exceeds that of y by a fixed amount for infinitely many N, then for all large N of this kind some class in use has births below e^{-cN} in one of the last T_i years before N, with a fixed c > 0. This does not show that the class dies out: returns after longer and longer absences are not excluded.

## 3. What the rule adds to fixed shares
At a best pulse, fixed shares already give the average V. The rule adds: exact target after an explicit number of years and an explicit total loss; targets that are not stationary or not periodic; T_i not a multiple of the period; and control of errors in every year after a finite time (Theorem 1 with ε > 0) and of the loss they cause (Theorem 2).

**Example (one species, burden 4 between cohorts at lag 1, breeding age 2, q = 1, r = 4, price 1).** Let z = 2.69344 solve (1+z)e^{z-4} = 1. The best constant has births z/5 = 0.53869, share left E = 1/(1+z) = 0.27075, Y\* = z(1-E)/5 = 0.392838.
Under this constant share it is unstable: a perturbation of log b multiplies by m per year with (1+x)m² + 4xm - 1 = 0, x = z/5, so m = -1.7680 (3.126 over two years). From 1.001 x the births run into the pulse (z,0), average 0.982096 = (5/2)Y\*, as Theorem 3 allows.
Under the rule with target x the births reach 0.53869 after finitely many years from every start with both year classes, and stay there; this shows stabilization, but that target is not the best one. The best pulse (z,0), V = z(1-E)/2 = 0.982096, is stable under its share (multiplier 0.27075 over two years).
With the rule, slack 1.3066, G = 5, all errors ε ≤ 0.217 are allowed. From one hundredth of the best pulse 2 years are off target (bound log(100)/1.3066 = 3.52).
**Example (predator and prey of [all-webs.md](all-webs.md): P = 0.4, M = 1, prey burdened by its own cohorts with 0.8, q = (1.4,1), r = (3,4)).** Best pulse 1.93184, 0.39127 (predator) and 2.53537, 0 (prey), V = 1.718291, shares left 0.270, 0.086 and 0.342. It is stable under fixed shares: largest multiplier over two years 0.646.
Slack (1.3096, 1.0734), G = (1.4, 2.514), so errors ε ≤ 0.305 are allowed. Computed loss for uniform errors up to 0.1 in the exponent: 0.0012 (bound of Theorem 2: 0.0178).

## 4. Not covered

Whether the births approach a best pulse under its fixed shares, outside the cases of [best-culls-attract.md](best-culls-attract.md); continuous time with lags down to 0; which average is best from a start that lacks a class used by every maximizer; census errors in b_i(t-T_i) itself so large that the count left exceeds the animals present; targets with E_i > 1 (V then not known to be attained);
fixed shares with errors, apart from the bound on the average distance in Theorem 4 of [best-culls-attract.md](best-culls-attract.md) and the average yield with random births in Theorem 3 of [random-environments.md](random-environments.md); the loss from a target computed with wrong parameters.
