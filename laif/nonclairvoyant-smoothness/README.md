# Smoothness constant of Maximal Robust Commitment (non-clairvoyant scheduling with a predicted order)

Posted 2026-12-24, upper bound added 2026-12-26, sharp constant added 2026-12-27 (Theorem 3).

## Result

| Algorithm | Question stated in [1] | Our bound | Status |
|---|---|---|---|
| MRC_R of [1], predicted order, total completion time, R > 2 | Is cost ≤ c(R)·OPT plus a multiple of the inversion error η? ("Whether MRC_R is smooth is open.") | Yes, with a multiple that does not depend on n: cost ≤ c(R)·OPT + 2K*·η for every instance, K* = (R − c(R))/(R − 2); and cost ≤ c(R)·OPT + (2K* − 1)·η whenever η ≤ (R − 2)·OPT/2. For R = 3: K* ≈ 1.844, 2K* ≈ 3.69 | Proof.paper (Theorem 2); exact rational simulation agrees |
| same | Is the multiple K* itself enough? | Yes: cost ≤ c(R)·OPT + K*·η for every n, all sizes and every predicted order, so the smallest multiple is exactly K* (R = 3: 1.844; R = 2.2: 3.81; R = 10: 1.12), and the bound is attained in the limit by the family of Theorem 1 | Proof.paper (Theorem 3, `PROOF_SHARP.md`); exact rational runs agree on about 18,000 instances |
| same | Best possible multiple | No multiple K < K* works for all n: for every ε > 0 an instance with cost > c(R)·OPT + (K* − ε)·η | Proof.paper (Theorem 1); the run on the family is also checked by exact rational simulation |

So the smallest multiple is exactly K*: Theorem 1 shows that no smaller multiple works and Theorem 3 shows that K* works. Theorem 2 (multiple 2K*) is kept for its shorter proof and for the refined form with η ≤ (R − 2)·OPT/2.

## Setting

n jobs are released at time 0 on one machine, with preemption. The processing times p₁, …, p_n are unknown to the
algorithm until a job completes. The prediction is an order of the jobs, here the index order 1, …, n. The objective is
the total completion time, OPT is its minimum (shortest jobs first). The algorithm MRC_R (Algorithm 1 of [1]) is
R-robust for every R > 2 and has consistency c(R) = R(1 − (1 − (R+2)/R²)^{R/(R+2)}): its cost is at most c(R)·OPT when
the order is correct (Theorem 1.1 of [1]).

The inversion error of [2] is η = Σ (p_i − p_k) over the pairs i < k with p_i > p_k. The smoothness criterion of
Section 6 of [1] asks for cost ≤ c(R)·OPT + K·η with a multiple K that does not depend on n.

## Theorem 1 (lower bound on the multiple)

Let R > 2, n > R, and T = R·n(n−1) / (2(n−R)), L₀ = T − (n−1). On the instance p = (L, 1, …, 1) with n − 1 unit jobs and
L > L₀:

  cost(MRC_R) = (n−1)·T + L + n − 1,  OPT = n(n−1)/2 + (n−1) + L,  η = (n−1)(L−1).

For L = λn with λ > (R−2)/2 fixed and n → ∞,

  (cost − c(R)·OPT)/η → (R − c(R)) / (2λ),

so the supremum over instances of (cost − c(R)·OPT)/η is at least K* = (R − c(R))/(R − 2) (let λ ↓ (R−2)/2). Hence no
n-independent multiple smaller than K* satisfies the criterion. Values of K*: R = 2.2: 3.81; R = 3: 1.844; R = 5: 1.318;
R = 10: 1.124. On the instance with L = L₀ the algorithm reaches the robustness bound, with η = (R−2)·OPT in the limit.

## Proof of Theorem 1

Since n > R > 2 we have L₀ > 1, so η > 0 for L > L₀. At time 0, N = n, all elapsed times are 0, the slack D = F − R·Φ is 0,
the committed job is job 1. Then γ_c = 1 < N/R, so the mixing branch applies, with γ_r = 1 + N/2 (no job is above the level), and the committed job runs at rate
a = (γ_r − N/R)/(γ_r − γ_c) = 1 − 2(n−R)/(R·n), and 0 < a < 1 because n > R > 2. Each of the n − 1 waiting jobs runs
at rate w = (1−a)/(n−1) = 2(n−R)/(R·n(n−1)). Job 1 runs faster than each waiting job, since n·a = ((R−2)n + 2R)/R > 1 > 2/R > n·w.
While no job has completed, γ_c, γ_r and the rates stay constant and D stays 0. The first event is
the level reaching 1, at time T = 1/w, because job 1 would complete only at time L/a and
aT = T − (n−1) = L₀ < L. At time T the n − 1 unit jobs complete together, so they contribute (n−1)·T. Then N = 1, job 1
runs alone, and the machine never idles, so job 1 completes at time L + n − 1. Summing gives the cost. The values of OPT
and η are immediate (all pairs (1, k) are inverted, with difference L − 1).

For L = λn: T = (R/2)·n + O(1), so (n−1)T = (R/2)·n² + O(n); OPT = n²/2 + O(n); η = λn² + O(n). Therefore
cost − c·OPT = ((R − c)/2)·n² + O(n), and the quotient with η tends to (R − c)/(2λ). The condition L > L₀ reads
λ > (R−2)/2 + o(1). ∎

On this family and L ≥ L₀ the bound with K* holds exactly:
cost − c·OPT − K*·η = −K*·T − (K*(n−1) + c − 1)(L − L₀) < 0, using (R − c) = K*(R − 2) and the invariant
D(T) = 0, that is nT = R(T + n(n−1)/2).

## Theorem 2 (upper bound: MRC_R is smooth)

Let R > 2, c = c(R), K* = (R − c)/(R − 2). For every instance with predicted order 1, …, n and η as above,

  cost(MRC_R) ≤ c·OPT + 2K*·η,

and cost ≤ c·OPT + (2K* − 1)·η whenever η ≤ (R − 2)·OPT/2. The multiple does not depend on n.

The proof follows the analysis of the consistency in [1] (Appendices A to D). It shows that the same layer accounting holds for an arbitrary
order up to a pair term that inversions pay for, and that the comparison argument of [1] goes through with a margin of size η/OPT.

### Notation and facts used from [1]

The jobs are relabelled so that the predicted order is the identity. Write n_s = #{i : p_i > s}, Φ_s(p) = n_s(n_s+1)/2, so
OPT = ∫Φ_s(p) ds, and w(s) = (1/OPT)·∫₀^s Φ_v(p) dv. For the state e(t) of elapsed times: N = number of unfinished jobs, j = the
first unfinished job in the predicted order (committed), the other unfinished jobs wait, F(t) = ∫₀^t N, Φ(e) = Σe_i + Σ_{i<k} min(e_i, e_k),
D = F − R·Φ(e). Put q(ξ) = ((1−ξ)² − (R−1))/2, h(ξ) = ξ − (1+R)ξ²/2, ξ̃ = 1/(1+R), Γ_x(w) = ∫₀^w q(x) + (1−w)·h(x(w)).
The following statements of [1] hold for every order: Lemma A.1 (Φ(e) = ∫Φ_s(e) ds, Φ_s(e) = k_s(k_s+1)/2 with k_s = #{i : e_i > s});
Lemma B.1 (the waiting jobs have a common elapsed time ℓ, the level, and e_j ≥ ℓ; ℓ is continuous, nondecreasing, and constant while j runs alone);
Lemmas B.2 and B.3 (growth rate of Φ; O(n²) events); Theorem C.1 (D ≤ 0, so cost ≤ R·OPT); the first part of Lemma D.2 (F(t) = ∫F_s ds, where F_s
is the sum over the jobs i with e_i(t) > s of the number N(τ_i(s)) of unfinished jobs when i crosses layer s); Lemma D.5 (the profile x* on [0, w̃*) with Γ_{x*} = 0, x* < ξ̃,
and x* = 1 afterwards, with ∫(1 − x*)² = c − 1); and the change of variables Φ_s(p) ds = OPT·dw. A layer s is regular if it is not a job size and not a
level value on an interval of constancy; statements are for regular s (all but finitely many).

### Step 1: layer accounting for an arbitrary order

For a state at time t with level ℓ, put k_s = k_s(e(t)), U_s = N at the first time the level reaches s (0 if never), and
C_s = #{(a, b) : e_a > s, p_b ≤ s, b unfinished at the time a crosses s}.

**Lemma 1.** For regular s < ℓ: F_s = Φ_s(p) + U_s(U_s−1)/2 + C_s. For regular s > ℓ: F_s = k_s·n_s − k_s(k_s−1)/2 + C_s.

*Proof.* F_s is the sum over crossers i of s of N(τ_i(s)). Split the unfinished jobs at τ_i(s) into those with p > s and those with p ≤ s; the second
part summed over crossers is C_s. For the first part, count a crosser i with itself (k_s in total), each unordered pair of crossers (i, i') once or twice
(twice if each is unfinished when the other crosses; at least once, since the later crosser has not yet crossed at the earlier time), and each pair of a crosser and a
non-crosser with p > s once. This gives F_s = k_s·n_s − k_s(k_s−1)/2 + W_s + C_s, where W_s is the number of crossing pairs counted twice.
A job with level below s at its crossing time is the committed job, and all other unfinished jobs are then waiting below s. Hence for s > ℓ every earlier crosser is complete when a later one crosses, so W_s = 0.
For s < ℓ all n_s jobs above s have crossed; the jobs counted twice are exactly the pairs among the U_s jobs unfinished at the time the level reaches s, so W_s = U_s(U_s−1)/2,
which together with the other terms gives the first formula. ∎

**Lemma 2.** C_s ≤ η_s := #{(a, b) : a before b in the predicted order, p_b ≤ s < p_a}, and ∫η_s ds = η.

*Proof.* If (a, b) is counted in C_s, then a crosses s at a time when the level is below s (at level s every unfinished job has p > s), so a is the committed job, the first unfinished
job in the order, and b is unfinished, hence after a. So (a, b) is an inverted pair with s in [p_b, p_a). Each pair is counted at most once per layer. ∎

**Corollary 3.** cost = OPT + S + ∫C_s ds with S = ∫U_s(U_s−1)/2 ds and 0 ≤ ∫C_s ds ≤ η. (Apply Lemma 1 at the end of the run and Lemma A.1.)
For a correct order C_s = 0 and this is the accounting of [1].

### Step 2: a target with margin

Let β = η/OPT and w₀ = 2β/(R−2) < 1. Let x* and w̃* be as in Lemma D.5 and define
x(w) = 0 for w < w₀, x(w) = x*((w − w₀)/(1 − w₀)) for w₀ ≤ w < w̃ := w₀ + (1−w₀)w̃*, and x(w) = 1 for w ≥ w̃.

**Proposition 4.** (i) Γ_x(w) = −β for w₀ ≤ w < w̃. (ii) ∫₀^{w̃} q(x) + (1 − w̃)·h(ξ̃) = −β. (iii) ∫₀¹(1−x)² dw = (c−1) + 2(K*−1)·β.

*Proof.* q(0) = (2−R)/2, so ∫₀^{w₀} q(0) = −(R−2)w₀/2 = −β. Substituting u = (w − w₀)/(1 − w₀) gives Γ_x(w) = −β + (1 − w₀)·Γ_{x*}(u) = −β, and the same computation gives (ii).
For (iii), ∫₀¹(1−x)² = w₀ + (1 − w₀)(c − 1) = (c−1) + (2−c)·w₀, and (2−c)·w₀ = 2β(2−c)/(R−2) = 2(K*−1)β because K* − 1 = (2−c)/(R−2). ∎

### Step 3: the budget inequality

**Theorem 5.** With β, x as in Step 2 and T_s = Φ_s(p)·(1 − x(w(s)))², for every regular s: U_s(U_s−1)/2 ≤ T_s. Hence S ≤ OPT·∫(1−x)² = OPT·[(c−1) + 2(K*−1)β].

*Proof.* This is the first-violation argument of [1, Theorem D.4] with the following changes. Suppose the inequality fails; let t* be the first time in the mixing branch with
N(N−1)/2 ≥ T_{ℓ(t)} (it exists as in [1], using only the continuity and monotonicity of ℓ from Lemma B.1). Write u = N(t*), ℓ = ℓ(t*), z = e_j(t*).

(a) *No violation while x = 0.* Every unfinished job has p > ℓ, so N ≤ n_ℓ and N(N−1)/2 < Φ_ℓ(p). Hence x(w(ℓ)) > 0 at t*, that is, w(ℓ) ≥ w₀.

(b) *State at t*.* As in [1]: the layers below ℓ are within budget, u(u−1)/2 ≥ T_ℓ, D(t*) = 0 and γ_c < u/R.

(c) *Hypothetical commit.* Let j run alone from z to z′ ≤ p_j and put ψ(z′) = F(t*) + u(z′−z) − R·Φ(e′). Then ψ(z) = 0 and ψ′(z+) = u − Rγ_c > 0 (Lemma B.2), so ψ > 0 for some z′;
we show ψ ≤ 0 for every z′, a contradiction. The commit changes only the layers in [z, z′), and the state after it has the structure used in Lemma 1, so by Lemma 1
ψ(z′) = ∫₀^ℓ [U_s(U_s−1)/2 + C_s − (R−1)Φ_s(p)] ds + ∫_ℓ^∞ [k′_s n_s − k′_s(k′_s−1)/2 − R·k′_s(k′_s+1)/2 + C′_s] ds.

(d) *Layers below ℓ.* By (b) and the change of variables, the first integral is at most 2·OPT·∫₀^{w(ℓ)} q(x) + ∫₀^ℓ C_s ds.

(e) *Layers above ℓ.* Fix s ≥ ℓ, m = n_s, k = k′_s, and let u^≤ be the number of unfinished jobs with p ≤ s (they have p > ℓ). Here the argument of [1] needs one more term, since in a correct order u^≤ = 0.
If w(ℓ) ≥ w̃, then m²h(k/m) ≤ m(m+1)·h(ξ̃) as in [1]. If w₀ ≤ w(ℓ) < w̃, put ξ_ℓ = x(w(ℓ)) ∈ (0, ξ̃). From u(u−1)/2 ≥ (1−ξ_ℓ)²Φ_ℓ(p) one gets
k ≤ ξ_ℓ·m + ξ_ℓ/2 + ξ_ℓ·u^≤. By monotonicity and concavity of h on [0, ξ̃] and 0 ≤ h′ ≤ 1, m²h(k/m) ≤ m(m+1)·h(ξ_ℓ) + k·u^≤ (the case k/m ≤ ξ_ℓ is immediate).
Each pair counted in k·u^≤ (a crosser of s after the commit, an unfinished job with p ≤ s) is counted in C′_s. So the integrand of the second integral is at most 2Φ_s(p)·h(ξ_ℓ) + 2C′_s, and by the change of variables the second integral is at most 2·OPT·(1 − w(ℓ))·h(ξ_ℓ) + 2∫_ℓ^∞ C′_s ds.

(f) *Conclusion.* By Lemma 2, ∫₀^ℓ C_s + 2∫_ℓ^∞ C′_s ≤ 2η. Therefore ψ(z′)/(2·OPT) ≤ Γ_x(w(ℓ)) + β (or its analogue for w(ℓ) ≥ w̃, using Proposition 4(ii)), and this is 0 by Proposition 4. So ψ ≤ 0, a contradiction.
Thus the inequality holds for all regular s. The cost bound follows by integrating, with Proposition 4(iii). ∎

### Step 4: proof of Theorem 2

Let y = η/OPT. If y ≤ (R−2)/2, Corollary 3 and Theorem 5 give
cost ≤ OPT + (c−1)·OPT + 2(K*−1)·η + η = c·OPT + (2K*−1)·η.
If y > (R−2)/2, Theorem C.1 of [1] gives cost ≤ R·OPT = c·OPT + K*(R−2)·OPT < c·OPT + 2K*·η. In both cases cost ≤ c·OPT + 2K*·η. ∎

The factor 2 comes from paying the pairs that cross the layers twice (once in C′_s and once in k·u^≤). A bound with η in place of 2η for these pairs would give the multiple K*;
this is not shown here.


## Files

- `sim/mrc.py`: exact simulation (rational arithmetic) of Algorithm 1 of [1] for a predicted order given by the index order.
- `sim/closed_form_check.py`: the simulation equals the closed form of the cost (n = 20 to 160).
- `sim/lower_bound_family.py`: values of (cost − c·OPT)/η from the closed form for n up to 10⁶ approach K* from below.
- `sim/family_identity_check.py`: the identity above on random (R, n, L).
- `sim/upper_bound_check.py`: exact costs on random and structured instances (R = 2.2, 3, 6) satisfy cost ≤ c(R)·OPT + 2K*·η; the largest observed (cost − c(R)·OPT)/η is below K*.
- `PROOF_SHARP.md`: the proof of Theorem 3 (a multiplier on the potential gap, layer by layer).
- `sim/cert_layers.py`, `sim/layer_sum_check.py`, `sim/mrcf.py`: exact rational checks of the steps of Theorem 3 (see Section 8 of `PROOF_SHARP.md`).
- `lean/`: Lean 4 and Mathlib (pinned in `lean/lakefile.toml`), with `lean/axioms.txt` from a clean build. It checks the algebra of the family of Theorem 1: the identity, the exact ratio at L₀, the violation of every multiple K < K* for some n, and that the bound with K* holds on the family for L ≥ L₀. See `lean/README.md`.

Not formalized in Lean: the closed form of the run of Algorithm 1 on the family (stated as the model of the Lean file and checked by exact simulation), the consistency constant c(R) and the statements quoted from [1], and Theorems 2 and 3 (the upper bounds), which are proved on paper only.

## References

[1] Z. Benomar, V. Perchet, Pareto-optimal non-clairvoyant scheduling with predictions, arXiv:2610.32503.

[2] A. Lindermayr, N. Megow, Permutation predictions for non-clairvoyant scheduling, SPAA 2022, arXiv:2202.10199.
