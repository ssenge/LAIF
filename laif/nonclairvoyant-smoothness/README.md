# Smoothness constant of Maximal Robust Commitment (non-clairvoyant scheduling with a predicted order)

Posted 2026-12-24.

## Result

| Algorithm | Question stated in [1] | Our bound | Status |
|---|---|---|---|
| MRC_R of [1], predicted order, total completion time, R > 2 | Is cost ≤ c(R)·OPT plus a multiple of the inversion error η? ("Whether MRC_R is smooth is open.") | No multiple K < (R − c(R))/(R − 2) works for all n: for every ε > 0 an instance with cost > c(R)·OPT + (K* − ε)·η, K* = (R − c(R))/(R − 2). For R = 3, K* ≈ 1.844 | Claim; the run of the algorithm on the family is also checked by exact rational simulation |

The general upper bound, cost ≤ c(R)·OPT + K*·η for every instance, is open. On the family below it holds exactly, and
in exact computations on a range of other instances (n ≤ 40, several values of R, ties, several long jobs) the ratio
(cost − c(R)·OPT)/η stayed below K*.

## Setting

n jobs are released at time 0 on one machine, with preemption. The processing times p₁, …, p_n are unknown to the
algorithm until a job completes. The prediction is an order of the jobs, here the index order 1, …, n. The objective is
the total completion time, OPT is its minimum (shortest jobs first). The algorithm MRC_R (Algorithm 1 of [1]) is
R-robust for every R > 2 and has consistency c(R) = R(1 − (1 − (R+2)/R²)^{R/(R+2)}): its cost is at most c(R)·OPT when
the order is correct (Theorem 1.1 of [1]).

The inversion error of [2] is η = Σ (p_i − p_k) over the pairs i < k with p_i > p_k. The smoothness criterion of
Section 6 of [1] asks for cost ≤ c(R)·OPT + K·η with a multiple K that does not depend on n.

## Theorem

Let R > 2, n > R, and T = R·n(n−1) / (2(n−R)), L₀ = T − (n−1). On the instance p = (L, 1, …, 1) with n − 1 unit jobs and
L > L₀:

  cost(MRC_R) = (n−1)·T + L + n − 1,  OPT = n(n−1)/2 + (n−1) + L,  η = (n−1)(L−1).

For L = λn with λ > (R−2)/2 fixed and n → ∞,

  (cost − c(R)·OPT)/η → (R − c(R)) / (2λ),

so the supremum over instances of (cost − c(R)·OPT)/η is at least K* = (R − c(R))/(R − 2) (let λ ↓ (R−2)/2). Hence no
n-independent multiple smaller than K* satisfies the criterion. Values of K*: R = 2.2: 3.81; R = 3: 1.844; R = 5: 1.318;
R = 10: 1.124. On the instance with L = L₀ the algorithm reaches the robustness bound, with η = (R−2)·OPT in the limit.

## Proof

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

## Files

- `sim/mrc.py`: exact simulation (rational arithmetic) of Algorithm 1 of [1] for a predicted order given by the index order.
- `sim/closed_form_check.py`: the simulation equals the closed form of the cost (n = 20 to 160).
- `sim/lower_bound_family.py`: values of (cost − c·OPT)/η from the closed form for n up to 10⁶ approach K* from below.
- `sim/family_identity_check.py`: the identity above on random (R, n, L).

Not formalized in Lean. The consistency constant c(R) is taken from [1].

## References

[1] Z. Benomar, V. Perchet, Pareto-optimal non-clairvoyant scheduling with predictions, arXiv:2610.32503.

[2] A. Lindermayr, N. Megow, Permutation predictions for non-clairvoyant scheduling, SPAA 2022, arXiv:2202.10199.
