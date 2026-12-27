# Randomization with a predicted order only: non-clairvoyant scheduling

Posted 2026-12-26.

## Results

Single machine, preemptive, total completion time, job sizes unknown until a job finishes, the algorithm receives a
predicted order of the jobs. Consistency is the expected cost divided by OPT when the order is correct, robustness the
worst expected ratio over all instances and all predictions (oblivious adversary). Write the consistency as 1 + ε and the
robustness as 1 + δ. For two jobs we use the two-sided form: an (ε, δ)-algorithm has expected cost at most (1 + ε)·OPT on every instance with a correct predicted order and at most (1 + δ)·OPT on every instance with a wrong predicted order (so consistency 1 + ε and robustness 1 + max(ε, δ)).
The exact deterministic trade-off for a predicted order is known [1], and randomization with an order only was left open there.

| Question | Result | Status |
|---|---|---|
| Exact randomized trade-off for two jobs | an (ε, δ)-algorithm exists if and only if ε + δ + 3√(εδ) ≥ 1; consequently the best robustness at consistency 1 + ε is 1 + max(δ\*(ε), 1/5) with √δ\*(ε) = (√(4 + 5ε) − 3√ε)/2 for ε ≤ 1 | Proof.paper |
| Randomized algorithm for any number of jobs | consistency 1 + b/3 and robustness 2 + K/√b for every b in (0, 1), K < 1.4864, for every number of jobs; so robustness at most 2 + 0.8582 ε^(−1/2) at consistency 1 + ε, below the best deterministic robustness valid for all numbers of jobs, ε^(−1/2) + 1/6 + O(√ε) [1], for ε < 0.0063 | Proof.paper |

For two jobs no deterministic algorithm, even one that sees predicted sizes, has consistency 1 + ε and robustness below 1 + 1/(1 + 6ε) for ε ≤ 1/3 [3]; the randomized robustness is strictly lower
for every ε in (0, 1/3]. For example at consistency 1.1 the robustness is 1.3438 instead of 1.625, and at consistency 1.2
it is 1.2 instead of 1.4545. Without predictions the two-job randomized lower bound 6/5 is classical [2].

Scope. The exact trade-off for more than two jobs is not determined here. For ε ≥ 0.0064 the second result does not beat
the deterministic bound valid for all numbers of jobs, and for a fixed small number of jobs the deterministic trade-off is better than that bound and the second result gives no gain. Whether consistency 1 + o(1) and robustness 2 + o(1) can be achieved together is not decided.
With predicted sizes a randomized algorithm with robustness (3ε)^(−1/2) + O(1) is known [1]. A December 2026 preprint [4] announces a randomized trade-off of order ε^(−1/3) for predicted sizes; its abstract was consulted and it treats predicted sizes, while the results here use the order only.

## Two jobs

Job 1 is predicted first. The state of a (deterministic) algorithm is a monotone path (e₁, e₂) of elapsed times; a
randomized algorithm is a distribution over paths. For sizes (a, b) let Y(a) be the value of e₂ when e₁ first reaches a
and X(b) the value of e₁ when e₂ first reaches b. The total completion time is 2a + b + Y(a) if Y(a) < b, and 2b + a + X(b)
otherwise. OPT = 2·min(a, b) + max(a, b).

**Algorithm.** Let L = √(ε/δ) and q = 3√(εδ) = 1 − ε − δ. With probability δ run job 1 to completion first, with
probability ε run job 2 first, with probability q time-share along the ray e₂ = L·e₁ (job 2 runs L times as fast as job 1).

**Upper bound.** For the ray L and sizes (1, t), the excess over OPT is: for a wrong order t ≤ 1: t/L if t ≤ L and 1 − t + L
if t > L; for a correct order t ≥ 1: L if L < t and t − 1 + t/L otherwise. Take L ≤ 1 (the case L > 1 follows by exchanging
the jobs and ε with δ). Correct order: the excess is qL + ε(t − 1) = 3ε + ε(t − 1) = ε(2 + t) = ε·OPT. Wrong order with
t ≤ L: δ(1 − t) + q·t/L = δ(1 + 2t) = δ·OPT; with t > L the excess is δ(1 − t) + q(1 − t + L), decreasing in t and equal to
δ(1 + 2L) at t = L. So consistency 1 + ε and robustness 1 + δ.

**Lower bound.** Let x = √(ε/δ). For every x > 0 the inequality (1 + 3x/2)·δ + (1 + 3/(2x))·ε ≥ 1 is necessary; with
x = √(ε/δ) it reads ε + δ + 3√(εδ) ≥ 1. Proof. Put r₀ = x/(2 + x), s₀ = 1 + 2x, m = (2 + x)/2, N = 1/(2x). The
instances are (a, r₀a) (wrong order) and (a, s₀a) (right order) with a log-uniform on [1, e^T]; the adversary weights them m and N.
Note m(1 − r₀) = 1, m·r₀ = x/2, N(s₀ − 1) = 1, m(1 + 2r₀) = 1 + 3x/2, N(2 + s₀) = 1 + 3/(2x). With u = log e₁, v = log e₂
and λ = e₂/e₁, the weighted extra cost of a path, averaged over the scale, equals up to O(1/T)

avg over du of [ 1{λ < r₀}(1 + (m + N)λ) + 1{r₀ ≤ λ < s₀}·Nλ + 1{λ ≥ s₀} ] + avg over dv of [ 1{λ ≥ r₀}(x/2)/λ + 1{λ ≥ s₀}·N s₀/λ ].

On the sector r₀ ≤ λ < s₀ put φ = x/(2λ). The integral of φ·(dv − du) over the sector is the integral of φ d(log λ),
which is bounded, so the average over dv of φ equals the average over du of φ up to O(1/T). Since Nλ + φ = λ/(2x) + x/(2λ) ≥ 1
on the sector, the total is at least 1 − O(1/T) for every path, hence for every mixture of paths. Dividing the extra cost
by OPT shows that every algorithm has (1 + 3x/2)·δ + (1 + 3/(2x))·ε ≥ 1 − O(1/T). Let T → ∞. ∎

## Any number of jobs

**Algorithm.** Draw B = b·min(U₁, U₂) with U₁, U₂ independent and uniform on [0, 1]. Let M be the largest elapsed time of any
job so far. Phase 1: run the first unfinished job in the predicted order (the front job) and keep every other unfinished job at
level exactly B·M. Phase 2 starts when some job completes with size below M (the order is then refuted): from then on always run
the unfinished jobs of least elapsed time. No size scale is needed.

**Consistency.** If the order is correct, when job i completes M = pᵢ and every later job has level B·pᵢ, so the cost is
OPT + B·Σᵢ(n − i)pᵢ ≤ (1 + B)·OPT, and E[min(U₁, U₂)] = 1/3.

**Robustness.** The cost is Σp + Σ over pairs of (w_sl + w_ls), where w_ls is the work on l before s completes. For pᵢ < p_l:
w_sl ≤ pₛ and w_ls ≤ pₛ + (w_ls − pₛ)⁺, so cost ≤ 2·OPT + Excess, where Excess is the work on a job above level pₛ while a
smaller job s is unfinished. There is none in phase 2 (the least level is at most pₛ), none from the hedging level, and it arises
only while a long front job runs in phase 1. Let d be the first index with p_d < p_(d−1), the fronts a₁ ≤ … ≤ a_k (k = d − 1), N = n − k
the jobs from d on, y their minimum size and m = y/B. Phase 1 ends when M reaches m or when d completes, so
Excess ≤ N[Σ_(l ≤ k) a_l·1{a_l ≤ m} + m·1{a_k > m}] + (N − 1)·p_d·1{a_k ≤ m}.
Write m₀ = y/b and W(a) = P(m ≥ a), which is 1 for a ≤ m₀ and 2m₀/a − (m₀/a)² after. With g(a) = a·W(a) and h(a) = E[m; m < a]
one gets g′ = 1 then (m₀/s)², and h′ = 0 then 2m₀/s − 2(m₀/s)². With A = {a₁, …, a_k, p_d}, nₛ = #{elements of A above s} and
Φ = OPT(A) = ∫ nₛ(nₛ + 1)/2 ds,

E[Excess] ≤ N ∫₀^(a_k) (nₛ·g′ + h′) ds ≤ N·√(2Φ)·√(m₀)·K,

by Cauchy-Schwarz and (n·g′ + h′)²/(n(n + 1)) ≤ max(g′², (g′ + h′)²/2) for real n ≥ 1, with
K² = 1 + ∫₁^∞ max(s⁻⁴, (2/s − 1/s²)²/2) ds = 2.2092, K = 1.48632. Finally OPT ≥ Φ + N²y/2 (for N ≥ 2: N(N − 1)y/2 + (k + 1)(N − 1)y;
for N = 1 take A = {a₁, …, a_k} and add the job of size y, which gives OPT ≥ Φ + y), and N·√(2Φy) ≤ Φ + N²y/2 by the
arithmetic-geometric mean inequality. So E[Excess] ≤ (K/√b)·OPT and the robustness is at most 2 + K/√b.

With b = 3ε this is robustness 2 + (K/√3)·ε^(−1/2) = 2 + 0.8582·ε^(−1/2) at consistency 1 + ε. The deterministic robustness is
the solution R of c(R) = 1 + ε with c(R) = R(1 − (1 − (R + 2)/R²)^(R/(R + 2))) [1]; the two curves cross at ε = 0.0063829.

## Numerical checks

- `sim/two_jobs_rays.py`: the linear program over rays for two jobs, agrees with the closed form at ε = 0.1, 0.2, 0.25.
- `sim/checks.py`: the two-job formulas and an event simulation of the algorithm for any number of jobs (consistency, expected
  robustness and the proof inequalities); all inequalities hold to 1e-15.
- `sim/simulate_theorem_b.py`: an independent simulator of the algorithm; 35,438 instances with up to 30 jobs (large fronts,
  many inversions, equal and geometric sizes): consistency never above 1 + B, expected robustness always below the bound.

## References

[1] Pareto-optimal non-clairvoyant scheduling with predictions, arXiv:2610.32503.
[2] R. Motwani, S. Phillips, E. Torng, Non-clairvoyant scheduling, Theoretical Computer Science 130 (1994).
[3] Optimal robustness-consistency trade-offs for learning-augmented online algorithms, arXiv:2010.11443 (two jobs, predicted sizes).
[4] Randomized Non-Clairvoyant Scheduling with Predictions: The Cube-Root Consistency-Robustness Tradeoff, preprint, 24 Dec 2026 (abstract only).
