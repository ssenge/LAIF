# Equal-length intervals, randomized online scheduling: a ratio below 1.91038

Posted 2026-12-29.

## Result

| Question | Result | Status |
|---|---|---|
| Intervals of equal length and arbitrary weights are released online on one machine. The machine must start each at its release or lose it, and may abort a running interval, which then earns nothing. How small is the best competitive ratio of a randomized algorithm (against an oblivious adversary)? | At most 237487841662501/124314647054940 < 1.91038 | Proof.paper; exact certificate in `sim/` |

Previous best bounds: ratio 2 [2]; at most 29258/15279 ≈ 1.91491 [1]. Lower bound 1 + ln 2 + 10^-6 ≈ 1.693 in [1], raising the bound 1 + ln 2 of [3]; the lower bound is not improved here. The bound here is smaller than 29258/15279 by about 0.0045. To our knowledge it is new.

Scope. The algorithm is a modification of the one in [1]: the same structure, a mixture of the algorithm of [2] with an algorithm on pairs of slots in which every third slot is ignored, with a different mixing probability; the joint law of the start threshold and of the give-up level is chosen by a small linear program, and the result is certified by exact rational arithmetic. Weights are real numbers at least 0. The best ratio is not determined.

## 1. Model and notation

Jobs have length 1, a release time r ≥ 0 and a weight w ≥ 0. A job is started at its release or never; the running job may be aborted for a new job, and then earns 0; only completed jobs earn their weight. The input is fixed in advance. The ratio is at most c if for every input the expected online weight is at least 1/c times the largest weight of a set of pairwise compatible jobs (jobs released at least 1 apart are compatible). There is no additive term. Unit slots are [s, s+1) for integers s after a fixed origin; a job belongs to the slot of its release time.

## 2. Algorithm P on a pair of slots

Data: cells t_0 < ... < t_K = 1 of [t_0, 1] (here t_0 = 2/5), thresholds 1 ≤ q_1 < ... < q_L, and integer masses n[i][l]: for i < K, τ is uniform in the cell (t_i, t_{i+1}] and θ = q_l; the row K stands for τ = 1. Dividing by the total gives a probability law ν of (τ, θ). Let 0 < t_0 and let ρ be the density of τ on (t_0, 1), with ρ = 0 on (0, t_0].

(C0) ρ is nondecreasing from cell to cell.

**Lemma 1.** For weights 0 ≤ m < w ≤ M put p(m, w, M) = ν(τ ∈ (m/M, w/M]). Then p is nonincreasing in M ≥ w.

*Proof.* For M > w the atom at 1 is not in the interval, and the length (w − m)/M of the interval shrinks while the interval moves left, where the nondecreasing density is not larger. Formally, for M > w, p = ∫_m^w ρ(s/M) ds/M, and both ρ(s/M) and 1/M are nonincreasing in M. From M = w to M > w the atom is lost, which only lowers p. ∎

Let I_1 = [s, s+1) and I_2 = [s+1, s+2) be a pair of slots; the machine is idle at s and the slot [s+2, s+3) is ignored.

*Slot 1.* Let M be the largest weight so far in the slot. For a job j let m_j be the largest weight released before it in the slot (0 if there is none). The algorithm keeps the invariant P(j runs) = p(m_j, w_j, M) for every record j (w_j > m_j); these numbers sum to 1. When a new record of weight M' arrives, the running job j is kept with probability p(m_j, w_j, M')/p(m_j, w_j, M) (at most 1 by Lemma 1; 0 if the denominator is 0), otherwise the new job is started; the new job then has the remaining probability, which is p(M, M', M'). Non-records are ignored. At the end of slot 1, with B the largest weight of the slot, the running job f has the law of "first job of weight ≥ τ·B". Draw (τ, θ) from ν conditioned on τ·B ∈ (m_f, w_f]. Then (τ, θ) has law ν and f is the first job of slot 1 with weight ≥ τ·B.

*Slot 2.* If f is still running when a job z arrives with w_z ≥ θ·B and z is a record of slot 2, abort f and start z. Once f was aborted or has ended, start every job that is heavier than all jobs released since then (for an aborted f, z included). If slot 1 has no positive weight, start every record of slot 2. All jobs end before s + 3.

## 3. Income of a pair

Let y be the weight of a job of slot 1 and x the weight of a job of slot 2 released at least one unit later (y = 0 or x = 0 if absent), and B, C the largest weights of the slots. Let A ≥ 0, 0 ≤ A' ≤ 1 and μ ≥ 0 be constants. For an index g with 1 ≤ g ≤ L write κ_i for ν(cell i, θ ≥ q_g) (the row K is the atom τ = 1), mid_i for the midpoint of cell i (mid_K = 1), and U(y) = Σ{κ_i : i < K, t_{i+1} ≤ y}, and at y = 1 once this value and once with κ_K added. Sums over i run over 0 ≤ i ≤ K.

**Lemma 2.** If (C0) and the following conditions hold, then E[income] ≥ A·y + A'·x − μ·B.

- (C1) For every g, every c ∈ {q_{g−1}, q_g} (q_0 := 0), every x ∈ {0, c} and every y ∈ {t_0, t_1, ..., t_K = 1} (at y = 1 both without and with the atom): Σ_i κ_i·mid_i + (1 − Σ_i κ_i)·c + x·U(y) ≥ A·y + A'·x − μ, where U(t_0) = 0.
- (C3) q_L ≥ A + A'·q_L − μ.

(These are exactly the inequalities checked by `sim/verify_ub.py`, which enumerates them.)

*Proof.* If B = 0 the income is C ≥ x ≥ A'x. Otherwise scale B = 1 and fix (τ, θ).
(i) θ ≤ C. If f is aborted at z, then z is a record of slot 2 and all later heavier jobs are taken, so the income is C. If f ended first, the first job of weight ≥ θ was released at or after the end of f (it is a record of slot 2), hence so was a job of weight C, and the income is at least C.

(ii) θ > C. Then f is never aborted and earns w_f ≥ τ. If moreover τ ≤ y, the job of weight y has weight ≥ τ, so f is released no later than it, f ends no later than x is released, and after f the algorithm also earns at least x. So the income is at least τ + x·1[τ ≤ y].

Thus E[income] ≥ Ψ(y, x, C) := C·ν(θ ≤ C) + ∫_{θ>C} (τ + x·1[τ ≤ y]) dν. We claim Ψ ≥ A·y + A'·x − μ for all 0 ≤ y ≤ 1 and 0 ≤ x ≤ C. For C in [q_{g−1}, q_g) (q_0 := 0) the event θ > C is θ ≥ q_g and does not change, so for fixed y the difference is affine in (x, C); its minimum over the closed region 0 ≤ x ≤ C, q_{g−1} ≤ C ≤ q_g is at x ∈ {0, C}, C ∈ {q_{g−1}, q_g}. For fixed (x, C) it is affine in y on every cell and is at least as large for y < t_0 as at t_0; at y = 1 the two values without and with the atom are checked. These finitely many inequalities are (C1). For C ≥ q_L, Ψ = C and C − A·y − A'·x + μ ≥ (1 − A')C − A + μ, which is nondecreasing in C, so C = q_L suffices: this is (C3). ∎

## 4. The mixture

**Lemma 3.** Under the conditions of Lemma 2 the best randomized ratio is at most (3 + 2μ)/(A + A').

*Proof.* Unit slots; B_i is the largest weight released in slot i and y_i the weight of the job of a fixed feasible schedule released in slot i (at most one, 0 if none).

Algorithm 1 ([2]): a fair coin picks the odd or the even slots; run the records of the chosen slots. The income is (1/2)·Σ B_i.

Algorithm 2: choose one of the three residues mod 3 uniformly, ignore these slots (an empty slot is put before slot 0), and run P on the pairs between them. The scheduled jobs of slots i, i + 1 are compatible, so Lemma 2 applies; each slot is first with probability 1/3 and second with probability 1/3. The income is at least (1/3)·Σ ((A + A')·y_i − μ·B_i).

Use Algorithm 2 with probability q = 3/(3 + 2μ) and Algorithm 1 otherwise. The coefficient of B_i is (1 − q)/2 − q·μ/3 = 0 and that of y_i is (A + A')/(3 + 2μ). ∎

## 5. The certificate

`sim/ub_36.json` has 36 cells on [2/5, 1], 32 thresholds q_l (the last is 6), integer masses, and A = 3.305409, A' = 0.838425, μ = 2.4581425688... (exact rationals in the file). `sim/verify_ub.py` checks (C0), (C1) and (C3) in exact rational arithmetic (0 violations) and prints the ratio (3 + 2μ)/(A + A') = 237487841662501/124314647054940 < 1.91038 < 29258/15279. By Lemmas 1 to 3 this proves the bound for all inputs.

## Files

- `sim/ub_36.json`: the certificate.
- `sim/verify_ub.py`: the exact check, `python verify_ub.py ub_36.json` (under one second).

## References

[1] P. Graham, The best randomized ratio for scheduling equal-length intervals online is below 2. Hexagon 2612.06724, 2026.

[2] S. P. Y. Fung, C. K. Poon, F. Zheng, Improved randomized online scheduling of intervals and jobs, Theory Comput. Syst. 55 (2014), 202-228, arXiv:1204.2933.

[3] L. Epstein, A. Levin, Improved randomized results for the interval selection problem. Theoret. Comput. Sci. 411 (2010), 3129-3135.
