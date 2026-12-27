# Lower bounds for the price of anarchy of multi-stage machine scheduling games

## Result

| Problem | Previous best bound | Our bound | Status |
|---|---|---|---|
| Price of anarchy (PoA) of greedy play in the multi-stage machine scheduling game: k stages in series, stage i with m_i machines of speed s_i, job j of size p_j needs p_j/s_i at stage i, all jobs released at time 0 in a given order, each job joins the least loaded machine of a stage when it enters it, cost = makespan | 2 − 1/m_max ≤ PoA ≤ 3 − 1/m_max, where m_max is the largest number of machines in a stage ([1], Theorems 4 and 5); the exact value is left open | For suitable stage speeds and machine counts: (1) for every m ≥ 2 and k ≥ 2, PoA ≥ 2 − 1/(1 + (m−1)(k−1)) with m_max = m, which is larger than 2 − 1/m for k ≥ 3 and tends to 2 as k grows; (2) with one machine per stage (m_max = 1), PoA ≥ 1 + (r/(1+r))² with r = √(k−1), so the supremum over k and speeds equals 2 = 3 − 1/m_max; (3) the PoA can exceed 2: for k = 5, m = (1, 40, 40, 40, 40) an explicit instance with 27691 jobs has greedy makespan 1537036 against a feasible makespan 762242, ratio 2.0164; (4) an exact small instance with ratio 14/9 > 3/2 | Proof.paper |

The bounds are lower bounds for chosen speeds and machine counts. No upper bound is claimed. The exact value of the PoA for m_max ≥ 2 stays open, between these lower bounds and 3 − 1/m_max.

## Model

As in [1]. There are k stages in series. Stage i has m_i machines of speed s_i. Job j has one size p_j and needs the time p_j/s_i on a machine of stage i. All jobs are released at time 0 at stage 1 in a given order. At each stage the jobs enter in the order of their completion times at the previous stage (ties in any order) and every job joins the machine of the stage that is free earliest. Machines serve non-preemptively in the order of joining. The makespan C is the largest completion time at stage k. OPT is the least makespan over all feasible schedules. The price of anarchy of a network (the numbers k, m_i, s_i) is the supremum of C/OPT over all job sizes and given orders. Write H = 1 + (m − 1)(k − 1).

## Proposition 1 (m ≥ 2)

Let m ≥ 2 and k ≥ 2. Take stage 1 with one machine of speed 1 and stages 2, ..., k with m machines each of speed 1/(m−1). Then for every ε > 0 there are job sizes with C/OPT ≥ 2 − 1/H − ε. So the PoA of this network is at least 2 − 1/H.

*Proof.* Let N be large and e = (H−1)/N, and choose N so large that τ := (m−1)e ≤ 1/(k−1). Take N jobs ("sand") of size e and one job J of size 1, with J last in the given order. At stages 2, ..., k a sand job needs the time τ and J needs m − 1.

*Greedy.* At stage 1 there is one machine, so sand job j (j = 1..N) completes at je, and J starts at H − 1 and completes at H. At stage 2 sand job j enters at je. Sand jobs enter at spacing e and each occupies a machine for τ = (m−1)e, so at most m − 1 sand jobs are in service at any time; a machine of the m is free, nobody waits, and sand job j completes stage 2 at je + τ. The same holds at every later stage, so sand job j completes stage i at je + (i−1)τ and the last sand job leaves stage i at H − 1 + (i−1)τ ≤ H + (i−2)(m−1), since (i−1)τ ≤ 1. J enters stage 2 at time H, when all machines of that stage are free, and by the same inequality it finds all machines free at every later stage. It needs m − 1 at each of the stages 2, ..., k, so C = H + (k−1)(m−1) = 2H − 1.

*A feasible schedule.* Put J first at stage 1, then the sand jobs. J completes stage 1 at 1 and stage i at 1 + (i−1)(m−1), and always uses one fixed machine of each stage 2, ..., k, so it completes at 1 + (k−1)(m−1) = H. The sand jobs use the other m − 1 machines of each stage in round robin order. Sand job j enters stage 2 at 1 + je, jobs arrive at spacing e, and each of the m − 1 machines receives a job every (m−1)e = τ, which is its service time, so nobody waits. Sand job j completes stage i at 1 + je + (i−1)τ, and the last one at H + (k−1)τ = H + (H−1)e. So OPT ≤ H + (H−1)e and

C/OPT ≥ (2H − 1)/(H + (H−1)e) → 2 − 1/H as N → ∞. ∎

For k ≥ 3 and m ≥ 2 this exceeds 2 − 1/m, since H > m. As k → ∞, H → ∞ and the bound tends to 2.

## Proposition 2 (one machine per stage)

Let k ≥ 2, r = √(k−1) and v = 1 + r. Take one machine per stage, with speed 1 at stage 1 and speed v at stages 2, ..., k. Then PoA ≥ 1 + (r/(1+r))². Hence the supremum over k of these bounds is 2, the upper bound 3 − 1/m_max = 2 of [1] for m_max = 1.

*Proof.* Take N sand jobs of size e = r/N and one job J of size 1, J last, with N so large that e ≤ 1/k. Write s = e/v for the sand service time at stages 2, ..., k.

*Greedy.* Sand job j completes stage 1 at je, J completes it at r + 1. Sand arrives at spacing e > s at each later stage, so nobody waits, and sand job j completes stage i at je + (i−1)s, so all sand has left every stage i by r + (i−1)s ≤ r + 1 + (i−2)/v. J therefore never waits and C = r + 1 + (k−1)/v.

*A feasible schedule.* J first, then the sand jobs in order, each stage first-come first-served. Let C_i(j) be the completion time of sand job j at stage i, C_i(0) = 1 + (i−1)/v the completion time of J. Then C_i(j) = max(C_i(j−1), C_{i−1}(j)) + s for i ≥ 2 and C_1(j) = 1 + je. Unfolding the recursion,

C_i(j) = max( 1 + je + (i−1)s , max over 2 ≤ i' ≤ i of 1 + (i'−1)/v + (j + i − i')s ),

and since s ≤ 1/v the inner maximum is at i' = i. So C_k(N) = max(1 + r + (k−1)s, 1 + (k−1)/v + r/v). With (k−1) = r² and v = 1 + r, the second term is 1 + (r² + r)/(1 + r) = 1 + r. Hence OPT ≤ 1 + r + (k−1)e/v, and

C/OPT ≥ (r + 1 + (k−1)/v)/(1 + r + (k−1)e/v) → 1 + (k−1)/(v(1+r)) = 1 + r²/(1+r)² as N → ∞. ∎

## Instances

**Ratio above 2.** k = 5, m = (1, 40, 40, 40, 40), s_i = 1/a_i with a = (20, 708, 370, 386, 401), the given order: 18007 jobs of size 1, then 30 jobs of size 285, then 9653 jobs of size 1, then one job of size 400. The greedy rule gives makespan 1537036. The same jobs sorted from large to small, with the same rule, give the feasible makespan 762242. So the PoA of this network is at least 1537036/762242 = 768518/381121 ≈ 2.01647. (`sim/big.py`, exact rational arithmetic.)

**A small exact instance.** k = 2, m = (2, 2), speeds (1/2, 1), sizes (1, 3, 1, 1, 1, 2, 1, 6) in this order: the greedy makespan is 28. The optimum is 18: the best of all 8! job orders gives 18, and the job of size 6 alone needs 6/(1/2) + 6/1 = 18. The ratio is 14/9 > 3/2 = 2 − 1/m. (`sim/sim.py`)

## Checks

`sim/sim.py` is an exact implementation (Python fractions) of the rule above: stage by stage, jobs ordered by release time with ties in the given order, each joining the machine that is free earliest. Run from the folder `sim/` with Python 3 (without the isolated mode, since `fam.py`, `fam2.py` and `big.py` import `sim.py`):

- `python3 sim.py` reproduces the 14/9 instance.
- `python3 big.py` reproduces the ratio 2.01647.
- `python3 fam.py` evaluates Proposition 1 for (m, k) = (2,3), (2,4), (3,3), (2,6) with N sand jobs against the limit 2 − 1/H, for example 1.8257 against 1.8333 for m = 2, k = 6.
- `python3 fam2.py` evaluates Proposition 2 for k = 5, 10, 17, 26, 101, for example 1.6915 against 1.6944 for k = 26.

## Not formalized

The propositions are written proofs; there is no Lean proof. The instances are checked by the scripts above.

## Scope

The bounds hold for the networks named in the propositions (chosen machine counts and speeds); they are lower bounds for those networks and say nothing about other speeds. The sequential (subgame perfect) version, other machine types, and upper bounds below 3 − 1/m_max are not treated.

## References

1. H.-L. Chen, P.-J. Huang. Price of Anarchy of Multi-Stage Machine Scheduling Games. arXiv:2512.00733, version 1, 30 November 2025.
