# Online routing against the dynamic system optimum

Posted 2026-12-13.

## Result

| Setting | Previous bound | Our bound | Status |
|---|---|---|---|
| Flows over time with a point queue, two parallel links (free-flow times τ and τ + δ, capacity ν on the fast link, ample capacity on the slow one); one router sends each particle on arrival and knows the inflow only up to the present | None known to us | The competitive ratio against the clairvoyant system optimum is exactly e/(e − 1) ≈ 1.582 for arbitrary inflows: one online rule is within e/(e − 1) of the optimum on every inflow, and for every rule, also randomized, and every ε > 0 some inflow forces a ratio above e/(e − 1) − ε | Lower bound, also for randomized rules: Lean. Upper bound: Claim, numerical checks; cost per cohort in Lean |
| Fluid version of single-machine scheduling with rejection: work arrives at rate u(t), the machine serves at rate ν, waiting work costs 1 per unit and time, and work may be rejected at any time at cost δ per unit | For unit jobs with equal rejection costs: between e/(e − 1) and 2 [1] | The competitive ratio is exactly e/(e − 1) for every input | Claim, numerical checks; analytic steps in Lean |

In words: a burst of demand above the capacity of the fast link can wait in its queue or take the slow link at once.
Waiting pays off if the burst ends soon, since the queue then drains for free; the router does not know when it ends.
This is a rent-or-buy problem with a queue, and the answer is the constant of fractional ski rental. The rule that
attains it gives each unit of excess a clock that advances with the cumulative inflow since its arrival, and sends
traffic to the slow link at the ski-rental rate of these clocks. Reading the time in this way keeps the detours within
the inflow, even when the inflow stops. The optimum has a closed form, the largest backlog built up within the last δ
time units, integrated over time.

## Model

**Network.** Link 1 has free-flow time τ, capacity ν > 0 and a point queue at its entrance: with inflow rate x and
queue Q, Q' = x − ν while Q > 0 and Q' = max(x − ν, 0) while Q = 0, and a particle entering at time θ leaves at
θ + τ + Q(θ)/ν. Link 2 has free-flow time τ + δ, δ > 0, and capacity at least the total inflow.

**Routing.** Particles arrive at one origin at rate u(t) ≥ 0, t ≥ 0. Each particle is sent on arrival to link 1 or
link 2 and cannot wait elsewhere; y(t) ∈ [0, u(t)] is the rate sent to link 2. The total travel time is
τ ∫u + ∫Q dt + δ ∫y dt, so the cost of a routing is ∫Q dt + δ ∫y dt. The clairvoyant system optimum OPT(u) knows u
in advance. An online rule chooses y(t) from u on [0, t] and its own past choices; a randomized rule may also use
random bits. Its competitive ratio is the supremum over inflows of its (expected) cost divided by OPT(u).

**Notation.** e(t) = (u(t) − ν)⁺ is the excess and s(t) = (ν − u(t))⁺ the spare capacity. Time is measured in
units of δ where convenient; C = e/(e − 1).

The cost leaves out the free-flow part τ ∫u, which is the same for every routing. For τ = 0 it is the total travel time.
For τ > 0 the upper bound also holds for the total travel time; the lower bound concerns the cost without this part.

**Related work.** Online routing on capacity-constrained parallel networks has been studied in a static model,
with worst-case limits of deterministic rules, in [2]; flow time with rejection penalties on a single machine, with
rejection at any time, in [1, 3].

## Theorem 1 (lower bound)

Let ρ ∈ (0, 1). On the bursts u = ν + ρν on [0, T) and u = ρν afterwards, with T ≥ 0 unknown, every online rule
(deterministic or randomized) has competitive ratio at least (1 − ρ) e/(e − 1). So for every ε > 0 some inflow forces
a ratio above e/(e − 1) − ε. (These inflows drop by at most ν at any time.)

*Proof.* Scale so that δ = 1 and the excess ρν = 1. A deterministic rule meets the same inflow on [0, T) for every
T, so its queue V(T) at the end of the burst is a function of T, with V(0) = 0, |V'| bounded and 0 ≤ V(T) ≤ T. Let
G(T) = ∫_0^T V. During the burst the rule pays G(T) for the queue and at least T − V(T) for the detour, so
ALG(T) ≥ G(T) + T − V(T). Let OPT₀(T) = T²/2 for T ≤ 1 and T − 1/2 for T > 1. The routing that queues the excess
of the last min(T, 1) time units and sends the rest to link 2 costs OPT₀(T) plus the drain V²/(2(ν − ρν)) of its
final queue V = min(T, 1), which is at most ρ/(1 − ρ) times OPT₀(T) in these units; so OPT(T) ≤ OPT₀(T)/(1 − ρ).
If the rule has ratio c, put c' = c/(1 − ρ); then G' ≥ G + T − c' OPT₀(T) for all T. On [0, 1] this gives
G(1) ≥ ∫_0^1 e^{1−s}(s − c's²/2) ds = (e − 2) − c'(2e − 5)/2. On [1, ∞), with P(T) = (c' − 1)T + c'/2 − 1,
(G − P)' ≥ G − P; if G(1) > P(1), then G − P grows like e^T, which contradicts G(T) ≤ T²/2. Hence
(e − 2) − c'(2e − 5)/2 ≤ 3c'/2 − 2, that is c' ≥ e/(e − 1). For a randomized rule the bound ALG(T) ≥ G(T) + T − V(T) is linear in the path, so its mean path satisfies
the same inequalities and the same argument applies. ∎

## Theorem 2 (upper bound)

The rule below is online and costs at most e/(e − 1) · OPT(u) on every locally integrable inflow u. With Theorem 1, the
competitive ratio on two links is exactly e/(e − 1).

**Alive excess.** Take δ = 1. Let U(t) = ∫_0^t u and N(t) = U(t) − νt. The excess that arrives at time θ is alive at
t ≥ θ if N ≥ N(θ) on [θ, t]; write θ ∈ A_t, and let L(θ) be the time for which it stays alive. This is the waiting
time of that excess if nothing is sent to link 2 and spare capacity serves the most recent excess first.

**The rule.** The clock of the excess θ is κ_θ(t) = (U(t) − U(θ))/ν. With g(x) = e^x/(e − 1) on [0, 1) and g = 0 on
[1, ∞), send to link 2 at time t the rate

r(t) = (u(t)/ν) ∫_0^t e(θ) 1[θ ∈ A_t] g(κ_θ(t)) dθ.

It depends on u on [0, t] only. Put G(x) = ∫_0^x g = min((e^x − 1)/(e − 1), 1) and S = 1 − G.

*Feasible: 0 ≤ r ≤ u.* As e ≤ u and d/dθ of ν G(κ_θ(t)) is −u(θ) g(κ_θ(t)), the integral is at most
∫_0^t u(θ) g(κ_θ(t)) dθ = ν G(κ_0(t)) ≤ ν.

*Clock and age.* κ_θ(t) = t − θ + (N(t) − N(θ))/ν. So the clock is at least the age while θ is alive, and it equals
L(θ) at the end, where N(θ + L(θ)) = N(θ).

*A count of alive excess.* For s ≤ t, ∫_s^t e(θ) 1[θ ∈ A_t] dθ = N(t) − min over [s, t] of N. (1)
Indeed M(θ) = min of N over [θ, t] is nondecreasing and absolutely continuous in θ, constant near every θ that is not
alive at t, and M' = N' = u − ν = e at almost every θ that is alive.

*Queue.* If θ is alive at t, it is alive at all times in [θ, t]. So for s ≤ t,
∫_s^t r ≥ ∫_s^t e(θ) 1[θ ∈ A_t] ∫_θ^t (u(x)/ν) g(κ_θ(x)) dx dθ = ∫_s^t e(θ) 1[θ ∈ A_t] G(κ_θ(t)) dθ.
The queue is Q(t) = max over s ≤ t of N(t) − N(s) − ∫_s^t r, hence by (1)
Q(t) ≤ ∫_0^t e(θ) 1[θ ∈ A_t] S(κ_θ(t)) dθ.

*Cost.* Integrate this bound and r over t and change the order of integration. Per unit of excess θ, with
ℓ = min(L(θ), 1), waiting costs at most ∫_0^ℓ S(a) da, since the clock is at least the age, S is nonincreasing and
S = 0 on [1, ∞). The detour costs G(κ) at the end of life, which is G(ℓ). Since
∫_0^ℓ S + G(ℓ) = (e/(e − 1)) ℓ, the cost is at most (e/(e − 1)) ∫ e(θ) min(L(θ), 1) dθ, which is
(e/(e − 1)) OPT(u) by Lemma 3. ∎

## Corollary 4 (fluid scheduling with rejection)

In the fluid version of single-machine scheduling with rejection (second row), the rule of Theorem 2, read as a rejection
rate, costs at most e/(e − 1) times the optimum on every input, and for every ε > 0 some input forces every online rule above
e/(e − 1) − ε. For unit jobs a lower bound of the same value and an upper bound of 2 are known [1].

*Proof.* This model is the relaxation of Lemma 3, which has the same optimum, and the rule is a schedule of this model with
the same cost. For the lower bound, let Z(t) be the amount rejected up to time t on the burst that never ends. In the
units of Theorem 1 the work that waits is at least t − Z(t), so the cost on a burst of length T is at least
∫_0^T (t − Z) dt + Z(T) for all T at which Z is continuous, which is the inequality used there for almost every T. ∎

## Lemma 3 (the clairvoyant optimum)

With δ = 1, for every locally integrable inflow, infinite values included,

OPT(u) = ∫_0^∞ D(t) dt = ∫_0^∞ e(θ) min(L(θ), 1) dθ, where D(t) = max of N(t) − N(s) over max(t − 1, 0) ≤ s ≤ t.

The optimum sends excess to link 2 on arrival exactly if L(θ) > 1. It is also the optimum of the relaxation in which
particles may leave the queue for link 2 at any time and in any amount.

*Proof.* By (1), D(t) is the excess of the last time unit that is alive at t; integrating over t gives the second form.
Lower bound: let Z(t) be the amount sent to link 2 up to time t in the relaxation and Q the amount that waits. Link 1
serves at most ν(t − s) in [s, t], so N(t) − N(s) ≤ Q(t) + Z(t) − Z(s), and D(t) ≤ Q(t) + Z(t) − Z(max(t − 1, 0)).
Integrate over [0, T]: the terms in Z give ∫_{T−1}^T Z ≤ Z(T), so ∫_0^T D ≤ ∫_0^T Q + Z(T). Let T → ∞.
Upper bound: let y = e 1[L > 1]. Then ∫_s^t y ≥ ∫_s^t e(θ) 1[θ ∈ A_t, L(θ) > 1] dθ, and as in Theorem 2
Q(t) ≤ ∫_0^t e(θ) 1[θ ∈ A_t, L(θ) ≤ 1] dθ. The cost is at most ∫ e 1[L ≤ 1] L + ∫ e 1[L > 1]. ∎

## Remark: ratio on bursts of fixed intensity

For the bursts u = ν + ρν on [0, T) and u = 0 afterwards, consider the queue path on which the cost is exactly c times
the optimum for every T; it solves V'(1 − ρV) = V + 1 − c(1 + ρ)T on [0, 1/(1 + ρ)] with V = c − 1 afterwards, where
c = c(ρ) makes V continuous. Numerically c(ρ) = 1.577, 1.481, 1.322, 1.145, 1.009 for ρ = 0.01, 0.25, 1, 4, 100, and
c(ρ) → e/(e − 1) as ρ → 0 (status: numerical). So smaller ratios are possible on bursts of a fixed intensity.

## Checks

- `sim/clock_rule.py`: the rule of Theorem 2 on 67 piecewise constant inflows with ν = 1 (bursts, bursts followed by a
  phase at capacity, three-phase inflows, random inflows that drop to zero). At time steps 0.02 and 0.01 it never sends
  more than the inflow to link 2, and its largest ratio to the optimum is 1.575. The formula of Lemma 3 agrees with a
  linear program for the discretized problem to a relative difference of 10⁻¹².
- `sim/two_links.py`: on 15 random instances the optimum of the linear program of the relaxation equals the value of
  Lemma 3 to 10⁻⁶. It also holds the inflows and the linear program used by `sim/clock_rule.py`.
- `sim/bursts.py`: c(ρ) of the remark by shooting, with c(10⁻⁹) = e/(e − 1) to 10⁻⁶ and the bound of Theorem 1.

## Lean

`lean/OnlineDso/` (Lean 4 with Mathlib; `lean/axioms.txt` lists only `propext`, `Classical.choice` and
`Quot.sound`). The Lean model uses the units δ = 1 and ρν = 1, so ν = 1/ρ, and counts the cost ∫Q dt + ∫y dt over
[0, ∞). The queue is the reflection at zero of the net inflow ∫_0^t (u − y − ν), which is the solution of the queue
equation of the model. The optimum is the infimum of the cost over all feasible routings.

- `Lower.lean`: the model (`burst`, `queue`, `Feasible`, `cost`, `opt`, `Causal`), the offline routing of the
  proof of Theorem 1 with its exact cost (`wit_feasible_cost`, `opt_le_witCost`), the reduction of an online rule
  to its path on the burst that never ends (`path_props`, `lower_core`), and Theorem 1 for deterministic rules
  (`lower_bound`): every causal rule with ratio c on all bursts has c ≥ (1 − 1/ν) e/(e − 1).
- `Rand.lean`: Theorem 1 for randomized rules (`lower_bound_random`): a family of causal rules indexed by the
  outcomes of a probability space, jointly measurable in outcome and time, with expected ratio c on all bursts
  has the same bound.
- `NonVac.lean`: `nonvacuous_lower`: the rule that queues the excess up to time 1 and sends it to link 2
  afterwards is causal and has ratio 16 + 4/(ν − 1) on all bursts, so the hypotheses of Theorem 1 can hold. It
  uses the bound `opt_ge` on the optimum of every burst from below.
- `RandNV.lean`: `nonvacuous_random`: the hypotheses of the randomized version hold for a point seed with the
  same rule.
- `Dual.lean`: `weak_duality`: for every inflow u and every function p(t) = ∫_t^H (−q) with q ≥ −1 and 0 ≤ p ≤ 1 on
  [0, H], every feasible routing costs at least ∫_0^H p(u − ν), a lower bound on the optimum for every inflow; with
  `triangle_swap` (order of integration over 0 ≤ s ≤ t ≤ H) and `weighted_monotone_nonneg` (a weight with
  nonnegative tails integrates to a nonnegative value against a monotone function).
- `Ski.lean`: `cohort_cost`: ∫_0^L S + (1 − S(L)) = (e/(e − 1)) L, the cost per cohort in Theorem 2; `S_zero`,
  `S_one`, `S_nonneg` and `move_weights` (the ski-rental weights e^a/(e − 1) integrate to one on [0, 1]); the
  comparison steps `head_bound`, `tail_growth`, `tail_forces` and `ratio_ge` used by Theorem 1; `nonvacuous_ski`.

Not formalized: the rule of Theorem 2 and its proof apart from the cost per unit of excess, Lemma 3, and Corollary 4.

## References

[1] D. P. Bunde. Scheduling on a single machine to minimize total flow time with job rejections. Proceedings of the 2nd Multidisciplinary International Conference on Scheduling: Theory and Applications (MISTA), 2005, 562 to 572.

[2] D. Jalota, D. Paccagnan, M. Schiffer, M. Pavone. Online routing over parallel networks: deterministic limits and data-driven enhancements. INFORMS Journal on Computing, 2023.

[3] S.-H. Chan, T.-W. Lam, L.-K. Lee. Scheduling for weighted flow time and energy with rejection penalty. Theoretical Computer Science, 2012.

## Use of AI

The results, proofs and scripts in this folder were produced with Claude Opus 5.5.
