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
attains it keeps a ledger of the queue in which free capacity serves the most recent arrivals first. Each entry runs a
clock, its age plus the time the younger entries need to drain, and moves to the slow link at the ski-rental rate of
that clock. Reading the clock ahead in this way keeps the moves within the inflow, even when the inflow stops.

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

The rule LIFO-ski below is online and costs at most e/(e − 1) · OPT(u) on every inflow u. With Theorem 1, the
competitive ratio on two links is exactly e/(e − 1).

**The rule.** Take δ = 1. The rule keeps a ledger that splits the queue into cohorts by arrival time: at time t the
excess e(t) dt forms a new cohort, and the spare capacity s(t) dt is booked against the youngest cohorts first. For a
cohort c let a_c(t) be its age and Y_c(t) the ledger mass of the cohorts younger than c, and let its clock be
κ_c(t) = max over t' ≤ t of a_c(t') + Y_c(t')/ν. A fraction S(κ_c) of the initial mass of c stays in the ledger,
with S(x) = (e − e^x)/(e − 1), and the rest is moved to link 2; at clock 1 nothing is left. A move at time t is
carried out by sending the same amount of the arrivals at t to link 2 in place of the queued particles; the queue
and the cost depend only on the amounts, not on which particles move.

*Proof.* Pool view: the queue has Q' = e − s − r, where r ≥ 0 is the rate of particles moved out of the ledger.

Cost per cohort. The clock is nondecreasing and at least the age. Let t* be the age at which cohort c leaves the
ledger, by service or because its clock reaches 1, and κ* its clock then; t* ≤ min(κ*, 1). Per unit of initial
mass the cohort pays ∫_0^{t*} S(κ_c) ≤ ∫_0^{t*} S(a) da ≤ ∫_0^{min(κ*,1)} S for waiting and 1 − S(min(κ*, 1)) for
moving, in total at most C min(κ*, 1), since ∫_0^x S = (ex − e^x + 1)/(e − 1) and 1 − S(x) = (e^x − 1)/(e − 1).

Clock against the optimum. Let L⁰_c be the age at which cohort c is served in the ledger without any moves. The mass
above c, Y_c, is the reflected solution of Y' = e − m − s, with m ≥ 0 the moves of younger cohorts; reflection is
monotone in the input, so Y_c(t) ≤ Y⁰_c(t), its value without moves. Without moves, the mass Y⁰_c(t) above c must be
served before c, at rate at most ν, so L⁰_c ≥ a_c(t) + Y⁰_c(t)/ν ≥ a_c(t) + Y_c(t)/ν for every t, and κ* ≤ L⁰_c.

Hence the rule costs at most C ∫ e(t) min(L⁰_t, 1) dt, which is C · OPT(u) by Lemma 3.

Moves are feasible. Fix t and order the cohorts in the ledger from the youngest. For a cohort at position z let W(z)
be the sum of m⁰ e^{κ}/(e − 1) over the cohorts up to z (m⁰ the initial mass) and D(z) their move rate. While the
clock of a cohort runs, its rate is 1 + Y'/ν with Y' = e − D (if u ≥ ν) or Y' = −s − D (if u < ν, cohorts below the
top), that is (u − D)/ν in both cases; a stopped clock moves nothing. So dD/dW ≤ (u − D)/ν, and D ≤ u(1 − e^{−W/ν})
< u at every position. The total move rate is below the inflow u(t) for every inflow. ∎

## Corollary 4 (fluid scheduling with rejection)

In the fluid version of single-machine scheduling with rejection (second row), the rule LIFO-ski costs at most
e/(e − 1) times the optimum on every input, and for every ε > 0 some input forces every online rule above
e/(e − 1) − ε. For unit jobs a lower bound of the same value and an upper bound of 2 are known [1].

*Proof.* This model is the pool relaxation, in which work may also leave at any time; the proof of Theorem 2
applies verbatim. The bursts of Theorem 1 give the lower bound, since the
relaxation has the same optimum on them and the same bound ALG(T) ≥ G(T) + T − V(T). ∎

## Lemma 3 (the clairvoyant optimum)

OPT(u) = ∫ e(t) min(L⁰_t, 1) dt, and this is also the optimum of the pool relaxation, in which particles may leave
the queue for link 2 at any time and any rate: serve the most recent excess first, send excess to link 2 at arrival
if it would wait more than δ, and never move queued particles.

*Proof.* A routing of the pool relaxation is a fractional matching of excess at time t to spare capacity at times
σ ≥ t at cost σ − t, or to link 2 at cost 1. An optimal routing never matches at distance more than 1, so its cost is
the cost of the matching under min(σ − t, 1), with unmatched excess at cost 1. Three exchanges do not increase the
cost: spare capacity unused while earlier excess is unmatched gets matched; spare at σ matched to t₁ while excess at
t₂ ∈ (t₁, σ] is unmatched is matched to t₂ instead; crossing pairs t₁ < t₂ ≤ σ₁ < σ₂ with t₁ → σ₁ and t₂ → σ₂ become
t₁ → σ₂ and t₂ → σ₁, which keeps the sum of the distances and spreads them, and min(·, 1) is concave. The only
matching left is the one that serves the most recent excess first. It never moves queued particles, and its queue
falls at the rate of the spare capacity, at most ν, so it is a routing of the two links. ∎

## Remark: exact ratio on bursts

For the bursts u = ν + ρν on [0, T) and u = 0 afterwards, the best online ratio c(ρ) is attained by the queue path
on which the cost is exactly c times the optimum for every T; it solves V'(1 − ρV) = V + 1 − c(1 + ρ)T on
[0, 1/(1 + ρ)] with V = c − 1 afterwards. Numerically c(ρ) = 1.577, 1.481, 1.322, 1.145, 1.009 for
ρ = 0.01, 0.25, 1, 4, 100, and c(ρ) → e/(e − 1) as ρ → 0 (status: numerical).

## Checks

- `sim/two_links.py`: on 15 random pool instances the LP optimum of the pool relaxation equals the value of
  Lemma 3 to 10⁻⁶. On bursts, bursts followed by a phase at capacity, three-phase inflows and random inflows that
  drop to zero (ν = 1, time step 0.01), the rule never moves more than the inflow, and its ratio to the LP optimum
  stays below e/(e − 1) up to the discretization error: the worst instance (a short burst, then a phase at
  capacity) gives 1.5831, 1.5805 and 1.5792 at time steps 0.01, 0.005 and 0.0025.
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

Not formalized: the ledger, the clock and the coupling of Theorem 2, the exchange argument of Lemma 3, and
Corollary 4.

## References

[1] D. P. Bunde. Scheduling on a single machine to minimize total flow time with job rejections. Proceedings of the 2nd Multidisciplinary International Conference on Scheduling: Theory and Applications (MISTA), 2005, 562 to 572.

[2] D. Jalota, D. Paccagnan, M. Schiffer, M. Pavone. Online routing over parallel networks: deterministic limits and data-driven enhancements. INFORMS Journal on Computing, 2023.

[3] S.-H. Chan, T.-W. Lam, L.-K. Lee. Scheduling for weighted flow time and energy with rejection penalty. Theoretical Computer Science, 2012.

## Use of AI

The results, proofs and scripts in this folder were produced with Claude Opus 5.5.
