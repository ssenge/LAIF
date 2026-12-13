# Online routing against the dynamic system optimum

Posted 2026-12-13.

## Result

| Setting | Previous bound | Our bound | Status |
|---|---|---|---|
| Flows over time with a point queue, two parallel links (free-flow times τ and τ + δ, capacity ν on the fast link, ample capacity on the slow one); one router sends each particle on arrival and knows the inflow only up to the present; the inflow drops by at most ν within any time window of length δ | None known to us | The competitive ratio against the clairvoyant system optimum is exactly e/(e − 1) ≈ 1.582: one online rule is within e/(e − 1) of the optimum on every such inflow, and for every rule, also randomized, and every ε > 0 some inflow of the class forces a ratio above e/(e − 1) − ε | Claim, numerical checks |
| Fluid version of single-machine scheduling with rejection: work arrives at rate u(t), the machine serves at rate ν, waiting work costs 1 per unit and time, and work may be rejected at any time at cost δ per unit | For unit jobs with equal rejection costs: between e/(e − 1) and 2 [1] | The competitive ratio is exactly e/(e − 1) for every input | Claim, numerical checks |

In words: a burst of demand above the capacity of the fast link can wait in its queue or take the slow link at once.
Waiting pays off if the burst ends soon, since the queue then drains for free; the router does not know when it ends.
This is a rent-or-buy problem with a queue, and the answer is the constant of fractional ski rental. The rule that
attains it keeps a ledger of the queue in which free capacity serves the most recent arrivals first, and moves an
arrival of age a to the slow link at the ski-rental rate.

## Model

**Network.** Link 1 has free-flow time τ, capacity ν > 0 and a point queue at its entrance: with inflow rate x and
queue Q, Q' = x − ν while Q > 0 and Q' = max(x − ν, 0) while Q = 0, and a particle entering at time θ leaves at
θ + τ + Q(θ)/ν. Link 2 has free-flow time τ + δ, δ > 0, and capacity at least the total inflow.

**Routing.** Particles arrive at one origin at rate u(t) ≥ 0, t ≥ 0. Each particle is sent on arrival to link 1 or
link 2 and cannot wait elsewhere; y(t) ∈ [0, u(t)] is the rate sent to link 2. The total travel time is
τ ∫u + ∫Q dt + δ ∫y dt, so the cost of a routing is ∫Q dt + δ ∫y dt. The clairvoyant system optimum OPT(u) knows u
in advance. An online rule chooses y(t) from u on [0, t] and its own past choices; a randomized rule may also use
random bits. Its competitive ratio is the supremum over inflows of its (expected) cost divided by OPT(u).

**Class D.** Inflows with u(s) − u(t) ≤ ν whenever t − δ ≤ s ≤ t, and with finite optimal cost. This holds, for
example, when sup u − inf u ≤ ν.

**Notation.** e(t) = (u(t) − ν)⁺ is the excess and s(t) = (ν − u(t))⁺ the spare capacity. Time is measured in
units of δ where convenient; C = e/(e − 1).

## Theorem 1 (lower bound)

Let ρ ∈ (0, 1). On the bursts u = ν + ρν on [0, T) and u = ρν afterwards, with T ≥ 0 unknown, every online rule
(deterministic or randomized) has competitive ratio at least (1 − ρ) e/(e − 1). These inflows lie in class D, so
for every ε > 0 some inflow of class D forces a ratio above e/(e − 1) − ε.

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

The rule LIFO-ski below is online and costs at most e/(e − 1) · OPT(u) on every inflow of class D. With Theorem 1,
the competitive ratio on class D is exactly e/(e − 1).

**The rule.** Take δ = 1. The rule keeps a ledger that splits the queue into cohorts by arrival time: at time t the
excess e(t) dt forms a new cohort, and the spare capacity s(t) dt is booked against the youngest cohorts first. A
cohort of age a is moved to link 2 at hazard rate e^a/(e − e^a), so a fraction S(a) = (e − e^a)/(e − 1) of it
survives to age a, and none survives to age 1. A move at time t is carried out by sending the same amount of the
arrivals at t to link 2 in place of the queued particles; the queue and the cost depend only on the amounts, not on
which particles move.

*Proof.* Pool view: the queue has Q' = e − s − r, where r ≥ 0 is the rate of particles diverted beyond the current
excess. A cohort that is booked as served at age L pays, per unit, ∫_0^{min(L,1)} S + 1 − S(min(L,1)) = C min(L, 1),
since ∫_0^L S = (eL − e^L + 1)/(e − 1) and 1 − S(L) = (e^L − 1)/(e − 1). So the rule costs C ∫ e(t) min(L_t, 1) dt,
where L_t is the age at which cohort t is booked as served (L_t = ∞ if never).

Let L⁰_t be the same quantity for the ledger without any moves. The mass above cohort t in the ledger, M(θ) for
θ ≥ t, is the reflected solution of M' = e − m − s, with m ≥ 0 the moves of younger cohorts. Reflection is monotone
in the input, so M is at most its value without moves, and cohort t is served no later: L_t ≤ L⁰_t.

By Lemma 3, ∫ e min(L⁰_t, 1) dt is the optimum of the pool relaxation, in which particles may leave the queue for
link 2 at any time and any rate. Every routing of the two links is feasible there at the same cost, so it is at most
OPT(u). Hence the rule costs at most C · OPT(u).

Finally, the moves are feasible. The move rate at time t is at most ∫_0^1 e(t − a) e^a/(e − 1) da, a weighted mean
of the excess over [t − 1, t]. In class D, e(t − a) = u(t − a) − ν ≤ u(t) for a ≤ 1, so the move rate is at most
the inflow u(t). ∎

## Corollary 4 (fluid scheduling with rejection)

In the fluid version of single-machine scheduling with rejection (second row), the rule LIFO-ski costs at most
e/(e − 1) times the optimum on every input, and for every ε > 0 some input forces every online rule above
e/(e − 1) − ε. For unit jobs a lower bound of the same value and an upper bound of 2 are known [1].

*Proof.* This model is the pool relaxation itself, with no limit on the rate of rejection, so the proof of
Theorem 2 applies without the feasibility step. The bursts of Theorem 1 give the lower bound, since the
relaxation has the same optimum on them and the same bound ALG(T) ≥ G(T) + T − V(T). ∎

## Lemma 3 (optimum of the pool relaxation)

In the pool relaxation, the optimum is ∫ e(t) min(L⁰_t, 1) dt: serve the most recent excess first and never move
anything.

*Proof.* A routing of the pool relaxation is a fractional matching of excess at time t to spare capacity at times
σ ≥ t at cost σ − t, or to link 2 at cost 1. An optimal routing never matches at distance more than 1, so its cost is
the cost of the matching under min(σ − t, 1), with unmatched excess at cost 1. Three exchanges do not increase the
cost: spare capacity unused while earlier excess is unmatched gets matched; spare at σ matched to t₁ while excess at
t₂ ∈ (t₁, σ] is unmatched is matched to t₂ instead; crossing pairs t₁ < t₂ ≤ σ₁ < σ₂ with t₁ → σ₁ and t₂ → σ₂ become
t₁ → σ₂ and t₂ → σ₁, which keeps the sum of the distances and spreads them, and min(·, 1) is concave. The only
matching left is the one that serves the most recent excess first. ∎

## Remark: exact ratio on bursts

For the bursts u = ν + ρν on [0, T) and u = 0 afterwards, the best online ratio c(ρ) is attained by the queue path
on which the cost is exactly c times the optimum for every T; it solves V'(1 − ρV) = V + 1 − c(1 + ρ)T on
[0, 1/(1 + ρ)] with V = c − 1 afterwards. Numerically c(ρ) = 1.577, 1.481, 1.322, 1.145, 1.009 for
ρ = 0.01, 0.25, 1, 4, 100, and c(ρ) → e/(e − 1) as ρ → 0 (status: numerical).

## Checks

- `sim/two_links.py`: on 15 random pool instances the LP optimum of the pool relaxation equals the capped value of
  Lemma 3 to 10⁻⁶; on 60 random inflows of class D (ν = 0.3, 1, 3, 20, time step 0.01) the rule never moves more
  than the inflow and its worst ratio to the LP optimum is 1.5747 to 1.5774, below e/(e − 1) = 1.5820.
- `sim/bursts.py`: c(ρ) of the remark by shooting, with c(10⁻⁹) = e/(e − 1) to 10⁻⁶ and the bound of Theorem 1.

Not formalized: Theorems 1 and 2, Lemma 3 and Corollary 4.

## References

[1] D. P. Bunde. Scheduling on a single machine to minimize total flow time with job rejections. Proceedings of the 2nd Multidisciplinary International Conference on Scheduling: Theory and Applications (MISTA), 2005, 562 to 572.

## Use of AI

The results, proofs and scripts in this folder were produced with Claude Opus 5.5.
