# The price of old information for decentralized routers

Posted 2026-12-11.

## Result

| Setting | Previous bound | Our bound | Status |
|---|---|---|---|
| Flows over time with a point queue, two parallel links (free-flow times τ and τ + δ, capacity ν₁ on the fast link), k routers; each router knows its own inflow at once and everything else Δ time units late; the total rate rises by β ≥ s per router of an unknown set at an unknown time, s the free capacity of the fast link; total travel time against the dynamic system optimum | Equilibria with predicted travel times [1, 2]; route choice with stale information [3, 4]; to our knowledge no bound for every online rule | Every rule, deterministic or randomized, loses at least δa − δ√(2ν₁δa)/k on some set of routers, with a = (1 − 1/k)sΔ; sharing the old free capacity equally loses at most δa. So the price of Δ-old information is δ(1 − 1/k)sΔ up to a term of order √Δ, and it vanishes for one router | Claim; numerical check |

In words: a router that sees its own demand rise does not know whether the others rose at the same time. If it takes
the free capacity of the fast link, all routers may do so together and build a queue; if it leaves the capacity
unused, the optimum, which knows who rose, uses it. A quadratic queue cost against a linear detour cost fixes the
balance, and to first order every rule loses the detour cost of the share 1 − 1/k of the free capacity over one
delay Δ. A single router, or a central router that sees all demand, loses nothing.

## Model

**Network.** Link 1 has free-flow time τ, capacity ν₁ > 0 and a point queue at its entrance: with inflow rate f₁
and queue q, q' = f₁ − ν₁ while q > 0 and q' = max(f₁ − ν₁, 0) while q = 0, and a particle entering at time θ
leaves at θ + τ + q(θ)/ν₁. Link 2 has free-flow time τ + δ with δ > 0 and capacity at least the total inflow, so it
never holds a queue.

**Routers and information.** Routers 1, ..., k, k ≥ 2, receive particles at rates u_j(t) and send every particle on
arrival to link 1 or link 2; they cannot hold particles. At time t router j knows its own inflow up to time t and
everything else (the other inflows, all routing decisions, the queue) up to time t − Δ, with Δ > 0. A rule maps
this information to a split, deterministically or with random choices.

**Instances.** The network is empty at a start time −T₀ ≤ −Δ. Up to time 0 the rates are constant with total
U₀ = ν₁ − s, 0 < s ≤ ν₁. At time 0 every router of a set S ⊆ {1, ..., k} raises its rate by β ≥ s, and the rates
stay constant afterwards. The rule may know k, ν₁, s, β, δ, Δ and the time 0; only S is unknown.

**Measure.** The loss of a rule on an instance is liminf_{T→∞} of the total travel time of the particles entering
in [−T₀, T], minus the same total for the dynamic system optimum, which knows S. Up to time 0 the optimum sends all
particles to link 1, and for S ≠ ∅ it sends rate exactly ν₁ to link 1 from time 0 on (the total is at least
ν₁ − s + β ≥ ν₁); it never holds a queue.

## Theorem

**Theorem 1.** Let a = (1 − 1/k)sΔ and

  L* = min_{V ≥ 0} max(δ(a − V/k), V²/(2ν₁)) = V*²/(2ν₁),  V* = −ν₁δ/k + √((ν₁δ/k)² + 2ν₁δa).

(i) For every rule there is a set S with expected loss at least L*, and L* ≥ δa − δ√(2ν₁δa)/k.

(ii) The share rule has loss at most δa on every instance with S ≠ ∅: a router whose rate rises at time 0 sends
min(β, s/k) of the rise to link 1 and the rest to link 2 until time Δ, all routers otherwise send their particles
as the optimum would for the rates they know, and from time Δ on the routers fill link 1 up to ν₁ in the order of
their index. With |S| = r its loss is exactly δ(1 − r/k)sΔ.

So L* ≤ inf over rules of the worst loss ≤ δa, and the ratio of the two bounds tends to 1 as sΔ/(ν₁δ) grows.
For k = 1, a = 0 and the router loses nothing.

## Proof

*Deficit and queue.* Write f₁ for the link-1 inflow of the rule and D(t) for the link-1 volume of the optimum on
[−T₀, t) minus that of the rule. Up to time 0 the optimum sends everything to link 1, so D(0) ≥ 0. From time 0 on
the optimum sends ν₁, so D' = ν₁ − f₁, and D' + q' = 0 while q > 0 and D' + q' = max(ν₁ − f₁, 0) ≥ 0 while q = 0:
D + q never decreases on [0, ∞). Every particle has the free-flow time of its link plus its wait in the queue,
so for the particles entering in [−T₀, T] the rule pays δD(T) more free-flow time than the optimum, and its waiting
time is at least ∫ q over [−T₀, T] plus q(T)²/(2ν₁) for the particles still queued at T (the queue is served at
rate ν₁). If ∫_0^∞ q = ∞, then δD(T) + q(T)²/(2ν₁) ≥ δ(D(0) + q(0)) − ν₁δ²/2 and the loss is infinite.
Otherwise q(T) → 0, since q is Lipschitz, and

  loss ≥ δ(D(Δ) + q(Δ)) + ∫_Δ^∞ q.

*Two kinds of instances.* Up to time Δ, router j sees no change of the others, so its link-1 volume on [0, Δ) is
F_j¹ if j ∈ S and F_j⁰ if j ∉ S, the same random variables in every instance. The routers outside S receive at most
U₀Δ = (ν₁ − s)Δ on [0, Δ) together, so Σ_j F_j⁰ ≤ (ν₁ − s)Δ.

- S = {1, ..., k}: q(Δ) ≥ Σ_j F_j¹ − ν₁Δ, and V := max(Σ_j F_j¹ − ν₁Δ, 0). After Δ the queue falls at rate at most
  ν₁, so ∫_Δ^∞ q ≥ V²/(2ν₁), and D(Δ) + q(Δ) ≥ D(0) + q(0) ≥ 0. The loss is at least V²/(2ν₁).
- S = {j}: D(Δ) ≥ D_j := ν₁Δ − F_j¹ − Σ_{i≠j} F_i⁰, and the loss is at least δD_j. Summing,
  Σ_j D_j = kν₁Δ − Σ_j F_j¹ − (k − 1)Σ_j F_j⁰ ≥ kν₁Δ − (ν₁Δ + V) − (k − 1)(ν₁ − s)Δ = (k − 1)sΔ − V,
  so some j has D_j ≥ a − V/k.

Taking expectations, Jensen's inequality gives E[V²] ≥ E[V]², and some j has E[D_j] ≥ a − E[V]/k. With v = E[V] the
worst of these k + 1 instances has expected loss at least max(δ(a − v/k), v²/(2ν₁)) ≥ L*. The first term decreases
and the second increases in v, so the minimum is at their crossing, which is the stated V*; since V* ≤ √(2ν₁δa),
L* = δ(a − V*/k) ≥ δa − δ√(2ν₁δa)/k.

*Share rule.* Before time 0 the total is below ν₁ and all particles take link 1 without a queue. On [0, Δ) the
link-1 inflow is ν₁ − s + r·min(β, s/k) = ν₁ − s + rs/k ≤ ν₁, so no queue forms, and the optimum sends
(1 − r/k)sΔ more to link 1. From time Δ on every router knows all rates as of time 0, which are the current ones,
and the rule equals the optimum. The loss is δ(1 − r/k)sΔ ≤ δa.

## Checks

- `sim/price_check.py` (Python 3, standard library only) checks, on random instances with 2 ≤ k ≤ 5:
  - the closed form of L* against a grid minimization;
  - 300 random rules, each with random link-1 profiles on the window with and without a rise: the worst of the
    instances S = {1, ..., k} and S = {j} has loss at least L*, where the loss is computed by integrating the
    queue on the window and completing with the best continuation;
  - the share rule for every |S| = r: no queue, loss δ(1 − r/k)sΔ;
  - 200 instances of the family of rules that take the share s/k and push a further volume at the end of the
    window: the best member lies between L* and δa.

## Scope

- **Not formalized.** The proof is a written proof; the script checks finite families of rules and instances.
- The instances are two links, one fast link with a queue and one slower link without, and one rise of the rates
  by β ≥ s per router. Falls of the rates, rises below the free capacity, several changes within one delay and
  networks with more links are not covered.
- The upper bound is attained by the share rule; the second-order term lies between −δ√(2ν₁δa)/k and 0 and is not
  determined exactly.

## Files

- `README.md`: this page with the proof.
- `sim/price_check.py`: the numerical checks.

## References

1. L. Graf, T. Harks, K. Kollias, M. Markl. Machine-learned prediction equilibrium for dynamic traffic assignment.
   arXiv:2109.06713.
2. L. Graf, T. Harks, M. Markl. Stochastic prediction equilibrium for dynamic traffic assignment. arXiv:2409.12650.
3. S. Fischer, B. Vöcking. Adaptive routing with stale information. Theoretical Computer Science, 2009.
4. M. Mitzenmacher. How useful is old information? IEEE Transactions on Parallel and Distributed Systems, 2000.

## Use of AI

The theorem, the proof, the checks and this page were produced with Claude Opus 5.5.
