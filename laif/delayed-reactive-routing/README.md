# Reactive routing with delayed travel times against the system optimum

Posted 2026-12-08.

## Result

| Setting | Previous bound | Our bound | Status |
|---|---|---|---|
| Flows over time with point queues, two parallel links with free-flow time τ and capacity ν, constant inflow u; every particle takes the link whose travel time was smallest Δ time units earlier; mean travel time against the dynamic system optimum | Oscillation of shortest-path routing with delayed measurements [5]; oscillations beyond a bifurcation point for smooth route choice with delayed information, numerically and by linearization [1, 2, 6, 7]; to our knowledge no exact gap to the system optimum | As T → ∞ and then δ → 0, the mean travel time exceeds the optimum by u(u − ν)Δ / (2ν²), which is Δ at full load u = 2ν, so the ratio tends to 1 + u(u − ν)Δ / (2ν²τ); for large T the excess lies between (u − ν)²Δ / (2u(2u − ν)) and Δ up to O(δ) terms. With current travel times the same rule is optimal up to an arbitrarily small term. The cycle arithmetic is in Lean | Proof.paper |
| The same rule on m parallel links with equal free-flow time τ and capacity ν, full load u = mν | As above | The excess over the optimum converges to exactly (m − 1)(m + 2)Δ/(2m) (Theorem 16), so the ratio tends to 1 + (m − 1)(m + 2)Δ/(2mτ): the loss grows linearly in m. If routes are fixed at departure with exact current travel times, behind a common approach of free-flow time τ₀, the ratio tends to 1 + (m − 1)(m + 2)τ₀/(2m(τ₀ + τ)); choosing at the branch point is optimal. Counting steps with the constants of Theorem 5 are in Lean | Proof.paper |
| Complete b-ary hierarchy of depth h, m = b^h routes, full load; every node has a local table over its own edges, Δ old | m parallel links of capacity ν with one delayed table at s lose at least mΔ/2 (Theorem 14) | The loss lies between hbΔ/2 and h(b − 1)Δ (Theorem 14), and is exactly Δ log₂ m for b = 2. Level sums with the constants of Theorem 10 are in Lean | Proof.paper |
| Series-parallel networks in which the capacities leaving each node sum to the capacity into it, any split of capacity at a split, full load, local tables at every split, Δ old | As above | The loss lies between Σ_v L_vΔ/c and Σ_v φ_v(k_v − 1)Δ over the splits v, with k_v outgoing edges, share φ_v of the flow and L_v = Σ_i i·ν_(i) over the capacities at v in non-increasing order without the smallest; for equal capacities L_v/c can be replaced by φ_v k_v/2, and if every split has two edges the loss is exactly Σ_v φ_vΔ (Theorems 12 and 14). The per-split algebra and the weighted deadline count are in Lean | Proof.paper |

In words: when route choice reacts to travel times that are Δ old, the inflow swings from one link to the other,
and queues of order (u − ν)Δ build and drain in every swing. Each particle loses u(u − ν)Δ / (2ν²) on average, Δ at full
load, while the system optimum loses almost nothing. So the ratio to central routing grows without bound as Δ/τ grows.
Below full load, for ν < u ≤ (m − 1)ν, the loss is exactly (u − ν)Δ/(2ν) for every number of routes m ≥ 3 (from
the empty network, for horizons that are multiples of Δ). A hierarchy of local tables limits the loss to the depth of
the hierarchy: with m = b^h routes in a b-ary hierarchy of depth h it lies between hbΔ/2 and h(b − 1)Δ, against at
least mΔ/2 when one delayed table at s chooses among m parallel links. The same per-split accounting holds in
every series-parallel network of Theorem 12: a split with k outgoing edges of equal capacity costs the share of the flow through it
between kΔ/2 and (k − 1)Δ, and unequal capacities change only the lower constant. For k = 2 both bounds are Δ, for any
capacities, so a binary hierarchy loses exactly Δ log₂ m.
With m parallel routes at full load the loss is exactly (m − 1)(m + 2)Δ/(2m), so it grows linearly with the number of
routes; for m ≥ 3 it exceeds the two-link loss Δ.
The same holds for routes fixed at departure with exact current travel times: by the time a driver reaches the
branch point, the information is as old as the drive there.

## Model

**Network and queues.** Two parallel links e = 1, 2 from s to t with free-flow times τ_1 = τ and τ_2 = τ + δ
(δ > 0 small) and the same capacity ν > 0. Each link has a point queue at its entrance: if f_e(θ) is the inflow
rate into link e at time θ and q_e(θ) its queue, then q_e' = f_e − ν while q_e > 0 and q_e' = max(f_e − ν, 0) while
q_e = 0. Queues are first in, first out, so a particle that enters link e at time θ reaches t at time
θ + τ_e + q_e(θ)/ν. These are the travel times of the point-queue model of flows over time; only the position of the
queue differs, and with it what is observed. The network is empty before time 0, and particles enter at the
constant rate u with ν < u ≤ 2ν, more than one link can carry and at most what both can carry.

**Delayed reactive routing.** c_e(θ) = τ_e + q_e(θ)/ν is the travel time of a particle that enters link e at time
θ, and g(θ) = c_1(θ) − c_2(θ). With information delay Δ > 0, all particles entering at time θ take link 1 if
g(θ − Δ) < 0 and link 2 if g(θ − Δ) > 0, as with a routing table of travel times that is Δ old. On
[kΔ, (k + 1)Δ] the inflows depend only on the past, so the flow is unique; ties occur only at isolated times. With
current travel times (Δ = 0) the rule is the instantaneous equilibrium: it sends the inflow to the faster link
and splits it at ties so that equal travel times stay equal. If queues sit at the exits instead and the rule reads
the current queues, these readings are about τ_e old, and the effective delay is Δ + τ_e.

**Several links (Theorem 5).** Links e = 1, ..., m from s to t with the same free-flow time τ and capacity ν, the
same point queues, and inflow u = mν from time 0 on, m ≥ 2. The routing table A(t) holds a link with the smallest queue. It changes at
time t when some link is strictly cheaper than A immediately after t, that is, smaller in (q_e(t), q_e'(t+))
lexicographically, and then becomes the link minimizing (q_e(t), q_e'(t+), e); A is right-continuous. All
particles entering at θ take the link A(θ − Δ). Before time 0 the network is empty and A is link 1; the bounds of
Theorem 5 use this empty start.

**Measure.** m_T is the mean travel time of the particles that enter during [0, T]. The dynamic system optimum
minimizes this mean over all flows over time with the same inflow; OPT_T denotes its value. Every particle needs
at least τ, and sending rate ν to link 1 and u − ν ≤ ν to link 2 creates no queue, so
τ ≤ OPT_T ≤ τ + δ(u − ν)/u.

## Theorems

**Theorem 1 (full load).** Let u = 2ν. The total queue Q = q_1 + q_2 never decreases and tends to a value in
[2νΔ − νδ, 2νΔ + νδ]. Hence, as T → ∞, m_T tends to a value in [τ + Δ − δ/2, τ + Δ + 3δ/2], and

  liminf m_T / OPT_T ≥ (τ + Δ − δ/2) / (τ + δ/2),  limsup m_T / OPT_T ≤ (τ + Δ + 3δ/2) / τ.

As δ → 0 both tend to 1 + Δ/τ.

**Theorem 2 (any load).** Let ν < u ≤ 2ν. Then

  τ + (u − ν)²Δ / (2u(2u − ν)) − νδ/u − ε_T ≤ m_T ≤ τ + δ + Δ + νδ/u + ε'_T,

with ε_T, ε'_T → 0 as T → ∞, uniformly in δ ≤ 1. So liminf m_T / OPT_T ≥ 1 + (u − ν)²Δ / (2u(2u − ν)τ) − O(δ)
and limsup m_T / OPT_T ≤ 1 + (Δ + O(δ))/τ.

**Corollary 8 (share of reactive drivers).** In the model of Theorem 5, let a share p ∈ (0, 1] of the inflow
follow the delayed table and the rest split evenly, rate (1 − p)ν on every link. Then Q ≤ m²pνΔ, and

  p(m − 1)Δ/2 ≤ liminf_{T→∞} (m_T − τ) ≤ limsup_{T→∞} (m_T − τ) ≤ pmΔ,  OPT_T = τ.

The loss is proportional to the share of drivers who react to stale travel times.

**Theorem 9 (m links, load up to (m − 1)ν).** In the model of Theorem 5 with m ≥ 3 and inflow ν < u ≤ (m − 1)ν
instead of mν, every holding of the inflow lasts exactly Δ and starts at an empty link, and for every T that is a
positive multiple of Δ

  m_T − τ = (u − ν)Δ / (2ν),  OPT_T = τ.

The loss does not depend on m in this range. For u = (m − 1/2)ν and m = 3, 4 some holdings are longer than Δ, so the
proof needs u ≤ (m − 1)ν; in the simulations the loss there exceeds (u − ν)Δ/(2ν).

**Hierarchy (Theorem 10).** A complete b-ary tree with b ≥ 2 and depth h ≥ 1: the source s is the root, every
internal node v has b outgoing edges, the edges leaving a node at depth l (the root has depth 0) have capacity
ν_l = b^(h−l−1)ν, and the b^h edges at depth h − 1 lead to t. Free-flow times τ_e ≥ 0 are arbitrary, with the same
total τ on every path from s to t. Every edge has a point queue at its entrance; a queue with inflow g has
q' = g − ν_e while q > 0 or g > ν_e and q' = 0 otherwise, and its outflow is ν_e if q > 0 and min(g, ν_e) otherwise.
The inflow at s is mν with m = b^h, from time 0 on, into the empty network. Every internal node v has a local table
A_v over its outgoing edges, which compares their queues with the rule of Theorem 5 (all edges at v have the same
capacity), and sends all flow arriving at time θ along A_v(θ − Δ); before time 0 every table holds the first edge.

**Theorem 10 (hierarchy, full load).** In this model OPT_T = τ, every node v at depth l satisfies
liminf_{t→∞} Q_v(t) ≥ b(b − 1)ν_lΔ/2 and Q_v(t) ≤ b²ν_lΔ for all t, where Q_v is the total queue on the edges
leaving v, and

  h(b − 1)Δ/2 ≤ liminf_{T→∞} (m_T − τ) ≤ limsup_{T→∞} (m_T − τ) ≤ hbΔ.

For b = 2 the loss is Θ(log m)·Δ, while m parallel links of capacity ν with one delayed table at s (Theorem 5)
lose at least (m − 1)Δ/2; for h ≥ 5 the bound 2hΔ of the binary hierarchy is below (2^h − 1)Δ/2 (`tree_below_flat`).

**Series-parallel networks (Theorem 12).** A series-parallel network of capacity c from s to t is a single edge of
capacity c; a series composition of two such networks of capacity c; or a parallel composition of k ≥ 2 branches
with capacities c_1 + ... + c_k = c, each an edge of capacity c_i from s, followed by such a network of capacity c_i
or ending at t. It is balanced if all branches of every parallel composition have equal capacities. Free-flow times τ_e ≥ 0 are arbitrary, with the same total τ on every path from s to t, and every edge has a point
queue at its entrance as in Theorem 10. A split is a node with at least two outgoing
edges; by construction their capacities sum to the capacity c_v into v. Every split has a local table as in
Theorem 10, which compares the queue times q_e/ν_e of its edges (for equal capacities this is the rule of Theorem 5), every other node forwards along its single outgoing edge, and a node where branches meet
adds their outflows. The inflow at s is c from time 0 into the empty network.

**Theorem 12 (series-parallel, full load).** In this model OPT_T = τ and only the edges leaving splits ever hold a
queue. Let the split v have k_v outgoing edges with capacities ν_1 ≥ ν_2 ≥ ... ≥ ν_{k_v}, and
L_v = Σ_{i=1}^{k_v − 1} i ν_i. Then liminf Q_v ≥ L_vΔ, Q_v ≤ k_v c_vΔ, and with φ_v = c_v/c

  Σ_v L_vΔ/c ≤ liminf_{T→∞} (m_T − τ) ≤ limsup_{T→∞} (m_T − τ) ≤ Σ_v φ_v k_vΔ.

In a balanced network L_v = (k_v − 1)c_v/2, so the lower bound is Σ_v φ_v(k_v − 1)Δ/2.

Theorem 10 is the case of a complete b-ary tree, where every level contributes Σ φ_v = 1.

**Proposition 3 (current travel times).** With Δ = 0 the rule has m_T ≤ τ + δ.

**Theorem 4 (exact limit, any load).** Let ν < u ≤ 2ν. Then

  lim_{δ→0} lim_{T→∞} (m_T − τ) = u(u − ν)Δ / (2ν²),

and lim_{δ→0} liminf_{T→∞} m_T / OPT_T = lim_{δ→0} limsup_{T→∞} m_T / OPT_T = 1 + u(u − ν)Δ / (2ν²τ). As δ → 0, the
limit cycle has both queues equal to (u − ν)²Δ/ν at every zero of g, and the inflow switches links every uΔ/ν time
units.

**Theorem 5 (m links, full load).** In the model with several links, the total queue Q never decreases,
Q ≤ m²νΔ at all times, and

  (m − 1)Δ/2 ≤ liminf_{T→∞} (m_T − τ) ≤ limsup_{T→∞} (m_T − τ) ≤ mΔ,  OPT_T = τ,

so the ratio m_T / OPT_T lies between 1 + (m − 1)Δ/(2τ) and 1 + mΔ/τ in the limit. Theorem 16 gives the exact limit.

**Corollary 6 (routes fixed at departure).** Let a common approach link of free-flow time τ₀ and capacity at least
mν lead from s to the branch point of the m links of Theorem 5, inflow mν. If every particle fixes its route at
departure, choosing the route with the smallest current travel time (the same table rule, with Δ = 0), then

  1 + (m − 1)τ₀ / (2(τ₀ + τ)) ≤ liminf_{T→∞} m_T / OPT_T ≤ limsup_{T→∞} m_T / OPT_T ≤ 1 + mτ₀ / (τ₀ + τ),
  OPT_T = τ₀ + τ.

If the choice is made at the branch point with current travel times, splitting the inflow at ties, every link
receives rate ν, no queue forms, and m_T = OPT_T. For two links with offsets as in Theorem 4 and any load
ν < u ≤ 2ν, the excess of departure-time routing tends to u(u − ν)τ₀/(2ν²) in the limit of Theorem 4.

**Theorem 14 (sharper constants).** Let v be a split with k ≥ 2 edges of any capacities with sum F, as in Lemma 13, with
an inflow f(t) ∈ [0, F] of finite deficit. Then Q_v ≤ (k − 1)FΔ at all times, and

- liminf Q_v ≥ FΔ if k = 2, so that Q_v → FΔ;
- liminf Q_v ≥ kFΔ/2 if all k capacities are equal.

Hence the following bounds replace those of Theorems 5, 10 and 12 and Corollaries 6 and 8. OPT_T is as stated there.

- m links at full load: m_T − τ converges, and mΔ/2 ≤ lim (m_T − τ) ≤ (m − 1)Δ.
- Hierarchy: hbΔ/2 ≤ liminf (m_T − τ) ≤ limsup (m_T − τ) ≤ h(b − 1)Δ. For b = 2, lim (m_T − τ) = hΔ = Δ log₂ m, which
  is below the loss of one table over m parallel links for h ≥ 2 (Theorem 16).
- Series-parallel networks: limsup (m_T − τ) ≤ Σ_v φ_v(k_v − 1)Δ, and a split with equal capacities adds at least
  φ_v k_vΔ/2 to the lower bound. If every split has two outgoing edges, of any capacities, m_T − τ → Σ_v φ_vΔ.
- Routes fixed at departure: 1 + mτ₀/(2(τ₀ + τ)) ≤ lim m_T / OPT_T ≤ 1 + (m − 1)τ₀/(τ₀ + τ).
- Share p of reactive drivers: m_T − τ converges to p times the limit for p = 1, which lies in [pmΔ/2, p(m − 1)Δ].

**Theorem 15 (two links with equal free-flow times).** In the model with several links and m = 2, inflow ν < u ≤ 2ν,
m_T − τ ≤ u(u − ν)Δ/(2ν²) for all T > 0, and m_T − τ converges to this value as T → ∞. So the value of Theorem 4 holds
without an offset δ.

**Theorem 16 (m links, exact limit at full load).** In the model of Theorem 5 (equal links, inflow mν, empty start) the
total queue tends to (m − 1)(m + 2)νΔ/2, and

  lim_{T→∞} (m_T − τ) = (m − 1)(m + 2)Δ/(2m).

So the ratio of Corollary 6 tends to 1 + (m − 1)(m + 2)τ₀/(2m(τ₀ + τ)), and the loss of Corollary 8 to p(m − 1)(m + 2)Δ/(2m).

So for every Δ > 0, for fixed u/ν and as δ → 0, the excess of delayed reactive routing over the system optimum is Θ(Δ), and
the ratio is unbounded over instances with Δ/τ → ∞. With current travel times the same rule is optimal up to δ.

## Proof

**Rates.** While the inflow goes to link 1, q_1' = u − ν > 0, and q_2' = −ν if q_2 > 0 and 0 otherwise, so
d = q_1 − q_2 rises at a rate in [u − ν, u], and at rate u exactly if q_2 > 0. While it goes to link 2, d falls at
a rate in [u − ν, u]. Since g = d/ν − δ, the slope of g has absolute value in [(u − ν)/ν, u/ν] at all times.

**Zeros.** Let t_1 < t_2 < ... be the zeros of g. By induction, t_{k+1} − t_k > Δ, g > 0 on (t_k, t_{k+1}) for
odd k and g < 0 for even k, and the routing switches exactly at the times t_k + Δ. Before time 0, g = −δ < 0, so
the inflow goes to link 1 and g rises to its first zero t_1. Suppose g crosses 0 upwards at t_k and g < 0 on
(t_k − Δ, t_k). Then the inflow stays on link 1 during (t_k, t_k + Δ), so g rises to a peak P with
(u − ν)Δ/ν ≤ P ≤ uΔ/ν. From t_k + Δ on, the delayed value g(θ − Δ) is positive, so the inflow goes to link 2 and g
falls at rate at least (u − ν)/ν. It reaches 0 at t_{k+1}, after a fall of length at most Pν/(u − ν), and
t_{k+1} − Δ > t_k, so g > 0 on (t_{k+1} − Δ, t_{k+1}). The downward case is symmetric.

**Bounds on Q.** While both queues are positive, Q' = u − 2ν ≤ 0. Otherwise the link without inflow has an empty
queue, the other one grows at rate u − ν, and Q = |d| ≤ ν|g| + νδ. Each peak of |g| is at most uΔ/ν, and |g| ≤ δ
before t_1, so Q ≤ uΔ + νδ at all times. Also Q ≥ |d| ≥ ν|g| − νδ.

**Theorem 1.** For u = 2ν, Q' = 0 while both queues are positive and Q' = ν while the link without inflow is
empty, so Q never decreases, and since Q ≤ 2νΔ + νδ it converges. Let η > 0 and suppose Q < 2νΔ − νδ − η from
some time on. In a rise (t_k, t_k + Δ) after that time, νg grows at rate 2ν while both queues are positive and at
rate ν otherwise. It ends at most at Q + νδ < 2νΔ − η, so the link without inflow is empty for more than η/ν of
the rise, and Q grows by more than η. This happens in every cycle, which contradicts the bound on Q. So the limit
of Q lies in [2νΔ − νδ, 2νΔ + νδ]. A particle in a queue at time θ ≤ T entered before θ, and the particles entering
in [0, T] have left all queues by time T + Q_max/ν. So the total waiting time of the particles entering in [0, T]
lies between the integrals of Q over [0, T] and over [0, T + 2Δ + δ]. Dividing by the uT = 2νT particles gives a
mean waiting time that tends to a value in [Δ − δ/2, Δ + δ/2]. The free-flow time adds τ or τ + δ.

**Theorem 2.** By `cycle_length_le`, t_{k+1} − t_k ≤ Δ + uΔ/(u − ν) = Δ(2u − ν)/(u − ν). On (t_k, t_k + Δ),
|g(θ)| ≥ (u − ν)(θ − t_k)/ν, so the integral of |g| over a cycle is at least (u − ν)Δ²/(2ν), and by
`cycle_average` the time average of |g| over each cycle is at least (u − ν)²Δ/(2ν(2u − ν)). With Q ≥ ν|g| − νδ,
the waiting-time accounting of Theorem 1, and the partial cycles at both ends charged to ε_T, this gives the lower
bound. The first zero comes at t_1 = νδ/(u − ν), so ε_T does not depend on δ ≤ 1. The upper bound follows from
Q ≤ uΔ + νδ and the same accounting. `ratio_bound` turns the bounds into the ratios.

**Theorem 4.** Let a = u − ν and write y_k for the smaller queue at the zero t_k; at a zero, d = νδ, so the
queues are y_k and y_k + νδ. Take δ = 0 first. If y_k < νΔ, the queue without inflow empties during the rise, the
switch finds the queues at y_k + aΔ and 0, and both then move at rates −ν and a until they meet after
(y_k + aΔ)/u, at y_{k+1} = a(y_k + aΔ)/u. If y_k ≥ νΔ, both queues stay positive, the fall takes Δ, and
y_{k+1} = y_k − (ν − a)Δ. The two pieces agree at νΔ (`orbit_map_continuous`), the second decreases y by the fixed
amount (2ν − u)Δ > 0 for u < 2ν, and the first is a contraction with factor a/u < 1 and fixed point
x* = a²Δ/ν < νΔ (`orbit_map_fixed`). So y_k → x*, and the half-cycles tend to length Δ + aΔ/ν = uΔ/ν. On this
cycle Q is piecewise linear: 2x* + (a − ν)θ until the queue without inflow empties at x*/ν, then x* + aθ until Δ,
then x* + aΔ + (a − ν)θ during the fall. Its average over the half-cycle, divided by u, is u a Δ / (2ν²)
(`orbit_mean_wait`), and by the waiting-time accounting of Theorem 1 this is the limit of m_T − τ (the free-flow
time τ + δ of link 2 adds O(δ)). For u < 2ν and 0 < δ < min(a²Δ/ν², (2ν − u)Δ/ν), the same computation with
the offset δ gives the map y ↦ a(y + aΔ)/u at upward zeros and y ↦ a(y + aΔ)/u − ν²δ/u at downward zeros. Their
composition contracts with factor (a/u)², so y_k converges to a 2-cycle within νδ of x*, the flow converges to a
periodic orbit, lim_{T→∞} m_T exists, and it differs from the value above by O(δ). Letting δ → 0 gives the
theorem. Starting from the empty network, y_1 = 0 and the lower branch maps [0, νΔ) into [0, aΔ), so the upper
branch is not used. For u = 2ν, Theorem 1 gives Q → [2νΔ − νδ, 2νΔ + νδ], and Q = 2y + νδ at a zero gives
y → νΔ and the value Δ.

**Theorem 5.** Here OPT_T = τ, since rate ν on every link creates no queue. Write C(θ) = A(θ − Δ) for the link
that receives the inflow.

*Q never decreases.* The link C grows at rate (m − 1)ν, every other link with a positive queue shrinks at rate ν,
and an empty link that receives no inflow stays empty. So Q' = ν times the number of empty links other than C.

*Every holding lasts at least Δ.* A holding of A is a maximal interval on which A is constant. A is always a
cheapest link. Suppose A switches from c to k at time s and the holding of c lasted at least Δ. Then C = c on
[s, s + Δ), so every link other than c receives no inflow there, and its queue is max(0, q(s) − ν(θ − s)). Since
q_k(s) ≤ q_j(s) for all j, no such j becomes strictly cheaper than k, and c, which grows, does not either. So A = k
on [s, s + Δ], and the holding of k lasts at least Δ. The first holding (link 1, before time 0) is unbounded, so by
induction every holding of A lasts at least Δ, and so does every holding of C, which is the same sequence shifted
by Δ.

*Counting.* Let s be a time at which C switches to a link c, and for each of the other m − 1 links j let b_j be
the first time after s at which C = j. These are starts of holdings of C after the one of c, for different links,
so the i-th smallest of them is at least s + iΔ (`start_le`). During [s, b_j) link j receives no inflow and is
empty for (b_j − s − q_j(s)/ν)^+ time units, each of which raises Q at rate at least ν. So the limit of Q is at
least the sum over j of q_j(s) + ν(b_j − s − q_j(s)/ν)^+ ≥ ν(b_j − s) (`link_contrib`), which is at least
νΔ(1 + 2 + ... + (m − 1)) = m(m − 1)νΔ/2 (`deadline_sum`). If some b_j is infinite, Q is unbounded. By the
waiting-time accounting of Theorem 1, the mean waiting time of the particles entering in [0, T] is at least the
average of Q over [0, T] divided by u = mν, which tends to at least (m − 1)Δ/2.

*Upper bound (Lemma 7).* For a link j without inflow, let its expiry E_j be the time at which its queue would
empty: the end b of its last holding of C plus q_j(b)/ν, and E_j = 0 if j has not received inflow yet, so
q_j(t) = ν max(0, E_j − t). A changes only
while A = C: links without inflow drain in parallel, so their order by queue does not change, and tied links never
trigger a change. So when A switches from c to k at time s, link c receives the inflow and q_c(s) = q_k(s) =
ν max(0, E_k − s). Link c keeps the inflow until s + Δ and then holds q_c(s) + (m − 1)νΔ, so its new expiry is
max(s, E_k) + mΔ. **Lemma 7.** At every time t, every link j other than C satisfies E_j ≤ max(t, E_min) + mΔ,
where E_min is the smallest expiry among these links; hence q_j(t) ≤ min over them of q + mνΔ. Proof by
induction over the switches of C. At time 0 all queues are 0. The set of links without inflow changes only at
s + Δ, when k leaves it and c joins it. The smallest expiry does not decrease, since E_c ≥ E_k, so old links keep
the invariant (`expiry_old_le`). For c, max(s, E_k) ≤ max(s + Δ, E') with E' the new smallest expiry: either
E_k ≤ s + Δ, or k still has a queue at s + Δ, and then every other link had at least the queue of k at s, so
E' ≥ E_k (`expiry_new_le`). Between switches t grows and the invariant only gets weaker; `value_le` turns it into
the bound on queues.

*Q ≤ m²νΔ.* Q grows only while some link j other than C is empty. Then j has received no inflow during
[t − Δ, t]: a holding lasts at least Δ, so after a holding during that window j would still hold more than
(m − 2)νΔ ≥ 0. So q_j(t − Δ) ≤ νΔ, link C(t) = A(t − Δ) was cheapest at t − Δ, and q_C(t) ≤ νΔ + (m − 1)νΔ = mνΔ.
By Lemma 7 the other m − 1 links hold at most 0 + mνΔ each, so Q(t) ≤ m²νΔ (`growth_bound`). Since Q never
decreases and is constant outside these times, Q ≤ m²νΔ always. The particles entering in [0, T] have left the
queues by T + m²Δ, so their mean waiting time is at most m²νΔ(T + m²Δ)/(mνT), which tends to mΔ.

**Corollary 6.** The approach link never has a queue, so a particle departing at θ reaches the branch point at
θ + τ₀ and then takes the route chosen with the queues at θ. In terms of arrival times at the branch point this is
the rule of Theorem 5 with Δ = τ₀, and the inflow there is the constant mν. All routes share the approach, so
comparing route travel times is comparing the queues of the m links. Theorem 5 then gives a waiting time of at
least (m − 1)τ₀/2 and at most mτ₀, and OPT_T = τ₀ + τ, since rate ν on each link creates no queue. With the choice at the branch
point and current travel times, starting from empty queues, splitting the inflow equally keeps all travel times
equal to τ₀ + τ. The two-link statement is Theorem 4 with Δ = τ₀. Before the first particles arrive at the branch
point the table sees empty queues and holds link 1, for a span of length τ₀; the proof of Theorem 5 only uses a first
holding of length at least Δ.

**Corollary 8.** The link C receives (1 − p)ν + pmν and its queue grows at p(m − 1)ν; every other link receives
(1 − p)ν and its queue shrinks at pν while positive and stays empty otherwise. These are the rates of Theorem 5 with
capacity pν, and the table compares queues, so the queues follow the trajectory of Theorem 5 with ν replaced by pν.
Hence m(m − 1)pνΔ/2 ≤ lim Q ≤ m²pνΔ, and dividing by the inflow mν as in Theorem 5 gives the bounds.

**Theorem 9.** OPT_T = τ, since rate u/m < ν on every link creates no queue. We show by induction over k that the
holding of C on [kΔ, (k + 1)Δ) is link C_k, which is empty at kΔ, and that A switches at kΔ to an empty link
C_{k+1} ≠ C_k. At time 0, C_0 = link 1 is empty; it receives the inflow and grows at once, while the other links
are empty and stay so, so A switches at time 0 to an empty link C_1. Suppose the claim holds up to k. Link C_{k+1}
received no inflow on [kΔ, (k + 1)Δ), so it is still empty at (k + 1)Δ; it receives the inflow and grows at rate
u − ν on [(k + 1)Δ, (k + 2)Δ). A link left with the queue (u − ν)Δ at the end of its holding empties
within (u − ν)Δ/ν ≤ (m − 2)Δ (`drain_fits`). So at (k + 1)Δ the links C_k, C_{k−1}, ..., C_{k−m+3} may hold a queue
and every other link is empty. With C_{k+1} these are at most m − 1 links, so an empty link other than C_{k+1}
exists; it is strictly cheaper right after (k + 1)Δ, and A switches to it at (k + 1)Δ. It does not switch earlier: on (kΔ, (k + 1)Δ) the link
A = C_{k+1} is empty and receives no inflow, so (q, q') = (0, 0) is the lexicographic minimum and no link is
strictly cheaper. This completes the induction. A particle entering at offset r into a
holding finds the queue (u − ν)r and waits (u − ν)r/ν; the average over a holding is (u − ν)Δ/(2ν)
(`holding_wait`).

**Theorem 10.** OPT_T = τ: sending exactly ν_e along every edge creates no queue. Fix an internal node v with
outgoing capacity ν' each and inflow f(t) ∈ [0, bν'] (arrivals at v). The inflow deficit of v is the integral of
bν' − f over [0, ∞).

*Lemma 11. If the inflow deficit of v is finite, then liminf Q_v ≥ b(b − 1)ν'Δ/2, Q_v ≤ b²ν'Δ always, and the
outflow deficit of each edge leaving v, the integral of ν' minus its outflow, is finite.* The steps of Theorem 5
carry over, with inequalities where the inflow is below bν'.
- Holdings. The argument of Theorem 5 goes through: after a switch of A_v from c to k at s, on [s, s + Δ) the edge
  c receives f and so drains at most at rate ν', while every other edge drains at rate ν' until empty; so no edge
  becomes strictly cheaper than k, and every holding lasts at least Δ. A_v changes only while A_v = C_v, and at a
  switch q_c(s) = q_k(s).
- Expiries. The leaving edge c holds at most q_c(s) + (b − 1)ν'Δ at s + Δ and at least max(0, q_c(s) − ν'Δ), so
  max(s, E_k) ≤ E_c ≤ max(s, E_k) + bΔ, and the induction of Lemma 7 goes through with ≤ in place of =.
- Upper bound. Q_v' ≤ ν' times the number of empty edges other than C_v, so Q_v grows only while such an edge j is
  empty. A queue falls at rate at most ν', so q_j(t − Δ) ≤ q_j(t) + ν'Δ = ν'Δ; the edge C_v(t) = A_v(t − Δ) was
  cheapest at t − Δ and grows at rate at most (b − 1)ν', so q_C(t) ≤ bν'Δ, and by Lemma 7 the other edges hold
  at most bν'Δ each. So Q_v ≤ b²ν'Δ at such times, hence always.
- Lower bound. Q_v' ≥ (f − bν') + ν' times the number of empty edges other than C_v. For a switch time s of C_v,
  the counting of Theorem 5 gives liminf Q_v ≥ b(b − 1)ν'Δ/2 − (the inflow deficit after s), and this deficit tends
  to 0 as s → ∞. Switch times exist arbitrarily late: otherwise an edge without inflow stays empty forever and
  Q_v grows without bound, against the upper bound.
- Deficit. Summed over the edges leaving v, the outflow deficit is the inflow deficit plus Q_v(t) − Q_v(0), which is
  at most the inflow deficit plus b²ν'Δ (`deficit_step`).

*Lemma 13 (unequal capacities). Let v have k edges with capacities ν_1 ≥ ... ≥ ν_k and sum F, an inflow
f(t) ∈ [0, F] whose deficit (the integral of F − f) is finite, and a table that compares the queue times
w_e = q_e/ν_e with the rule of Theorem 5. Then liminf Q_v ≥ Δ Σ_{i=1}^{k−1} iν_i, Q_v ≤ kFΔ always, and the outflow
deficits are finite.* In queue times, an edge without inflow and with a queue falls at rate exactly 1 whatever its
capacity, and the edge with the inflow changes at rate f/ν_c − 1 ≥ −1, so the holdings argument of Lemma 11 is
unchanged and every holding lasts at least Δ. When A_v switches from c to k at s, w_c(s) = w_k(s), and c holds
w_c(s + Δ) ≤ w_c(s) + (F/ν_c − 1)Δ, so its new expiry lies between max(s, E_k), since a queue time falls at most at rate 1, and
max(s, E_k) + (F/ν_c)Δ; in particular E_min never decreases, and the induction of Lemma 7
then gives E_j ≤ max(t, E_min) + (F/ν_j)Δ for every edge j without inflow. When Q_v grows, some edge j other than C_v
is empty, so E_min ≤ t, max(t, E_min) = t, and every edge without inflow holds at most ν_j(F/ν_j)Δ = FΔ; moreover w_j(t − Δ) ≤ Δ, the
edge C = C_v(t) was cheapest at t − Δ, so w_C(t − Δ) ≤ Δ and q_C(t) ≤ ν_CΔ + (F − ν_C)Δ = FΔ. Hence Q_v ≤ kFΔ. For
the lower bound, every edge receives inflow arbitrarily late (otherwise Q_v is unbounded), so take a late switch
time s of C_v to the edge of smallest capacity. As in Theorem 5, every other edge j contributes at least
ν_j(b_j − s), and the i-th smallest of the times b_j is at least s + iΔ. By the rearrangement inequality the sum is
smallest when the largest capacity has the earliest time, which gives Δ Σ_{i=1}^{k−1} iν_i (`weighted_deadline`), up
to the inflow deficit after s. The deficit step is that of Lemma 11 with b²ν'Δ replaced by kFΔ.

The root has no inflow deficit, and the inflow of a child is the outflow of its edge, shifted by τ_e, which adds a
deficit of ν_e τ_e. So by induction over the depth every node has finite inflow deficit and Lemma 11 applies to all
of them. Level l has b^l nodes with ν' = ν_l, so the total queue of level l has liminf at least
b^h(b − 1)νΔ/2 (`level_lower`) and is at most b^(h+1)νΔ (`level_upper`). As in Theorem 1, the total waiting time of
the particles entering in [0, T] lies between the integrals of the total queue over [0, T] and over [0, T + K] for
a constant K, and dividing by mνT, summed over the h levels (`tree_lower`, `tree_upper`), gives the bounds.

**Theorem 12.** OPT_T = τ: sending exactly the capacity along every edge creates no queue. By induction in
topological order, the inflow of every node is at most the capacity of what follows it: an edge sends out at most
its capacity, the edges into the end of any series-parallel network of capacity c have capacities summing to c (by
induction over the composition), and the component leaving a node has the capacity of the edges into it; in
particular the edge leading into a branch has the capacity c_i of the branch. So an edge that does not leave a split receives at most its
capacity and never holds a queue, and every split v receives at most c_v. The inflow deficit of every node is
finite by the same induction: it is a sum of outflow deficits of the edges into it, plus ν_eτ_e for their free-flow
times; an edge that does not leave a split has the outflow deficit of its inflow, and Lemma 13 bounds the outflow
deficits of the edges leaving a split. So Lemma 13 applies at every split, with F = c_v, which gives
liminf Q_v ≥ L_vΔ and Q_v ≤ k_v c_vΔ. With equal capacities c_v/k_v, L_v = k_v(k_v − 1)(c_v/k_v)/2 = (k_v − 1)c_v/2
(`split_share`).
Summing over the splits and dividing by the inflow c, with the waiting-time accounting of Theorem 10, gives the
bounds.

**Theorem 14.** *Upper bound.* By Lemma 13, when Q_v grows some edge j other than C_v is empty, and every other edge holds
at most FΔ. So at most k − 1 edges hold a queue, and Q_v ≤ (k − 1)FΔ at these times, hence always.

*Number of holdings.* Let S_n be the start of holding n of C_v, c_n its edge, and Φ the sum of the expiries of the k − 1
edges without inflow. At S_{n+1} the edge c_{n+1} leaves this sum and c_n joins it. With s = S_{n+1} − Δ, the edge c_n gains
the queue time at least (F/ν_{c_n} − 1)Δ − ρ_n/ν_{c_n} during [s, s + Δ], where ρ_n is the integral of F − f over this interval,
so its new expiry is at least max(s, E) + (FΔ − ρ_n)/ν_{c_n} with E the expiry of c_{n+1}, and Φ grows by at least
(FΔ − ρ_n)/ν_{c_n}. The intervals do not overlap, so the ρ_n sum to at most the deficit. Since E_e ≤ t + w_e(t) and queue times
are bounded, Φ ≤ (k − 1)t + const. So, with a constant K that does not depend on N,

  Σ_{n<N} FΔ/ν_{c_n} ≤ (k − 1)S_N + K.  (∗)

*Lower bound.* Let b_j^n be the first time after S_n at which j receives the inflow, and G_n = Σ_{j ≠ c_n} ν_j(b_j^n − S_n). The
counting of Lemma 13 gives liminf Q_v ≥ limsup_n G_n.
- Equal capacities ν' = F/k. The i-th smallest b_j^n is at least S_{n+i}, so G_n ≥ ν' Σ_{i<k} (S_{n+i} − S_n). The average of
  S_{n+i} − S_n over n ≤ N is at least iS_N/N − o(1), and S_N/N has liminf at least kΔ/(k − 1) by (∗). The limsup is at least the
  limsup of the averages, so limsup G_n ≥ ν' · (k(k − 1)/2) · kΔ/(k − 1) = kFΔ/2.
- k = 2. Here G_n = ν_{c_{n+1}}(S_{n+1} − S_n). If G* = limsup G_n and η > 0, then S_{n+1} − S_n ≤ (G* + η)/ν_{c_{n+1}} for large n. Summing and
  inserting into (∗) gives FΔ Σ_{n<N} 1/ν_{c_n} ≤ (G* + η) Σ_{n<N} 1/ν_{c_{n+1}} + const. The two sums differ by a bounded amount and
  tend to infinity, so G* ≥ FΔ.

The consequences follow as in Theorems 5, 10 and 12 and Corollaries 6 and 8, with these bounds in place of the earlier
ones. For m links at full load Q never decreases and is bounded, so it converges, and with it m_T − τ. In Corollary 8 the
queues are p times those for p = 1, since multiplying all capacities and the inflow by p multiplies all queues by p and
leaves the table unchanged.

**Theorem 15.** Let a = u − ν and let h_n be the length of holding n of C. Then h_0 = Δ, and by induction the link of holding
n starts it with an empty queue while the other link holds ah_{n−1}. The two queues meet after the time ah_{n−1}/u, at the height
a²h_{n−1}/u > 0, where A switches, so

  h_n = Δ + (a/u)h_{n−1},

which increases to Δ/(1 − a/u) = uΔ/ν. The other link is empty after the further time a²h_{n−1}/(uν) ≤ a²Δ/ν² ≤ Δ, so it is empty when
its turn starts, which completes the induction. A particle that enters at offset x into a holding waits ax/ν. The mean
over a holding is ah_n/(2ν), and over an initial part it is smaller, so all means are at most u(u − ν)Δ/(2ν²), and they
converge to this value.

**Theorem 16.** Measure time in units of Δ and queues in units of νΔ. Let S_n be the start of turn n (holding n of C, S_1 = 0) and
e_n the expiry of the link of turn n just before this turn, 0 if it was not fed before.

*First turns.* During the first m turns an unused empty link is always available, and a used link is not empty again before
time m. So S_n = n − 1 and e_n = 0 for n ≤ m, and e_{m+j} = m + j − 1 for 1 ≤ j ≤ m − 1.

*Recursion.* Let n ≥ m, let e_{n+1} < ... < e_{n+m−1} be the expiries of the unfed links at S_n, and e_{n+1} ≥ max(S_n, e_n). The fed link
has the queue max(0, e_n − S_n) at S_n and grows at rate m − 1. It meets the link that expires first at the time s_n, and

  s_n = S_n + (e_{n+1} − max(S_n, e_n))/m,  S_{n+1} = s_n + 1,  e_{n+m} = e_{n+1} + m,

the last because the queue at S_{n+1} is e_{n+1} − s_n + m − 1. So e_{m+1}, ..., e_{2m} are m, m + 1, ..., 2m − 2, 2m, and then
e_{n+m−1} = e_n + m. The gaps g_n = e_{n+1} − e_n, n ≥ m + 1, are 1, except that g_n = 2 if m − 1 divides n − 1.

*Lag.* For δ_n = S_n − e_n this gives δ_{m+1} = 1/m and

  δ_{n+1} = δ_n + 1 − g_n + (g_n − max(δ_n, 0))/m,

which is non-decreasing in δ_n. If δ_n < 1, then δ_{n+1} < 1. So δ_n < 1 ≤ g_n always, hence e_{n+1} > S_n, which confirms the
assumption of the recursion by induction.

*Convergence.* Let D_i be the lag at n_i = m + i(m − 1), i ≥ 1, just before a gap of 2. Then D_1 > 0. If D_i ≥ 0, the gap of 2 leads to
−(m − 2)/m + (1 − 1/m)D_i, and each of the next m − 2 steps adds (1 − max(δ, 0))/m ≤ 1/m. So D_{i+1} ≤ (1 − 1/m)D_i, and D_{i+1} ≥ 0,
since a start at −(m − 2)/m leads to exactly 0 and the steps are monotone. Hence D_i → 0.

*Queue.* At S_{n_i} the fed link is empty and the others hold e_{n_i+j} − S_{n_i} = j + 1 − D_i for 1 ≤ j ≤ m − 1. The sum tends to
(m − 1)(m + 2)/2. Q never decreases (Theorem 5), so it converges to this value, and the waiting-time accounting of Theorem 1
gives the loss. Corollaries 6 and 8 reduce to this case.

**Proposition 3.** With Δ = 0 the rule sends all particles to link 1 until q_1 = δν. From then on it keeps
c_1 = c_2 = τ + δ by sending ν to link 1 and u − ν to link 2, so no particle needs more than τ + δ.

## Checks

- `sim/relay.py` runs the delayed rule exactly in rational arithmetic. Events are the zeros of g, the switches
  t_k + Δ and the times when a queue empties. It covers 300 random instances with ν ≤ 6, ν < u ≤ 2ν (91 of them at
  u = 2ν), Δ up to 5, τ up to 12.5 and small δ, each for 30 cycle lengths. It asserts:
  - consecutive zeros are more than Δ apart and at most Δ(2u − ν)/(u − ν), and the routing switches at t_k + Δ;
  - Q ≤ uΔ + νδ at all times;
  - the per-cycle average of |g| of the proof of Theorem 2;
  - the lower bound of Theorem 2 for the lower estimate τ + (integral of Q over [0, T])/(uT) of the mean travel
    time, with the end cycles charged explicitly;
  - for u = 2ν, that Q never decreases and ends within the range of Theorem 1.
- `sim/orbit.py` runs 60 random instances with ν < u < 2ν and δ = 10^{−4} for 80 half-cycles and asserts that the
  smaller queue at the late zeros of g is within 2% of x* = (u − ν)²Δ/ν plus 4νδ, that the late half-cycles have
  length within 2% of uΔ/ν plus 4δ, and that the average of Q/u over the second half of the run is within 3% of
  u(u − ν)Δ/(2ν²). The largest observed errors are 2.2% (x*, for small u − ν where δ matters) and below 10^{−5}
  (mean waiting time).
- `sim/mlinks.py` runs the rule of Theorem 5 exactly for 40 random instances with 2 ≤ m ≤ 12, each for 60mΔ time
  units, and asserts that Q never decreases, that every holding of C lasts at least Δ, that the final Q is at least
  m(m − 1)νΔ/2, and that it is within 1% of (m − 1)(m + 2)νΔ/2. At every event it also asserts Lemma 7 for the
  queues and Q ≤ m²νΔ.
- `sim/mixed.py` runs Corollary 8 exactly for 30 random instances (2 ≤ m ≤ 8, p from 0.1 to 0.9) and asserts that
  the final Q equals that of Theorem 5 with capacity pν, lies in [m(m − 1)pνΔ/2, m²pνΔ], and is within 1% of
  (m − 1)(m + 2)pνΔ/2. In the units q/(νΔ) and t/Δ the dynamics of Theorem 5 depends only on m, so the random ν
  and Δ in `mlinks.py` check the scaling, and the coverage is m ≤ 12.
- `sim/partial.py` runs Theorem 9 exactly for 60 random instances (3 ≤ m ≤ 10, ν < u ≤ (m − 1)ν) and asserts that
  every holding lasts exactly Δ, starts at an empty link, and that the exact mean waiting time over [0, kΔ] equals
  (u − ν)Δ/(2ν); for u = (m − 1/2)ν and m = 3, 4 it checks that some holding is longer than Δ.
- `lean/StaleRouting/Partial.lean`: `holding_wait` (the average waiting time over a holding), `drain_fits` (the
  condition u ≤ (m − 1)ν), and `holding_wait_nonvacuous`.
- `sim/tree.py` runs Theorem 10 exactly (internal free-flow times 0) for b-ary hierarchies with (b, h) in
  (2, 1), (2, 2), (2, 3), (2, 4), (3, 2), (4, 2) (the dynamics is scale-free in q/(νΔ) and t/Δ, so this is one case
  per (b, h)), and asserts that the late average waiting time
  lies in [h(b − 1)Δ/2 − Δ/20, hbΔ], and, at every event and every node, Lemma 7 and Q_v ≤ b²ν_lΔ. For b = 2 and internal
  free-flow times 0 the observed loss is Δ per level, as for two links in Theorem 1.
- `sim/sp.py` runs Theorem 12 exactly on 50 random series-parallel networks (depth up to 3, splits with 2 or 3
  edges, free-flow times 0), 25 balanced and 25 with capacity weights 1 to 4 at each split, and asserts that edges
  not leaving a split never hold a queue, that every holding of every table lasts at least Δ, that Q_v ≤ k_v c_vΔ at
  every event, and that the late average waiting time lies within the bounds of Theorem 12 (lower bound with slack
  Δ/20).
- `sim/bounds.py` compares Theorems 14 and 15 with exact runs: the queue bounds for m links with 2 ≤ m ≤ 12, 120 single
  splits with 2 to 6 edges, integer capacities and an inflow that stays below F for a finite time, hierarchies and random
  series-parallel networks (late mean waiting times, slack Δ/20), and the holding lengths of Theorem 15 for 40 values of u.
- `sim/exact.py` compares the recursion of Theorem 16 with the event-driven simulation for 2 ≤ m ≤ 16. The starting times of the
  first 12m − 1 turns agree exactly, and the gaps of the expiries and the decay of D_i are asserted.
- `lean/StaleRouting/Tree.lean`: `level_lower`, `level_upper`, `tree_lower`, `tree_upper` (the level sums),
  `split_share` (the per-split algebra of Theorem 12), `weighted_deadline` (the weighted deadline count of Lemma 13,
  by the rearrangement inequality) with `weighted_deadline_nonvacuous`,
  `tree_below_flat`, `deficit_step` and `tree_nonvacuous`.
- `lean/StaleRouting/Split.lean`: `holding_keeps_min` (the holding step of Lemmas 11 and 13 in queue time: if the new
  cheapest edge k and every other edge without inflow drain as max(0, w(s) − (θ − s)) on [s, s + Δ] and the edge
  with the inflow stays above its own drain curve, then no edge has a smaller queue time than k on [s, s + Δ]),
  `expiry_step_bounds` (the new expiry of the edge leaving the inflow lies in [max(s, E_k), max(s, E_k) + (F/ν_c)Δ],
  which with `expiry_new_le` and `expiry_old_le` gives the step of the weighted invariant), and `queue_le_of_expiry`,
  `queue_C_le` and `split_total_le` (the steps of Q_v ≤ kFΔ), with `holding_keeps_min_nonvacuous` and
  `split_total_le_nonvacuous`.
- `lean/StaleRouting/SPNet.lean`: series-parallel networks as an inductive type. `SP.cap_eq` is the capacity
  induction of Theorem 12 (in a balanced network the capacities out of the source and into the sink are equal;
  `SP.cap_eq_needs_balance` shows the hypothesis is needed), `SP.inflow_le` bounds the inflow of an inner node by the
  capacity leaving it, and `SP.deficit_le` is the deficit induction: with the per-split deficit step of Lemma 13 as
  hypothesis, the outflow deficit is at most the inflow deficit plus the sum of the edge terms ν_eτ_e and the split
  constants (`SP.deficit_le_nonvacuous` attains it).
- `lean/StaleRouting/Links.lean`: `start_le`, `link_contrib` and `deadline_sum` are the counting step of the
  lower bound of Theorem 5; `expiry_new_le`, `expiry_old_le` and `value_le` are the steps of Lemma 7, and
  `growth_bound` the count of the upper bound. `deadline_sum_nonvacuous` and `growth_bound_nonvacuous` show that
  the hypotheses can hold with the bounds attained, and `expiry_new_le_needs_hyp` that the case hypothesis of
  `expiry_new_le` is needed.
- `lean/StaleRouting/Relay.lean`:
  - `cycle_length_le` bounds the cycle length.
  - `cycle_average` is the arithmetic step from the integral over the rise to the per-cycle average.
  - `ratio_bound` turns bounds on m_T and OPT_T into a bound on the ratio.
  - `orbit_map_fixed`, `orbit_map_continuous` and `orbit_mean_wait` are the algebra of Theorem 4: the fixed point
    of the zero-state map, the agreement of its two pieces, and the average of Q on the limit cycle.
  - `cycle_nonvacuous` and `ratio_bound_nonvacuous` show that the hypotheses can hold, with the bounds attained.
  - `lean/axioms.txt`: all of them use only propext, Classical.choice and Quot.sound.

## Scope

- **Not formalized:** the dynamics, that is, the rates, the induction over the zeros of g, the monotonicity
  argument of Theorem 1, the zero-state map of Theorem 4 with its O(δ) perturbation, the holding argument,
  the expiry induction and the growth-time argument of Theorem 5 (an empty link other than C had no inflow for Δ,
  so q_C ≤ mνΔ), the reductions of Corollaries 6 and 8, the induction of Theorem 9, in Lemmas 11 and 13 the drain curves (from the rates), the induction over the switches and the conservation identity of the deficit step (Lean checks the holding, expiry and queue-bound steps), the capacity and deficit inductions of Theorem 10 (Lean checks those of Theorem 12, with the per-split deficit step as a hypothesis), the waiting-time accounting, and Theorems 14 to 16. These are written proofs, checked numerically above. Lean
  covers the arithmetic steps.
- The instances are parallel links with equal capacities (two links with inflow ν < u ≤ 2ν, or m links, in
  Corollary 6 behind a common approach link), and, with unequal capacities allowed at splits, complete b-ary hierarchies and series-parallel networks at full
  load whose tables compare only the queue times of their own edges. Tables that add the current travel time beyond
  the next node (distance vectors) are not covered. The bounds hold on these families and do not bound the ratio on other networks. Theorem 16 is exact
  for the empty start and m equal links. For hierarchies with b ≥ 3 the constants of Theorem 14 are not known to be tight.
- Theorem 2 holds for every T and δ; Theorem 4 is a limit. The lower constant of Theorem 2 is not tight, and
  Theorem 4 gives the exact value.
- The rule sends all particles entering at the same time to one link, as a best response does. Rules that split
  the inflow smoothly, as in [1, 2, 6, 7], or that average information over time, behave differently.

## Files

- `README.md`: this page with the proofs.
- `sim/relay.py`, `sim/orbit.py`, `sim/mlinks.py`, `sim/mixed.py`, `sim/partial.py`, `sim/tree.py`, `sim/sp.py`, `sim/bounds.py`, `sim/exact.py`: the exact simulations and the limit-cycle check (Python 3,
  standard library only).
- `lean/StaleRouting/Relay.lean`, `lean/StaleRouting/Links.lean`, `lean/StaleRouting/Partial.lean`, `lean/StaleRouting/Tree.lean`, `lean/StaleRouting/Split.lean`, `lean/StaleRouting/SPNet.lean`, `lean/StaleRouting/Axioms.lean`, `lean/axioms.txt`: the Lean part.

## References

1. V. Krall, M. F. Burg, F. Pagenkopf, H. Wolf, M. Timme, M. Schröder. Obscuring digital route choice information
   prevents delay-induced congestion. arXiv:2105.11790.
2. K. Abe, T. Phung-Duc. Load balancing in parallel infinite-server queues with action delay via phase
   representation. arXiv:2607.27976.
3. S. Fischer, B. Vöcking. Adaptive routing with stale information. Theoretical Computer Science, 2009.
4. M. Mitzenmacher. How useful is old information? IEEE Transactions on Parallel and Distributed Systems, 2000.
5. D. P. Bertsekas. Dynamic behavior of shortest path routing algorithms for communication networks. IEEE
   Transactions on Automatic Control, 1982.
6. J. Pender, R. H. Rand, E. Wesson. Queues with choice via delay differential equations. International Journal of
   Bifurcation and Chaos, 2017.

7. P. Doldo, J. Pender. Mean field queues with delayed information. arXiv:2112.05899.

## Use of AI

The theorem, the proofs, the checks and this page were produced with Claude Opus 5.5.
