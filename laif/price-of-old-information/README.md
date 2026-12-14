# The price of old information for decentralized routers

Posted 2026-12-11.

## Result

| Setting | Previous bound | Our bound | Status |
|---|---|---|---|
| Flows over time with a point queue, two parallel links (free-flow times τ and τ + δ, capacity ν₁ on the fast link), k routers; each router knows its own inflow at once and everything else Δ time units late; the total rate rises by β ≥ s per router of an unknown set at an unknown time, s the free capacity of the fast link; total travel time against the dynamic system optimum | Equilibria with predicted travel times [1, 2]; route choice with stale information [3, 4]; to our knowledge no bound for every online rule | Every rule, deterministic or randomized, loses at least δa − δ√(2ν₁δa)/k on some set of routers, with a = (1 − 1/k)sΔ; sharing the old free capacity equally loses at most δa. So the price of Δ-old information is δ(1 − 1/k)sΔ up to a term of order √Δ, and it vanishes for one router | Lean, both bounds as flows over time; numerical check |
| The same network with link 1 full and flow w on link 2; the rates of an unknown set of r routers fall by β each, rβ ≤ w | As above | Every rule loses at least δb − δ√(2δb((1 − r/k)²ν₁ + (r/k)²w)) on some such set or without a fall, b = r(β − w/k)Δ, and equal shares of the link-2 flow lose at most δb: a freed capacity is wasted for one delay, except the share w/k that the falling router can refill itself | Claim; numerical check; the counting and minimax steps in Lean |
| The same network; the rates rise by any β > 0 with kβ ≥ s, including rises smaller than the free capacity | As above | With a_r = (min(rβ, s) − rs/k)Δ and A = max over r of a_r, every rule loses at least δA − δ√(2ν₁δA) on some set of routers, and the share rule loses exactly δa_r on every set of r routers; A is attained at r = max(1, ⌊s/β⌋) or ⌈s/β⌉ and equals (1 − s/(kβ))sΔ when s/β is an integer | Claim; numerical check; the averaging and minimax steps in Lean |
| Any number m of parallel links ordered by free-flow time, a point queue on each but the slowest; N_i and S_i are the capacity and the free capacity of the i fastest links, δ_i the gap to the next free-flow time | As above | With A_r = Σ_i δ_i(min(rβ, S_i) − rS_i/k)⁺Δ, every rule loses at least A_r − (r/k)√(2A_r)·Σ_i δ_i√N_i on some set of routers, for every r, and the share rule loses exactly A_r on every set of r routers: the price is max_r A_r up to a term of order √Δ | Claim; numerical check; the averaging and minimax steps in Lean |
| Two parallel links as in the first row, rises β ≥ s; the routers form a regular hierarchy with g_ℓ blocks on level ℓ, and each router sees its own block of level ℓ Δ_ℓ late (0 = Δ₀ < Δ₁ < ... < Δ_h) and everything Δ_h late | As above | With A = sΣ_ℓ(1 − 1/g_ℓ)(Δ_{ℓ+1} − Δ_ℓ) and c = Σ_ℓ 1/g_ℓ, every rule loses at least δA − δc√(2ν₁δA) on some set of routers, and the rule that gives every block with a rising router the share s/g_ℓ loses at most δA: while its routers see each other, a block costs as much as one router | Claim; numerical check; the averaging and minimax steps in Lean |

In words: a router that sees its own demand rise does not know whether the others rose at the same time. If it takes
the free capacity of the fast link, all routers may do so together and build a queue; if it leaves the capacity
unused, the optimum, which knows who rose, uses it. A quadratic queue cost against a linear detour cost fixes the
balance, and to first order every rule loses the detour cost of the share 1 − 1/k of the free capacity over one
delay Δ. A smaller rise β costs less: when s/β is an integer, the share is 1 − s/(kβ). Routers that see each other sooner act as one router meanwhile: with g groups that see inside the group Δ₁ late and everything Δ₂ late, the share 1 − 1/k over Δ₂ drops to 1 − 1/k over Δ₁ and 1 − 1/g over the rest. A single router, or a central router that sees all demand, loses nothing.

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

**Rises of any size (Theorem 3).** As above, but with any β > 0 such that kβ ≥ s. For |S| = r the optimum sends
min(ν₁ − s + rβ, ν₁) to link 1 from time 0 on and the rest to link 2.

**More links (Theorem 4).** Links 1, ..., m have free-flow times τ₁ < ... < τ_m; links 1, ..., m − 1 have point
queues with capacities ν₁, ..., ν_{m−1}, and link m has ample capacity. Write N_i = ν₁ + ... + ν_i,
δ_i = τ_{i+1} − τ_i and S_i = max(N_i − U₀, 0), the free capacity of the i fastest links. Up to time 0 the total
rate is U₀, at time 0 every router of S rises by β > 0, and the optimum fills the links in order of free-flow time.

**Hierarchical information (Theorem 5).** As in the first model, with β ≥ s, but the routers form a regular
hierarchy: for ℓ = 0, ..., h they are split into g_ℓ blocks of k/g_ℓ routers each, where g₀ = k (single routers),
g_h = 1, g_{h−1} ≥ 2, and every block of level ℓ is a union of blocks of level ℓ − 1. With delays
0 = Δ₀ < Δ₁ < ... < Δ_h, router j knows at time t the inflows and routing decisions of the routers in its block of
level ℓ up to time t − Δ_ℓ, for each ℓ < h, and everything, including the queue, up to time t − Δ_h. Phase ℓ is the
interval [Δ_ℓ, Δ_{ℓ+1}), of length L_ℓ. For h = 1 this is the first model with Δ = Δ₁.

**Falls (Theorem 2).** Up to time 0 the rates are constant with total U₀ = ν₁ + w, w > 0, and every rate is at
least max(β, w/k). At time 0 every router of a set S with |S| = r falls by β, where 1 ≤ r ≤ k and rβ ≤ w; the
rule may know r but not S. The optimum sends ν₁ to link 1 at all times.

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
as the optimum would for the rates they know, and from time Δ on the routers split ν₁ on link 1 in proportion to
their rates. With |S| = r its loss is exactly δ(1 − r/k)sΔ.

So L* ≤ inf over rules of the worst loss ≤ δa, and the ratio of the two bounds tends to 1 as sΔ/(ν₁δ) grows.
For k = 1, a = 0 and the router loses nothing.

**Theorem 2 (falls).** In the model of falls let b = r(β − w/k)Δ with β ≥ w/k, and
L_r = min_{V, Q ≥ 0} max(δ(b − (1 − r/k)V − (r/k)Q), V²/(2ν₁) + Q²/(2w)). For every rule there is a set S of size r,
or the instance without a fall, with expected loss at least L_r, and L_r ≥ δb − δ√(2δbC) with
C = (1 − r/k)²ν₁ + (r/k)²w. The equal-share rule loses at most δb on every set of size r: up to
time 0 every router sends w/k of its particles to link 2 and the rest to link 1, a router whose rate falls moves
min(β, w/k) of its link-2 particles to link 1 until time Δ, and from time Δ on the routers follow the optimum.
Here Q stands for a queue that a rule may build on link 1 before time 0 to bridge the freed capacity.

**Theorem 3 (rises of any size).** In the model of rises of any size let a_r = (min(rβ, s) − rs/k)Δ for
1 ≤ r ≤ k and A = max_r a_r. For every rule and every r with a_r > 0 there is a set S of size r, or
S = {1, ..., k}, with expected loss at least

  L_r = min_{V ≥ 0} max(δ(a_r − rV/k), V²/(2ν₁)) ≥ δa_r − δ(r/k)√(2ν₁δa_r),

and the share rule of Theorem 1 loses exactly δa_r on every set of size r. So the price of Δ-old information is
δA up to a term of order √Δ. The maximum A is attained at r = max(1, ⌊s/β⌋) or r = ⌈s/β⌉. For β ≥ s it is
a_1 = (1 − 1/k)sΔ, as in Theorem 1, and when s/β is an integer it is A = (1 − s/(kβ))sΔ.

**Theorem 4 (more links).** In the model with m links let a_{i,r} = max(min(rβ, S_i) − rS_i/k, 0)Δ and
A_r = Σ_{i<m} δ_i a_{i,r}. For every rule and every r with A_r > 0 there is a set S of size r, or
S = {1, ..., k}, with expected loss at least

  A_r − (r/k)√(2A_r)·Σ_{i: a_{i,r} > 0} δ_i√N_i.

In the share rule a rising router sends s_l/k of its rise to link l, where s_l = S_l − S_{l−1} (S₀ = 0) is the free capacity
of link l, in order of free-flow time until the rise is used up, and the rest to link m; from time Δ on all
routers follow the optimum. It loses exactly A_r on every set of size r. So the price of Δ-old information is
max_r A_r up to a term of order √Δ. For m = 2 and kβ ≥ s this is Theorem 3.

**Theorem 5 (hierarchical information).** In the hierarchical model let A = sΣ_{ℓ<h}(1 − 1/g_ℓ)L_ℓ and
c = Σ_{ℓ<h} 1/g_ℓ. For every rule there is a set S with expected loss at least δA − δc√(2ν₁δA). In the share rule,
on phase ℓ every block of level ℓ that contains a rising router adds s/g_ℓ on link 1, taken from the rise of its
rising router of smallest index, and the rest of every rise goes to link 2; from time Δ_h on the routers fill link
1 up to ν₁ in the order of their index. On a set S that meets g'_ℓ blocks of level ℓ it loses exactly
δsΣ_ℓ(1 − g'_ℓ/g_ℓ)L_ℓ ≤ δA, so the price of hierarchical information is δA up to a term of order √Δ_h. With two
levels (g groups of k/g routers, the own group Δ₁ late, everything Δ₂ late) the price is
δs((1 − 1/k)Δ₁ + (1 − 1/g)(Δ₂ − Δ₁)), which is δs(1/g − 1/k)(Δ₂ − Δ₁) below the price δ(1 − 1/k)sΔ₂ of Theorem 1
with delay Δ₂.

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

**Theorem 2.** Here the optimum fills link 1 from the start, so D + q never decreases on [−T₀, ∞) and
D(0) + q(0) ≥ 0. Let Q = q(0), and let F_j⁰ be router j's link-1 volume on [0, Δ) when its rate does not fall and
F_j¹ when it does; F_j¹ ≤ (u_j − β)Δ. Before time 0 the queue grows at rate at most U₀ − ν₁ = w, so its area up to
time 0 is at least Q²/(2w).
- Without a fall: q(Δ) ≥ V := max(Q + Σ_j F_j⁰ − ν₁Δ, 0), and the loss is at least Q²/(2w) + V²/(2ν₁).
- With the set S falling, rβ ≤ w keeps the total at least ν₁ and the optimum still fills link 1. With
  D_S = ν₁Δ − Σ_{i∉S} F_i⁰ − Σ_{i∈S} F_i¹, D(Δ) = D(0) + D_S and q(Δ) ≥ q(0) − D_S, so
  D(Δ) + q(Δ) ≥ D(0) + max(D_S, Q) ≥ D_S − Q, and the loss is at least δ(D_S − Q).
Averaged over all sets of size r, each router lies in S with weight r/k, and
D_S ≥ ν₁Δ − Σ_j F_j⁰ + Σ_{i∈S} F_i⁰ − Σ_{i∈S} (u_i − β)Δ, so the average of D_S − Q is at least
ν₁Δ − (1 − r/k)Σ_j F_j⁰ − (r/k)(ν₁ + w)Δ + rβΔ − Q ≥ b − (1 − r/k)V − (r/k)Q, using Σ_j F_j⁰ ≤ ν₁Δ + V − Q and
Σ_j u_j = ν₁ + w. Some set reaches the average; with expectations, Jensen's inequality and the minimax follow as in
Theorem 1. If ℓ is the worst expected loss, then V²/(2ν₁) + Q²/(2w) ≤ ℓ and, by the Cauchy-Schwarz inequality,
δb − ℓ ≤ δ((1 − r/k)V + (r/k)Q) ≤ δ√(2ℓC), which gives ℓ ≥ δb − δ√(2δbC) whenever ℓ ≤ δb. For the
equal-share rule the link-1 inflow on [0, Δ) is ν₁ − rβ + r·min(β, w/k) ≤ ν₁, so no queue forms, and the optimum
sends r(β − w/k)Δ more to link 1; from time Δ on the rule is optimal.

**Theorem 3.** Let F_j⁰ and F_j¹ be as in the proof of Theorem 1, so Σ_j F_j⁰ ≤ (ν₁ − s)Δ, and let V be as there;
since kβ ≥ s the optimum fills link 1 in the instance S = {1, ..., k}, whose loss is at least V²/(2ν₁). For a set
S of size r let D_S = (ν₁ − s + min(rβ, s))Δ − Σ_{i∈S} F_i¹ − Σ_{i∉S} F_i⁰, the link-1 volume of the optimum on
[0, Δ) minus that of the rule. If rβ ≥ s, the optimum fills link 1 from time 0 on, D(Δ) ≥ D_S, and the loss is at
least δD_S as in Theorem 1. If rβ < s, the optimum sends every particle to link 1 without a queue, so every
particle that the rule sends to link 2 costs at least δ more than under the optimum; on [0, Δ) the rule sends
exactly D_S to link 2, and the loss is again at least δD_S. Averaged over all sets of size r, D_S is at least
(ν₁ − s + min(rβ, s))Δ − (1 − r/k)(ν₁ − s)Δ − (r/k)(ν₁Δ + V) = a_r − rV/k, and some set reaches the average.
Expectations, Jensen's inequality and the minimax follow as in Theorem 1 with 1/k replaced by r/k. For the share
rule, kβ ≥ s gives min(β, s/k) = s/k and rs/k ≤ min(rβ, s): on [0, Δ) the link-1 inflow is ν₁ − s + rs/k ≤ ν₁, no
queue forms, the optimum sends a_r more to link 1, and from time Δ on the rule is optimal.

**Theorem 4.** Let C_i be the volume entering links 1, ..., i and D_i that of the optimum minus that of the rule.
Since Σ_l τ_l·vol_l = τ_m·vol − Σ_{i<m} δ_i C_i, the loss is Σ_{i<m} δ_i D_i plus the waiting time of the rule.
While the optimum fills links 1, ..., i, at rate N_i, the total queue Q_i on them satisfies
D_i' + Q_i' = Σ (ν_l − f_l)⁺ over the links l ≤ i with an empty queue, so D_i + Q_i never decreases; otherwise
the optimum sends every particle to links 1, ..., i and D_i never decreases. Let E_i be the deficit of links
1, ..., i on [0, Δ). If N_i ≥ U₀, the optimum sends everything to these links before time 0, so D_i(0) ≥ 0, and
as in Theorem 1 the loss is at least Σ_i δ_i max(E_i, 0) + ∫_Δ^∞ Σ_l q_l, where the sum runs over these i; the
links with N_i < U₀ have S_i = 0 and a_{i,r} = 0. Router j's volume on links 1, ..., i on [0, Δ) is G_{ij}¹ or
G_{ij}⁰ as in Theorem 1, with Σ_j G_{ij}⁰ ≤ U₀Δ = (N_i − S_i)Δ, and the averaging of Theorem 3 gives, over the
sets of size r, an average of E_i of at least min(rβ, S_i)Δ − rS_iΔ/k − rV_i/k, where V_i is the overflow of
links 1, ..., i in the instance S = {1, ..., k}. Since max(·, 0) is convex, the average over the sets of
Σ_i δ_i max(E_i, 0) is at least Σ_{i: a_{i,r} > 0} δ_i(a_{i,r} − rV_i/k). In the instance S = {1, ..., k} the
queues on links 1, ..., i hold at least V_i at time Δ, and each link l drains at rate at most ν_l, so the waiting
time is at least Σ_l q_l(Δ)²/(2ν_l) ≥ V_i²/(2N_i) by the Cauchy-Schwarz inequality. With expectations, the
worst expected loss ℓ satisfies E[V_i] ≤ √(2N_iℓ) and ℓ ≥ A_r − (r/k)√(2ℓ)·Σ δ_i√N_i, which gives the bound
whenever ℓ ≤ A_r. For the share rule link l receives at most rs_l/k ≤ s_l more, so no queue forms. On links
1, ..., i the rule adds r·min(β, S_i/k) and the optimum min(rβ, S_i); if β ≥ S_i/k the difference is
(min(rβ, S_i) − rS_i/k)Δ ≥ 0, and if β < S_i/k then rβ < S_i and both add rβ. So the loss is A_r, and from
time Δ on the rule is optimal.

**Theorem 5.** Fix a phase ℓ and a block B of level ℓ. At a time t < Δ_{ℓ+1} a router of B knows the routers
outside B only up to time t − Δ_{ℓ+1} < 0, before any rise, since its blocks of level above ℓ are seen at least
Δ_{ℓ+1} late and its blocks of level up to ℓ lie inside B. So the link-1 volume of B on phase ℓ is a random
variable H_B(S ∩ B), the same in every instance. Let h_ℓ(B, i) and h⁰_ℓ(B) be the expectations of H_B({i}) and
H_B(∅). The routers outside S receive at most (ν₁ − s)L_ℓ on phase ℓ together, so Σ_B h⁰_ℓ(B) ≤ (ν₁ − s)L_ℓ. In
the instance S = {j}, with B_ℓ(j) the block of level ℓ that contains j, D(0) ≥ 0 gives

  E[D(Δ_h)] ≥ Σ_ℓ (ν₁L_ℓ − h_ℓ(B_ℓ(j), j) − Σ_{B ≠ B_ℓ(j)} h⁰_ℓ(B)),

and the loss is at least δE[D(Δ_h)], as in Theorem 1. In every block B of level ℓ choose a router t_ℓ(B) with the
largest value of h_ℓ(B, ·), let T_ℓ be the set of these g_ℓ routers and W_ℓ = Σ_B h_ℓ(B, t_ℓ(B)). The largest
value in a block is at least the mean, so the average over j of the phase-ℓ term is at least
(1 − 1/g_ℓ)sL_ℓ − (W_ℓ − ν₁L_ℓ)/g_ℓ, and some j has E[D(Δ_h)] ≥ A − Σ_ℓ v_ℓ/g_ℓ with v_ℓ = max(W_ℓ − ν₁L_ℓ, 0).
In the instance S = T_ℓ the queue at time Δ_{ℓ+1} is at least the link-1 inflow on phase ℓ minus ν₁L_ℓ, whose
expectation is W_ℓ − ν₁L_ℓ, and D(Δ_{ℓ+1}) + q(Δ_{ℓ+1}) ≥ 0, so with Jensen's inequality the expected loss is at
least v_ℓ²/(2ν₁); for ℓ = 0 this is the instance S = {1, ..., k}. If the worst expected loss λ is below δA, then
v_ℓ ≤ √(2ν₁λ) ≤ √(2ν₁δA) for every ℓ and λ ≥ δA − δc√(2ν₁δA). For the share rule, a router of block B knows
S ∩ B from time Δ_ℓ on, so it knows whether B adds s/g_ℓ. On phase ℓ the link-1 inflow is ν₁ − s + g'_ℓs/g_ℓ ≤ ν₁,
no queue forms, and the optimum sends (1 − g'_ℓ/g_ℓ)sL_ℓ more to link 1. From time Δ_h on every router knows the
current rates and the empty queue, and the rule equals the optimum.

## Checks

- `sim/price_check.py` (Python 3, standard library only) checks, on random instances with 2 ≤ k ≤ 5:
  - the closed form of L* against a grid minimization;
  - 300 random rules, each with random link-1 profiles on the window with and without a rise: the worst of the
    instances S = {1, ..., k} and S = {j} has loss at least L*, where the loss is computed by integrating the
    queue on the window and completing with the best continuation;
  - the share rule for every |S| = r: no queue, loss δ(1 − r/k)sΔ;
  - 200 instances of the family of rules that take the share s/k and push a further volume at the end of the
    window: the best member lies between L* and δa;
  - falls: 300 random instances, of which 132 satisfy the hypotheses of Theorem 2, each with a random rule and no queue at time 0: the
    worst of the instance without a fall and all sets of size r has loss at least the value of L_r at Q = 0, and the equal-share rule
    loses exactly δr'(β − w/k)Δ on sets of every size r' ≤ r;
  - rises of any size: 200 instances with s/k ≤ β ≤ s and random rules, all sets S checked: the worst loss is at
    least max_r L_r, and the share rule loses exactly δa_r on every set of size r, so its worst loss is δA.
- `sim/mlinks_check.py` checks Theorem 4 on 150 random instances with m = 3 or 4 links and 2 ≤ k ≤ 4: random
  rules over all sets S, and 600 rules that move extra flow from link m to the fast links, constant or at the end
  of the window, stay above the bound for every r; the share rule loses exactly A_r on every set of size r. The
  loss after the window is taken as the lower estimate of the proof.
- `sim/hier_check.py` checks Theorem 5 on hierarchies with block sizes (1, 2, 4), (1, 3, 6), (1, 2, 6) and
  (1, 2, 4, 8): 135 instances with random rules, in which the link-1 volume of every block on its phase is a random
  function of the rising routers in the block, have worst loss over all sets S at least the minimax value
  min_v max(δ(A − cv), v²/(2ν₁)); the share rule loses exactly δsΣ_ℓ(1 − g'_ℓ/g_ℓ)L_ℓ on every set, so its worst
  loss is δA; 150 rules that add a further share to every block with a rising router stay above the bound.

- `lean/OldInfo/Price.lean` (Lean 4 with Mathlib):
  - `deficit_sum` and `deficit_sum_ge`: the sum of the deficits over the instances with one rising router is
    kν₁Δ − ΣF¹ − (k − 1)ΣF⁰ ≥ (k − 1)sΔ − V;
  - `exists_large_deficit`: some router has deficit at least (1 − 1/k)sΔ − V/k;
  - `Vstar_nonneg`, `Vstar_quad`, `crossing`: the closed form V* solves V² + 2(ν₁δ/k)V = 2ν₁δa, and both costs
    agree there;
  - `minimax_ge`: for every v ≥ 0 the worse of the two costs is at least L*;
  - `lstar_ge`: L* ≥ δa − δ√(2ν₁δa)/k;
  - `share_rule`: the share rule keeps the link-1 inflow within capacity and loses at most δa;
  - `nonvacuous`: the hypotheses of `exists_large_deficit` hold on an instance with k = 2, and L* > 0 whenever
    a > 0;
- `lean/OldInfo/Flow.lean`, `lean/OldInfo/Thm1.lean`, `lean/OldInfo/Share.lean` (Theorem 1 as flows over time):
  - the model: inflows of the routers (`Net.inflow`), a rule with a random seed shared by all routers that maps the
    own inflow up to t and all inflows up to t − Δ to a link-1 rate (`InfoDelayed`, `Net.Admissible`), the queue as
    the reflection of the net inflow of link 1 (`refl`, `Net.q`), the deficit D against the optimum (`Net.D`), and
    the loss up to a horizon T, δD(T) + ∫q + q(T)²/(2ν₁), which is the total travel time of the particles entering
    up to T minus that of the optimum (`Net.loss`);
  - path facts: `q_fall` (the queue falls at rate at most ν₁), `Dq_mono` (D + q never decreases from time 0 on),
    `D0_nonneg`, `q_Delta`, `tri` (after Δ the queue needs area q(Δ)²/(2ν₁), counting the remaining wait), and
    `x_early`, `vol_congr` (before Δ a router acts alike in all instances in which it rises or not alike);
  - `small_or_large` and `exp_bound`: the expected queue at T tends to 0 or its integral grows without bound;
    `jensen_sq`: E[V]² ≤ E[V²];
  - `Net.lower_bound`: Theorem 1 (i) for every admissible rule, deterministic or randomized: some instance with one
    or all routers rising has expected loss up to T at least L* − ε for all large T, for every ε > 0;
  - `Net.share_loss`, `Net.share_upper`: Theorem 1 (ii): the share rule is admissible (`admissible_share`), never
    queues, and loses exactly δ(1 − r/k)sΔ ≤ δa up to every horizon T ≥ Δ on an instance with r ≥ 1 rising routers;
  - `Net.nonvacuous_flow`: the hypotheses hold for k = 2 with the share rule, L* > 0 there, and the share rule loses
    0 when both routers rise and 1/4 when one rises.
- `lean/OldInfo/Subsets.lean` (Theorems 3 and 4):
  - `card_window`, `sum_window`, `sum_vol`: the cyclic windows of r routers have exactly r routers each, and every
    router lies in exactly r of them, so the window volumes add up to rΣF¹ + (k − r)ΣF⁰;
  - `exists_set_le`: some set of exactly r routers has window volume at most (r/k)ΣF¹ + (1 − r/k)ΣF⁰;
  - `avg_deficit_ge`: with ΣF⁰ ≤ (N − s)Δ and ΣF¹ − NΔ ≤ V, the deficit against the optimum's volume
    (N − s + m)Δ is at least mΔ − rsΔ/k − rV/k;
  - `exists_set_prefixes`: for several groups of fastest links with weights δ_i ≥ 0, one set of exactly r routers
    has Σ_i δ_i max(E_i, 0) at least Σ_i δ_i max(average of E_i, 0);
  - `sqrt_step`: from ℓ ≥ Σ_i δ_i(a_i − cV_i), V_i ≤ √(2N_iℓ) and ℓ ≤ A = Σ_i δ_i a_i follows
    ℓ ≥ A − c√(2A)Σ_i δ_i√N_i, the bound of Theorem 4 with c = r/k, and of Theorem 3 for one group;
  - `share_prefix`: on each group the share rule adds r·min(β, S/k) ≤ S, and its deficit is
    max(min(rβ, S) − rS/k, 0);
  - `nonvacuous_subsets`: windows exist for k = 3, r = 2, and the hypotheses of `sqrt_step` hold on an instance
    with a positive bound.
- `lean/OldInfo/Hier.lean` (Theorem 5):
  - `phase_avg`: on one phase with g blocks of b routers and Σ_B h⁰(B) ≤ (ν₁ − s)L, some choice t of one router
    per block has b((g − 1)sL − (Σ_B h(B, t(B)) − ν₁L)) at most the sum of the phase deficits over all g·b routers;
  - `hier_price_ge`: from λ ≥ δΣ_ℓ(a_ℓ − w_ℓv_ℓ) with w_ℓ ≥ 0 and λ ≥ v_ℓ²/(2ν₁) for every phase follows
    λ ≥ δA − δc√(2ν₁δA) with A = Σ_ℓ a_ℓ and c = Σ_ℓ w_ℓ;
  - `hier_share`: when 1 ≤ g' ≤ g blocks add s/g, the link-1 inflow stays within ν₁ and the phase deficit is at most
    (1 − 1/g)sL;
  - `nonvacuous_hier`: the hypotheses of `phase_avg` hold for g = b = 2, and those of `hier_price_ge` hold on an
    instance with a positive bound.
- `lean/axioms.txt`: all of them use only propext, Classical.choice and Quot.sound.

## Scope

- **Lean scope:** Theorem 1 is checked as flows over time, both bounds. For a randomized rule Lean bounds the
  expected loss up to a horizon T: for every ε > 0 it is at least L* − ε for all large T.
- **Not formalized:** the flow-over-time parts of Theorems 2 to 5 (their queue dynamics and expectation steps follow
  those of Theorem 1), the averaging and the minimax of Theorem 2, the cost identity and the queue bounds of Theorem 4,
  the information structure of Theorem 5 (that a block's volume depends only on its own rising routers), and their
  share rules as flows over time. These are written proofs; the script checks finite families of rules and
  instances, and Lean checks the counting and minimax steps of Theorems 3, 4 and 5.
- The instances are parallel links, with a queue on every link but the slowest, and one change of the rates: a
  rise by β per router, or, on two links, a fall by β per router of r routers with rβ ≤ w. Several changes within
  one delay and networks other than parallel links are not covered.
- The upper bound is attained by the share rule; the second-order term lies between −δ√(2ν₁δa)/k and 0 and is not
  determined exactly.

## Files

- `README.md`: this page with the proof.
- `sim/price_check.py`: the numerical checks.
- `sim/mlinks_check.py`: the numerical checks of Theorem 4.
- `sim/hier_check.py`: the numerical checks of Theorem 5.
- `lean/OldInfo/*.lean`, `lean/axioms.txt`: the Lean part.

## References

1. L. Graf, T. Harks, K. Kollias, M. Markl. Machine-learned prediction equilibrium for dynamic traffic assignment.
   arXiv:2109.06713.
2. L. Graf, T. Harks, M. Markl. Stochastic prediction equilibrium for dynamic traffic assignment. arXiv:2409.12650.
3. S. Fischer, B. Vöcking. Adaptive routing with stale information. Theoretical Computer Science, 2009.
4. M. Mitzenmacher. How useful is old information? IEEE Transactions on Parallel and Distributed Systems, 2000.

## Use of AI

The theorem, the proof, the checks and this page were produced with Claude Opus 5.5.
