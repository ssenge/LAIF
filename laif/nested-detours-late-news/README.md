# Rerouting when the news is late: every rule, regions and nested detours

Posted 2026-12-23.

## Results

| Setting | Previous best bound | Our bound | Status |
|---|---|---|---|
| Constant demand from one origin to one destination, road capacities that change over time, news that travels one road per round; every rule, also randomized, with unlimited messages and memory | Fresh local against older global observations for quadratic team costs and random signals [1]; optimal control when news needs time for the distance, for spatially invariant linear systems [2]; to our knowledge no bound for routing with capacities | For every h ≥ 2 there is a network of two routes of h roads on which every rule loses at least (h − 1)/4 times the total weighted change of the capacities on some sequence, and one rule never loses more than h − 1 times it (Theorem 1) | Proof.paper |
| The same, with regions that combine cost curves over a tree and whose messages take one round at any distance, on every series-parallel network | As above | Loss at most A times the total weighted change, A ≤ 2(log₂ n + 2d) for n roads and nesting depth d; A = 2⌈log₂ h⌉ + 2 on the network above, which is less than every rule with hop-by-hop news loses there for all h ≥ 66 (Theorem 1) | Proof.paper |
| News that travels one road per round for everybody; each junction divides the flow that reaches it by the values inside its own region of the series-parallel network | As above | Loss at most the sum over the regions of the age of their news times the change that still matters at that level; on networks of nested detours with capacities that change at random within a factor of 2 of every rule, and optimal in expectation if every detour costs half of the overload price (Theorem 2) | Proof.paper |
| The same news, but all splits are computed at one centre; M networks with one detour each in series | As above | Expected loss at least (M − 1)²/(2M) times that of the nested regions, wherever the centre is (Theorem 2) | Proof.paper |
| News that travels one road per round for everybody, on any connected network with any number of origins and destinations; nested regions, each of which plans only the flow over the borders of its parts, with news as old as the region is large | As above | Loss at most the sum over the regions of the age of their news times the change of the cost of their parts that depends on the plan; at most twice the largest age times the total weighted change if the ages at least double from level to level; on the nested detours above within a factor of 4 of every rule, if no detour starts at the changing road (Theorem 3) | Proof.paper |
| Queues with storage that block the road behind them (simplified kinematic wave model, jam wave speed w); one corridor with a closing road, junctions that turn traffic off, news with speed v | Speed of news against speed of the jam wave in simulations [4]; delays that favour controllers with few links in linear consensus systems [5]; to our knowledge no condition for junctions that share the traffic | For v ≥ w a junction that turns off all excess traffic itself is never blocked, at any distance and for every sequence of capacities; for v < w and one closure it is blocked if and only if the tail of the queue is faster than the news; an exact condition for several junctions that share the traffic; a split that changes only after a time T, as with a far centre, costs passing traffic a waiting time that grows with the square of T beyond the arrival of the queue (Theorem 4) | Proof.paper |
| Capacities that change at random by a known law, news as old as its way is long; one closing road that costs e less than the detour, overload price Λ, closed with probability p, memory r per round | Old load reports can be worse than none for queues at servers, and weighing them by their age helps [6], [7]; to our knowledge no threshold for road closures and no comparison of regions with a single plan | Following the news is worse than ignoring it if and only if its age is more than log((1 − p)/(e/Λ − p))/log(1/r), for rare long closures log(Λ/e) times their mean length; a rule that weighs old news has in the mean at most the excess of every fixed routing, on every network; with it, dividing the lowest regions of a tree further never raises the mean excess of the planned flows, so nested regions are at most as costly as a single plan (Theorem 5) | Proof.paper |
| Any network, closures of single roads one at a time, news that travels one road per round; which regions are best | Random trees that keep distances up to a factor O(log n) in the mean [8]; to our knowledge no bound for regions of junctions that reroute | Circles around the closed road that grow by one road per round have at most the planned excess of every tree of regions, in every round; some tree is within the factor (16/ln 2)(1 + ln n) of them; on street grids with m × m nodes every tree loses in the mean at least 1 + (ln(m/27) − 1)/72 times as much (Theorem 6) | Proof.paper |
| The same, but m roads change in one round | Repair of a distributed output in a time that depends on the number of faults [9]; to our knowledge no bound for flows that are rerouted locally | Circles that touch are merged, and a group replans once all its nodes must know the whole group, without further messages: planned loss at most 2m + 1 times that of every rule that changes the flow only inside the circles, so of every tree of regions; changes in groups far apart do not add up; the factor is right up to a constant for this rule (Theorem 7) | Proof.paper |

In words: what a rule loses when capacities change is governed by the age of the news at the junction that has to react. Regions with fast messages keep the news young on long routes. If messages need time for the distance, one centre for a long row of networks loses more than junctions that watch only the roads up to the point where their own alternatives meet again.

## Setting

A directed network has roads a with cost c_a > 0, the free-flow time, and one origin s with constant demand W and one destination. The capacity left for this demand on road a in round k is R_a(k) ≥ 0. Flow is fluid and crosses the network within a round; F_a(k) is the flow on road a. Overload costs Λ > 0 per unit, so

    excess(k) = Σ_a c_a F_a(k) + Λ Σ_a (F_a(k) − R_a(k))⁺ − OPT(k) ≥ 0,

with OPT(k) the least value of the first two terms over all flows of size W. The total excess is the sum over k. The total weighted change is Var = Λ Σ_a Σ_{k≥1} |R_a(k) − R_a(k − 1)|. Only the R_a(k) change, and the node at the start of road a sees R_a(k) in round k. All nodes know the network, W, Λ and the values R(0) from the start, and R(j) = R(0) for j < 0.
*Hop-by-hop news* means that in round k a node knows, about a road whose start is j hops away from it, only R(0) and the values up to round k − j. News may cross a road in both directions. Message lengths, memory, computation and random choices are not limited, and the rule may know the network, W and Λ.

## Regions on a series-parallel network

A series-parallel network is built from single roads by series and parallel composition. Let it have n roads and let d be the largest number of nested compositions, alternately series and parallel, around one road. Order the regions as a binary tree: every road is a region, and the parts of each composition are merged in pairs, in their order, along an alphabetic code tree
weighted by numbers of roads. A region I keeps one curve, f_I(y): the least cost plus Λ times overload of sending y through it. For a road f_a(y) = c_a y + Λ(y − R_a)⁺; in series f = f_1 + f_2, in parallel f(y) = min { f_1(u) + f_2(y − u) : 0 ≤ u ≤ y }. Curves go up the tree. On the way down each region is told its flow and divides it among its two parts in the best way,
with the curves of the same pass, which it has kept. Each message goes one level per round, whatever the distance, a new pass starts in every round, and every node splits by the flows of the pass that started A rounds ago.

## Theorem 1 (loss and age of the news)

1. *(Hop by hop, every rule.) For all h ≥ 2, W, Λ > 0 and N ≥ 1 there are a series-parallel network of two disjoint routes of h roads each and, for every rule with hop-by-hop news, a sequence R of (N + 1)(h − 1) rounds with*

       expected total excess ≥ N(h − 1)WΛ/4    *and*    Var ≤ NWΛ,    *so*    expected total excess ≥ ((h − 1)/4) · Var.

   *On this network the rule that splits by R(k − h + 1) uses hop-by-hop news only and has total excess ≤ (h − 1) · Var for every R, so the order is right up to a factor of 4.*

2. *(Regions.) On every series-parallel network the regions give, for every sequence R, total excess ≤ A · Var with A ≤ 2(log₂ n + 2d). On the network of part 1, A = 2⌈log₂ h⌉ + 2.*
3. *(Rounded curves.) Let S ≥ 1 be an integer, and let each road first replace its curve by the linear interpolation between the points 0, W/S, 2W/S, ..., W. Then every message up the tree has S + 1 numbers, and total excess ≤ A · Var + MΛW/(4S), where M counts the pairs of a road and a round in which R_a < W is not a multiple of W/S. On the sequence of part 1, M = 0 already for S = 1.*

*So on the sequence of part 1 the regions lose at most a fraction 4A/(h − 1) = O(log h / h) of the expected loss of the rule with hop-by-hop news.*

*Proof.* **1.** Route A is shorter than route B by Λ/2. All R_a are W except that of the last road z of A. The rounds are cut into epochs 0, ..., N of h − 1 rounds; in epoch n, R_z = W·S_n with S_0 = 1 and independent fair coins S_1, ..., S_N ∈ {0, 1}. The start of z is h − 1 hops from s along A and h + 1 hops the other way round. So in every round of an epoch n ≥ 1 the origin knows
only S_0, ..., S_{n−1}, which are independent of S_n. No other node has a choice, and the origin sees no flow but its own. Let x be the flow it sends into A. If S_n = 1 all of W fits on A and the excess is (W − x)Λ/2. If S_n = 0 the best is to send everything to B, and the excess is xΛ − xΛ/2 = xΛ/2. Given what the origin knows, the mean is WΛ/4 whatever x is.
Summed over the N(h − 1) rounds of the epochs 1, ..., N the mean over the coins and the rule is N(h − 1)WΛ/4, so some sequence reaches it. Every sequence has at most N changes, each of WΛ. The origin is at most h − 1 hops from the start of every road, so it knows all of R(k − h + 1); the loss step of part 2 with h − 1 in place of A gives the upper bound.

**2.** *Exactness.* The curves are convex and the recursions are the definition of the least cost of a composition, so the root knows the least cost for W and the way down gives an optimal flow for the values R′ = R(k − A). So F(k) minimizes cost + ΛΣ(F_a − R′_a)⁺.
*Loss.* Let F° be optimal for R = R(k). Going over from R′ to R changes the total of F(k) minus the total of F° by the sum over a of φ_a(F_a(k)) − φ_a(F°_a), where φ_a(y) = Λ(y − R_a)⁺ − Λ(y − R′_a)⁺. The values of φ_a lie in an interval of length Λ|R_a − R′_a|, and for R′ the difference is at most 0. So
excess(k) ≤ Λ Σ_a |R_a(k) − R_a(k − A)| ≤ Λ Σ_a Σ_{i=0..A−1} |R_a(k − i) − R_a(k − i − 1)|, and summed over k each change counts at most A times.
*Age.* An alphabetic code gives a part with w of the w′ roads of its composition a depth of at most ⌈log₂(w′/w)⌉ + 1 < log₂(w′/w) + 2, in the given order. Along the at most d compositions around a road the logarithms telescope to at most log₂ n. So the tree has height at most log₂ n + 2d, and A is twice the height. In part 1 a balanced tree over the h roads of each route has height ⌈log₂ h⌉, and one more level joins the routes.

**3.** The interpolated curve is convex, equals the old one except on the interval with the kink, and is above it by at most ΛW/(4S); it equals the old one everywhere on [0, W] if R_a ≥ W or R_a is a grid point. Sums of convex functions that are linear between the grid points are of the same kind, and so is their minimum in the parallel rule. So S + 1 numbers are enough. The flow F(k) minimizes the interpolated total for R′, so its true total for R′ is above the least one by at most ΛW/(4S) for each road with a kink between grid points.
With this number in place of 0, the loss step of part 2 gives the claim. ∎

*Scope.* The gain comes only from the age of the news: a region is assumed to reach its parts and its parent in one round, whatever the distance. If a message needed one round per road, the regions would not be faster in order. If every node could send to every other node in one round, sending all R_a everywhere would give an age of 1, and one centre that hears all roads an age of 2; with regions, no region receives more than three messages per round.
The lower bound of part 1 exceeds the upper bound of part 2 for all h ≥ 66; the news of the regions is younger than the hop-by-hop news, A < h − 1, from h = 12 on. The comparison is for the sequence of part 1: if the capacities change completely in every round, no news is of use to either side. On other networks regions can have older news than hop-by-hop messages, for example with many nested compositions. Part 2 is for one origin and one destination on series-parallel networks, which general road networks are not.

## When news takes time with distance: nested detours

Part 2 of Theorem 1 needs messages that take one round at any distance. Here news travels one road per round, for everybody, also for regions and for a centre. Then no other way of sending messages gives a node fresher news than hop-by-hop messages do, and the question is which node needs which news.

*Setting.* As before: a series-parallel network with one origin and destination, constant demand W, changing R_a(k) ≥ 0, news over roads in both directions, R(0) known to all and R(j) = R(0) for j < 0. A node also sees the flow that reaches it in the present round. Hops are counted along a shortest way. Regions are the parts of a fixed binary series-parallel decomposition. For a parallel region I with parts I_1 and I_2 let s_I be its start,
and A_I the largest number of hops from s_I to the start of a road in I.

*Rule of nested regions.* In round k the node s_I divides whatever flow y reaches I in the best way for the values R(k − A_I) inside I: it takes u with f_{I_1}(u) + f_{I_2}(y − u) least, for the curves above at these values. It uses only the flow y and news from inside I, and different nodes use news of different age.

For a region J write osc_J(k) = max − min over 0 ≤ y ≤ W of f_J(y) at R(k) minus f_J(y) at R(k − 1). It measures how much a change inside J matters outside J. It is at most Λ Σ_{a in J} |R_a(k) − R_a(k − 1)|, and it is small if J has a detour of its own around the change with enough room and little extra cost.

## Theorem 2 (nested regions)

1. *(Upper bound.) For every sequence R the rule of nested regions has*

       total excess ≤ Σ_I A_I Σ_{k≥1} ( osc_{I_1}(k) + osc_{I_2}(k) ),    *the first sum over all parallel regions I.*

   *So a change costs the age A_I only at those levels at which it still matters.*
2. *(Lower bound for every rule.) Let 0 ≤ d_1 < d_2 < ... < d_m be integers with d_m ≥ 1, b_i > 0 with sum W, and Λ/4 ≤ e_i ≤ 3Λ/4. In the network below, with the capacity of one road z changing between 0 and W at random after every d_m rounds, every rule, also randomized and with unlimited messages, has expected excess at least (Λ/8) Σ_i d_i b_i per d_m rounds,
   and the rule of nested regions has at most (Λ/4) Σ_i d_i b_i. So it is optimal up to a factor of 2, and exactly optimal if all e_i = Λ/2.*
3. *(One centre.) Put M ≥ 3 such networks with m = 1, d_1 = h − 1 ≥ 1 and e_1 = Λ/2 in series, each with its own z and its own coins, independent of the others, thrown anew after every Mh rounds. If all splits are computed at one node from the news that has reached it, and sent back at one road per round, the expected excess per throw, from the second throw on, is at least (M − 1)²/(2M) times that of the rule of nested regions, wherever that node is. For M ≥ 4 this is more than 1.*

*Network of part 2.* A main route leads from s = s_m through s_{m−1}, ..., s_1 to the start of its last road z, which ends in t. The node s_i lies d_i roads before the start of z. From s_i a detour B_i of d_i + 1 roads leads to t; it costs e_i more than the main route from s_i to t. All R_a are W, except W·S on z and b_i on the roads of B_i. S is a fair coin, thrown anew after every d_m rounds, and the rounds before the second throw are not counted.

*Proof.* **1.** For a region J let g_J(y) be the cost plus Λ times overload that J really has in round k if y enters it, and f_J the least one at R(k). For a road g = f. In a series region g_J − f_J is the sum over the two parts. In a parallel region with the division u, y − u

    g_I(y) − f_I(y) = (g_{I_1} − f_{I_1})(u) + (g_{I_2} − f_{I_2})(y − u) + [ f_{I_1}(u) + f_{I_2}(y − u) − f_I(y) ].

The bracket is 0 for the curves at R(k − A_I), for which u is best. Going over to R(k), it grows by at most the oscillation of the change of f_{I_1} plus that of f_{I_2}, as in part 2 of Theorem 1, and these are at most Σ_{i=0..A_I−1} (osc_{I_1}(k − i) + osc_{I_2}(k − i)). Unrolled from the root, the excess is a sum with one bracket for each parallel region. Summed over k each osc counts at most A_I times.
The rule uses hop-by-hop news only, since s_I knows R_a up to round k − A_I for each a in I.

**2.** *Distances.* A way from the start of z to s_i that uses z must return along some B_j, which has d_j + 1 roads. It reaches s_j after more than d_j hops, so it is never shorter than the main route. So s_i is d_i hops from the start of z.
*Flow as news.* Flow crosses the network within a round, so a node behind z or on a detour can see from its flow that a node s_j has reacted, but not before round d_j after the throw. From t back to s_i there are at least d_i + 1 hops, and from a node of B_j at least d_i − d_j if j < i. So this way too brings the news to s_i not before round d_i. In the t-th round after a throw, t = 0, ..., d_m − 1, the node s_i does not know the new S if t < d_i; call these i the set U.
*Excess.* Let x_i be the flow into B_i. Then W − Σx_i goes over z. If S = 1 the best is x = 0 and the excess is at least Σ e_i x_i. If S = 0 the best is x_i = b_i, since e_i < Λ and Σb_i = W, and the overload is at least W − Σx_i = Σ(b_i − x_i) on z and x_i − b_i on B_i, so the excess is at least

    Σ e_i (x_i − b_i) + Λ (Σ (b_i − x_i))⁺ + Λ Σ (x_i − b_i)⁺ ≥ Σ (Λ − e_i)(b_i − x_i)⁺.

*Lower bound.* The flow that s_i receives depends on the nodes before it, and these are further from z and do not know the new S either. So for i in U the flow x_i does not depend on the new S. The mean of the two cases is at least ½ Σ_{i in U} (e_i x_i + (Λ − e_i)(b_i − x_i)⁺) ≥ ½ Σ_{i in U} min(e_i, Λ − e_i) b_i ≥ (Λ/8) Σ_{i in U} b_i. The index i is in U for d_i rounds.
*Rule of nested regions.* The node s_i uses S as it was d_i rounds ago. If that is 1 it sends nothing into B_i, if it is 0 it sends b_i, whatever the other nodes do. For no node s_j before it sends more than b_j into its detour, so at least b_1 + ... + b_i reaches s_i; in the best division for the old value 0 all detours inside its region are then full, since every e_j < Λ, and what is left costs Λ on z but at least Λ + e_i more on B_i. So the excess is the sum of e_i b_i over the i with old value 0 if S = 1, and of (Λ − e_i) b_i over the i with old value 1 if S = 0.
For i in U the old value is the coin before, which is independent of the new one, so the mean for i is ¼ e_i b_i + ¼ (Λ − e_i) b_i = Λb_i/4; for the other i it is 0. If all e_i = Λ/2, both bounds are (Λ/4) Σ_i d_i b_i.

**3.** The excess is the sum over the networks in series, and each of them receives all of W. The rule of nested regions has the mean (Λ/4)(h − 1)W per network and throw. Let the centre be a node of network j′ and j ≠ j′, δ = |j − j′|. The way from the start of z in network j to the centre and from there to s_1 of network j has at least (2δ − 1)h − 1 hops.
For so many rounds after a throw, or for all Mh, the split there does not depend on the new coin, and its mean excess is at least ΛW/4 per round as in part 2. With D networks on one side of the centre and M − 1 − D on the other, Σ_j min(M, 2δ − 1) is a convex function of D, equal to D² as long as 2D − 1 ≤ M. So the sum over both sides is least for the most even division, where neither side reaches the cap, and it is at least (M − 1)²/2. So the centre has at least
(ΛW/4) ( h(M − 1)²/2 − (M − 1) ) ≥ (ΛW/4)(h − 1)(M − 1)²/2 per throw for M ≥ 3. Divided by (ΛW/4)(h − 1)M this is (M − 1)²/(2M). ∎

*What this says.* If news needs time for the distance, the centre of part 3 only makes it older. The rule of nested regions takes its regions from the road network itself: each junction uses the flow that reaches it and the state of the roads between itself and the point where its alternatives meet again. A change that an inner detour with enough room absorbs at little extra cost causes little loss at the junctions further out.

*Scope.* One origin and destination, series-parallel networks, flow that crosses its route within a round, no hold-ups. Parts 2 and 3 are for one family of networks each and capacities that change at random. Other ways of forming regions are not compared. In general the bound of part 1 can be far above the least possible loss. The rule is not the best one for every sequence: if a road drops out for single rounds only, each level reacts in a different round, and splitting everywhere by values of one common age, the largest one, can lose less, by a factor that grows with the number of levels in the examples of `sim/check_nested.py`; on the sequence of part 2 the common age loses more. The rule takes every old value as if it were the present one; a rule that hedges can do better when the changes are known to be frequent. A centre that sends whole tables for all cases in advance, so that the nodes act on their own news, is not a centre in the sense of part 3. Not formalized in Lean.

## General networks and several destinations

*Setting.* Any directed network that is connected when directions are ignored, without roads from a node to itself, any number of origins and destinations with constant demand, each destination within reach of its origins, changing R_a(k) ≥ 0, cost, overload and excess as before, now with F_a the sum over the destinations. News travels one road per round in both directions. All nodes know the network, Λ, the demand, the regions below and R(0).

*Nested regions.* A tree of sets of roads: the root I_0 is the set of all roads, the children of a region are a partition of it, and the leaves are single roads. A node belongs to a region if one of its roads does. A_I is the largest number of hops from a node of I to the start of a road in I, for regions I with more than one road.
The *border plan* β_J of a region J says for each destination and each node of J how much more flow leaves the node over roads of J than arrives over roads of J. Let f_J(β; R) be the least cost plus Λ times overload of a flow on the roads of J with border plan β. Which β can be met does not depend on R, since overload is allowed at a price. For the root β is given by the demand, and this is its only *possible* plan. The possible plans of a child J of I are those that flows on I with a possible plan of I and without a directed cycle for any destination have on J. As costs are positive, best flows have no such cycle.

*Rule.* In round k the plans are fixed from the root down. For a region I with plan β_I take a flow on the roads of I with this plan that is best for the values R_a(k − A_I), a in I, with a fixed choice among equals; it gives the plans β_J of the children J. The plan of a single road is its flow.
A node of I knows R_a(k − A_I) for all roads of I, and it belongs to all regions above I. So it computes β_I itself from the root down, and all nodes of I find the same plan. The nodes need no further messages, and the planned flows add up to a flow that meets the demand. A node divides the flow that really reaches it in the planned proportions. If plans of different age leave a circulation that no demand feeds, it does not arise, and the real flow only costs less than the planned one.

## Theorem 3 (nested regions on any network)

*For every sequence R,*

    total excess ≤ Σ_I A_I Σ_{k≥1} Σ_{J child of I} osc_J(k),

*over all regions I that are not single roads, with osc_J(k) the oscillation (max − min) of f_J(β; R(k)) − f_J(β; R(k − 1)) over all possible plans β of J. It is at most Λ Σ_{a in J} |R_a(k) − R_a(k − 1)|. In particular:*

1. *If A_I ≥ 2A_J for every child J that is not a single road, the total excess is at most 2A_{I_0} · Var, whatever the changes are.*
2. *If the changes happen in a region J only and every change of f_J is the same for all possible plans up to ε, as it is when J has detours of its own with enough room and little extra cost for these plans, the regions above J add at most ε times the sum of their ages for each change.*
3. *On the networks of part 2 of Theorem 2 with d_1 ≥ 1, let the regions be I_m ⊃ ... ⊃ I_1, where I_i holds the roads between s_i and t, and all other children be single roads. Then the expected excess per d_m rounds, once the coin has been thrown three times, is at most (Λ/4) Σ_i (d_i + 1) b_i, which is at most 4 times that of every rule.*

*Proof.* Fix k and let R = R(k). Let g_J be the cost plus Λ times overload of the planned flow on J. For a region I with plan β_I and planned children β_J

    g_I − f_I(β_I; R) = Σ_J ( g_J − f_J(β_J; R) ) + [ Σ_J f_J(β_J; R) − f_I(β_I; R) ].

For a single road g_J = f_J. The plans β_J are best for R′ = R(k − A_I): the flow chosen for I costs least among all flows with plan β_I, so Σ_J f_J(β_J; R′) = f_I(β_I; R′). Let β°_J be the plans of the children in a flow on I with plan β_I that is best for R. All these plans are possible ones. Then f_I(β_I; R) = Σ_J f_J(β°_J; R) and f_I(β_I; R′) ≤ Σ_J f_J(β°_J; R′), so the bracket is at most

    Σ_J ( [f_J(β_J; R) − f_J(β_J; R′)] − [f_J(β°_J; R) − f_J(β°_J; R′)] ) ≤ Σ_J Σ_{i=0..A_I−1} osc_J(k − i).

Unrolled from the root, where f is OPT(k), the excess of the planned flow is the sum of the brackets, and that of the real flow is not larger. Summed over k each osc_J counts at most A_I times. For the bound on osc_J: for a fixed flow the change of R_a changes Λ(F_a − R_a)⁺ by a number in an interval of length Λ|R_a(k) − R_a(k − 1)| that does not depend on the flow, with ends 0 and Λ(R_a(k − 1) − R_a(k)), and the least value over all flows with plan β changes by a number in the sum of these intervals.
**1.** A road a lies in the children of its regions I_0, I_1, ..., whose ages at least halve from one to the next, so its change counts at most A_{I_0}(1 + 1/2 + ...) times. **2.** By the decomposition above, the change of f_I lies between the sums over the children J of the least and of the largest change of f_J. So the oscillation of a region above J is at most that of its changing child, and at most ε.
**3.** Any two nodes of I_i lie on a common ring of at most 2d_i + 2 roads, made of two ways to t from some s_j with j ≤ i. So A_{I_i} ≤ d_i + 1. The plan of I_i fixes the flow into B_i from the value of S that is A_{I_i} rounds old, and as in the proof of Theorem 2 this flow is b_i or 0. In at most min(d_i + 1, d_m) of the d_m rounds after a throw this value belongs to an earlier coin, which is independent of the new one, so the mean for i is at most (Λ/4)(d_i + 1)b_i. The least possible is (Λ/8) Σ d_i b_i, and d_i + 1 ≤ 2d_i. ∎

*What this says.* Every region, large or small, plans only the flow over the borders of its parts, with news as old as the region is large, and leaves the rest to its parts, which use news that is at least as recent. By consequence 2 a change that a part can absorb costs little at the levels above it. By consequence 1 the bound for all levels together is at most twice the bound A_{I_0} · Var for a single plan of the whole network at the age A_{I_0}, if the ages at least double from level to level. This compares the bounds: on some sequences the single plan loses less.

*Scope.* The bound holds for every tree of regions; which tree is best for a given road network is not answered, and the bound can be far above the least possible loss. That regions lose less than a single plan is shown for the nested detours of consequence 3 only, there if d_i + 1 < d_m for some i, and not for general networks. When capacities change often and in step with the ages, the single plan can lose much less. Every node solves the plans of the regions it belongs to, so the largest one is a problem of the size of the whole network, with old values. Demand is constant, flow crosses the network within a round, and there are no hold-ups. The rule of Theorem 2 needs only the inflow and the news of one region at each junction; on general networks a junction has to know the plans of the regions above it.
## Queues that block the road behind them

Theorems 1 to 3 price overload and let every flow cross the network within a round. Here vehicles need time, wait in queues, and a queue that reaches a junction also holds up those who want to go elsewhere.

*Setting.* Time is continuous. Free traffic moves one road per time unit. Each road follows the simplified kinematic wave model [3]: at most J vehicles fit on a road, a jam starts to dissolve from its head with a wave that moves backwards at w > 0 roads per time unit, and the capacity is q = Jw/(1 + w). Write A(t) and D(t) for the numbers of vehicles that have entered a stretch of d roads and left it up to time t, counted so that D(t) = A(t − d) in free flow.
Then D(t) ≤ A(t − d) and

    A(t) ≤ D(t − d/w) + Jd.                                                                  (4)

If (4) holds with equality, the stretch takes in no more than leaves it d/w earlier. A junction at its start is *blocked* when more wants to enter than the stretch takes in. The point z is the start of the closing road. The point z at its end lets through at most R(t) ≤ x per time unit, x ≤ q the flow that wants to go there. News of R travels v roads per time unit. At the junction s at the start of the stretch, traffic can turn off into a detour with enough room.
Vehicles pass s in the order in which they arrive. Before time 0 all is free, R = x and A' = x.

If R falls from x to c < x and nobody turns off, the tail of the queue moves backwards at

    u = (x − c)/(J − x − c/w) ≤ w    roads per time unit.                                      (5)

## Theorem 4 (news against queues)

1. *(Near junction.) Let s send on, at time t, the flow R(t − d/v) and turn off the rest. If v ≥ w, the stretch always takes in this flow, so s is never blocked, for every d and every sequence R with values in [0, x]. If v < w and R falls once from x to c, s is blocked if and only if u > v, again for every d.*
2. *(Several junctions.) Take junctions and detours placed as in part 2 of Theorem 2, with 0 < d_1 < ... < d_m and room for b_i > 0 on the detour of s_i. Let R fall once from x to c = x − Σ_i b_i ≥ 0, and let s_i turn off b_i from time d_i/v on. No junction is ever blocked if and only if*

       Σ_i b_i ( d_i/v + d_i − d_1 ) ≤ (d_1/u) Σ_i b_i.

3. *(Late decision, for example by a far centre.) Let other traffic with constant flow y > 0, x + y ≤ q, also pass s without entering the stretch. If R falls from x to c and the split at s stays as it was until a time T > d/u, this traffic loses at least*

       (y/2)(1 − c/x)(T − d/u)²

   *in waiting time up to T, while it loses nothing with the junction of part 1 if v ≥ u. If the split is computed at a centre from which z and s are ℓ_z and ℓ_s roads away, T = (ℓ_z + ℓ_s)/v, and the bound applies if this is more than d/u. A centre near z and s, or one with very fast news, loses nothing here.*

*Proof.* **(5).** In the queue the flow is c and the density J − c/w, upstream of it they are x and x. The tail moves at the difference of the flows over that of the densities. As x ≤ q means x(1 + w) ≤ Jw, we have x − c ≤ w(J − x − c/w).

**1.** Let G(t) be the integral of R from 0 to t, with G(t) = xt for t < 0. If s is not blocked, A(t) = G(t − d/v) up to a constant that is chosen as 0. The end z lets through all that has arrived, up to R, so D(t) = min over r ≤ t of A(r − d) + G(t) − G(r) = G(t) − max_{r ≤ t} ( G(r) − G(r − d − d/v) ) ≥ G(t) − x(d + d/v). So

    A(t) − D(t − d/w) ≤ G(t − d/v) − G(t − d/w) + x(d + d/v).

For v ≥ w the difference of the first two terms is at most x(d/w − d/v), so the right side is at most xd(1 + 1/w) = Jdx/q ≤ Jd, and (4) never stops the flow R(t − d/v).
Now let v < w and let R fall at time 0. Count from A(0) = 0. Then A(t) = xt up to d/v and xd/v + c(t − d/v) later, D(t) = −xd + ct for t ≥ 0, and for t ≥ d/v > d/w

    A(t) − D(t − d/w) = (x − c)d/v + xd + cd/w,

which is at most Jd if and only if (x − c)/v ≤ J − x − c/w, that is u ≤ v; before d/v the left side is smaller.

**2.** As long as s_1 is not blocked, all is free upstream of it, and the flow past s_1 falls by b_i at the time τ_i = d_i/v + d_i − d_1: the news needs d_i/v to s_i, and the gap moves on with the traffic. So the number that has passed s_1 less ct grows until the last τ_i and is then Σ_i b_i τ_i. Up to d_1/w, (4) for the d_1 roads before z holds as x ≤ q. From then on its left side less its right side does not fall, so it holds for all t if and only if Σ_i b_i τ_i ≤ d_1 (J − x − c/w) = (d_1/u) Σ_i b_i. If all τ_i < d_1/w, both are true, as u ≤ w.

**3.** Up to d/u the stretch takes in x. At d/u (4) becomes an equality, since then (x − c)t = d(J − x − c/w), and d/u ≥ d/w. From then on it takes in c. As vehicles pass s in order and a share x/(x + y) of them still wants to go to z, the others pass s at the rate cy/x instead of y. At time t up to T, y(1 − c/x)(t − d/u) of them are late. The integral is the waiting time. With the junction of part 1 and v ≥ u the stretch takes in all that is sent, so nobody waits at s. The centre hears of the change after ℓ_z/v, and its answer needs ℓ_s/v. ∎

*What this says.* Whether a junction can turn traffic off before the queue blocks it does not depend on how far it is from the closure, only on whether news is at least as fast as the tail of the queue. A queue never grows faster than w, so news that travels at least that fast always comes in time, if one junction acts on it itself and its detour has room for all that has to turn off. If several junctions have to share this traffic, the stretch between the nearest one and z has to hold the queue until the gap made by the furthest one has arrived, and this can fail even for fast news. For a centre the way there and back counts, and from T = d/u on its lateness is paid also by traffic that has nothing to do with the closure.
The speed of news and that of the jam wave have been compared in simulations of messages between vehicles [4], and for linear consensus systems it is known that delays which grow with the number of links can favour controllers with few links [5].

For one fall, part 1 with v ≥ w follows from the known fact that no wave in this model moves backwards faster than w; the other parts and the case of changing R need the counts.

*Scope.* One corridor, one closing road, traffic that passes a junction in order, detours without queues of their own. Part 1 for v ≥ w allows every sequence with values in [0, x]; everything else is for one fall. In part 3 the split at s is fixed until T: a centre that has told s in advance what to do when z closes, or a junction that watches the queue in front of it, is not covered. The waiting time of the traffic to z itself is not compared: a queue between s and z that has formed before the news arrives stays until R rises above the flow that is sent.
## When late news is worse than none, and how to weigh it

The rules so far take every old value as if it were the present one. If capacities change often, this can lose more than a fixed routing that ignores all news. Here the changes are random with a known law, and old news is weighed by what it still says about the present.

*Setting.* As in Theorem 3, but R is a random process whose law all nodes know and that does not depend on the flows. For a region I and a road a in I let A_I(a) ≤ A_I be the largest number of hops from a node of I to the start of a. The *common news* S_I(k) of a region I consists of all R_a(j) with j ≤ k − A_{I′}(a), for I itself and all regions I′ above it and all roads a in I′. All nodes of I know S_I(k), and S_J(k) contains S_I(k) for every part J of I.

*Weighed rule.* The plans are fixed from the root down as in Theorem 3, but region I takes, among all flows on its roads with plan β_I, one with the least

    Σ_{a in I} ( c_a F_a + Λ E[ (F_a − R_a(k))⁺ | S_I(k) ] ).                                       (6)

Among several such flows a fixed measurable rule chooses, which depends only on I, β_I and S_I(k), so that all nodes of I find the same one. (6) is a sum of convex functions of the single roads, as before. If a road is either open with R_a = C_a or closed with R_a = 0, and closed with probability π_a given the news, its term is c_a F_a + Λπ_a F_a + Λ(1 − π_a)(F_a − C_a)⁺. For independent roads that open and close as Markov chains with known constant rates, π_a depends only on the last known state of a and its age.

A *fixed routing* is a flow that does not depend on R. The *single plan* is the weighed rule with the root as the only region of more than one road. A tree is *finer* than another one if it arises from it by dividing, once or repeatedly, regions all of whose parts are single roads into further regions. Every tree arises in this way from the single plan, from the top down.

## Theorem 5 (weighing old news)

1. *(One closing road.) Let the flow W have two ways, one over a road z and a detour that costs e more, 0 < e < Λ, and let all roads but z have room for W. Let z be open, with room for W, or closed with R = 0, as a stationary Markov chain that closes with probability α and opens with probability β per round, α > 0, β > 0, α + β < 1. Put p = α/(α + β) < e/Λ and r = 1 − α − β. With news of age A, in every round k ≥ A, the rule that follows the news has the mean excess Λp(1 − p)(1 − r^A) per round and unit of flow, ignoring the news has (Λ − e)p, and the weighed rule has the smaller of the two. Late news is worse than none if and only if A is more than*

       A* = log( (1 − p)/(e/Λ − p) ) / log(1/r).

   *If closures are rare and long, 1/β = ℓ rounds with p → 0, A\*/ℓ tends to log(Λ/e) for ℓ → ∞. The loss from following the news can be up to (1 − p)/(1 − e/Λ) times that of ignoring it.*
2. *(Never worse than none.) On every network and for every law of R, the expected excess of the weighed rule is in every round at most that of every fixed routing, and at most that of every rule by which all nodes follow one plan that is computed from S_{I_0}(k). This includes the rule that takes these old values as the present ones, and a centre whose plan is carried out everywhere at the same time, so not before its furthest node has it.*
3. *(Dividing the lowest regions never hurts.) If a tree of regions is made finer, the expected excess of the planned flows of the weighed rule does not increase in any round. So nested regions are never worse than a single plan.*

*Proof.* **1.** The chain is reversible, and given the state A rounds ago it is closed with probability p + (1 − p)r^A if it was closed then, and p(1 − r^A) if it was open. So "closed then, open now" and "open then, closed now" both have probability p(1 − p)(1 − r^A). The first costs e per unit when the news is followed, the second Λ − e, together Λ. A fixed routing over z costs Λ − e with probability p; the one over the detour costs e(1 − p), which is more as p < e/Λ. The weighed rule sends the flow over the detour if and only if the probability of a closure given the news is more than e/Λ.
After the news "open" this never happens, as p < e/Λ. After "closed" it happens for p + (1 − p)r^A > e/Λ, that is A < A*. So it follows the news up to A* and ignores it afterwards. Λ(1 − p)(1 − r^A) > Λ − e is the same as (1 − p)r^A < e/Λ − p. For p → 0 and ℓ → ∞ log(1/r) is 1/ℓ to first order, and the last claim is the case r^A → 0.

**2.** OPT(k) does not depend on the flows, so rules can be compared by E[Σ_a c_a F_a + ΛΣ_a (F_a − R_a(k))⁺]. A flow that depends only on S_{I_0}(k) has a conditional mean given S_{I_0}(k) that is a value of (6) for the root, and the single plan has the least one. A fixed routing is such a flow. The plan of a centre v that all nodes carry out at the same time k uses R_a(j) only for j ≤ k − hops(a, v) − max_u hops(v, u) ≤ k − A_{I_0}(a), which is part of S_{I_0}(k). So the single plan is at most as costly as all these rules, and part 2 follows from part 3. By the remark on circulations before Theorem 3 the real flow of the weighed rule does not cost more than the planned one, and the real flow of another rule of this kind is again a flow that depends only on S_{I_0}(k).

**3.** It is enough to divide one region I with single roads as parts into regions J. Both rules find the same flow X on I, from the same plan and the same news by the same choice. In the finer tree each J then takes a flow with the plan that X has on J, with the least mean cost given S_J(k). The restriction of X to J is such a flow, and it is known to J since S_J(k) contains S_I(k). So given S_J(k) the mean cost on J is at most that of X. Take the mean and add over the parts J. ∎

*What this says.* That more news does not hurt a single decision maker is well known, and so is the advice to weigh old load reports by their age [6], [7]. Here many nodes with news of different age decide, without further messages, and their plans still fit together. A message about a closure should expire. Up to the age A* it is right to act on it, later it is better to route as if nothing had been heard; for rare and long closures A* is log(Λ/e) times their mean length, so the news stays useful longer if the detour is cheap compared with the overload. In a tree of regions the same message is still fresh for the junctions nearby and already expired for those far away. With this weighing, regions can only gain over a single plan, while a single plan by the rule of Theorem 3 is worse than a fixed routing as soon as A > A* in part 1.

*Scope.* The law of the changes has to be known; with a wrong law the comparison with fixed routing can fail. The statements are about means, not about every sequence. A new region between a region and parts that are already divided is not covered by part 3 and can raise the mean excess, since it plans without knowing what its parts will correct. On one and the same tree the weighed rule can also be worse than the rule of Theorem 3: an upper region that weighs old news may send flow around a part that could still have reacted in time. So it is safe against routing without news and against all single plans, not against every rule. How much regions gain is not bounded from below here, and a centre whose plan each node carries out as soon as it arrives is not compared.
## Which regions are best

*Setting.* The network, demand and news of Theorem 3, with n nodes. Every road is open with its full capacity, or closed with R = 0. Closures come one at a time: a road z closes, stays closed for at least D rounds, opens again, and at least D rounds pass until the next closure, where D is the largest number of hops between two nodes, plus one. So D is at least the age of every region.
Let X be a best flow with all roads open and Y_z a best one with z closed. A region takes the restriction of X if its news says that all roads are open, and that of Y_z if its news says that z is closed, whenever this is among its best flows.

For a set I of roads with z in I let

- σ_z(I) be the excess, with z closed, of the best flow that agrees with X outside I and has the border plan of X on I,
- τ_z(I) be the excess, with z open, of the best flow that agrees with Y_z outside I and has the border plan of Y_z on I,

and φ_z(I) = σ_z(I) + τ_z(I). Larger sets have more choice, so φ_z(I) ≤ φ_z(J) for J ⊂ I, and φ_z of all roads is 0. The *circle* B_z(t) holds z and all roads with both ends at most t hops from the start of z.

*Rule of growing circles.* If a node knows that z closed t rounds ago and lies in B_z(t), it uses the flow that defines σ_z(B_z(t)); if z opened t rounds ago, the one that defines τ_z(B_z(t)); all other nodes go on as before. A node that is at most t hops from the start of z knows by then when z has changed, so all nodes of the circle agree without further messages. The only news is which road changed, and when.

Below, the *loss* L_z of a rule is the total excess of its *planned* flows for one closing and one opening of z. Among several best flows in σ_z or τ_z a fixed one is used, and for the set of all roads this is Y_z for σ_z and X for τ_z.

## Theorem 6 (circles and trees)

1. *(Circles.) The rule of growing circles has L_z = Σ_{t≥0} φ_z(B_z(t)). The rule of nested regions has at least this loss for every road z and every tree of regions, and at least this planned excess in every single round.*
2. *(A good tree.) On every network there is a random tree of regions whose expected loss is, for all roads z at the same time, at most*

       (16/ln 2)(1 + ln n) · Σ_{t≥0} φ_z(B_z(t)).

   *So for given frequencies of the closures there is one fixed tree whose mean loss is within the factor (16/ln 2)(1 + ln n) of the growing circles, and so of the best tree.*
3. *(No tree does better in order.) On the street grid with m × m nodes below, m ≥ 74, Λ ≥ 8, if each road that is not on the rim is equally likely to close, every tree of regions has a mean loss of at least 1 + (ln(m/27) − 1)/72 times that of the growing circles.*

*Grid of part 3.* Neighbouring nodes are joined by one road in each direction, each with cost 1 and capacity 3/2. For each road (u, u′) there is a demand of 1 from u to u′. So X sends each demand over its own road. If z = (u, u′) is closed, the best is to send 1/2 around each of the two blocks beside z, at 2 more in total.

*Proof.* **1.** *Circles.* In round t after a change exactly the flows that define σ and τ are planned, and after D rounds the circle holds all roads.
*Regions.* The regions that contain z form a chain, and their ages do not decrease from the inside out. In round t after the closure those with A_I ≤ t know of it. Let I be the largest of them, or z alone if there is none. The regions above I plan with all roads open, so they take the restriction of X, and I has the border plan of X. I and all its parts plan with z closed, so what they find together is a best flow on I with this plan. So the excess is σ_z(I).
After D rounds the root knows of the closure and Y_z is planned. In round t after the opening the regions above I still plan with z closed and take the restriction of Y_z, and the excess is τ_z(I) in the same way. By definition of A_I every node of I is at most A_I ≤ t hops from the start of z. So I is contained in B_z(t), and σ_z and τ_z do not increase from I to B_z(t).

**2.** *Tree.* Take a random order of the nodes and a random number b in [1, 2) with density 1/(b ln 2). For i = 0, 1, 2, ... put ρ_i = b·2^{i−1}. Let all nodes be one cluster at the top level, the first one with ρ_i ≥ D. On each level i below it, each cluster is divided: a node goes to the first node w in the random order with hops(node, w) ≤ ρ_i. At level 0 all clusters are single nodes. A region holds the roads whose starts lie in one cluster; below level 0 come the single roads.
Two nodes in a cluster of level i are at most 2ρ_i < 2^{i+1} hops apart, and the end of a road is one hop from its start. So the region has age at most 2^{i+1}.
*Cut circles.* Let x be the start of z and t ≥ 1. If all nodes at most t hops from x are in one cluster, its region contains B_z(t). Look at a level i on which they are not all assigned to the same w. Number the nodes w_1, w_2, ... by their distance from x. Let w_j be the first node in the random order that is at most ρ_i hops from one of these nodes. If w_j divides them, then hops(x, w_j) − t ≤ ρ_i < hops(x, w_j) + t.
Then w_1, ..., w_{j−1} are also candidates, so w_j comes first among w_1, ..., w_j, which has probability 1/j for every b. If i is the highest level that divides them, they are in one cluster of level i + 1, and a region of level i + 1 with age at most 2^{i+2} ≤ 8ρ_i contains B_z(t). The numbers ρ_i for different i lie in disjoint intervals and have density 1/(ρ ln 2) there. So the expected age of the smallest region that contains B_z(t) is at most

    Σ_i E[8ρ_i · 1(level i divides)] ≤ Σ_j (1/j) ∫ 8ρ · dρ/(ρ ln 2) ≤ Σ_j (1/j) · 16t/ln 2 ≤ (16/ln 2)(1 + ln n) t,

with the integral over an interval of length 2t for each j.
*Loss.* For a number y > 0 let T(y) be the first round t with φ_z(B_z(t)) ≤ y, and T′(y) the first one in which the largest informed region I has φ_z(I) ≤ y. The loss of the circles is the integral of T(y) over y > 0, that of the regions the integral of T′(y). If T(y) = 0, then T′(y) = 0, as both start with z alone. Otherwise T′(y) is at most the age of the smallest region that contains B_z(T(y)). So E T′(y) ≤ (16/ln 2)(1 + ln n) T(y). The last claim follows by taking the mean over z: some tree is at most as costly as the mean over the random trees.

**3.** *Circles.* X and Y_z are the only best flows: every other way costs at least 2 more per unit, an overload costs Λ ≥ 8, and only two ways of three roads avoid z, each with room for 1/2. The two blocks beside z lie in B_z(2), so φ_z(B_z(t)) = 0 for t ≥ 2. For t = 0, 1 it is at most φ_z({z}) = (Λ + 1 − 3) + (3 − 1) = Λ. So the circles lose at most 2Λ.
*Regions.* Let z = (u, u′) be in I, and suppose that I has at most one other road that leaves u, or at most one other that enters u′. In the first case the roads of I that leave u, k + 1 ≤ 2 with z, must carry at least k + 1 units by the border plan of X, and have capacity 3k/2 in total. So the overload is at least 1/2. The second case is the same for the roads that enter u′. No flow with the border plan of X costs less than X on I, so σ_z(I) ≥ Λ/2 − 2 ≥ Λ/4.
Call z *good* at age A ≥ 1 if it lies in a region of age at most A with at least three roads that leave u and at least three that enter u′. The largest regions of age at most A have no roads in common. For such a region I let T_I be the nodes with at least three leaving roads in I and H_I those with at least three entering ones. A node has at most four roads of each kind, so the sets T_I are disjoint, and so are the H_I. All nodes of I are at most A hops from one node, so |T_I|, |H_I| ≤ 2A² + 2A + 1 ≤ 5A².
Good roads of I lead from T_I to H_I. In one row of the grid, the roads from nodes of T_I to nodes of H_I form a graph without cycles if each node is taken once as a start and once as an end. So there are at most |T_I| + |H_I| − 1 roads if we count only the nodes in this row, and the same holds for columns. With s_I = (|T_I| + |H_I|)/2 and r rows and c columns that contain nodes of T_I or H_I we have rc ≥ s_I, and I has at most 4s_I − r − c ≤ 4s_I − 2√s_I ≤ (4 − 2/(√5 A)) s_I good roads. As Σ s_I ≤ m², there are at most (4 − 2/(√5 A)) m² good roads in all.
There are 4(m − 1)(m − 2) ≥ 4m² − 12m roads that are not on the rim, so at least the fraction 1/(2√5 A) − 3/m of them is not good. This is at least 1/(4√5 A) if A ≤ m/(12√5). In round t ≥ 2 after its closure, a road that is not good at age t has an excess of at least Λ/4, while the circles have none any more. In the rounds before, the regions lose at least as much as the circles by part 1. So the mean loss of the regions is at least that of the circles plus

    (Λ/4) Σ_{2≤t≤m/(12√5)} 1/(4√5 t) ≥ (Λ/4) · (ln(m/(12√5)) − 1)/(4√5),

and the circles lose at most 2Λ. With 8 · 4√5 < 72 and 12√5 < 27 this is the claim. ∎

*What this says.* A tree of regions has borders, and a closure near a border of high level has to wait for a large region, even if the way around the block is short. A good tree has few such roads, but on a grid of streets not fewer than give a factor of order log m on average. Circles around the closed road have no fixed borders and need no choice of regions: the neighbours repair first, and each round one more ring joins in.

*Scope.* The losses are those of the planned flows; a real flow can cost less if plans of different age leave a circulation that no demand feeds. Then a tree can really lose less than the circles, by a detour that it plans only in part. Part 3 is a statement about the order on this grid, and its constant is not optimized: it exceeds 1 from m = 74 on, but reaches 2 only on grids far larger than any city. Closures one at a time and far enough apart in time, known plans X and Y_z, the rule of Theorem 3 without weighing. If circles of several closures meet, the rule of growing circles is not defined here, whereas regions handle all changes at once. The comparison is with trees of regions, not with every rule: a junction close to z that sends traffic on a long detour can react before the whole detour is inside the circle. Which tree is exactly the best is not determined. The random tree of part 2 is the construction of [8] with regions of roads.
## Several changes at once

*Setting.* The network and demand of Theorem 3. All nodes know the old capacities, and before round 0 they use F, a best flow for the old capacities. In round 0 the capacities of m roads change, to any values and in both directions, closings and openings alike, and then nothing changes for at least D rounds, with D as in Theorem 6. A node that is j hops from the start of a road learns its new capacity in round j. A region whose news shows the old capacities takes the restriction of F whenever this is among its best flows for its plan. All choices among equals are fixed. The *excess* of a rule in round t ≥ 0 is that of its planned flow, and its *loss* is the sum over these rounds.

For a changed road e the circle B_e(r) of radius r ≥ 1 is defined as in Theorem 6: e and all roads with both ends at most r hops from the start of e. Two circles *touch* if they have a node in common. The *groups* of radius r are the unions of circles of radius r that are connected by touching.

*Local rules.* A rule is *local* if its planned flow is F in round 0, and in round t ≥ 1 a flow for the demand that agrees with F, for each destination, on all roads outside the circles B_e(t). Every tree of regions gives a local rule: a region that contains e and has news of its change has age at most t, so it lies in B_e(t), and outside the largest such regions F stays. In round 0 no region with more than one road has news.

*Rule of merged circles.* The *wait* of a group U of radius r is the largest number of hops from a node of U to the start of a road, changed or not, whose circle of radius r has a node in common with U. U is *ready* in round t if t is at least its wait. Each node looks for the largest radius r ≤ D for which it lies in a ready group. The nodes of this group replace F on the roads of the group by a best flow for the new capacities with the border plan of F. Nodes in no ready group keep to F.

## Theorem 7 (merged circles)

1. *(The rule can be carried out.) Each node finds its group from the news it has, all nodes of a group find the same one, and groups that are used in the same round have no node in common. The wait of a group with s changed roads is at most (2s + 1)r. The only messages are the changes themselves, each passed on once over every road in each direction.*
2. *(Bound.) In every round t ≥ (2m + 1)t′ the excess of the merged circles is at most that of every local rule in round t′ ≥ 0. So their loss is at most 2m + 1 times that of every local rule, and of every tree of regions. If the local rule has no excess from a round r ≥ 1 on, m can be replaced by the largest number of changed roads in one group of radius r.*
3. *(Circles that do not touch.) In a round t ≥ 1 in which no two circles B_e(t) touch, the rule of growing circles, used around every changed road by itself, has at most the excess of every local rule in the same round.*
4. *(Where they touch, no rule can promise this.) For every odd N ≥ 5 and Λ > 2 there are a network and two cases of N + 1 closures such that for every rule with hop-by-hop news, also a randomized one, the mean excess in one of the cases, summed over the rounds 2, ..., (N − 1)/2, is at least (N − 3)(Λ − 2)/4, while in each case some tree of regions has no excess in these rounds.*
5. *(The factor is real for this rule.) In the cases of part 4, with m = N + 1 changes, the merged circles lose at least m − 1/2 times as much as this tree. So the factor 2m + 1 of part 2 is right up to a constant for the rule of merged circles.*

*Proof.* **1.** Let v be a node of a ready group U. It has news of round 0 or later about every road whose circle would touch U, so it knows all changed roads of U and knows that there are no more.
The other way round, let v find a group from the changes it knows, with a wait of at most t. Then it would know every further changed road that belongs to it, so the group is the true one. A group of radius r lies in one group of each larger radius, and different groups of the same radius have no node in common. So two ready groups are nested or have no node in common, and the largest ones that contain a node are the same for all their nodes.
*Wait.* The starts of two roads whose circles of radius r touch are at most 2r hops apart. So in a group with s changed roads a node is at most r + 2r(s − 1) hops from the start of each of them, and at most (2s + 1)r hops from the start of any road whose circle touches the group. So the wait is at most (2s + 1)r. It is also less than D, so from round D on all changes are in one ready group that holds all roads, and there is no excess.

**2.** Let G be the flow of a local rule in round t′ and t ≥ (2m + 1)t′. For t′ = 0 we have G = F. The merged circles are not worse than F in any round, since F is allowed in every group.
Let t′ ≥ 1. The groups of radius t′ have at most m changed roads, so all of them are ready, and each lies in a group U that is used in round t. G − F is 0 outside the groups of radius t′. These have no node in common, so for each destination G − F has no net flow out of any node of a group, counted over the roads of the group alone. So G has the border plan of F on every U that is used, and agrees with F outside. On U the merged circles have the least cost plus Λ times overload with this plan. Add over the groups.
Each t′ stands for the 2m + 1 rounds t with ⌊t/(2m + 1)⌋ = t′. For the last claim, the local rule has the best flow in round r, and so have the merged circles as soon as all groups of radius r are ready. Before that only radii t′ ≤ r are used, and their groups have no more changed roads than those of radius r.

**3.** The groups of radius t are the single circles, and the argument of part 2 applies with t′ = t.

**4.** *Network.* For i = 1, ..., N there is a demand of 1 from a_i to b_i and a road z_i from a_i to b_i. For i = 0, ..., N there is a spare road q_i from p_i to p′_i. Further roads lead from a_i to p_{i−1} and to p_i, and from p′_{i−1} and from p′_i to b_i. All costs and capacities are 1. F uses only the z_i. In both cases all z_i close; in case A also q_0, in case B also q_N.
*Trees.* In case A let the regions be I_i = {z_i, (a_i, p_i), q_i, (p′_i, b_i)}, all other roads being single. The age of I_i is 2. From round 2 on every demand goes over its own q_i, which is a best flow at cost 3 each. In case B take q_{i−1} in place of q_i.
*Every rule.* Let i = (N + 1)/2, and let a_i send x to p_i, y to p_{i−1} and w = 1 − x − y over z_i. In case A the demands 1, ..., i − 1 and the flow y can only use z_1, ..., z_{i−1} and q_0, ..., q_{i−1}, with a total capacity of i − 1. So the overload is at least y there, and at least w on z_i. In the same way it is at least x + w in case B.
It is also at least the total flow over all z_j, and only this flow costs less than in the best flow, by 2 per unit. So the excess is at least Λ − 2 times the overload, and the two cases together have at least (Λ − 2)(y + w + x + w) ≥ Λ − 2. The node a_i is N hops from the starts of q_0 and q_N, but nodes can also learn from the flows of others. Every road between the a, p, p′ and b joins nodes whose numbers differ by at most 1, and the flow of a_j passes only nodes with the numbers j − 1 and j. So a_j, p_j, p′_j and b_j learn nothing of q_0 before round j, and in the same way from the other end nothing of q_N before round N + 1 − j, for p_j and p′_j before round N − j. So up to round (N − 1)/2 the split of a_i has the same law in both cases. Sum over the rounds 2, ..., (N − 1)/2; one of the cases has at least half.

**5.** Already for radius 1 all circles form one group, as those of z_i and z_{i+1} have p_i in common. It contains p_0 and p_N, and the circles of the roads that start at p′_N and p′_0 touch it. From p_0 to p′_N there are 2N + 1 hops, and as many from p_N to p′_0. Groups of larger radius contain this one and have at least the same wait. So the merged circles keep to F in the rounds 0, ..., 2N, with an excess of N(Λ − 2) in each: every unit costs 1 + Λ in place of 3. The tree has this excess only in the rounds 0 and 1. The ratio is at least (2N + 1)/2 = m − 1/2. ∎

*What this says.* When several roads change at once, the repairs must not get into each other's way: two circles that overlap may both count on the same free road. The rule waits until everybody in a group knows the whole group. This costs a factor of at most 2s + 1 for a group of s changes, less if the network is small or the changes lie close together, and changes so far away that their circles still lie in other groups when the repair is complete do not count. Part 4 shows that in single rounds some price has to be paid: which of two free roads a junction should leave to its neighbour can depend on a closure far away.

*Scope.* Part 3 compares single rounds; the nodes cannot see whether circles touch elsewhere, so it is not a rule for all rounds. All changes fall in the same round. If they fall in different rounds, nodes near a young change see a group that others do not see yet, and the rule is not defined for this. Planned flows, as in Theorem 6. The bound does not say that the merged circles are better than a tree: on small networks, where a few regions already hold everything, a tree often loses less. Whether another local rule with this news has a factor that does not grow with the number of changes in a group is not determined; part 5 is only about the rule of merged circles, and part 4 gives no lower bound for the loss over all rounds. Rules that are not local can do better: in the cases of part 4 with Λ = 8, sending half of every demand to each side from round 0 on has an excess of 4 per round, against 6N for F in the first rounds of every local rule. For a single change the growing circles of Theorem 6 are up to 3 times better, since they need not wait. F and the map are known to all.

## Files

- `sim/check_any_rule.py`: Theorem 1. Curves passed up and down on random series-parallel networks against a linear program, and the network of part 1 with six hop-by-hop rules.
- `sim/check_nested.py`: Theorem 2. The bound of part 1 on random series-parallel networks and a case where it is nearly reached; the exact mean on nested detours against the least possible one from a linear program; one common age against ages by level; the ages at a centre in every place.
- `sim/check_general.py`: Theorem 3, by linear programs. The bridge with one and two destinations, random networks with two destinations, a ladder whose ages at least halve, nested detours, and changes in step with the largest age.
- `sim/check_spillback.py`: Theorem 4, by cumulative counts on roads with storage: random sequences of capacities, one closure on both sides of the threshold, several junctions, and the waiting time of passing traffic.
- `sim/check_weighing.py`: Theorem 5, exact means: the threshold for one closing road, and fixed routing, single plan and nested regions on ladder networks with two closing roads (independent, or always closing together), a chain of detours where each level gains, and the two limits named in the scope.
- `sim/check_circles.py losses` and `trees`: Theorem 6, the rule of nested regions round by round on random networks against the formulas and the circles, sets of roads around a closed street, and squares, random trees and a chessboard of blocks on street grids of up to 32 × 32 nodes.
- `sim/check_merged.py`: Theorem 7, merged circles on random networks with each node on its own news, against random trees and the strongest local rule, and the example of parts 4 and 5 (uses `check_circles.py`).

## References

1. S. Moeller, B. Krishnamachari. A theory of information architecture for networked decisions: freshness, locality, and coordination. arXiv:2609.06351, 2026.
2. B. Bamieh, P. G. Voulgaris. A convex characterization of distributed control problems in spatially invariant systems with communication constraints. Systems & Control Letters, 2005.
3. G. F. Newell. A simplified theory of kinematic waves in highway traffic, part I: general theory. Transportation Research Part B, 27(4), 281-287, 1993.
4. Y. H. Kim, S. Peeta. Modeling of the dynamic flow propagation of multiple units of information under vehicle-to-vehicle communications based advanced traveler information systems. 2017.
5. L. Ballotta, M. R. Jovanović, L. Schenato. Can decentralized control outperform centralized? The role of communication latency. IEEE Transactions on Control of Network Systems, 2023. doi:10.1109/tcns.2023.3237483.
6. M. Mitzenmacher. How useful is old information? ACM Symposium on Principles of Distributed Computing (PODC), 1997. doi:10.1145/259380.259426.
7. M. Dahlin. Interpreting stale load information. IEEE Transactions on Parallel and Distributed Systems, 11(10), 2000. doi:10.1109/71.888643.
8. J. Fakcharoenphol, S. Rao, K. Talwar. A tight bound on approximating arbitrary metrics by tree metrics. Journal of Computer and System Sciences, 69(3), 485-497, 2004. doi:10.1016/j.jcss.2004.04.011.
9. S. Kutten, D. Peleg. Fault-local distributed mending (extended abstract). ACM Symposium on Principles of Distributed Computing (PODC), 1995. doi:10.1145/224964.224967.
