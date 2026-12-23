# Rerouting when the news is late: every rule, regions and nested detours

Posted 2026-12-23.

## Results

| Setting | Previous best bound | Our bound | Status |
|---|---|---|---|
| Constant demand from one origin to one destination, road capacities that change over time, news that travels one road per round; every rule, also randomized, with unlimited messages and memory | Fresh local against older global observations for quadratic team costs and random signals [1]; optimal control when news needs time for the distance, for spatially invariant linear systems [2]; to our knowledge no bound for routing with capacities | For every h ≥ 2 there is a network of two routes of h roads on which every rule loses at least (h − 1)/4 times the total weighted change of the capacities on some sequence, and one rule never loses more than h − 1 times it (Theorem 1) | Proof.paper |
| The same, with regions that combine cost curves over a tree and whose messages take one round at any distance, on every series-parallel network | As above | Loss at most A times the total weighted change, A ≤ 2(log₂ n + 2d) for n roads and nesting depth d; A = 2⌈log₂ h⌉ + 2 on the network above, which is less than every rule with hop-by-hop news loses there for all h ≥ 66 (Theorem 1) | Proof.paper |
| News that travels one road per round for everybody; each junction divides the flow that reaches it by the values inside its own region of the series-parallel network | As above | Loss at most the sum over the regions of the age of their news times the change that still matters at that level; on networks of nested detours with capacities that change at random within a factor of 2 of every rule, and optimal in expectation if every detour costs half of the overload price (Theorem 2) | Proof.paper |
| The same news, but all splits are computed at one centre; M networks with one detour each in series | As above | Expected loss at least (M − 1)²/(2M) times that of the nested regions, wherever the centre is (Theorem 2) | Proof.paper |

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


## Files

- `sim/check_any_rule.py`: Theorem 1. Curves passed up and down on random series-parallel networks against a linear program, and the network of part 1 with six hop-by-hop rules.
- `sim/check_nested.py`: Theorem 2. The bound of part 1 on random series-parallel networks and a case where it is nearly reached; the exact mean on nested detours against the least possible one from a linear program; one common age against ages by level; the ages at a centre in every place.

## References

1. S. Moeller, B. Krishnamachari. A theory of information architecture for networked decisions: freshness, locality, and coordination. arXiv:2609.06351, 2026.
2. B. Bamieh, P. G. Voulgaris. A convex characterization of distributed control problems in spatially invariant systems with communication constraints. Systems & Control Letters, 2005.
