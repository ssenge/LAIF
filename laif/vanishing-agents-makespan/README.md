# Vehicles that vanish at their targets: how long the last one needs

Posted 2026-12-27.

## Result

| Setting | Previous best bound | Our bound | Status |
|---|---|---|---|
| k vehicles (agents) on an undirected graph, at most one per vertex, per edge and per time step; each appears at its start at a time that the planner chooses and vanishes at its target; least makespan λ, D = largest distance from a start to its target | λ ≤ 1 + sum of the distances, tight for two vehicles [1, Lemma 3]; whether λ ≤ 2D + k always holds was asked in [1, Section 7] | No: for every ε > 0 there are a number k and infinitely many instances with k vehicles, D without bound and λ ≥ (3 − ε)D. So no bound λ ≤ cD + g(k) with c < 3 holds, for any function g (Theorem 1) | Proof.paper |
| The same, if the vehicles have shortest paths that split into c classes such that any two paths of a class visit their common vertices in the same order | The same | λ ≤ cD + k − 1. If the graph is a path, λ ≤ 2D + k − 1, and this is tight for all k ≥ 2 and all D (Theorem 2) | Proof.paper |

In words: on a single road twice the longest trip is enough, up to one step per vehicle. On general networks it is not. Vehicles in
opposite directions exclude each other on a long road without passing places, and roads of several lengths can be combined such that some vehicle
is late at nearly every road it needs.

## Model

The model is that of [1]. G is a connected undirected graph, and agent i = 1..k has a start s_i and a target t_i ≠ s_i. Agent i appears at s_i at a time
x_i ≥ 0 that the schedule chooses. In each step it stays or moves to a neighbour, and it vanishes when it reaches t_i, which it still occupies at that time.
Two agents are never at the same vertex at the same time and never use the same edge in the same step. The makespan is the last arrival time, and λ is its minimum
over all schedules. Different agents may have the same start or target; Remark 1 makes them distinct.

**Theorem 1.** *For every ε > 0 there are a number k and an infinite family of instances with exactly k agents, max_i dist(s_i, t_i) → ∞ and λ ≥ (3 − ε) max_i dist(s_i, t_i).*

**Corollary.** *For every c < 3 and every function g, the bound λ ≤ c · max_i dist(s_i, t_i) + g(k) fails for infinitely many instances.*
(Fix k from Theorem 1 with 3 − ε > c and let the distances grow.)

**Theorem 2.** *Let the agents have shortest paths that split into c classes such that any two paths of a class visit all their common vertices in the same order.
Then λ ≤ c · max_i dist(s_i, t_i) + k − 1. If G is a path, λ ≤ 2 max_i dist(s_i, t_i) + k − 1, and this is tight for all k ≥ 2 and all values of the largest distance.*

**Proposition 3.** *Suppose that terminals and vertices of degree at least 3 can hold any number of agents. Choose one shortest path per agent, and let m be the largest
number of segments into which the terminals and branching vertices of the union of these paths divide one of them. Then λ ≤ 3 max_i dist(s_i, t_i) + 2km. The paths can be
chosen with m ≤ 2k − 1, so λ ≤ 3 max_i dist(s_i, t_i) + 2k(2k − 1).* So in this relaxed model the constant 3 is exact, up to terms that depend on k only.

**Idea of Theorem 1.** Take a graph without short cycles in which every large set of vertices contains an edge of each class, and give the classes different lengths. Detours are then too long to help.
On a road of length h, agents in opposite directions exclude each other. If agents can be made late by any chosen x between 0 and h at both ends of a road, some of them just miss their slot
and lose x + 3h (Lemma B). If lateness can be produced at the ratio r of time to distance, this gives the ratio 4r/(r + 1). Starting from 1, the ratios are 2, 8/3, 32/11, ... and tend to 3.

## Proof of Theorem 1

### Skeleton graph
**Lemma A.** For all C, g and α > 0 there is a graph H on n vertices with disjoint edge sets E\_1,...,E\_C such that H = (V, E\_1 ∪ ... ∪ E\_C) has no cycle with at most g edges, and no (V,E\_c) has an independent set of more than α n vertices.

Proof. Take N vertices and 0 < θ < 1/g, p = N^(θ-1), N so large that Cp ≤ 1. Each pair independently goes to class c with probability p for each c, and to none otherwise. The expected number of cycles of length ≤ g is at most sum\_{i=3..g} (CpN)^i ≤ g C^g N^(θg) = o(N). So with probability 1-o(1) there are at most N/2 of them; delete one vertex from each, leaving n ≥ N/2 vertices. An independent set of more than α n ≥ α N/2 vertices in some class contains one of size a = ceil(α N/2) in the original graph. The expected number of those is at most C N^a (1-p)^(a(a-1)/2) ≤ C exp(a(ln N − p(a-1)/2)) → 0, since p(a-1) is of order N^θ. Both events hold together for large N. ∎

### Instance
Given C, positive rational lengths l\_1..l\_C and a rational D > 0 with l\_1 ≤ D. Let l\_min = min l\_c and take H from Lemma A with some α < 1 and g ≥ C + 3D/l\_min + 1.
For M such that all M l\_c and MD are positive integers, replace each edge of class E\_c by a path with M l\_c edges. If the result is disconnected, join its components in a tree-like way by paths longer than 3MD whose ends are vertices of H; this makes no cycle, and the inner vertices of the paths that replace edges keep degree 2. Call the graph G\_M. Vertices of H are *skeleton vertices*, the edges of H *skeleton edges*. All lengths and times below are divided by M.

An *increasing path* is a walk in H whose edges lie in classes with strictly increasing index. It has at most C edges and never repeats an edge, so it is non-backtracking; as the girth exceeds C it is a path. A single vertex is a trivial increasing path.
Agents: one for each increasing path P (with direction) with 0 < |P| ≤ D, from its first to its last vertex, where |P| is its length. Their number k does not depend on M.

**(U) Uniqueness.** Let P be an increasing path from u to v, and e an edge of P. Every u-v walk in G\_M that does not traverse all of e has length > 3D. Indeed it contains a u-v path R ≠ P. If R uses a joining path it is too long. Otherwise R lies in H and P ∪ R contains a cycle, which has > g edges, so R has more than g − C edges and length > (g-C) l\_min ≥ 3D.
Hence P is the unique shortest path, dist = |P|, and max dist ≤ D.

Assume from now on a schedule with makespan T ≤ 3D (otherwise there is nothing to prove).

**(V) Crossings.** Let an agent have path v\_0,...,v\_m, with e\_i = v\_{i-1}v\_i. Let a\_i be its first time at v\_i. Then a\_i exists, and there is b\_i ≥ a\_{i-1} such that during [b\_i, a\_i] the agent goes from v\_{i-1} to v\_i inside e\_i without leaving e\_i. In particular a\_i ≥ b\_i + |e\_i|.
Proof. The route has duration, hence length, at most 3D, so by (U) it traverses all edges of its path and visits all v\_i. Its part up to a\_i is a v\_0-v\_i walk of length ≤ 3D. By (U), applied to the increasing path v\_0..v\_i, it traverses e\_i completely. It is at v\_i only at its end, so its last step enters v\_i through e\_i. Let b\_i be the last time before a\_i at a skeleton vertex. Afterwards it is in the interior of e\_i, so this vertex is an end of e\_i, and it is not v\_i by the choice of a\_i. So it is v\_{i-1}, and b\_i ≥ a\_{i-1}. ∎
Waiting, turning back, side trips and late starts are all covered, because only first visits are used.

**(W) Exclusion.** If one agent crosses e = vw from v to w during [b,a] and another crosses from w to v during [b',a'] (in the sense of (V)), the closed intervals are disjoint.
Proof. Suppose they meet, and let I = [max(b,b'), min(a,a')]. Let p, p' be the positions on e measured from v. At the start of I, one agent is at its own starting end, so p ≤ p'. At the end of I one of them is at its goal end, so p ≥ p'. In each step p − p' changes by at most 2 in unscaled units. So either p = p' at some time (same vertex), or p − p' jumps from -1 to 1, which means that both use the same edge in one step. Both are conflicts. ∎

### Late vertices
For an increasing path P let f(P) be the minimum, over all agents whose path starts with P, of the first time at the last vertex of P (infinity if there are none). Say that v is *(t,b,c)-late* if an increasing path P ends at v that uses only classes ≤ c, with |P| ≤ b and f(P) ≥ t. This stays true if t decreases or b or c increases. Every vertex is (0,0,0)-late by the trivial path.
If P is extended by an edge vw of length l, then f(P+vw) ≥ f(P) + l by (V).

**Statement S(r)**, r ≥ 1: for all z, d, θ > 0 there are finitely many rational lengths l\_1..l\_C and an α > 0 with the following property. In every instance as above (with a schedule T ≤ 3D) containing consecutive classes c+1..c+C with these lengths and independence numbers ≤ α n, for all t, b ≥ 0 and every set X of (t,b,c)-late vertices, all but at most θ n vertices of X are (t+z, b+z/r+d, c+C)-late.
The set X is arbitrary, and the exceptional number is measured against n. Clearly S(r) implies S(r') for r' ≤ r.

**S(1) holds.** Take C = 1, α = θ and a rational l in [z, z+d]. The vertices of X without a neighbour in X in this class are independent, so there are at most θ n. Any other w in X has a neighbour v in X; extending the path P\_v by vw gives f ≥ t+z and length ≤ b+z+d.

**Lemma B (one long edge).** Let h > 0, q ≥ 1 an integer, x\_i = ih/q for i = 0..q. Let e = vw be a skeleton edge of length h in class c'. Let increasing paths P\_i ending at v and Q\_i ending at w (i = 0..q) use only classes < c', with f(P\_i), f(Q\_i) ≥ t + x\_i. Then for some i, f(P\_i+vw) or f(Q\_i+wv) is at least t + x\_i + 3h − h/q.
Proof. Let A\_i be the set of agents whose path starts with P\_i+vw, and B\_i the same for Q\_i+wv. If A\_0 or B\_0 is empty, i = 0 works, since that value is infinite. Otherwise let A, B be the unions. The crossing of e by an agent of A\_i or B\_i starts at or after t + x\_i. By (W) crossings of A-agents and B-agents are disjoint, so the earliest start in A differs from the earliest start in B; by symmetry let the one in A be earlier. Let s\_B be the earliest start in B, and s the latest start in A before s\_B. Then t ≤ s and s\_B ≥ s + h.
 - If s ≥ t + h: every agent of B\_0 arrives at v no earlier than s\_B + h ≥ s + 2h ≥ t + 3h. Take i = 0.
 - If s < t + h: let i be minimal with t + x\_i > s. It exists because t + x\_q = t + h, and i ≥ 1 because s ≥ t. By minimality x\_i ≤ s − t + h/q. Agents of A\_i start after s, hence not before s\_B by the choice of s, hence after the crossing of the first B-agent, so at or after s\_B + h ≥ s + 2h. They arrive at or after s + 3h ≥ t + x\_i + 3h − h/q. ∎

**Lemma C.** If S(r) holds with 1 ≤ r < 3, then S(r') holds for every r' < 4r/(r+1).
Proof. We may take r' ≥ 1, since S(r') implies S(r'') for r'' ≤ r'. Given z, d, θ. For x in [0,h] we have (x+3h)/(x/r+h) ≥ 4r/(r+1): the quotient is decreasing in x for r < 3 and equals 4/(1/r+1) at x = h. Fix a rational h ≤ d/4, then q large and d' > 0 small such that for all i
  x\_i/r + d' + h ≤ g\_i/r',  where g\_i = x\_i + 3h − h/q, so 2h ≤ g\_i ≤ 4h.   (1)
*Macro-step* on a set X of (t,b,c)-late vertices: for i = 1..q use a fresh block of classes from S(r) with z = x\_i, tolerance d' and exceptional share θ₀, always applied to X. Up to q θ₀ n vertices are lost; call the rest X'. Each v in X' ends a path P\_i with f ≥ t+x\_i and |P\_i| ≤ b + x\_i/r + d' for every i = 0..q (for i = 0 the original path). Then use one fresh class with length h and independence number ≤ θ₀ n. By Lemma B every edge vw of this class inside X' has an end y (the head of the extension) and an i such that y is (t+g\_i, b+g\_i/r', c')-late, by (1). The vertices of X' that are not such a head are independent, so there are at most θ₀ n.
So all but (q+1) θ₀ n vertices of X get an outcome i in {0..q}, with gain g\_i ≥ 2h in time and at most g\_i/r' in length.
*Iteration.* Give each surviving vertex one of its outcomes; this splits X into at most q+1 sets, each with common values (t\_j,b\_j). Apply the macro-step, with its own fresh classes, to each set with t\_j < t+z separately, and repeat for K = ceil(z/2h) rounds. Afterwards every surviving vertex has reached a time in [t+z, t+z+4h), with extra length at most (z+4h)/r' ≤ z/r' + d. At most K (q+1)^K macro-steps occur, so the list of classes can be fixed in advance (possible sets that are empty or finished are skipped, and unused classes do no harm). The loss is at most K (q+1)^(K+1) θ₀ n ≤ θ n for θ₀ small enough. ∎

### Conclusion
From r\_0 = 1, the map r → 4r/(r+1) satisfies 3 − 4r/(r+1) = (3-r)/(r+1), so it gives 2, 8/3, 32/11, ... → 3. By S(1) and Lemma C, S(r) holds for every r < 3 (at each step choose r' slightly below the image).

Let 0 < ε < 1. Take S(r) with r = 3 − ε/2, z = 1, θ = 1/4 and a rational D = 1/r + d', where d' > 0 is so small that 1/D ≥ 3 − ε, and use S(r) with tolerance d ≤ min(d', 1/2). We may take α ≤ 1/4. The lengths in the list satisfy l ≤ D: as r > 1 the list comes from Lemma C, whose long edges have length h ≤ d/4, and all shorter requests have z ≤ h, so by induction (in Lemma C the inner tolerance can be taken ≤ h) every length is at most 2h ≤ 1/4 < 1/3 < D.
Build the instance as above. If T > 3D we are done. Otherwise S(r) with X = V, t = b = c = 0 shows that at least 3n/4 vertices are (1,D,C)-late. Take one with its path P, |P| ≤ D, f(P) ≥ 1. P is not trivial or, if it is, its vertex v can be chosen non-isolated in E\_1 (at most n/4 vertices are isolated there), so in both cases some agent has a path starting with P. Therefore T ≥ f(P) ≥ 1 ≥ (3-ε) D.
Unscaled: λ ≥ (3-ε) MD ≥ (3-ε) max dist. The number k is fixed and max dist ≥ M l\_1 → infinity as M grows. ∎

**Remark 1 (distinct terminals).** Give each agent its own pendant vertex at its first and at its last skeleton vertex, as new start and goal. Distances grow by 2, which a slightly smaller ε absorbs for large M; pendant vertices are useless for detours, and (V), (W) hold with v\_0 replaced by the first visit to v\_0. So Theorem 1 also holds with pairwise distinct terminals.

**Remark 2 (maximum degree 3).** Replace each skeleton vertex v by a binary tree B\_v (not subdivided) with one port per incident skeleton edge or joining path, and put the terminals at the root. Distances change by a constant depending on H only, which vanishes after division by M and is absorbed by a slightly smaller ε. In (V) take the first visit to B\_{v\_i} and the last time in B\_{v\_{i-1}} before it; (W) and Lemma B concern only the inside of the long path. So Theorem 1 holds for subcubic graphs.

## Proof of Theorem 2
Let D = max dist. In one class with r agents, let every agent walk its path without waiting. If two paths P\_i, P\_j of the class have common vertices u, v, in this order on both, then the distance from u to v along both is dist(u,v), since both are shortest paths. So the difference of positions pos\_i(u) − pos\_j(u) is the same for all common vertices, and agents i, j meet at a vertex only for one value of x\_i − x\_j. A swap on an edge uv would need opposite orders of u, v, which is excluded; using one edge in the same direction in the same step implies a common vertex. Choose start offsets greedily: the m-θ agent has at most m-1 forbidden values, so an offset in {0..m-1} is free. The class is finished by time D + r − 1 after its start. Start the next class one step after this. The total is at most sum\_j (D + r\_j − 1) + (c-1) = cD + k − 1. (Empty classes can be dropped, which only lowers the bound.)

Path graphs: the classes are the right-going and the left-going agents.
Tightness: a path of length D, r ≥ 1 agents from left to right and l ≥ 1 from right to left, r + l = k. By (W), whose proof works here with the first time at the goal and the last earlier time at the start, crossings in opposite directions are disjoint in time. Order the crossings by time; they form B ≥ 2 maximal blocks of one direction. A block of m agents lasts at least D + m − 1 steps, since the arrival times at the common goal are distinct and the first is at least D after the block starts. The next block starts at least one step later. The total is at least BD + k − 1 ≥ 2D + k − 1. ∎

## Proof of Proposition 3
Fix one shortest path per agent, and let the skeleton vertices be the terminals and the branching vertices of the union, each able to hold any number of agents. Give each skeleton edge uv of length l the period 2(l+k): agent j (0 ≤ j < k) may leave u at times congruent to j and v at times congruent to l+k+j, and crosses without waiting. Agents going the same way keep different offsets. Agents from u are inside during [0, l+k-1] of the period, those from v during [l+k, 2l+2k-1], so there is no conflict. An agent waits less than 2(l+k) and then needs l, so at most 3l + 2k per edge; summing gives 3|P| + 2km. ∎

Choice of the paths: give edge number j the weight 1 + 2^(−j−1). Paths of least weight are shortest paths, they are unique, and so are their subpaths, so two chosen paths meet
in one common subpath or not at all. A branching vertex or terminal inside a path P is an end of the common part of P with another chosen path. Each of the other k − 1 paths
gives at most two such ends, so P has at most 2k branching vertices and terminals, its own ends included, and m ≤ 2k − 1. ∎

Theorem 1 holds in this relaxed model as well. There an agent may reach v in the step in which an opposite agent leaves v, so opposite crossings can share one time point but no more. Their lengths are at least h > 0, so the earliest starts in A and B still differ, and the inequalities s\_B ≥ s + h and "start ≥ s\_B + h" in the proof of Lemma B stay true. (V) and the rest do not use conflicts.

## Numerical checks

`sim/check.py` (exact integers) tests Lemma B on all schedules of four small discrete cases with one agent per set. It also computes optimal makespans by breadth-first search in the model above
for all 855 sets of agents on small path graphs (up to 5 vertices with 2 agents, 4 with 3 and 3 with 4). All are within Theorem 2. Four further end-to-end instances
attain the bound.

## Scope and limits

- Theorem 1 is an existence proof: the graph comes from the probabilistic method, and k is very large. No explicit instance with λ > 2D + k is given, and the smallest such k is not determined.
- An upper bound of the form cD + g(k) for all graphs is not known to us; Proposition 3 needs places to wait at the branching vertices. General trees are not covered.
- The proofs are written, not machine-checked.

## Files

- `sim/check.py`: the checks above (Python, standard library only, a few seconds).

## References

1. M. Bentert, E. Eiben, F. V. Fomin, P. A. Golovach. Routing multiple agents below the sum of distances. IPEC 2026, LIPIcs 398, article 20. arXiv:2609.18802.
