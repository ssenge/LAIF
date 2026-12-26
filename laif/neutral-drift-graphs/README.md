# Neutral drift: networks that lose their diversity faster than the well-mixed population

*26 December 2026*

**Model.** N individuals sit on the vertices of a connected undirected graph and all have different types at the start. In each step a uniformly random vertex u reproduces, and its offspring replaces the individual at a uniformly random neighbour of u (birth-death updating). Nobody has an advantage. T_N is the expected number of steps until only one type is left. It measures how long the network keeps its diversity by chance alone [1].

**Theorem 1 (a network faster than the well-mixed population).** Under birth-death updating there are connected graphs on N vertices, for every N ≥ 3, with T_N ≤ C·N·(log N)³ for an absolute constant C. The complete graph needs (N-1)² steps [1], so for large N it is not the fastest graph. The general lower bound is Ω(N log N), and [1] leaves open which graphs come close to it under birth-death updating. The graphs of Theorem 1 do, up to a factor (log N)². For a single neutral mutant, some of the 112 graphs with six vertices are known to be faster than the complete graph [3].

**Theorem 2 (when order N² is needed).** Let d_min and d_av be the least and the average degree and W the sum of 1/deg(v) over all vertices. Under birth-death updating every connected graph has

T_N ≥ N·d_min·W/4 ≥ (d_min/d_av)·N²/4.

So T_N ≥ N²/4 for regular graphs, T_N ≥ N²/8 for trees and T_N ≥ N²/24 for planar graphs.

| Birth-death updating, connected undirected graphs | before [1] | here |
|---|---|---|
| Least T_N over all graphs on N vertices | between Ω(N log N) and (N-1)², the time of the complete graph | at most C·N·(log N)³ |
| Lower bound for a given graph | Ω(N log N) | (d_min/d_av)·N²/4 |

So a layered network can mix its lines of descent far better than a population in which everybody is a neighbour of everybody. It needs very uneven degrees: by Theorem 2 the ratio d_av/d_min has to grow without bound.

## The fast network

Put the vertices into levels of sizes 1, 2, 4, 8, ..., where the last level takes the rest, and join two vertices when their levels are equal or next to each other. Ancestry explains the speed. Followed back in time, a line of descent moves between the levels almost like a symmetric random walk on about log N places, although the levels grow exponentially. So all lines soon pass through the single vertex at the top, where they merge.

Simulated times, as a multiple of (N-1)² (60 runs for N = 127, 12 runs for the others):

| N | level network, T_N/(N-1)² | standard error |
|---|---|---|
| 127 | 1.01 | 0.06 |
| 255 | 0.84 | 0.08 |
| 511 | 0.45 | 0.04 |

For N = 2²⁰-1 a numerical upper bound gives 0.0162·(N-1)². For few vertices the level network is not faster: at N = 7 it needs 47.6 steps against 36.

## Lines of descent

Let the steps happen at the points of a Poisson process; this does not change the mean number of steps, if time is measured in its mean waiting time. For neighbours u, v the events "u replaces v" are then independent Poisson processes. Follow the ancestry of the individual at v back in time: the line jumps from v to u at every event "u replaces v". Lines at different vertices use different events, so they move independently until they meet, and then they stay together. All individuals have one type exactly when all N lines have merged. So T_N is the expected time in which N coalescing random walks, one from each vertex, merge into one. Per step the jump rates are q(v,u) = 1/(N·d_u), where d_u is the degree of u.

The walk is reversible with weights 1/d_v and conductances 1/(N·d_u·d_v).

**Commute times.** For a finite reversible chain with weights w and conductances c(x,y) = w(x)q(x,y), the expected time from x to y plus the expected time from y to x is w(V)·R(x,y), where w(V) is the sum of all weights and R the effective resistance. R(x,y) is at most the energy Σ f(e)²/c(e) of any unit flow f from x to y; for a path this is the sum of 1/c.

## Proof of Theorem 1

Measure time in units of N steps. Then the jump rates are q(v,u) = 1/d_u, and T_N = N·E τ with τ the time in which all lines merge.

**The graph.** N ≥ 3. Let L ≥ 1 be the integer with 2^{L+1}-1 ≤ N < 2^{L+2}-1. Take levels V_0,...,V_L of sizes n_i = 2^i for i < L and
n_L = N - (2^L - 1), so 2^L ≤ n_L < 3·2^L. Two distinct vertices are adjacent when their levels differ by at most 1.
G_N is connected and V_0 is a single vertex, called 0. A vertex of level i has degree d_i = n_{i-1}+n_i+n_{i+1}-1
(absent levels count 0). Let a_i = n_i/d_i.

**Lemma 1.** 2/15 ≤ a_i ≤ 1 for all i.
Proof. Upper bound: a_0 = 1/n_1 ≤ 1; for i ≥ 1, d_i ≥ n_{i-1}+n_i-1 ≥ n_i. Lower bound: d_i < n_{i-1}+n_i+n_{i+1}.
Always n_{i-1} ≤ n_i/2 for i ≥ 1, and n_{i+1} < 6 n_i. Hence d_i < 7.5 n_i. QED

A walk at level i jumps to each vertex of level i+1 or i-1 at rate 1/d_{i+1} or 1/d_{i-1}. So its level is itself a Markov chain,
a nearest-neighbour chain on {0,...,L} with

    rate(i → i+1) = a_{i+1},   rate(i → i-1) = a_{i-1}.

It is reversible with weights a_i and conductances a_i a_{i+1} ≥ (2/15)^2. (Informally: every level has a weight of
constant order, the level does a nearly symmetric walk on about log_2 N sites, and lines meet quickly in the small levels.)

**Lemma 2.** From every vertex the expected time to hit vertex 0 is at most H := (15/2)^2 L(L+1).
Proof. Hitting 0 is hitting level 0. The total weight is at most L+1 and the resistance at most L (15/2)^2. QED

**Lemma 3.** For any two starting vertices the expected meeting time is at most
M := (15/2)^3 (L+1)^2 (8 ln(L+1) + 100).
Proof. Let the two walks run independently for ever. When both are at level 0 they are at the same vertex, so they
have met by then. The pair of levels is a product chain on the grid {0..L}^2, reversible with weights a_i a_j (total at most (L+1)^2)
and conductances a_i a_{i+1} a_j or a_i a_j a_{j+1}, all at least (2/15)^3. It remains to show that in the grid with
unit conductances R(p,(0,0)) ≤ 8 ln(L+1) + 100 for each p = (x,y). Put r = floor(L/2), so r+1 ≥ (L+1)/2.

(a) *Spreading.* There are signs s,t with p + (s i, t j) in the grid for all i,j ≥ 0 with i+j ≤ r. Write (i,j) for this point.
Send (i+1)/((k+1)(k+2)) from (i,j) to (i+1,j) and (j+1)/((k+1)(k+2)) from (i,j) to (i,j+1), where k = i+j < r.
If each point with i+j = k receives 1/(k+1), it sends out (k+2)/((k+1)(k+2)) = 1/(k+1), and a point with i+j = k+1 receives
(i+j)/((k+1)(k+2)) = 1/(k+2). So this is a unit flow from p to the uniform distribution on the r+1 points with i+j = r. The
flows from layer k to layer k+1 sum to 1 and each is at most 1/(k+2), so the energy is at most
sum_{k<r} 1/(k+2) ≤ ln(r+1).

(b) *Rows.* These r+1 points lie in r+1 consecutive rows. Send the mass 1/(r+1) of each along its row to column 0.
Energy at most (r+1) L/(r+1)^2 = L/(r+1) ≤ 2. The result is uniform on {0} x I_p, with I_p = {c,...,c+r}.

(c) *Joining.* Do (a), (b) also for q = (0,0), with s = t = +1; this gives I_q = {0,...,r}. Move mass 1/(r+1) from (0,j) along
row j to (j,j), then along column j to (j,c+j), then along row c+j to (0,c+j), for j = 0..r. Each of these three stages uses
r+1 disjoint paths of length at most L, so its energy is at most 2.

The sum of the 7 flows (two of type a, two of type b, three of type c, the ones of q or p reversed as needed) is a unit flow between p
and (0,0). The square root of the energy is a norm, so sqrt(R) ≤ 2 sqrt(ln(r+1)) + 5 sqrt(2), and
R ≤ 8 ln(r+1) + 100. QED

**The two phases.** Let m = ceil(log_2 N) and S = 2 H m.

*Phase 1, time S.* By Lemma 2 and Markov's inequality, in each time block of length 2H a walk hits vertex 0 with probability at
least 1/2, whatever its position at the start of the block. So a given line has not visited vertex 0 by time S with
probability at most 2^{-m} ≤ 1/N. Let J be the number of events that replace the individual at vertex 0, met by the lines during [0,S]. It is
Poisson with mean S n_1/d_1 = S a_1 ≤ S. These events cut [0,S] into J+1 intervals. Two lines that are at vertex 0 at
some times in the same interval both stay there until the end of the interval, so they coalesce. Hence the number K of
distinct lines at time S satisfies

    K ≤ (J+1) + #{v : the line of v has not visited 0 by time S},   E K ≤ S + 2.

*Phase 2.* Restart at time S from the set A of occupied vertices, |A| = K, and fix x_0 in A. If not all lines have coalesced
after a further time t, some x in A has a line different from that of x_0. By Lemma 3 and Markov's inequality in blocks of length 2M,

    P(not coalesced after further time t | A) ≤ min(1, K 2^{-floor(t/(2M))}).

Integration gives a conditional expected remaining time of at most 2M ceil(log_2 K) + 4M ≤ 2M (log_2 K + 3).

*Sum.* By Jensen's inequality, E τ ≤ 2 H m + 2M (log_2(S+2) + 3). Here L+1 ≤ log_2(N+1), H = O(L^2), m ≤ L+2,
M = O(L^2 log(L+1)) and S = O(L^3), so the first term is O(L^3) and the second is O(L^2 log^2(L+1)) = O(L^3), for L ≥ 1 with
absolute constants. Thus T_N(G_N) = N E τ ≤ C N (log N)^3. Since N (log N)^3/(N-1)^2 → 0, all claims follow. QED

## Proof of Theorem 2

Measure time in units of N steps, so that u replaces a given neighbour v at rate 1/d_u. Put w_v = 1/(d_v W), so Σ_v w_v = 1. Let p_k(t) be the sum of w_v over the vertices of
type k at time t, and F = sum_k p_k^2. Then F(0) = Σ_v w_v^2 and F(τ) = 1.

An event "u replaces v" with type(u) = l, type(v) = k, k != l, changes F by
(p_k - w_v)^2 + (p_l + w_v)^2 - p_k^2 - p_l^2 = 2 w_v (p_l - p_k) + 2 w_v^2. For k = l nothing changes, and the first term is 0
as well. The drift from the first term is

    (2/W) sum over ordered adjacent pairs (u,v) of (p_{type(u)} - p_{type(v)}) / (d_u d_v) = 0,

because the summand is antisymmetric. So the drift of F is at most 2 B, with B = sum over ordered adjacent (u,v) of w_v^2/d_u.
By Dynkin's formula (finite chain, E τ finite), 1 - Σ_v w_v^2 ≤ 2 B E τ.

Bound B: w_v^2 = w_v/(d_v W) ≤ w_v/(d_min W), and

    sum_{(u,v)} w_v/d_u = (1/W) sum_{(u,v)} 1/(d_u d_v) ≤ (1/W) sum_{(u,v)} (d_u^{-2} + d_v^{-2})/2 = (1/W) Σ_v 1/d_v = 1.

So B ≤ 1/(d_min W), and T_N = N E τ ≥ (N d_min W/2)(1 - Σ_v w_v^2), the first inequality.
For the second, Σ_v w_v^2 ≤ max_v w_v ≤ 1/2: the vertices other than v contribute at least (N-1)/(N-1) = 1 ≥ 1/d_v to W.
For the third, W ≥ N/d_av by the inequality of the arithmetic and harmonic means. Trees have d_min = 1, d_av < 2; planar
graphs have d_min ≥ 1, d_av < 6. QED

## Files

- `sim/level_graph.py` checks the level description of the fast network, tests Theorem 2 on all connected graphs with 3 to 5 vertices, and produces the simulated times and the numerical upper bounds above.

The script uses floating point numbers. No proof depends on it.

## Scope

Both theorems are proved above; they are not formalized. The constant C of Theorem 1 is large, so the proof names no population size from which the level network is faster. The order of the least T_N between N log N and N·(log N)³ is open. The results are about neutral types and birth-death updating; under death-birth updating the star needs only Θ(N log N) steps [1]. The largest T_N under birth-death updating has order N⁴ [1, 2].

## References

1. D. A. Brewster, J. Svoboda, D. Roscow, K. Chatterjee, J. Tkadlec, M. A. Nowak. Maintaining diversity in structured populations. PNAS Nexus 4(8), pgaf252, 2025. arXiv:2503.09841.
2. S. Schubr. Diversity times of the double star and the barbell under birth-death and death-birth updating. Zenodo, 2026. https://doi.org/10.5281/zenodo.25520266.
3. S. Gao, Y. Liu, B. Wu. The speed of neutral evolution on graphs. Journal of the Royal Society Interface 21(214), 20230594, 2024. doi:10.1098/rsif.2023.0594.
