# Consensus time of the voter model on temporal graphs in terms of the number of vertices

Date: 2 January 2027

**Status.** Written proofs in [proofs/](proofs/), numerical checks in [sim/](sim/). Not formalized in Lean.

## Setting

A temporal graph is a sequence of simple graphs G₀, G₁, ... on the same n vertices. Here the degree d(v) of each vertex does not change with time, and m is the number of edges. In each step of the voter model every vertex keeps its opinion with probability 1/2 and otherwise copies the opinion of a random neighbour. All vertices act at the same time. The consensus time T is the first time at which all opinions agree.

The volume of a set S is the sum of its degrees, and the conductance of S at time t is the number of edges that leave S at time t, divided by its volume. A window of Δ steps has conductance at least φ if every set S of volume at most m has conductance at least φ at some time in the window. This time may depend on S, and each single graph may be disconnected. The temporal conductance Φ of [1] is the largest value of φ/Δ over all Δ, where φ is the smallest conductance of a window of length Δ.

In [1] consensus is reached within order m/(d_min·Φ) steps with probability at least 1/2, where d_min is the smallest degree. If every single graph has conductance at least φ, [2, Theorem 1.1] also gives order n·log n/φ², and more generally consensus once the sum of the squared conductances reaches order n·log n. This is better if the degrees are very unequal. Section 1.1 of [1] calls a bound of this kind in terms of temporal conductance an interesting open question. For a graph that does not change, order n/φ² without the logarithm is implied by [3, Theorem 1] and the Cheeger inequality, and [6] has a bound of order n/φ if the ratio of the largest and the smallest degree is bounded. By [6, Theorem 1.1] consensus on such a graph takes the order of the meeting time if that is at least (log n)² times the mixing time. For changing graphs that are all connected, [4, Theorem 1.8] bounds the consensus time by the largest hitting time of a single graph.

## Results

1. **Upper bound.** If every window of length Δ has conductance at least φ, then E[T] ≤ 10⁴·n·Δ/φ², for every start, any number of opinions and all degrees. At the best window length this is at most 10⁴·n/Φ². Section 1.1 of [1] asks for a bound of this type. It holds without the logarithm. The proof also gives E[T] ≤ 1152·m·Δ/(d_min·φ).
2. **Adaptive sequences.** Result 1 also holds if each graph may be chosen with knowledge of all opinions so far. In this setting it is sharp up to a constant factor: for every Δ and a grid of values φ between 1/(5n) and 1/4000, for infinitely many n, there are such sequences that need order n·Δ/φ² steps with probability at least 1/2. Here the degrees are very unequal.
3. **Sequences fixed in advance.** For φ of constant order and every Δ ≥ 3 there are sequences that need order n·Δ steps, so result 1 is sharp there.
4. **Windows of different quality.** If window j has conductance at least φ_j and the sum of the φ_j² reaches 25344·n·log n, then consensus is reached with probability at least 1/2. For windows of length 1 this is the second bound in [2, Theorem 1.1], up to the constant.
5. **Graphs fixed in advance with conductance at least φ in every step (Δ = 1).** Here the order n/φ² can be improved to the exact order. E[T] ≤ C·n/φ with an absolute constant C, for all degrees, every φ, any start and any number of opinions, without a logarithm. The same bound holds for the expected time until two independent random walks meet, from any two starts. The order n/φ cannot be improved for φ between C/n² and a constant, already for graphs that never change. So for very unequal degrees and small φ, graphs that react to the opinions can delay consensus by a factor of order 1/φ compared with all sequences fixed in advance.
6. **One graph that never changes.** The sum of 1/(1 - λ) over the eigenvalues λ ≠ 1 of the random walk (the Kemeny constant) is at most 68·(n/φ)·log(68/φ), for all degrees and all φ.

Example: take a complete graph on n - 1 vertices and join one more vertex to it by a single edge. Here m/d_min is of order n² and the conductance is of constant order. The bound with m/d_min gives order n², result 1 gives order n.

## Idea

Follow the volume x of one opinion, as a share of the total volume. It is a martingale, and a concave function g of it decreases on average. In a window there are two cases. Either x changes by a factor with a probability of order φ, or the cut of the set of the vertices that held the opinion at the start of the window is seen in full at its good time. In both cases vertices of total mass of order φ·x change their opinion on average. The least favourable case is that these are the lightest vertices. The function g is built from the sorted list of masses such that the decrease per window is at least 1/8 in this case as well. Its largest value is of order n/φ², since there are only n vertices. This replaces the mixing time, which would bring in the logarithm.

For graphs fixed in advance one traces the opinions back in time. This gives random walks that merge when they meet, and the graphs do not depend on the walks. In a simple graph c cut edges touch at least √(2c) vertices. This bounds the energy of the density of a walk, level by level, by numbers of vertices instead of degrees. The density of a walk from a typical vertex then falls so that the expected number of repeated meetings is a geometric sum on both sides of one critical time, and no logarithm appears. A convex potential shows that a walk from any start spreads within order n/φ steps. When k walks are left, either they share the same small regions and meet fast, or together they fill a larger volume, and larger volumes are left faster. The time in which a constant fraction of k walks merges then falls like a power of k, or grows like one, and the sum over k = 2, 4, 8, ... is of order n/φ.

For result 6 the Kemeny constant is bounded. If R holds half of the total volume, then a flow argument shows that the effective resistance from y to R, averaged over the y outside R with their volume shares, is at most |R^c|/φ, whatever the degrees are. A partition of the graph into pieces of small resistance diameter handles the vertices in R and costs the logarithm.

For the lower bound in result 2 the two opinions meet only at light vertices whose total mass is of order φ. Their opinions drift without direction, and only about once in n steps do heavy vertices have to be exposed.

## Scope

- For sequences fixed in advance and windows with Δ > 1, the order n·Δ/φ² is an upper bound only. Result 5 needs conductance at least φ in every single step.
- For regular graphs the known bounds of [1] and [2] of order n/Φ and n/φ are better than results 1 and 5.
- The degrees are fixed in time and the graphs are simple.
- The constants are large and not optimized.
- The numerical checks compute the window inequality and the main inequalities behind results 5 and 6 on small graphs with 4 to 8 vertices. They test the lower bound graphs of result 2 on selected sets only. For result 5 they cover exact meeting times on graphs with up to 14 vertices, not consensus.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): results 1 to 4 with proofs
- [proofs/PROOFS_FIXED_SEQUENCES.md](proofs/PROOFS_FIXED_SEQUENCES.md): result 6, and a second route to result 5 with a logarithm
- [proofs/PROOFS_WITHOUT_LOGARITHM.md](proofs/PROOFS_WITHOUT_LOGARITHM.md): result 5 with proofs
- [sim/check.py](sim/check.py), [sim/check_fixed.py](sim/check_fixed.py), [sim/check_meeting.py](sim/check_meeting.py): numerical checks

## References

1. T. Rocha Avila, H. Dell, J. Lapinskas. Temporal conductance and bounds on the voter model for dynamic networks. 2026. arXiv:2606.13374
2. P. Berenbrink, G. Giakkoupis, A.-M. Kermarrec, F. Mallmann-Trenn. Bounds on the voter model in dynamic networks. ICALP 2016. arXiv:1603.01895
3. C. Cooper, R. Elsässer, H. Ono, T. Radzik. Coalescing random walks and voting on connected graphs. SIAM Journal on Discrete Mathematics 27, 2013. arXiv:1204.4106
4. N. Shimizu, T. Shiraga. Reversible random walks on dynamic graphs. Random Structures and Algorithms, 2023. arXiv:2102.08002
5. Z. Loevseth. The mean coalescence time of reversible random walks is less than the maximal commute time. Hexagon preprint 2612.06349, version 2, 2026
6. V. Kanade, F. Mallmann-Trenn, T. Sauerwald. On coalescence time in graphs: when is coalescing as fast as meeting? ACM Transactions on Algorithms 19, 2023. arXiv:1611.02460
