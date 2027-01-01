# Dynamic averaging on graphs that are not regular

2 January 2027. Status: written proofs, with numerical checks.

## Question

Every vertex of a connected graph G on n vertices holds some load. In each step one edge is chosen at random, new load arrives, and the two ends of the edge balance their loads. How large is the gap, the difference between the largest and the smallest load, after a long time?

Two arrival rules are studied in [1]:

- **Attached arrivals (ABal).** One token is given to a random end of the chosen edge.
- **Independent arrivals (SBal).** M tokens are given to uniformly random vertices, independently of the edge.

The edge is chosen as in [1], by taking a uniform vertex and then a uniform edge at this vertex (rule V), or uniformly among all edges as in [2] (rule E). For regular graphs of bounded degree the gap is at most of order √(n·log n) [1], and of order √n in the setting of [2]. In [1, Section 6] it is expected that the results carry over to arbitrary graphs if the probability of each edge is bounded from below, with the bias introduced by vertices of high degree named as an example of the problems to overcome. In [2, Section 5] it is asked to what extent regularity can be removed, and whether the edges can be chosen with unequal probabilities.

## Results

Let p_e be the probability of edge e, p_min the smallest one, and R_max the largest effective resistance between two vertices when edge e has conductance p_e. The results below are for full balancing. The proofs also cover partial balancing with a fixed parameter β and the rounding rule of [1].

1. **Independent arrivals: the bound for regular graphs carries over if p_min is of order 1/n.** For every connected graph, all edge probabilities and every time, with one token per step,

   E gap ≤ 6·√(R_max·(log n)/n) + 40·(1 + 1/(n·p_min))·log n.

   If p_min ≥ c/n, the gap is O_c(√n). With rule V it is at most 8·√(n·log n) + 40·(1 + Δ/2)·log n for every graph of maximum degree Δ.

2. **Attached arrivals: one more term decides.** The mean loads converge to a fixed profile y, given by an explicit linear system. Then, up to a fluctuation term, the expected gap is gap(y). For bounded degree and edge probabilities between c/n and C/n, this term is O(√n + (1 + D)·(log n)²), with constants depending on c, C and the degree. Here D ≤ gap(y) is the largest difference of y over a single edge. The profile is flat if and only if the sum of p_e over the edges at a vertex is the same for all vertices. In that case the bounds of result 1 hold again. With rules E and V this happens only for regular graphs.

3. **The extra term can be large.**

   | Attached arrivals | Largest order of the gap, maximum degree at most a constant Δ | Example |
   |---|---|---|
   | rule V, Δ ≥ 4 | n | at least (n - 3)/630 on trees of maximum degree 4 with p_min = 7/(12n) |
   | rule E, Δ ≥ 3 | n² | at least (n² - 9)/27 on graphs of maximum degree 3 |

   So for attached arrivals a lower bound on p_min alone is not sufficient for a gap of order √n, up to logarithms. With rule V, gap(y) ≤ 1.23·n holds for every graph, of any degrees. With rule E, the worst order over all graphs on n vertices is n³.

4. **Order of the gap.** For attached arrivals, rules E and V, and bounded degree, the long-time average of the expected gap is max(1, gap(y), √R), up to constants that depend on the degree and one factor log n. Here R is the largest effective resistance with unit resistances.

## Idea

*Mean profile.* With attached arrivals, a vertex whose edges are used more often also receives more load. The mean load solves an electrical flow problem with these arrivals as sources. If one half of a graph has larger degrees than the other half, a constant share of all new load has to pass the edges in between, one after the other.

*Fluctuation.* The deviation W from the profile is controlled by E exp⟨θ,W⟩ ≤ exp(Φ(θ)), where Φ is a sum of the energy θᵀL⁺θ and a multiple of |θ|². One step of the process does not increase this bound. The energy term absorbs the arrivals, and the second term absorbs the error that the balancing of a single edge makes. This is the estimate that is asked for in [2, Section 5] for unequal edge probabilities.

## Scope

- Result 1 is for one edge per step. For random matchings with independent arrivals, the proofs contain the flat mean and a bound on the variance of the difference of two loads, and no bound on the expected gap. This part of the question in [1] stays open.
- Each step adds the same number of tokens.
- Whether the factor log n in result 4 is needed is open. The dependence on the maximum degree is not optimized.
- The simulations use small graphs, and the linear gap with rule V is checked through the exact mean profile.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks (`python sim/check.py`)

## References

1. P. Berenbrink, L. Hintze, H. Hosseinpour, D. Kaaser, M. Rau. Dynamic averaging load balancing on arbitrary graphs. ICALP 2023. arXiv:2302.12201
2. D. Kraizberg. Dynamic averaging on regular graphs. 2026. arXiv:2607.00966
