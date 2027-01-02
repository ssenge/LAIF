# How far a little steering raises the stationary probability of a vertex

Date: 2 January 2027

**Status.** Written proofs in [proofs/PROOFS.md](proofs/PROOFS.md), exact checks on small networks in [sim/](sim/). Not formalized in Lean.

## Setting

In the ε-biased random walk on a graph [1] each step is, with probability 1-ε, a step of simple random walk. With probability ε a controller chooses the neighbour to which the walk moves. The choice depends on the current vertex only. Let p be the stationary probability of a fixed vertex v for the simple random walk. How large can the controller make it?

As stated in [2], it is shown in [1] that p can be raised to p^(1-c·ε) on regular graphs with bounded degree, for a constant c > 0, and it is conjectured that p^(1-ε) can be reached on every graph. It is noted in [2] that this needs a small correction, since on the graph with two vertices nothing can be gained. In [2, Conjecture 4.2, repeated as Conjecture 6.1] the refined form is conjectured: on every graph the controller can reach p^(1-ε+δ) with δ = O(1/|log p|). This is the same as a bound c·p^(1-ε) with a universal constant c. It is shown in [2] with δ = ln(12·t_rel·ln n)/|ln p|, where t_rel is the relaxation time, so with a loss of the factor 12·t_rel·ln n.

## Results

1. **The refined conjecture holds.** On every finite connected graph, for every vertex v and every 0 < ε < 1, the controller can raise the stationary probability of v from p to at least c·p^(1-ε) with c = (1-1/e)/2 > 0.316. The relaxation time, the degrees and the number of vertices do not enter. No universal constant above 1/2 is possible, by the graph with two vertices and ε close to 1. The same holds for all networks with symmetric edge weights, also with loops.
2. **Explicit strategy.** Let q = (1-ε)^(1/ε) and let u(x) be the smaller of 1 and the sum of q^t·P^t(x,v) over t ≥ 0. Multiply the weight of every edge xy by max(u(x), u(y))^ε. The random walk on the new weights is a strategy for the controller, and it reaches ((1-q)/2)^ε·p^(1-ε).
3. **Sharp constant on trees.** On every tree the controller can reach 2^(-ε)·p^(1-ε). Equality holds for the graph with two vertices, so no larger constant of this kind is possible. On graphs without a loop at v the same constant is reached if p is small, by a condition that is stated in the proofs. It was computed on a grid to hold for p ≤ 0.083.

Equivalently, the controller can bring the expected return time to v from R down to at most R^(1-ε)/c.

## Idea

The new weights must satisfy two demands. They have to put much weight near v and little elsewhere, and at every vertex the new walk may differ from the old one only by what the controller can do with a share ε of the steps.

The function u is large near v, and its total stationary mass is at most p/(1-q). One step of the walk raises its mean by at most the factor 1/q. Taking the larger of the two values on an edge, to the power ε, raises the total weight at a vertex x by at most the factor 1/(1-ε) compared with u(x)^ε. That is exactly the room which the controller has. The weight at v itself does not change, and by concavity the total weight is at most of order p^ε. The quotient of the two is p^(1-ε) up to a constant.

## Scope

- The sharp constant on graphs with cycles is not determined if p is large. The proved constant there is smaller than 2^(-ε) by at most a factor of about 0.86, by a computation on a grid.
- The walk is reversible (symmetric edge weights). Directed graphs are not covered.
- The result concerns one vertex and raising its probability. Lowering it, or cover times, are not treated.
- The checks compare with the exact optimum on small networks.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): checks of every step and comparison with the optimum
- [sim/brw.py](sim/brw.py): exact optimum of the controller by policy iteration

## References

1. Y. Azar, A. Z. Broder, A. R. Karlin, N. Linial, S. Phillips. Biased random walks. Combinatorica 16, 1-18, 1996
2. J. Haslegrave, T. Sauerwald, J. Sylvester. Time dependent biased random walks. ACM Transactions on Algorithms 18, 2022. arXiv:2006.02475
