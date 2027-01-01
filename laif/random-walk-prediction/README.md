# How well can one predict where a random walk is?

2 January 2027. Status: written proofs, with numerical checks.

## Question

A lazy random walk starts at a known vertex u of a connected graph G: in each step it stays with probability 1/2, and otherwise moves to a random neighbour. A predictor also moves on the graph, by at most one edge per step, and its path x_0, x_1, ... is fixed in advance. It scores a point whenever it is at the same vertex as the walk. Let t_hit be the largest expected time to get from one vertex to another, and let π be the stationary distribution.

In [1, Conjecture 4.11] it is asked whether, for a universal constant C, every graph, every start and every path satisfy

Σ P^t(u, x_t) ≤ C·Σ π(x_t), both sums over 0 ≤ t ≤ t_hit.

The left side is the expected score. The right side without C is the expected score when the walk starts from the stationary distribution. For a predictor that stays at one vertex the inequality holds with C = 4 [1, Lemma 4.1]. The authors of [1] write that they do not know whether the conjecture is true in this generality.

## Results

The conjectured bound does not hold in general. The best factor C is determined up to constants: it is of order n over all graphs, √n on trees and √(log n) on regular graphs.

| Graphs on n vertices | Largest possible factor | Upper bound | Example |
|---|---|---|---|
| all | of order n | 1 + 2n | (n - 2)/72, for every n ≥ 5 |
| trees | of order √n | 1 + 2√(2(n - 1)) | of order √n, for every n ≥ 8 |
| regular | of order √(log n) | 1 + √(2 + log n) | at least √(log n)/17000 for some regular graph with at most n vertices; for large n of degree 3 |

For graphs with smallest degree δ and largest degree Δ, the factor is at most (Δ/δ)·(1 + √(2 + log n)). In general it is at most 1 + 2/√π_min, where π_min is the smallest stationary probability. All upper bounds hold for every sequence x_0, x_1, ..., also for one that jumps.

## Idea

*Examples for all graphs.* Take a star with k leaves, a clique on k more vertices, and join the centre of the star to the clique. The walk starts at the centre and needs about k steps to leave the star, and during this time it is at the centre with probability at least 1/4. The predictor stays there for k steps and then waits at a leaf. The stationary distribution gives the centre weight of order 1/k and the leaf weight of order 1/k², and t_hit has order k². So the expected score is of order k, and the right side is bounded.

*Upper bounds.* The return probabilities of a lazy walk decrease, and their excess over π has a sum of at most π·t_hit. Hence P^t(u, x) ≤ π(x)·(1 + t_hit/(t + 1)). For regular graphs, a second use of the Cauchy-Schwarz inequality, over the times t, replaces log n by √(log n).

*Examples for regular graphs.* There are about log n traps on exponentially growing scales, binary trees which hold the walk for a time proportional to their size. They hang on a line, in order of size. Seen from the place of one trap, all larger traps together are only about √J times easier to reach than this trap itself, where J is the number of traps. So at the time scale of each trap the walk is in it with probability of order at least 1/√J. The predictor moves from trap to trap and collects √J times the stationary score.

## Scope

- The constants are not optimized.
- For irregular graphs with a given ratio Δ/δ, it is open whether the product of Δ/δ and √(log n) is the right order.
- In [1] the conjecture is proposed as a way to show that a walk meets any fixed path within order t_hit steps with constant probability. For a walk that starts from the stationary distribution, this statement is proved in [2, Theorem 3]; the results on this page do not contradict it.
- The numerical checks use floating point numbers, explicit graphs with up to 932 vertices, and a chain reduced by symmetry for the large regular graphs.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check_general.py](sim/check_general.py), [sim/check_regular.py](sim/check_regular.py): numerical checks

## References

1. V. Kanade, F. Mallmann-Trenn, T. Sauerwald. On coalescence time in graphs: When is coalescing as fast as meeting? ACM Transactions on Algorithms 19, 2023. arXiv:1611.02460
2. R. I. Oliveira, Y. Peres. Random walks on graphs: new bounds on hitting, meeting, coalescing and returning. 2018. arXiv:1807.06858
