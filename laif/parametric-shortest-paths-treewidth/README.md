# Parametric shortest paths in graphs of bounded treewidth

Posted 2026-12-09.

## Result

| Setting | Previous best bound | Our bound | Status |
|---|---|---|---|
| Number of breakpoints of the parametric shortest-path cost C(λ) = min over s-t paths of Σ (c_e + λ d_e), n-vertex graphs of treewidth w ≥ 2, on any interval where all weights are nonnegative | polynomial for every fixed w [1, 4]; n^O(w log w) [3] | n^O(log² w), implied by [1], [2] | Claim; the reduction to time-dependent shortest paths in Lean |

The best known lower bound is n^Ω(log w − log log n) for graphs of pathwidth w [3].

## Model

G is a directed or undirected graph on n vertices whose underlying undirected graph has treewidth w. Every edge e
has the weight c_e + λ d_e with real c_e, d_e. On an interval [a, b] on which every weight is nonnegative,
C(λ) is the lower envelope of finitely many lines, one per simple s-t path, and a breakpoint is a point of (a, b)
where the line attaining C changes.

In the time-dependent model of [1, 2] every edge has a piecewise linear arrival function A_e with A_e(t) ≥ t that
is nondecreasing (FIFO), and the arrival function of s and t is the minimum over s-t paths of the composed edge
functions. By Theorem 3 of [2], on n vertices and treewidth w with K linear pieces in total it has at most
K n^O(log² w) breakpoints.

## Theorem

**Theorem 1.** On every interval where all weights are nonnegative, C(λ) has at most n^O(log² w) breakpoints.

## Proof

The reduction from parametric to time-dependent shortest paths is the one used for the lower bound in [1]: the
time plays the role of the parameter.

Let z_1 < … < z_M be the breakpoints in (a, b). Put b' = (z_M + b)/2 and η = b − b'. Let W bound all weights on
[a, b], D bound all |d_e|, and let L = n − 1. Pick x_0 in [a, z_1), x_i in (z_i, z_{i+1}) and x_M in (z_M, b'].
Consecutive pieces of the envelope lie on different lines, so the sets of minimizing paths at x_i and x_{i+1} are
disjoint.

For a small ε > 0 give the allowed direction u → v of an edge the arrival function
A_uv(t) = t + max(0, c_e + ε d_e t), and a direction that the edge does not allow the function t + H with
H = LW + 1. For ε D ≤ 1 these functions are FIFO and satisfy A(t) ≥ t. Each has at most two pieces, so K ≤ 4|E| ≤ 4nw.

At departure time t = x / ε the edge weights met along a forward path are evaluated at parameters in
[x, x + ε L W]. The composed arrival time therefore satisfies |A_p(t) − t − (c_p + x d_p)| ≤ ε D L² W. Once this
error is below half of the smallest gap between optimal and non-optimal path costs at the points x_i, the
minimizing paths at t_i = x_i / ε are among those at x_i. Paths that use a forbidden direction arrive later than
every forward path.

On [a/ε, b'/ε] every forward arrival function is affine, so the end-to-end arrival function is a lower envelope of
lines there. Its minimizer sets at t_0 < … < t_M are pairwise disjoint for consecutive points, which forces a
breakpoint between consecutive points. Hence M is at most the breakpoint count of the time-dependent instance,
which is at most 4nw · n^O(log² w) = n^O(log² w) by [2].

## Checks

- `lean/ParamTransfer/Transfer.lean`:
  - `edge_fifo`: the edge arrival functions are FIFO and never arrive before departure.
  - `arr_close`: the error bound |A_p(t) − t − cost_p(εt)| ≤ ε D S |p| when every weight is nonnegative on the time
    window [t, t + S] and the path arrives by t + S.
  - `arr_le`: arrival by t + |p| W.
  - `witness_transfer`: if the parametric family of paths has M + 1 increasing points with disjoint consecutive sets
    of minimizers in [a, b], with weights in [0, W] on [a, b + η], then for all small ε > 0 the time-dependent
    family has such points in [a/ε, b/ε].
  - `witness_transfer_nonvacuous`: two parallel edges with weights 1 + λ and 2 − λ satisfy all hypotheses with
    M = 1.
  - `not_witness_single`: a single path never has two points with disjoint minimizer sets.
- `lean/axioms.txt`: all theorems use only propext, Classical.choice and Quot.sound.
- `sim/transfer.py` builds the time-dependent instance in exact rational arithmetic for 296 random instances
  (layered graphs and random digraphs) and asserts that its breakpoint count in the window is at least the
  parametric count on [0, 1].
- `sim/transfer_hard.py` runs the same check on layered graphs whose weights were optimized for many breakpoints
  (10, 10 and 12 breakpoints, matched exactly).

## Scope

- **Assuming:** Theorem 3 of [2] (the n^O(log² w) bound for time-dependent shortest paths).
- **Not formalized:** the passage between breakpoints of a lower envelope of lines and points with disjoint
  minimizer sets (both directions), and the comparison with paths that use a forbidden direction.
- The bound concerns intervals of the parameter on which no weight is negative.

## Files

- `README.md`: this page.
- `lean/ParamTransfer/Transfer.lean`: the reduction; `lean/ParamTransfer/Axioms.lean`, `lean/axioms.txt`.
- `sim/transfer.py`, `sim/transfer_hard.py`: the checks above (Python 3, standard library only).

## References

1. L. Foschini, J. Hershberger, S. Suri. On the complexity of time-dependent shortest paths. Algorithmica 68(4),
   2014.
2. G. Borradaile, M. Shirley. Time-dependent shortest paths in bounded treewidth graphs. arXiv:1706.01508.
3. K. Gajjar, J. Radhakrishnan. Parametric shortest paths in planar graphs. FOCS 2019; ECCC TR18-211.
4. D. Fernández-Baca, G. Slutzki. Parametric problems on graphs of bounded tree-width. SWAT 1992.

## Use of AI

The proof, the checks and this page were produced with Claude Opus 5.5.
