# Which closed manifolds synchronise? The Kuramoto model on random geometric graphs

## Problem
Scatter n random points on a closed manifold M (a closed surface, for example) and join points that are closer than a small radius h. Each point carries a phase, an angle u_i, and is pulled towards the phases of its neighbours:

u_i' = Σ_j a_ij sin(u_j − u_i)  (Kuramoto model with equal frequencies; a_ij >= 0 are the edge weights).

Do all phases become equal as time goes on? How does the answer depend on the shape of M?

A 2026 paper [1] proves this for the sphere S² almost surely for all large n, if the initial phases converge to a smooth function. It conjectures similar behaviour for more general simply connected closed manifolds; we read this as: for all of them. It expects synchronisation for almost all initial data ("global synchronisation") to fail when M is not simply connected.

## Previous best
- **[1]**: S², uniform points, limit data in C^{2,α}. The phases follow the heat equation on compact time intervals and then synchronise. The conjecture and the expectation above are stated there. For the failure on manifolds that are not simply connected, [1] refers to [4], where it is shown for the circle, and to [3], where it is suggested.
- **[3]**: heat-equation limit on flat tori, on compact time intervals.
- **[2]** (not peer reviewed; abstract only): the closest earlier result for points 2 and 3 below. By its abstract it covers flat tori in every dimension: stable twisted equilibria, a heat-equation limit uniform for all times, weighted harmonic maps for non-uniform points, basins of fixed size, and a bound uniform in the conductances.

## Result
M is any closed connected Riemannian manifold, of any dimension d. The points are independent with a smooth positive density, h → 0 and n h^{d+2}/log n → ∞ (for d = 2 the range of [1]). b_1(M) is the first Betti number: b_1(M) = 0 means that every continuous map from M to the circle can be deformed to a constant (is *null-homotopic*).

1. **Synchronisation.** If the initial phases converge to a continuous map f: M → S¹ that is null-homotopic, then almost surely all phases synchronise for all large n. It is even enough that they stay within a fixed distance δ < π/2 of f. The common phase is the mean of the initial phases, lifted to real numbers. **So if b_1(M) = 0, all continuous limit data synchronise.** This proves the conjecture of [1] in the form of its Theorem 2.4. It also covers manifolds that are not simply connected, such as real projective spaces of dimension >= 2, SO(3) and lens spaces.
2. **Twisted states.** If b_1(M) > 0, there are stable equilibria that are not synchronous, any fixed number of them for large n. Each attracts a set of initial data of positive measure. So global synchronisation, in the sense of almost all initial data, fails on every such M. The set of data that is guaranteed to be attracted is small, of relative size about (δ/π)^n. Nothing is shown about independent random initial phases.
3. **All times.** For every continuous f, in every homotopy class, the phases follow the heat flow of f uniformly for all times t >= 0. Here time is rescaled: the sum is divided by n h^{d+2}.

**Open.** Global synchronisation (almost all initial data) when b_1(M) = 0, the sphere S² included. A sharp or explicit condition for finite n.

## Idea of the proof
- **Compare instead of lift.** Let F be the heat flow of f and w = u − F. On neighbouring points F changes little, and sin(b + y) − sin b = 2cos(b + y/2) sin(y/2). So w solves a linear diffusion on the graph with positive symmetric weights, plus a small error, as long as w varies by less than π. This works in every homotopy class.
- **Result 1.** On a compact time interval the maximum principle keeps w under control. For null-homotopic f the heat flow becomes nearly constant. Then all phases lie in an arc shorter than π, and phases in such an arc on a connected graph synchronise. The step from "simply connected" to b_1(M) = 0 is a short remark from topology.
- **Results 2 and 3.** A Nash inequality on the graph gives a mixing rate that does not depend on n or on the weights, so the errors do not add up over long times. For f in a nontrivial class the heat flow tends to a nonconstant harmonic map, and the phases stay near it.

## Scope and limits
- Result 1 concerns initial data close to a continuous map. It is not global synchronisation. [1] points out the same limit for its own theorem.
- For manifolds with b_1(M) = 0 that are not simply connected (projective spaces, SO(3), lens spaces) the expectation of [1] that global synchronisation fails is neither proved nor refuted here. For b_1(M) > 0 it is proved.
- "Large n" is not explicit. For steep f and moderate n the argument does not apply: at the least, δ plus half the largest change of f along an edge must be below π/2.
- The tools are standard: consistency of graph Laplacians, maximum principle, Poincaré and Nash inequalities. Result 1 is short once the comparison is set up. Results 2 and 3 extend to general M what [2] announces for flat tori.
- How far the sources were read: [1] in its arXiv version 2, not the journal version; [2] only its abstract, known through OpenAlex; [3] and [4] not in full, they are described here as [1] and their catalogue entries describe them. Zenodo was covered only through OpenAlex.
- To our knowledge new: result 1 with the criterion b_1(M) = 0, hence the proof of the conjecture, and results 2 and 3 on general closed manifolds. For flat tori results 2 and 3 are credited to [2]. The program is support only and no part of a proof. Not peer reviewed.

## Files
- PROOF.md: complete proofs, standard theorems used, open points.
- sim/check.py: examples that meet the condition above: synchronisation on the projective plane, twisted states on a Klein bottle (numpy, scipy; under a minute on one core).

## References

- [1] Phase synchronization in random geometric graphs on the two-dimensional sphere. SIAM J. Appl. Dyn. Syst. (2026). doi 10.1137/25m1748202; arXiv 2504.01151v2.
- [2] Stable twisted equilibria on random geometric tori in every fixed dimension. Zenodo (2026). doi 10.5281/zenodo.23934299.
- [3] Scaling limit of the Kuramoto model on random geometric graphs. SIAM J. Appl. Math. 85, 1719 (2025). doi 10.1137/24m1641518.
- [4] The energy landscape of the Kuramoto model in random geometric graphs in a circle. SIAM J. Appl. Dyn. Syst. 24, 1 (2025). doi 10.1137/24m1642111.
