# A quadratic lower bound for the exact diameter of unweighted planar networks

Posted 9 Dec 2026. Status: Claim, with the proof below and the checks in [`sim/`](sim/); Lemma 1 and the coordinate counting of Lemma 3 in Lean, see [Lean](#lean).

## Result

The model is CONGEST: synchronous rounds, messages of B bits on every edge, unbounded local computation. Networks are connected, undirected and unweighted, with n vertices and hop diameter D.

**Theorem.** Let A be a randomized algorithm that, on every connected unweighted planar network, lets some vertex output the diameter with probability at least 2/3. For all D and n with n ≥ 4D there are planar networks with n vertices and hop diameter Θ(D) on which A takes Ω(min(n, D²)/B) rounds.

**Corollary.** The same bound holds when every vertex must learn its eccentricity. A (1 + ε)-approximation of the diameter takes Ω(min(n, 1/ε²)/B) rounds, on networks of hop diameter Θ(1/ε) with n ≥ 1/ε vertices.

| Problem | Previous best lower bound | Here |
|---|---|---|
| Exact diameter, unweighted planar networks, CONGEST | Ω(D) | Ω(min(n, D²)/B) |
| (1 + ε)-approximate diameter, same class | Ω(D) | Ω(min(n, 1/ε²)/B) |

For B = O(log n) and n ≥ D², the theorem gives Ω(D²/log n). All eccentricities of unweighted planar networks are computed deterministically in Õ(D²) rounds in [`DIAMETER.md`](../exact-shortest-paths-and-flows-on-planar-graphs/notes/DIAMETER.md), so the exact diameter takes Θ̃(D²) rounds on these networks, and no algorithm runs in Õ(D) rounds on all of them. With edge lengths, a bound of Ω(n/log n) at hop diameter 4 is shown in [3]; to our knowledge no bound beyond Ω(D) was known without lengths.

## Construction

**Lattice triangle.** Δ(s) has the vertices p = (i, j) with i, j ≥ 0 and i + j ≤ s, and edges for the steps (1, 0), (0, 1) and (1, −1). Its coordinates are y(p) = (i, j, s − i − j), with sum s. The corner c_k is the vertex with y_k = s.

**Lemma 1.** d(p, c_k) = s − y_k(p) in Δ(s).

*Proof.* A step changes one coordinate by +1 and another by −1, so s − y_k changes by at most 1 per edge. While y_k < s, another coordinate is positive, and the step that moves one unit from it to y_k stays in Δ(s). ∎

Let s be divisible by 3, h = 2s/3 and L ≥ 1. Let E be the set of p ∈ Δ(s) with y_k(p) ≤ h for k = 1, 2, 3. Then N = |E| = (s + 1)(s + 2)/2 − 3·(s/3)(s/3 + 1)/2, about s²/3. For p ∈ E its *partner* p* is the vertex with y(p*) = h − y(p); its coordinates are non-negative and sum to 3h − s = s.

For S, T ⊆ E the network H(S, T) has:
- two copies Δ_A and Δ_B of Δ(s), with corners c_k and d_k;
- for k = 1, 2, 3 a path of length L from c_k to d_k;
- at the copy of p ∈ E in Δ_A, a path of length 2 if p ∈ S and two leaves otherwise; at the copy of p* in Δ_B the same with T.

Every element adds two vertices either way, so n does not depend on S and T. Fix one edge on each joining path. Alice's side is Δ_A with its pendants and the parts of the joining paths before the fixed edges. The three fixed edges are the only edges between the sides, Alice's side depends only on S, and Bob's only on T.

The network is planar: two lattice triangles joined by three disjoint paths between their corners, in the same cyclic order, with pendants.

**Lemma 2.** For p ∈ Δ_A and q ∈ Δ_B, d(p, q) = L + min_k (2s − y_k(p) − y_k(q)).

*Proof.* A path from p to q traverses an odd number of joining paths. If it traverses three, it also goes inside a triangle from one corner to another twice, which costs s each time by Lemma 1, so it is at least 3L + 2s long, more than the right side, which is at most L + 2s. If it traverses only the path k, it is at least d(p, c_k) + L + d(d_k, q) = s − y_k(p) + L + s − y_k(q), since pendants and joining paths give no shortcuts inside a side. This is attained. ∎

**Lemma 3.** Let θ = L + 4s/3 + 4. If S ∩ T ≠ ∅, the diameter of H(S, T) is θ. Otherwise it is at most θ − 1.

*Proof.* For p ∈ Δ_A and q ∈ Δ_B the three sums y_k(p) + y_k(q) add up to 2s, so the largest is at least h, and d(p, q) ≤ L + 2s − h = L + 4s/3 by Lemma 2. Equality holds exactly when y(p) + y(q) = (h, h, h), that is p ∈ E and q = p*. A pendant reaches at most 2 from its base. So the far ends of the pendants at p and q are at most θ apart, with equality exactly when q = p* and both pendants are paths of length 2, that is p ∈ S ∩ T. Every other pair across is at most θ − 1 apart.

Two vertices of one triangle with its pendants are at most s + 4 apart. A vertex x of a joining path at distance t from its corner c_k is within t + s + 2 of every vertex of Δ_A with pendants and within L − t + s + 2 of every vertex of Δ_B with pendants. Two vertices of joining paths are within L + s of each other. All of these are below θ. ∎

The hop diameter is between θ − 2 and θ, and it is θ − 2 for S = T = ∅.

**Sizes.** The network has (s + 1)(s + 2) + 3(L − 1) + 4N vertices. Given D and n ≥ 4D with min(D, √n) ≥ 18, take s the largest multiple of 3 with s ≤ min(D, √n)/6, L = D, and add leaves at c_3 up to n vertices. A leaf at c_3 is within s + 1 of Δ_A and within L + s + 3 < θ − 1 of every vertex across, so Lemma 3 still holds. The hop diameter is Θ(D) and N = Θ(min(n, D²)).

## Proof of the theorem

Alice and Bob decide whether S ∩ T = ∅ with public randomness. Identifiers, the topology up to the pendants, and the split are fixed and known to both. Alice simulates her side, which needs only S, and Bob his side, which needs only T. In every round only the messages on the three fixed edges cross, at most 6B bits. If the output vertex lies on Bob's side, Bob sends its answer. By Lemma 3 the answer decides disjointness on the N elements of E. Randomized set disjointness on N elements needs Ω(N) bits of communication [1, 2], so A takes Ω(N/B) = Ω(min(n, D²)/B) rounds. ∎

**Eccentricities.** If every vertex learns its eccentricity, one convergecast of O(D) rounds gives the diameter, so the bound is Ω(min(n, D²)/B) − O(D).

**(1 + ε).** If S ∩ T ≠ ∅, an approximation Δ̃ with Δ ≤ Δ̃ ≤ (1 + ε)Δ is at least θ. Otherwise it is at most (1 + ε)(θ − 1), which is below θ when ε < 1/(θ − 1). For small ε and n ≥ 1/ε take L = ⌈1/(8ε)⌉ and s the largest multiple of 3 with s ≤ min(1/(8ε), √n/6), and pad. Then θ − 1 = L + 4s/3 + 3 < 1/ε, the hop diameter is Θ(1/ε), and N = Θ(min(n, 1/ε²)) when n ≥ 324.

## Checks

[`sim/lattice.py`](sim/lattice.py) builds H(S, T) for s = 3, 6, 9, 12 and L ∈ {1, s, 2s + 1}. It checks Lemma 1, Lemma 2 for every pair across, planarity, the cut of three edges, that n does not depend on S and T, and Lemma 3 against breadth-first search on random S and T, half of them with a forced common element. Run it with `python sim/lattice.py`. It needs networkx.

The checks cover these sizes only. The disjointness bound [1, 2] is used as stated there.

## Lean

[`lean/DiamLB.lean`](lean/DiamLB.lean), Lean 4 with Mathlib, standard axioms only ([`lean/axioms.txt`](lean/axioms.txt)). It covers the coordinate counting in the first paragraph of the proof of Lemma 3, for coordinate vectors y, z : Fin 3 → ℕ. [`lean/DiamLBLattice.lean`](lean/DiamLBLattice.lean) proves Lemma 1.

- `exists_large_sum`. If y and z both sum to s, some k has 3(y_k + z_k) ≥ 2s. With Lemma 2 this gives d(p, q) ≤ L + 4s/3 for every pair across.
- `all_eq_of_all_le`. If y and z both sum to s and no k has 3(y_k + z_k) > 2s, then 3(y_k + z_k) = 2s for every k. With Lemma 2 this gives the equality case y(p) + y(q) = (h, h, h) of Lemma 3.
- `partner_unique`. If y_k + z_k = h and y′_k + z_k = h for every k, then y = y′, so a vertex across is the partner of at most one element.
- `tri_dist_corner` (Lemma 1). On the vertices y : Fin 3 → ℕ with sum s, where one step moves one unit from one coordinate to another, the graph distance from p to the corner c_k (y_k = s) is s − y_k(p).
- `tri_dist_corner_nonvacuous` gives, for s = 3, distance 3 between two corners and distance 2 from (1, 1, 1) to a corner.
- `diamLB_nonvacuous` gives s = 3 and y = z = (1, 1, 1), where the hypotheses of `all_eq_of_all_le` hold, and y = (3, 0, 0), z = (0, 3, 0), where its conclusion fails, and y = y′ = z = (1, 1, 1) with h = 2, where the hypotheses of `partner_unique` hold.

Not formalized: Lemma 2 (the distances across), the pendant and same-side distances in Lemma 3, planarity, the size count and padding, the simulation argument, the corollaries, and the disjointness bound, which is used as stated in [1, 2].

## Use of AI

The construction, the proofs and the checks were produced with Claude Opus 5.5.

## References

1. B. Kalyanasundaram, G. Schnitger. The probabilistic communication complexity of set intersection. SIAM Journal on Discrete Mathematics, 1992.
2. A. A. Razborov. On the distributional complexity of disjointness. Theoretical Computer Science, 1992.
3. A. Abboud, V. Cohen-Addad, P. N. Klein. New hardness results for planar graph problems in P and an algorithm for sparsest cut. [arXiv:2007.02377](https://arxiv.org/abs/2007.02377).
