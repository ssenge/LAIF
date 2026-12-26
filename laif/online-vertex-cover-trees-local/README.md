# Online fractional vertex cover on trees: a barrier at 7/4 for endpoint-local algorithms

Posted 2026-12-26.

## Setting

The edges of a forest arrive one at a time. A fractional vertex cover assigns every vertex a weight y_v ≥ 0 that can only
increase; each arrived edge uv must satisfy y_u + y_v ≥ 1. The cost is the sum of the weights; the algorithm is r-competitive if its
cost is at most r times the size of a minimum vertex cover of the graph seen so far (on a forest, the size of a maximum matching).
A deterministic 7/4-competitive algorithm and a lower bound of (9 − √5)/4 = 1.6910 for trees under edge arrivals are known [1];
the optimal ratio lies between them.

## Results

| Statement | Status |
|---|---|
| Static form: with ρ = r − 1, an online cover with weights at most 1 is r-competitive on trees if and only if, after every prefix, y(I) ≤ ρ·\|V \ I\| for every independent set I | Proof.paper |
| Barrier: every deterministic endpoint-local algorithm has ratio at least 7/4, even on growing trees | Proof.paper |
| Optimal ratio against all growing trees on n vertices (before the leaves of the static form), n = 4, 5, 6, 7: 8/5, 29/18, 95/58, 110/67; n = 8, 9: 1871/1128, 123/74 | Empirical.computed (floating-point LP, fractions reconstructed) |

An algorithm is endpoint-local if every vertex keeps a state (any information) that changes only when an edge arrives at it,
and the new states of the two endpoints depend only on their two old states (all vertices start in the same state, there is no
arrival counter, and the vertex supply is unbounded). The algorithm of [1] is of this type, so its ratio 7/4 cannot be improved by
a better analysis; an algorithm below 7/4, if one exists, must use information beyond the two endpoint states.

## Static form

Weights above 1 can be truncated to 1. For the forward direction attach one new leaf to every vertex of O = V \ I: the new
optimum is |O| (cover O, or match every vertex of O to its leaf), and every pair (o, leaf) costs at least 1, so
y(I) + |O| ≤ cost ≤ r·|O|. For the converse take O to be a minimum cover: cost ≤ y(I) + |O| ≤ r·|O|.

## Proof of the barrier

For a reachable state t of a vertex v let V_I(t) and V_O(t) be the supremum, over growth of the tree by leaves starting at v, of
Σ_I y − ρ·|O| taken over v and its new descendants, with v labelled I (in the independent set) respectively O (outside).
The static form gives finiteness from above, and V_I ≥ y, V_O ≥ −ρ. A new leaf x at v moves both to states t′ and x with
y′ + y_x ≥ 1; by locality the futures of v and x are independent, so V_I(t) ≥ V_I(t′) + V_O(x) and V_O(t) ≥ V_O(t′) + V_I(x).
Put a = inf (V_I + V_O)/2 and b = inf (V_I + 2V_O)/3 over the reachable states (finite). Then

(V_I + 2V_O)/3 ≥ [y′ − 2ρ]/3 + V_I(x)/3 + [V_I(x) + V_O(x)]/3 ≥ 1/3 − 2ρ/3 + 2a/3, hence b ≥ 1/3 − 2ρ/3 + 2a/3;

(V_I + V_O)/2 ≥ Σ over z in {t′, x} of [V_I(z)/4 + (3/4)(V_I(z) + 2V_O(z))/3] ≥ 1/4 + 3b/2, hence a ≥ 1/4 + 3b/2.

Together a ≥ a + 3/4 − ρ with a finite, so ρ ≥ 3/4 and r ≥ 7/4. ∎

## Computed values

`sim/lp_game.py N mode` solves the LP game (the algorithm is a monotone weight assignment along the prefix tree, cost at most
r times the optimum at every prefix, the constraint of the static form for every independent set; `grow` for growing trees, `join` for
forests with merging components; needs `highspy`). It reproduces the values in the table. Paths alone give the same values up
to n = 9 and 1.6711, 1.6787, 1.6834, 1.6863 for n = 10, 12, 14, 16.

## Scope

The optimal ratio on trees is not determined. Only endpoint-local algorithms are covered by the barrier.

## References

[1] Tight competitive bounds for online matching on forests, arXiv:2611.12210.
