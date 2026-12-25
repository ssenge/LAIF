# Fractional online matching with edge arrivals on four nodes: the exact value 2/3

Posted 2026-12-25.

## Result

| Question | Value | Status |
|---|---|---|
| Best competitive ratio of an irrevocable fractional online matching algorithm with edge arrivals, on the complete graph on four nodes | exactly 2/3 | Proof.Lean.full |

The value is exact for this game: no algorithm is better than 2/3, and an explicit rule attains 2/3 on every edge sequence.
This is a small case. Nothing is claimed for more nodes.

## Model

The nodes are 0, 1, 2, 3. The edges of the complete graph arrive one at a time (each edge at most once), and the
sequence may end after any prefix. When an edge arrives, the algorithm assigns it a value x ≥ 0 that it can never change,
and that may depend on the whole prefix. The load of a node is the sum of the values of the arrived edges that contain
it, and it must be at most 1. The algorithm is c-competitive if on every sequence the total value is at least c times
the size of a maximum matching of the arrived edges. The competitive ratio is the largest such c.

## Upper bound 2/3 (every algorithm)

Take the sequences (0,1) and (0,1), (1,2), (0,3), with maximum matchings of size 1 and 2. Let x₁ be the value given to
the edge (0,1). Stopping after the first edge gives c ≤ x₁. Continuing, the loads of the nodes 1 and 0 give
x₂ ≤ 1 − x₁ and x₃ ≤ 1 − x₁, so 2c ≤ x₁ + x₂ + x₃ ≤ 2 − x₁. Adding c ≤ x₁ gives 3c ≤ 2.

## The rule that attains 2/3

The cap rule gives the arriving edge uv the value min(1 − load(u), 1 − load(v), 2/3). It is feasible by construction.
It attains 2/3 on all 1957 sequences of distinct edges of the complete graph on four nodes (all orders of all subsets of
the six edges). The check is a finite computation, carried out in Lean by kernel evaluation in thirds with natural numbers.
Together with the upper bound this gives the exact value 2/3.

## Lean

Lean `v4.36.0-rc1`, Mathlib at revision `d875a8de5222f62cf1c2fafc7984588adadc990a`. See `lean/README.md` for the modules,
`lean/axioms.txt` for the axioms of every theorem (only `propext`, `Classical.choice`, `Quot.sound`) and the scope.
The model definitions (edge sequences, loads, competitiveness) are the only premises.

## Files

- `lean/`: the Lean project (`OnlineMatching` library).

## References

No external results are used.
