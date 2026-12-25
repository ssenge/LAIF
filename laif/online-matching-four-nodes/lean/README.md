# Lean: fractional online matching on four nodes

Lean `v4.36.0-rc1`, Mathlib at revision `d875a8de5222f62cf1c2fafc7984588adadc990a` (pinned in `lakefile.toml`).
Build: `lake build OnlineMatching.Axioms`. The output of `#print axioms` for every theorem below is in `axioms.txt`
(only `propext`, `Classical.choice`, `Quot.sound`). No `sorry`, no `native_decide`.

## Modules

* `OnlineMatching/Covering.lean`: `covering_lemma`, weak duality for a covering design (a nonnegative combination of
  competitiveness and capacity inequalities along a tree of edge sequences). A general finite statement; the proof is a double
  counting with `Finset.sum_comm`.
* `OnlineMatching/Model.lean`: the model. An algorithm `Alg` gives a value to the newest edge after each prefix;
  `load`, `matchingNumber`, and `Competitive A c T` (nonnegative values, loads at most 1, ratio `c` on every sequence of
  the family `T`).
* `OnlineMatching/FourNodes.lean`: `n4_bound`, every algorithm that is `c`-competitive on the two sequences
  `[(0,1)]` and `[(0,1),(1,2),(0,3)]` has `c ≤ 2/3`.
* `OnlineMatching/CapRule.lean`: the cap rule in thirds (natural numbers) and the list `allSeqs4` of all 1957 sequences of
  distinct edges of the complete graph on `{0,1,2,3}`, with `allSeqs4_complete` (every such sequence is listed),
  `cap_check` (on every listed sequence the total value in thirds is at least twice the matching number, by
  `decide +kernel`), `capAlg_competitive` (the cap rule is a feasible `2/3`-competitive algorithm on `allSeqs4`), and
  `c4_exact`: some algorithm is `2/3`-competitive on `allSeqs4`, and no algorithm is `c`-competitive on `allSeqs4` for
  `c > 2/3`.
* `OnlineMatching/Axioms.lean`: `#print axioms` for the theorems above.
* `LIBSEARCH.md`: the general tools used (all from Mathlib).

## Non-vacuity

`c4_nonvacuous`: `allSeqs4` contains sequences with maximum matching size 1 and with size 2, so the value `2/3` is not
decided by a trivial family. `capAlg_competitive` constructs the competitive algorithm as a Lean term, and `c4_exact`
shows that no `c > 2/3` is possible, so the bound is tight in both directions.

## Scope

Lean covers the whole statement of the README: the model definitions are the premises, and everything else is proved.
Not covered: any number of nodes other than four.
