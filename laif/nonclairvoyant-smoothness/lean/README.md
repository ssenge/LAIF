# Lean: the one-long-job family (Theorem 1)

Lean `v4.36.0-rc1`, Mathlib at revision `d875a8de5222f62cf1c2fafc7984588adadc990a` (pinned in `lakefile.toml`).
Build: `lake build MrcSmoothness.Axioms`. The output of `#print axioms` for every theorem below is in `axioms.txt`
(only `propext`, `Classical.choice`, `Quot.sound`). No `sorry`, no `native_decide`.

## Modules

* `MrcSmoothness/Family.lean`. Real-number algebra of the family `p = (L, 1, ..., 1)` of Theorem 1, with
  `Tt R n = R n (n-1) / (2 (n-R))`, `L0 = Tt - (n-1)`, the closed form `costF`, `optF`, `etaF` and
  `Kstar R c = (R - c)/(R - 2)`:
  * `identity`: `costF - c optF - K* etaF = - K* T - (K* (n-1) + c - 1) (L - L0)` for `R < n`, `2 < R`.
  * `ratio_at_L0`: at `L = L0` the quotient `(costF - c optF)/etaF` equals `K* (R-2) n / ((R-2) n + R)`.
  * `exists_violation`, `exists_violation_nat`: for every `K < K*` there is an `n` (a real, respectively a natural
    number) with `R < n`, `1 < L0` and `c optF + K etaF < costF` at `L = L0`.
  * `holds_at_Kstar`: for `1 <= c < R` and `L >= L0` the bound `costF <= c optF + K* etaF` holds, so the threshold
    `K*` is sharp on the family.
  * `family_nonvacuous`: the family exists (`R = 3`, `n = 10`, an `L` above `L0`) and has `etaF > 0`.
* `MrcSmoothness/Axioms.lean`: `#print axioms` for the theorems above.
* `LIBSEARCH.md`: the general tools used (all from Mathlib).

## Scope

What Lean covers: the algebra of Theorem 1. The closed form `costF` of the cost of the algorithm on the family is the
model statement of the file; the theorems hold for every real `c`, so the value of `c(R)` enters only through the
choice of `c`.

Not formalized: the run of Algorithm 1 of [1] on the family and its closed form (derived in the proof of Theorem 1
and checked by exact rational simulation); the value of the consistency `c(R)` of [1]; the limit statement for
`n -> infinity` (Lean states the finite violation for large `n`); Theorem 2, the upper bound `2 K*` (proved on
paper only).
