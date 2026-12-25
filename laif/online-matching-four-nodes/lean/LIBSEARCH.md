# Library search for general lemmas (Meta/tools/lean_find.sh, 25 Dec 2026)

lemma | search words | used from
---|---|---
weak duality of a covering design (finite sums, double counting) | weak duality; farkas; linear program duality; lp duality | not found as a ready statement for this incidence form; TauCeti/Geometry/Convex/LinearProgramming/Duality.lean has strong duality for general LPs (heavier, not used); the proof here is a three-line double counting with Finset.sum_comm (Mathlib)
swap of finite double sums | sum_comm | Mathlib `Finset.sum_comm`
distribution of a product over a finite sum | mul_sum | Mathlib `Finset.mul_sum`
sublists / nodup of lists | sublists nodup | Mathlib `List.sublists`, `List.Nodup`
linear arithmetic over the reals | linarith | Mathlib tactic `linarith`
field identities | field_simp ring | Mathlib tactics `field_simp`, `ring`
