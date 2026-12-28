# List replicability at small Littlestone dimension: the value is 4 at dimension 2 and between 8 and 10 at dimension 3

_26 December 2026, updated 28 December 2026_

Limits: countable domain, binary labels, realizable setting. The learner is improper, uses unrestricted computation, and its constant C_d is very large. For d ≥ 3 the lower bound 2^d is not matched by the upper bound. From d = 6 on the earlier upper bound obtained by iterating the recursion of [693] is smaller (126126 against 10545934 at d = 6), and the exponential order 2^Θ(d) for large d is due to [691]. The comparison is with the bounds stated in [691] to [694]; works citing them are not part of the claim.

A learner is list replicable if, with high probability over the sample, its output lies in a short list of accurate functions that depends on the data distribution but not on the sample. For a class H of functions X → {0,1}, the number LR(H) is the least list size that suffices for every accuracy ε in (0,1) (Definition 1.1 of [691]; written out in [proof.md](proof.md), Section 1). Let V(d) be the supremum of LR(H) over all nonempty countable domains X and all classes H on X of Littlestone dimension d. For every d ≥ 1, [691] proves 2^(d−1) ≤ V(d) ≤ 8d · 2^(36d), and [693] proves V(d) ≤ (d+2)^d. For small d, sharper bounds are given in [692]: on finite classes the largest value is exactly 2 at d = 1 and exactly 4 at d = 2, and it is at most 22 at d = 3; iterating the recursion of [693] gives 3, 12, 76, 701, 8477 for d = 1 to 5 on all countable domains.

## Result

| Quantity | V(1) | V(2) | V(3) | V(4) | V(5) |
|---|---|---|---|---|---|
| Previous best bound, upper, finite classes | 2 [692] | 4 [692] | 22 [692] | 701 (implied by [693], stated in [692]) | 8477 (same) |
| Previous best bound, upper, countable domains | 3 (implied by [693], stated in [692]) | 12 (same) | 76 (same) | 701 (same) | 8477 (same) |
| Previous best bound, lower | 2 [692] | 4 [692, 694] | 8 [692, 694] | 16 (implied by [694]) | 32 (same) |
| This folder, upper, countable domains | **2** | **4** | **10** | **58** | **2962** |

**Theorem 1 (upper bound).** Let e_0 = e_1 = 1 and e_(j+1) = e_j^2 + ⌊(e_j + 1)^2/4⌋ for j ≥ 1, so e_1, ..., e_5 = 1, 2, 6, 48, 2904. For every d ≥ 0,

    V(d) ≤ U(d) = e_0 + e_1 + ... + e_d,   so U(1), ..., U(5) = 2, 4, 10, 58, 2962.

For every nonempty countable X, every H on X of Littlestone dimension d and every ε in (0,1), the list size U(d) is reached by a deterministic learner with sample size C_d ε^(−1) log(2/δ), where C_d depends only on d. For fixed H and ε, one learner serves every confidence parameter δ. The list depends on the distribution and on ε, but not on δ.

**Theorem 2 (lower bound, known in substance).** For every d ≥ 0, V(d) ≥ 2^d. The 2^(d+1) − 1 coordinate projections on {0,1}^(2^(d+1) − 1) have Littlestone dimension d and list replicability number at least 2^d. For d ≥ 1 this also follows from the value 1 + ⌊m/2⌋ for m coordinate projections [694] with m = 2^(d+1) − 2; at d = 2, six projections already give 4 [692]. A self-contained proof is included.

**Corollary 3.** Over all countable domains, V(1) = 2, V(2) = 4, 8 ≤ V(3) ≤ 10, 16 ≤ V(4) ≤ 58 and 32 ≤ V(5) ≤ 2962. Whether V(3) is 8, 9 or 10 is open.

**Proposition 4 (small classes).** A class with m members, 2 ≤ m < ∞, over a countable domain has LR(H) ≤ 1 + ⌊m/2⌋. So every class with LR(H) ≥ 9 has at least 16 members, in every Littlestone dimension and in particular at dimension 3. The bound is attained by m coordinate projections [694].

What is known and what is new: the values 2 and 4 on finite classes [692] and, in substance, the lower bound 2^d [694] are known. New to our knowledge are the values V(1) = 2 and V(2) = 4 for all classes on countable domains, including infinite ones, and the upper bounds 10 at d = 3, 58 at d = 4 and 2962 at d = 5, which are also smaller than the earlier bounds for finite classes. For m coordinate projections the value in Proposition 4 is known [694]; the bound for all classes with m members is included with a proof.

The upper bound assigns to each set of still consistent hypotheses one of d + 1 phases. The phase says into how few parts of smaller dimension a finite query tree can split the set, and it can only grow as more data arrive. Within phase j the learner's output is confined to at most e_j functions, with the numbers e_j of Theorem 1. Adding these numbers over the phases gives U(d). At d = 2 the phases contribute 1 + 1 + 2 = 4, and at d = 3 they contribute 1 + 1 + 2 + 6 = 10. The recursion for e_j comes from comparing two partitions of the same set into at most k parts each: once the set is large enough, the largest part of one partition shares its majority function with a part of the other (Lemma A in [proof.md](proof.md)). The learner looks for a sample size at which the phase is stable and outputs the most frequent function there.

## Proof

See [proof.md](proof.md).

## Status and checks

Proof.paper: complete written proof (Theorems 1 and 2, Corollary 3, Proposition 4). No part is formalized in Lean.
