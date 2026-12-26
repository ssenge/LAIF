# PAC learning with query feedback: the quadratic upper bound in the query dimension is tight up to polylog(K)

_26 December 2026_

Limits: the lower bound is for specific finite classes (H, Q) over a label space of size K = q^(2k), with D = Θ(q log² q) and log K = Θ(log² D); the bound D²/(128 ε log₂² K) is meaningful once q ≥ 523. The classes are realizable, the setting is multiclass with query feedback (not agnostic), and the number of labels K is quasi-polynomial in D (Theorem 3 gives K polynomial in D with exponent 2 − 1/r). It does not say that no other dimension characterizes the sample complexity, and it does not concern singleton queries or balanced query families, for which linear bounds in D are known [660].

In realizable multiclass PAC learning with query feedback [660] every training example gives one binary answer: whether its true label lies in a subset chosen from a fixed query family Q. [660] introduces the query dimension D = D_Q(H) and proves, for a non-trivial class H with |Y| = K labels, the lower bound Ω((D + log(1/δ))/ε) and the upper bound O((D log³K/ε)(D log K + log(1/δ))), which differ by a factor of order D up to logarithmic factors; it shows linear bounds for singleton queries and for balanced query families and states as the main open question whether a corresponding characterization holds for arbitrary query families.

## Result

| Quantity | Value |
|---|---|
| Previous best bound | lower Ω((D + log(1/δ))/ε), upper O((D log³K/ε)(D log K + log(1/δ))) [660] |
| This folder | m_Q(H; ε, 1/2) ≥ D²/(128 ε log₂² K) for suitable non-trivial (H, Q) with D → ∞ |

**Theorem 1.** Let d ≥ 2, let q be a prime with q ≥ 48 ln(100 d), and k = 2⌈log₈(120 d)⌉ + 2. There are finite sets X, Y with |X| = d + 1 and K = |Y| = q^(2k), a class H ⊂ Y^X and a family Q of subsets of Y such that H is non-trivial, max(d, 1) k log₂q ≤ D_Q(H) ≤ max{2k(q − 1), d⌈k log₂q⌉} ≤ max(d, q) log₂K, and for every ε ∈ (0, 1/8] and δ ≤ 1/2 the sample complexity satisfies m_Q(H; ε, δ) > ⌊dq/(128 ε)⌋.

**Corollary 2.** For d = q ≥ 523 prime, D = Θ(q log²q), log K = Θ(log²q) and m_Q(H; ε, 1/2) ≥ D²/(128 ε log₂²K). Hence the factor D² in the upper bound of [660] cannot be replaced by D^(2−c) polylog(K, 1/δ) for any c > 0.

**Corollary 3.** No bound g(D, K, ε, δ), non-decreasing in D, is correct up to polylog(K, 1/δ) factors for all (H, Q): with D″ = ⌈D_Q(H)⌉, a class with singleton queries and one point carrying D″ + 1 labels (padded to K labels) has dimension D″ and needs only O(D″ log(1/δ)/ε) examples, while H needs at least D²/(128 ε log₂²K) (proof.md, Section 4).

**Theorem 4 (K polynomial in D).** For every odd r ≥ 3 there are c_r > 0 and finite non-trivial classes with D → ∞, K ≤ D^(4r) and m_Q(H; ε, 1/2) ≥ c_r D^(2−1/r)/(ε log² D).

The construction hides one secret β ∈ F_q^k, shared by the labels of all d points: one full label reveals β, and then every other label costs only about log K queries (so all witnesses are cheap and D is small); but each example allows one query, and about q/8 needle queries at a point almost never reveal more than k/2 coordinates of the label, which say nothing about β, so the learner pays about q examples at each of the d points.

## Proof

See [proof.md](proof.md).

## Status and checks

Proof.paper: complete written proof (Theorem 1, Corollaries 2 and 3, Theorem 4). No part is formalized in Lean. Constants are not optimized. Exact computations in rational arithmetic confirm the finite-field facts used (independence of any k coordinates on every coset, for several small (q, k)), the per-point likelihood bound and the set-size bound on random patterns, and the product form of the transcript law on small cases; the theorem itself is for q ≥ 523 and was not tested against an optimal learner.
