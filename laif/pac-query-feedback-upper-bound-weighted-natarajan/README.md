# PAC learning with query feedback: a weighted Natarajan upper bound for arbitrary query families, and a separation beyond refinement profiles

_27 December 2026_

Limits: the setting is realizable multiclass PAC learning with a finite label set of size K and one binary answer per example (not agnostic); as in [660], measurability is not discussed. Theorem A is an upper bound for every class and every query family with 0 < N_Q(H) < ∞; it is not tight for every pair (H, Q). Corollary B is linear in D_Q(H) for every query family Q, but only for classes H with Π_{x ∈ S} H(x) ⊆ H|_S for every Natarajan-shattered set S; its lower bound needs a non-trivial pair (H, Q) and ε, δ ≤ 1/8, and "tight" means up to factors polylogarithmic in K and 1/δ. The inequality N_Q ≤ (1 + ln K) D_Q does not hold for all classes. For singleton queries a bound linear in the dimension is known for every class ([660], [722, Theorem 9]), so the upper bounds here are of interest for other query families. Theorem C concerns specific finite classes with log K = Θ(log²q), and Corollary D concerns query families that separate the points of Y and functionals that are stable in the sense defined below. No characterization of the sample complexity for arbitrary Q is claimed.

In realizable multiclass PAC learning with query feedback [660] every training example gives one binary answer: whether its true label lies in a set chosen from a fixed query family Q. [660] introduces the query dimension D_Q(H), built from the refinement cost ρ_Q(C) of label sets C at single instances, and proves an upper bound quadratic and a lower bound linear in D_Q(H), up to logarithmic factors. The folder pac-query-feedback-dimension-tightness shows that the quadratic order is attained by some pairs (H, Q). This folder gives an upper bound in a second parameter, which is linear in D_Q(H) for a family of classes under every Q, and a pair of query families with nearly the same refinement costs and very different sample complexities.

**Notation.** H(x) = {h(x) : h ∈ H}. For a label set C with |C| ≥ 2, hd_Q(C) is the least depth of a Q-decision tree whose cells on C have size at most |C|/2; b_Q(x) is the maximum of hd_Q(C) over C ⊆ H(x) with |C| ≥ 2 (0 if |H(x)| = 1), and B = max_x b_Q(x). The *weighted Natarajan parameter* is N_Q(H) = sup Σ_{x ∈ S} b_Q(x) over finite sets S that are Natarajan-shattered by H. The *refinement profile* c_Q(C, t) is the largest number of cells on C of a Q-decision tree of depth at most t; it determines ρ_Q(C) and the identification depth τ_Q(C).

## Result

| Quantity | Value |
|---|---|
| Previous best bound | upper O((D log³K/ε)(D log K + log(1/δ))) and, for non-trivial (H, Q), lower Ω((D + log(1/δ))/ε), with D = D_Q(H) [660]; upper bounds linear in D for balanced families [660] and for singleton queries, there O((D log²K + D log(1/δ))/ε) [722, Theorem 9]; for some (H, Q) lower D²/(128 ε log₂²K) (pac-query-feedback-dimension-tightness) |
| This folder, upper bound | O((log³K/ε)(N_Q log K + B log(1/δ))) for every (H, Q) with 0 < N_Q < ∞; O((D log⁴K/ε)(log K + log(1/δ))) for every Q if Π_{x ∈ S} H(x) ⊆ H\|_S for all Natarajan-shattered S |
| This folder, separation | one class H and two query families that differ in a single set, with refinement profiles within a factor 2 and query dimensions within a factor 3: m_Q > D²/(128 ε log₂²K) and m_Q′ = O(D log K log(1/δ)/ε), with log K = Θ(log²D) |

**Theorem A (upper bound).** Let K ≥ 2 and 0 < N_Q(H) < ∞. For all ε, δ ∈ (0, 1/2),

m_Q(H; ε, δ) = O((log³K/ε)(N_Q(H) log K + B log(1/δ))), B = max_x b_Q(x) ≤ N_Q(H),

with a universal constant.

If D = D_Q(H) is finite, then B = O(D log K) and N_Q(H) = O(D² log K), so this bound is at most a factor O(log K) above the general bound of [660] for all ε, δ. It can be much smaller: if one instance carries a product factor with K labels and n others carry a factor with 2 labels, all with singleton queries, then N_Q ≤ K + n.

**Corollary B (arbitrary Q, linear in D).** Suppose that Π_{x ∈ S} H(x) ⊆ H|_S for every Natarajan-shattered S, and 0 < D_Q(H) < ∞. Then N_Q(H) ≤ (1 + ln K) D_Q(H), and for **every** query family Q and all ε, δ ∈ (0, 1/2)

m_Q(H; ε, δ) = O((D_Q(H) log⁴K/ε)(log K + log(1/δ))).

If (H, Q) is non-trivial in the sense of [660], this is tight for ε, δ ≤ 1/8 up to factors polylogarithmic in K and 1/δ. The hypothesis on H holds for

- all product classes;
- on an infinite X, the class of all functions X → Y with at most n values different from a fixed label 0. With n ≥ 2 and R = max_{C ⊆ Y} ρ_Q(C) < ∞, here D_Q(H) = nR and m_Q(H; ε, δ) is of order nR/ε for ε, δ ≤ 1/8, up to factors polylogarithmic in K and 1/δ; the general bound of [660] gives the order n²R²/ε.

For singleton queries, Theorem 9 of [722] gives an upper bound linear in D_Q(H) for every class, with fewer logarithmic factors. Theorem 5 of [722] shows, also for singleton queries, that a product of label width and log(1/δ) can be necessary for some classes in a range of δ; the class used there does not satisfy the hypothesis of Corollary B. Whether the factor log(1/δ) in Corollary B can be made additive is not decided here.

**Remark (N_Q and D_Q).** Without the hypothesis of Corollary B, N_Q can exceed D_Q. For singleton queries and the class with h(x_i) ∈ {(a, 0), (a, 1)}, i ≤ n, with a common a ∈ {1, …, M}, one has D_Q = max{2M − 1, n} and N_Q = nM. The affine multiplexer of [722, Section 5.1] is a relative of this example: it also has a common group index and one bit per instance, its dimension is 2n − 1, and N_Q ≥ n².

**Theorem C (one additional query set).** For every prime q ≥ 523 there are finite X, Y, a class H ⊂ Y^X, a family Q ⊂ 2^Y that separates the points of Y, and one further set A ⊂ Y such that, with Q′ = Q ∪ {A}, D = D_Q(H) and K = |Y|:

1. for all C ⊆ Y and t ≥ 0: c_Q(C, t) ≤ c_{Q′}(C, t) ≤ 2c_Q(C, t); hence ρ_{Q′}(C) ≤ ρ_Q(C) ≤ 3ρ_{Q′}(C) and τ_{Q′}(C) ≤ τ_Q(C) ≤ 2τ_{Q′}(C) + 1;
2. D = Θ(q log²q), D/3 ≤ D_{Q′}(H) ≤ D, log K = Θ(log²q), and (H, Q), (H, Q′) are both non-trivial;
3. m_Q(H; ε, δ) > D²/(128 ε log₂²K) for all ε ≤ 1/8, δ ≤ 1/2;
4. m_{Q′}(H; ε, δ) = O(D log K · log(1/δ)/ε) for all ε, δ ∈ (0, 1/2).

**Parameters and sample complexity.** For singleton queries, Corollary 8 of [722] already shows that no function of the anchored dimension, the bandit DS dimension, the label width, ε and δ alone determines the sample complexity: for two classes with the same parameters, at ε = 1/16 and δ = 2^(−n/4−2), for n ≥ 16 divisible by four, such a function is off by a factor of at least c√n on one of them. Corollary D is a complementary statement for general query families: the class H is the same on both sides, δ = 1/8 is fixed, and the functional may depend on H and on the whole refinement profile, provided it is stable. Neither statement contains the other.

Call a functional Φ, which assigns a number Φ(H, c) ≥ 0 to a class H and the refinement profile c of a query family that separates the points of Y, *stable* if Φ(H, c) ≤ L·Φ(H, c′) for all such profiles with c ≤ c′ ≤ 2c pointwise, where L is polylogarithmic in K.

**Corollary D.** Let Φ be stable and P polylogarithmic in K. Then there are a class H and a family Q that separates the points of Y for which Φ(H, c_Q)/(Pε) ≤ m_Q(H; ε, 1/8) ≤ P·Φ(H, c_Q)/ε fails at ε = 1/8. In words: no stable functional of (H, refinement profile) characterizes m_Q up to factors polylogarithmic in K.

Stable functionals include D_Q, the variants of D_Q that are non-decreasing in the values ρ_Q(C) and grow by at most a constant factor when these are multiplied by 3, the analogous variants with τ_Q in place of ρ_Q that grow by at most a factor polylogarithmic in K when these values are multiplied by ⌈log₂K⌉ + 1, and, up to a factor O(log K), N_Q. Corollary D does not concern functionals that are not stable, or data on single instances that the cell counts do not determine. In the example of Theorem C the gap comes from how one query acts on several instances jointly: the answers to the set A at different instances are bits of one common secret, and together they reveal it.

To our knowledge, Theorem A and Corollary B for general query families, Theorem C and Corollary D are new.

## Proof

See [proof.md](proof.md).

## Status and checks

Proof.paper: complete written proof (Theorem A, Corollary B, Theorem C, Corollary D). No part is formalized in Lean. Constants and powers of log K are not optimized. The proofs use the list-halving learner, the bound on the VC dimension of the response class and the lower bounds of [660] as stated there. Exact computations confirm item 1 of Theorem C for 295 random separating families with 4 to 7 labels and random sets A (all C and t), and its bounds on ρ and τ on 214 label sets of a small version of the construction with 18 labels; the values of D_Q and N_Q in the remark for (n, M) = (2, 2), (2, 3), (3, 2) over all witnesses; and the numerical conditions on the parameters of Theorem C for all primes from 523 to 20000. The learner of item 4 and the lower bound of item 3 were not simulated.
