# A limit for snapshot estimators of streaming Max-2SAT

Written 13 Dec 2026.

The one-pass quantum streaming algorithm of [1] approximates the value of a Max-kSAT instance within ratio 0.7426 using polylog(n) qubits. It reduces the task to a statistic, the weighted snapshot, and outputs a linear combination of its coordinates. This folder shows that any estimator that only reads such a snapshot has ratio at most 0.74763, even if the snapshot is known exactly and the estimator is an arbitrary function of it. The bound also holds for a finer snapshot whose labels see each variable's partner signs.

## Snapshots

A rounding profile Θ = (ℓ0, w, I, r) of [1] fixes length weights w, a partition I of [−1, 1] into buckets, and rounding values. Each variable gets the bucket of its weighted bias, each literal gets the label (sign, bucket of its variable), and the weighted snapshot WSnap_Θ(Φ) counts clauses by length and the labels of one or two of their positions [1, Definition 2].

The *rich view* of a variable x in a 2-CNF instance lists the total weight of the unit clauses on x by sign and of the 2-clauses on x by the sign of x and the sign of the partner literal. A *rich snapshot* is defined like WSnap with the bucket replaced by any function of the rich view. The weighted bias is a function of the rich view, so every weighted snapshot is a function of a rich snapshot.

A *snapshot estimator* is a function F with F(Φ) ≤ OPT(Φ) for every instance Φ, where F(Φ) depends on Φ only through one rich snapshot of Φ. Its ratio is the infimum of F(Φ)/OPT(Φ).

**Theorem 1.** Every snapshot estimator, for every rounding profile and every labelling function, has ratio at most

c = 508818968450363/680581662537500 ≈ 0.7476237,

on Max-2SAT instances with no repeated variable in a clause.

Status: Claim. The base instance and the value of c are checked exactly by script.

## Before and after

| Problem | Previous bound | This work |
|---|---|---|
| Ratio of estimators of the weighted snapshot for streaming Max-2SAT | ratio 0.7426 from a linear function of the weighted snapshot [1] | no estimator of the weighted snapshot, or of the rich snapshot, has ratio above c ≈ 0.74763 |

## The base instance

Seven variables x0, …, x6 in three classes {x0, x1, x2}, {x3, x4, x5}, {x6}, with integer weights summing to 500000 ([`sim/instance.json`](sim/instance.json)):

| Clause | Weight | Clause | Weight |
|---|---|---|---|
| ¬x6 | 10212 | x1 ∨ x3 | 70215 |
| x0 ∨ ¬x1 | 8547 | ¬x1 ∨ ¬x3 | 73068 |
| ¬x0 ∨ x1 | 8547 | x1 ∨ ¬x4 | 2849 |
| x0 ∨ x2 | 78817 | x1 ∨ x5 | 8602 |
| ¬x0 ∨ ¬x2 | 73068 | x2 ∨ ¬x3 | 5698 |
| x0 ∨ ¬x4 | 2849 | x2 ∨ ¬x5 | 5698 |
| x4 ∨ x5 | 61613 | ¬x2 ∨ x6 | 8547 |
| ¬x4 ∨ ¬x5 | 73068 | x4 ∨ x6 | 8602 |

1. Variables in the same class have the same rich view.
2. Some assignment satisfies every clause, so OPT = 500000.
3. Round each variable of class c to true with probability r_c. The expected satisfied weight E(r) is a polynomial of degree 2 on [0, 1]^3. Its maximum is c · 500000, found exactly by solving for the critical points on every face of the cube.

## Proof of Theorem 1

Fix integers D and N, and write m for the number of clauses. The variables are the copies (v, j) with v a base variable and j ∈ [N]. Each base clause of weight w_C gives D N w_C clause copies. Every copy of a variable of class c carries D times the common rich view of class c as a multiset of stubs, each stub typed by (class, length, own sign, partner sign). An instance is a bijection between clause endpoints and stubs of matching type.

1. *Planted instance.* Match the endpoints of copies of each base clause uniformly at random to stubs of copies of the base variables of that clause. This is possible because each base variable already has the rich view of its class. The assignment (v, j) ↦ σ(v), for a satisfying assignment σ of the base instance, satisfies every clause, so OPT = m. No clause repeats a variable.
2. *Null instance.* Match the endpoints uniformly at random to stubs of the right type, with no regard for the base variable.
3. *Same snapshot.* In both instances every variable of class c has D times the rich view of class c, so it gets the same label under every labelling function. Each count of the snapshot is then fixed by the list of clause copies and the classes of their endpoints, which are the same in both instances. So F takes the same value on both. The pair of instances does not depend on the labelling function, and every rich snapshot is a function of the finest one, whose labels are the rich views themselves; so the argument also covers estimators that combine several labellings, such as mixtures or adaptive choices of the rounding.
4. *The null instance has small optimum.* Fix an assignment x and let r_c be the fraction of true variables in class c. All variables of a class carry the same stubs, so a fraction r_c of the stubs of every type of class c lies on true variables. Endpoints of different types are matched by independent uniform bijections, and two endpoints in the same pool are a uniform pair of distinct stubs, so the expected value of x is E(r) m / 500000 + O(1) ≤ c m + O(1). Clause copies have weight 1, and a transposition of two stubs changes the value by at most 2, so the concentration inequality for functions of random permutations [2, 3] gives probability at most exp(−a t² m) for a deviation above t m, with a constant a > 0. There are 2^{7N} assignments and m = Θ(D N), so with t = C/√D for a large constant C, every assignment satisfies at most (c + O(D^{−1/2})) m clauses, except with probability exponentially small in N. Clauses whose two endpoints land on the same variable arise only from a shared class, and their number Z has expectation O(D), so Z ≤ D² with probability 1 − O(1/D) by Markov's inequality. Repair each of them by exchanging one of its stubs with a stub of the same type that creates no new repetition; such stubs exist, since a pool has Θ(D N) stubs and each variable carries O(D) of them. An exchange keeps every stub type, so the snapshot is unchanged, and it changes the value of any assignment by at most 4. So some null instance without repeated variables has OPT ≤ (c + O(D^{−1/2})) m + 4D².
5. For that pair of instances, F(planted) = F(null) ≤ OPT(null) ≤ (c + O(D^{−1/2})) m + 4D² = (c + O(D^{−1/2}) + O(D/N)) OPT(planted). Letting N and then D grow proves the theorem.

## Scope

- The theorem covers every rounding profile (ℓ0, w, I, r), every bucket partition and every function of the snapshot, including the snapshot score of [1], mixtures of roundings and adaptive choices of the rounding from the snapshot. The snapshot is given exactly. A randomized estimator whose output is within ε m of a function of the snapshot gets ratio at most c + O(ε) by the same argument. The algorithm of [1] estimates a pseudo-snapshot score that is within ε m of the snapshot score [1], and its ratio is proved by bounding the snapshot score, so a proof of this form gives at most c + O(ε). Estimators that use the order of the stream beyond this are not covered.
- It does not cover statistics that label a clause by data beyond the rich views of its variables, such as the weight that each variable sends to each class of partners. On the base instance these statistics separate all seven variables.
- The instance has clauses of length at most 2, so the bound holds for Max-kSAT for every k ≥ 2.
- Not formalized: the whole proof. The checks of the base instance are exact computations in the script.

## Verification

[`sim/check_barrier.py`](sim/check_barrier.py) checks with exact integer and rational arithmetic that the rich views agree within classes, that OPT equals the total weight (all 2^7 assignments), and that the maximum of E over [0, 1]^3 is c · OPT with c < 0.74763.

## References

1. H. Wang, G. Yang. Exponential quantum space advantage for approximating Max-kSAT in the streaming setting. arXiv:2606.05366.
2. M. Talagrand. Concentration of measure and isoperimetric inequalities in product spaces. Publ. Math. IHÉS 81 (1995) 73.
3. C. McDiarmid. Concentration for independent permutations. Combin. Probab. Comput. 11 (2002) 163.
