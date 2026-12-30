# Prophet inequality with three variables in free order: the best ratio is 4/5

_28 December 2026_

Limits: the main results are for horizon n = 3. For larger n the page gives an exact finite reduction and a merging inequality, but no exact constant; C₄ is open. One step of the lower bound 4/5, an inequality in at most seven real parameters (Lemma 4 in [proof.md](proof.md)), is verified by a computer in exact rational arithmetic, without floating-point numbers or rounding. Two separately written interval programs with outward rounding confirm it as a cross-check. Theorem 6 also uses a computer verification in exact rational arithmetic (Lemma 8 in [proof.md](proof.md)). There is no Lean proof. The bounds for rules with samples hold for order-only rules, which use only labels and the relative order of the values, and they leave a gap for one and for two samples.

**Model.** Three independent nonnegative random variables X₁, X₂, X₃ satisfy 0 < E max < ∞; atoms are allowed, and nothing else is assumed. A player fixes an order of the three variables before any value is seen, then sees the values one by one in this order, accepts at most one, and decides at once. The ratio is E[accepted value]/E[max].

- **Known laws.** The player knows the three laws, chooses the order with this knowledge and stops optimally. Let C₃ be the infimum over all triples of laws of the best ratio.
- **k samples.** The laws are unknown, and the player has k independent samples of each variable. The order may depend on the samples and on private randomness, and the expectation includes both. A rule is **order-only** if all its decisions depend only on the labels and on the relative order of the values seen; ties are broken by independent uniform marks. Let R₃(k) be the best ratio that an order-only rule guarantees for all triples of laws.

## Result

| Quantity, n = 3 | Previous best bound | This folder | Status |
|---|---|---|---|
| C₃, known laws | at most 4/5 [702, 703]; at least about 0.7458 for all laws [701]; at least 4/5 if every law has two points [702] | C₃ = 4/5 for all laws | Proof.paper, computer-assisted with exact rational certificates (Lemma 4) |
| R₃(1), one sample per variable | at least about 0.704, from a rule for random order [700]; at most 7/9, from the [two-variable page](../prophet-inequality-samples-two-variables/) | 92/125 = 0.736 ≤ R₃(1) ≤ 0.7393 | Proof.paper, exact rational certificates |
| R₃(2), two samples per variable | at least about 0.704, by ignoring one sample [700]; at most 0.799994, from the [two-variable page](../prophet-inequality-samples-two-variables/) | 387/500 = 0.774 ≤ R₃(2) ≤ 0.7939 | Proof.paper, exact rational certificates |

| Quantity, known laws, n > 3 | Previous best bound | This folder | Status |
|---|---|---|---|
| Cₙ as a finite problem | not stated in the references read | 1/Cₙ is the maximum of an explicit function of 2ⁿ − 2 parameters, for every n | Proof.paper |
| C₅ | at most about 0.790541 [773] | not treated here | known |
| C₆ | at most about 0.783336 [773] | not treated here | known |

**Theorem 1 (known laws).** For all independent nonnegative X₁, X₂, X₃ with known laws and 0 < E max(X₁, X₂, X₃) < ∞, some fixed inspection order, chosen with knowledge of the laws, with optimal stopping along it has expected reward at least (4/5) E max(X₁, X₂, X₃). The constant 4/5 cannot be replaced by a larger one. So C₃ = 4/5, the same value as for two variables [701, 703].

**Theorem 2 (order-only rules with samples).**

1. Some order-only rule with one sample per variable has ratio at least 92/125 for all triples of laws, and for every order-only rule with one sample per variable the worst-case ratio is at most 0.7393.
2. Some order-only rule with two samples per variable has ratio at least 387/500 for all triples of laws, and for every order-only rule with two samples per variable the worst-case ratio is at most 0.7939.

For two variables the corresponding values are 7/9 for one sample and at least 0.798 for two samples ([prophet-inequality-samples-two-variables](../prophet-inequality-samples-two-variables/)). So the third variable costs nothing when the laws are known, but it strictly lowers the best order-only ratio with one or two samples.

### More than three variables

Let Cₙ be the infimum over all laws of n independent nonnegative variables of the best ratio for known laws.

**Theorem 3 (exact finite reduction).** For every n ≥ 2, 1/Cₙ is the maximum of an explicit function E(v) over all monotone set functions v on the subsets of {1, …, n} with v(∅) = 0 and v({1, …, n}) = 1. These are 2ⁿ − 2 real parameters, 6 for n = 3 and 14 for n = 4. In a worst case each variable takes only the value 0, the best order values of sets of other variables, and one rare huge value. This worst case is a limit of finite laws, in which the huge value tends to infinity.

**Theorem 4 (merging).** Replacing two variables i and j by one variable that stands for "i, then j" gives no order value above the best one and, in the normalized form of [proof.md](proof.md), lowers E max by at most an explicit term Bᵢⱼ. With C₃ = 4/5 (Theorem 1) as a premise this gives, with V the best order value:

1. For n = 4 the ratio is at least 4/5 if one variable takes only the value 0 and values at least V and another variable never exceeds V.
2. For every n ≥ 3 the ratio is at least 4/5 if n − 2 of the variables take only the values 0 and V.

**Theorem 5 (one unbounded variable).** Let n ≥ 2 and let V be the best order value. If all variables except one are at most V almost surely, then V ≥ (4/5) E max. So a family of laws with ratio below 4/5, for any n, has at least two variables that exceed V with positive probability. In particular the ratio is at least 4/5 whenever the expectation of some variable equals V. The proof is short and is given in [proof.md](proof.md), Section 7.3. We have not seen this statement in the references we know; it is close to the two-point case of [702] but does not follow from it.

**Theorem 6 (one mean close to the best order value).** Let 2 ≤ n ≤ 4 and let V be the best order value. If E Xᵢ ≥ 0.92 V for some i, then V ≥ (4/5) E max. The proof does not use C₃ = 4/5. It reduces the statement by hand to inequalities in finitely many real parameters, which a computer then verifies in exact rational arithmetic ([proof.md](proof.md), Section 7.4). The theorem covers only a part of the laws of four variables, and this page makes no claim about the value of C₄ beyond the known bound C₄ ≤ 4/5.

**Known upper bounds for larger n.** Identical laws are a special case, so Cₙ is at most the best ratio for n identical laws. These i.i.d. constants follow from a recursion given in [773]: about 0.8012125 for n = 4, 0.7905410 for n = 5 and 0.7833350 for n = 6. So it is known that Cₙ < 4/5 from n = 5 on. For n = 4 the bound C₄ ≤ 4/5 [703] is smaller than the i.i.d. constant. The explicit i.i.d. example of [703] for n = 6 has ratio 0.790589; it is not the worst case.

**Related work for Theorems 3 and 4.** The rare huge value, called a premium, and a compactness argument for the constant appear in [773] (Lemma 3 and Proposition 6). Finite reductions indexed by subsets, for neighbouring quantities, are in [703] (Section 10.6), and a recursion over subsets for the optimal value is in [701] (Proposition 1.1). For the random-order variant, [933] (Section 3) reduces each law to a pair of a bounded part and a rare-value mass, attains the infimum, and shows that a worst case exists with at most 2^(n-1)+1 support points for each law; that argument is close in spirit to the first step of Theorem 3. The formula for E(v) in Theorem 3 is not stated in the references read. The all-n constant for the free order is also treated in [934]; neither [933] nor [934] gives an exact value for a fixed n above 2.

**What is known and what is added.** Known: the factor 4/5 for any number of variables with two-point laws, and the example that shows that 4/5 is optimal, are in [702]. The value 4/5 for two variables with arbitrary laws is in [701, 703]. The bound C₃ ≤ 4/5 follows from the case of two variables, with a third variable equal to zero, and [703] states it for every horizon n ≥ 2. For three variables with arbitrary laws, Theorem 5 of [701] gives a ratio of at least about 0.7458. An order-only rule with one sample per variable has ratio about 0.704 for three variables in random order; this is optimal in the two-sided game of [700], where the pairs of numbers are arbitrary. Over all n, the tight constant for known laws and the best order is about 0.7454403321, with a computer-assisted proof [767]; C₃ = 4/5 is a value for the fixed horizon n = 3 and lies strictly above it. A uniformly random order is allowed in free order, so R₃(1) and R₃(2) are at least about 0.704. A third variable equal to zero gives R₃(1) ≤ 7/9 and R₃(2) ≤ 0.799994 from the case of two variables. For small n, posted-price mechanisms give factors 0.7586 for n = 2 and 0.7168 for n = 3 against the optimal revenue [768], a different benchmark from the expected maximum; they are lower bounds and are not claimed to be tight. Older work from the 1980s on which inspection order is best for given laws is known to us from its abstracts only. New to our knowledge: the extension of 4/5 from two-point laws to arbitrary laws for n = 3, and the bounds for order-only rules with one and two samples for n = 3. Further results on this page: the exact finite reduction for every n (Theorem 3) and the merging inequality with its two consequences (Theorem 4). Two further classes of laws with ratio at least 4/5 are in Theorems 5 and 6.

**Idea.** Scale the variables so that the best of the six orders has value 1; the claim is then E max ≤ 5/4. The six order values and E max depend only on three monotone functions, the distribution functions read downwards from 1. The part of the laws above 1 can be replaced by one number for each variable. Chebyshev's inequality for monotone functions then bounds the integral of the product of the three functions from below by a formula in seven parameters. What remains is one explicit inequality on a bounded domain. It is strict with a margin, so a subdivision of the domain into boxes proves it. For the rules with samples, the ratio follows from Pr(reward > t) ≥ ρ Pr(max > t) for all t. This is a statement about the relative order of a few independent draws, and it is proved by writing the difference as squares plus nonnegative terms.

## Proof

See [proof.md](proof.md).

## Scope and open questions

- Older work from the 1980s on which inspection order is best for given laws is known to us from its abstracts only.
- For known laws, choosing the next variable after seeing earlier values gives nothing more than a fixed order, so Theorem 1 also holds for adaptive orders.
- For n ≥ 4 the exact constant is open here. It never increases with n. It is known to be below 4/5 from n = 5 on, by the i.i.d. constants [773].
- Whether C₄ = 4/5 is open. The value 4/5 is approached by a family in which all four variables are active, and C₄ = 4/5 is equivalent to one inequality in 14 parameters (Theorem 3).
- The two consequences of Theorem 4 cover special classes of laws only and do not determine C₄.
- By Theorem 5, a family of four laws with ratio below 4/5 must have at least two variables that exceed the best order value with positive probability.
- By Theorem 6, a family of four laws with ratio below 4/5 must have E Xᵢ < 0.92 V for every i, where V is the best order value. The range E Xᵢ < 0.92 V for all i is not covered here.
- Open here: whether three samples per variable, or any finite number, reach 4/5 for n = 3, as three samples do for n = 2.
- Open here: the best ratio for n = 3 with samples when the rule may use the magnitudes of the values.

## Status and checks

Theorem 1: Proof.paper, computer-assisted proof with exact rational certificates. The reductions and Lemmas 2 and 3 are written proofs. Lemma 4 is verified in exact rational arithmetic: 4352 cells cover the parameter domain and are divided into 328,646 boxes, on each of which the inequality is proved or no admissible point exists. Two floating-point interval programs remain as a cross-check. Theorem 2: Proof.paper, complete written proof, with exact rational certificates for its finite parts. Theorems 3 and 4: Proof.paper, complete written proofs; the consequences of Theorem 4 use C₃ = 4/5. Theorem 5: Proof.paper, complete written proof. Theorem 6: Proof.paper, computer-assisted proof with an exact rational check. The reduction is a written proof. Lemma 8 is verified by a subdivision of the parameter domain for four ranges of 1 − E Xᵢ/V, which together cover [0, 0.08]; 102,601 boxes are closed by an exact test with a polytope or with explicit multipliers. No part is formalized in Lean.

The folder [code](code/) contains the programs and data. The Python programs use the standard library and rational arithmetic only, except `local/verify_local.py`, which also needs numpy and scipy.

- `exact/`: the exact verification of Lemma 4. `bound.py` contains the bound on a box and its proof, `verify.py` divides the cells and writes the certificates, and `check_cert.py` checks them again and confirms that all 4352 cells are covered. The certificates take about 46 MB and are not included; `verify.py` writes them again in about seven minutes on one core. The commands are in [proof.md](proof.md) and in `exact/README_RUN.md`.
- `c3_bb.c` and `c3_second.cpp`: two separately written interval programs for Lemma 4, as a cross-check. They cover the parameter domain by 93,344,294 and 7,728,807 boxes, with none undecided. Their output is in `c3_bb.log` and `c3_second.log`.
- `verify_order3.py` with `cert3_k1.json` (one sample, 92/125) and `cert3_k2.json` (two samples, 387/500). It checks that the rule in the file is feasible, that 34 matrices are positive definite and that 2520 linear inequalities hold.
- `verify_upper_order3.py` with `upper3_k1.json` (7 instances) and `upper3_k2.json` (44 instances). It computes the exact maximum, over all order-only rules, of a weighted mean of normalized tail inequalities: less than 0.7393 and less than 0.7939.
- `verify_second.py`: a second, separately written exact check of all four certificate files.
- `exact.log`: output of the exact checks.
- `local/verify_local.py`: the verification of Lemma 8 for Theorem 6. Floating-point linear programming only proposes multipliers; every box is closed by an exact rational test. The full run takes about 18 minutes on one core. One of the four ranges alone takes about two minutes (`verify_local.py 1`). The output is in `local/verify_local.log`.
- `further/setfn.py`: computes the functions Tᵢ and E(v) of Theorem 3 from a set function v.
