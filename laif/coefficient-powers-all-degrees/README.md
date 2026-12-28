# Which powers of the coefficients keep polynomials real-rooted in every degree?

*28 December 2026*

**Setting.** For a polynomial f = Σ a_j X^j with all a_j > 0 and only real zeros let T_p f = Σ a_j^p X^j. Let E be the set of real p > 0 for which T_p f has only real zeros for every such f of every degree. The question which exponents work, up to a prescribed degree or in all degrees, is asked in [1, Question 38.4]. Positive integers belong to E by a classical theorem on coefficientwise products. In [2] it was shown that for each fixed degree all sufficiently large p work, with a bound that depends on the degree.

## Results

**Theorem 1.** There is an absolute constant p0 such that every real p ≥ p0 belongs to E. For these p the zeros of T_p f are distinct, in every degree.

**Proposition 2.** E is closed, and p, p' in E implies p + p' in E. So [2,∞) is contained in E if and only if [2,3] is.

**Proposition 3.** For q > 0 the following are equivalent: q is in E; for every n and every f of degree n as above, Σ_j binom(n,j) a_j^q X^j has only real zeros.

**Theorem 5.** For every f of degree n as above, T_p f has n distinct real zeros in these ranges:

| degree n | exponents |
|---|---|
| n ≤ 8 | all real p ≥ 2 |
| 9 | p ≥ 2.2441 |
| 10 | p ≥ 2.5076 |
| 11 | p ≥ 2.7362 |

**Theorem 6.** Say that p fails in degree n if T_p f does not have n distinct real zeros for some f of degree n as above. If some real p ≥ 2 fails in some degree, take the least such degree n. Then the largest failing exponent p₊ is attained by an f with d ≤ floor(n/2)+1 distinct zeros -r_i, with multiplicities m_i, and for some ρ > 0

&emsp;Σ_j (-1)^j ρ^j a_j^(p₊-1) g_(j-s) = 0 for s = 0, ..., d, where g = Π (X+r_i)^(m_i-1).

**Theorem 7.** Every integer q ≥ 3 is an interior point of E: there is δ(q) > 0 such that every real p with |p-q| ≤ δ(q) belongs to E. For these p the zeros of T_p f are distinct, in every degree. The same holds for every real q ≥ 3 with q-1 in E. So [2,∞) is contained in E if and only if E contains all p with 2 < p < 3-δ(3).

**Theorem 8.** For every real p > 2 there is a constant V with the following property. Consider the functions Σ b_k X^k = g(X)h(1/X), where g and h have the form e^(αX) Π(1+t_i X) with α ≥ 0, 0 < t_i ≤ 1 and α + Σ t_i ≤ V; they form a compact family. If Σ b_k^p X^k has no multiple zero at X = -1 for any of them, then T_p f has only simple real zeros for every f of every degree, so p belongs to E.

**Theorem 9.** There is δ(2) > 0 such that every real p with 2 ≤ p ≤ 2+δ(2) belongs to E. For 2 < p < 2+δ(2) the zeros of T_p f are distinct, in every degree. So [2,∞) is contained in E if and only if E contains all p with 2+δ(2) < p < 3-δ(3).

**Theorem 10.** Let p > 2 belong to E, and let Φ = Σ b_k X^k be a function as in Theorem 8 for which Σ b_k^p X^k has a multiple zero at X = -1. Then Φ has only finitely many distinct zeros. For p ≥ 2+ε and a given V their number is at most a constant D(ε,V). So to prove [2,∞) ⊂ E it is enough to exclude multiple zeros for functions e^(αX+β/X) Π (1+t_i X)^(m_i) with at most D(ε) different t_i, for all ε > 0 and all exponents between 2+ε and 3-δ(3).

**Theorem 11.** If f has at most two distinct zeros and degree n ≤ 14, then T_p f has n distinct real zeros for every real p ≥ 2.

**Theorem 12.** The polynomial f in Theorem 6 has a zero of multiplicity at least 3, or all its zeros are double except one simple zero (n odd) or two simple zeros (n even).

**Which exponents can fail.** In [3, Theorem 1.1] it was shown that for f = (1+X)^n the polynomial T_p f has only real zeros in every degree exactly when p = 1 or p ≥ 2. So no other exponent belongs to E, and together with Theorems 1, 7 and 9

&emsp;{1} ∪ [2, 2+δ(2)] ∪ [3-δ(3), 3+δ(3)] ∪ [4-δ(4), 4+δ(4)] ∪ ... ∪ [p0, ∞) ⊂ E ⊂ {1} ∪ [2, ∞).

| Exponents that work for all f in all degrees | before | here |
|---|---|---|
| known members of E | positive integers (classical) | also every real p ≥ p0, intervals around the integers q ≥ 3, and an interval [2, 2+δ(2)] |
| bound for large p | depends on the degree [2] | one bound for all degrees |
| all real p ≥ 2 | f = (1+X)^n [3] | every f of degree at most 8 |

## Proofs

- [`LARGE_EXPONENTS.md`](LARGE_EXPONENTS.md): Theorem 1 and Propositions 2 and 3. T_p f is evaluated at n-1 points where its signs alternate. If the local variance of the normalized coefficients is small compared with p, the largest term dominates. Otherwise the alternating sum is evaluated by a saddle point argument, uniformly in f and n.
- [`SMALL_DEGREES.md`](SMALL_DEGREES.md): Theorems 5 and 6. For Theorem 5 the normalized values at the test points decrease along the flow f(X+ε), so they are bounded below by their values for (1+X)^n.
- [`EXTREMAL.md`](EXTREMAL.md): the bound on d in Theorem 6, and Theorem 10. If a multiple zero occurs, moving the zeros of f one by one gives one linear equation for each of them. These equations say that an entire function vanishes at all t_i, and it is not identically zero. In a fixed degree the second-order terms form an alternating quadratic form, whose signature bounds the number of distinct zeros.
- [`ABOVE_TWO.md`](ABOVE_TWO.md): Theorems 7 and 8. For p > 2 the values T_p f(-e^(pλ)) have an explicit asymptotic formula where the local variance is large, uniformly in f and n, so multiple zeros can only occur where it is bounded. The formula comes from an analytic interpolation of the squares a_j². After scaling, a compact family of functions remains. For an integer q ≥ 3 no member of this family has a multiple zero, and by compactness this stays true for p near q.
- [`NEAR_TWO_1.md`](NEAR_TWO_1.md), [`NEAR_TWO_2.md`](NEAR_TWO_2.md), [`NEAR_TWO_3.md`](NEAR_TWO_3.md): Theorem 9. The formula of `ABOVE_TWO.md` is not uniform as p tends to 2. The value Δ of the second logarithmic derivative of f at the point i times the radius decides what happens. If Δ stays bounded, the scaled sums tend to transforms of increasing weights, which have only simple real zeros. If Δ is unbounded, the asymptotic formula is recovered: by comparing a_j^(p-2) with one entire function, or, if the zeros of f lie mostly on one side of the radius, by an interpolation of the a_j whose zeros are excluded by an induction on the number of factors.
- [`FEW_ZEROS.md`](FEW_ZEROS.md): Theorems 11 and 12. Theorem 11 is a proof with ball arithmetic: the parameters are the ratio of the two zeros and p, and explicit test points give the signs on each box. For Theorem 12 a sign rule for the equations at a double zero is compared with Newton's inequalities.

## Scope

p0 is effective, but the constants in the proof give only a very large number. The numbers δ(q) and V are not computed; δ(q) comes from a compactness argument, also for q = 2. The proof gives no V that works for all p > 2 at once. Whether E contains the exponents between 2+δ(2) and 3-δ(3) is open. The proof of Theorem 5 uses computer algebra: exact integer polynomials with nonnegative coefficients (`sim/cert.py`) and interval arithmetic for (1+X)^n (`sim/base.py`); both need python-flint. The proof of Theorem 11 uses ball arithmetic (`sim/two_zeros.py`). The proofs are not formalized.

Sharp exponents for degrees 5 and 6 are in [quintic-coefficient-powers](../quintic-coefficient-powers/).

## References

1. A. Khare. Matrix Analysis and Entrywise Positivity Preservers. Lecture notes, Question 38.4.
2. Y. Wang and B. Zhang. Hadamard powers of polynomials with only real zeros. Linear Algebra and its Applications 439 (2013), 3173-3176.
3. Z. Kabluchko and A. Marynych. Real-rootedness of Σ_k binom(n,k)^γ z^k and Σ_k z^k/(k!)^γ. arXiv:2611.40129, 2026.
