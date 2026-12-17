# Quantum polynomial factoring over finite fields below exponent 4/3, conditional on a divisor hypothesis

Date: 2026-12-14

## Problem

Factor a monic polynomial f ∈ F_q[x] of degree n into irreducibles. Squarefree factorization and equal-degree factorization take n^{1+o(1)} poly(log q) bit operations, so the cost is set by distinct-degree factorization (DDF). Classically the best exponent is 3/2 [3]. The quantum algorithm of [1] runs in expected n^{1+o(1)} poly(log q) for all but a negligible fraction of inputs and in n^{4/3+o(1)} poly(log q) in the worst case.

## Results

**Theorem 1 (reduction).** Let 0 ≤ γ ≤ 1/2. Suppose a classical algorithm, given a monic squarefree f of degree n and t ≤ n, outputs a factor g | f that contains every irreducible factor of f of degree at most t, together with the DDF of g, in time n^{1+o(1)}·t^γ·poly(log q). Then there is a randomized quantum algorithm that factors every polynomial of degree n over F_q in expected

  n^{1 + γ/(1+γ) + o(1)} · poly(log q)

bit operations, and keeps the expected n^{1+o(1)} poly(log q) bound of [1] for all but a negligible fraction of inputs. A randomized small-degree algorithm is allowed if its output can be checked within the same time, so that it can be repeated until the check passes (this holds for [3] and for [2, Theorem 4.8]).

With γ = 1/2, given by the baby-step giant-step method of [3], this is the n^{4/3} bound of [1].

**Divisor Hypothesis D(α, β).** For every sufficiently large t there are sets S, T of positive integers with the following properties. Every integer in [1, t] divides a nonzero difference s − s' with s ∈ S, s' ∈ T. Every element is at most exp(t^{α+o(1)}). S = S_1 + ... + S_c and T = T_1 + ... + T_{c'} with c, c' ≤ t^{o(1)} arithmetic progressions S_i, T_j, and ∏|S_i|, ∏|T_j| ≤ t^{β+o(1)}. The progressions (first term, difference, length) can be computed in n^{1+o(1)} time for t ≤ n. This is the Strong (α, β)-Divisor Conjecture of [2, Conjecture 3.3], in a uniform form required for all sufficiently large t, which makes it stronger than the form stated in [2] for infinitely many n.

**Corollary 2.** Under D(α, β), with γ = max(α, β), polynomials of degree n over F_q factor on a quantum computer in expected n^{1 + γ/(1+γ) + o(1)} poly(log q) bit operations, in the worst case. This is below n^{4/3} whenever max(α, β) < 1/2, the same range in which [2] gives a classical exponent below 3/2. At α = β = 1/3 the bound is n^{5/4+o(1)} poly(log q), against the classical n^{4/3+o(1)} poly(log q) that [2] obtains under the same hypothesis.

| | Previous best bound | Here |
|---|---|---|
| Quantum, worst case, unconditional | n^{4/3+o(1)} poly(log q) [1] | same (Theorem 1, γ = 1/2) |
| Quantum, worst case, under D(α, β) | n^{4/3+o(1)} poly(log q), implied by [1] | n^{1+γ/(1+γ)+o(1)} poly(log q), γ = max(α, β) |
| Quantum, worst case, under D(1/3, 1/3) | n^{4/3+o(1)} poly(log q), implied by [1] | n^{5/4+o(1)} poly(log q) |
| Classical, under D(α, β) | n^{1+γ+o(1)} poly(log q) [2] | |

## Algorithm

1. **Small degrees, classically.** Run the given algorithm with parameter t. Under D(α, β) it comes from [2]: the polynomials x^{q^s} − x^{q^{s'}} (s ∈ S, s' ∈ T) are ordered as in [2, Eq. (1)]. Compute g = gcd(f, ∏ (x^{q^s} − x^{q^{s'}}) mod f), the product over all pairs with s ≠ s', as one interval product [2, Lemma 4.2, Lemma 4.3]. Pairs with s = s' are left out: in the multipoint step of [2, Lemma 4.3], at a point x^{q^s} with s ∈ T the derivative of p(Z) = ∏(Z − x^{q^{s'}}) is evaluated in place of p, since p(Z) = (Z − x^{q^s})·p_s(Z) gives p′(x^{q^s}) = p_s(x^{q^s}) over any commutative ring. Then split g by the recursive splitting of [2, Theorem 2.1] with [2, Theorem 4.8] at the leaves. The costs in these statements depend only on |S|, |T| and the magnitude of the elements, so sets for range t give time n^{1+o(1)} t^{max(α,β)} poly(log q). Every irreducible factor of degree at most t divides some s − s', so it lies in g.
2. **Large degrees, quantumly.** The rest f̃ = f/g has only irreducible factors of degree greater than t, so it has r < n/t of them. The order of the Frobenius map of F_q[x]/(f̃), and of each of its powers, divides the least common multiple of the factor degrees, which is at most n^r. Run the DDF of [1, Algorithm 3]. In place of [1, Algorithm 2], call the order finding of [1, Algorithm 1] directly with ℓ = ⌈(n/t) log₂ n⌉ + 1 bits. A call on a factor of degree m costs ℓ·m^{1+o(1)} poly(log q). The factors at one level of the recursion are disjoint, and the recursion has depth O(log n) [1, Lemma 7], so step 2 costs n^{2+o(1)}/t · poly(log q). The power sequences [1, Proposition 8] and the factorization of the order [1, Proposition 9] stay within the same bound.
3. **Balance.** The total is n^{1+o(1)}(t^γ + n/t) poly(log q). Take t = n^{1/(1+γ)}. To keep the average case of [1], first run [1, Algorithm 1] with ℓ = log² n, repeat it a constant number of times on a random failure, and fall back to steps 1 and 2 only when the order exceeds 2^ℓ. Equal-degree factorization finishes, and the squarefree part is handled as in [1].

## Lean

The folder `lean/` (library `PolyFactor`, Lean 4 with Mathlib) checks the following with the standard axioms only; `axioms.txt` lists them.

- `length_le_div`, `lcmList_le_pow`, `lcmList_lt_two_pow`: a polynomial whose irreducible factors all have degree greater than t, of total degree at most n, has at most n/t factors, and the least common multiple of the degrees is at most n^r and below 2^ℓ with ℓ = (n/t)(log₂ n + 1) + 1, so ℓ bits suffice for order finding.
- `algCost_le` (Theorem 1, cost): the total cost of the algorithm in a cost model in which small-degree extraction, order finding [1, Algorithm 1, Proposition 8] and the factorization of the order [1, Proposition 9] enter as named hypotheses, and the recursion is a list of at most D levels of disjoint nodes [1, Lemma 7]; `level_length_le` and `level_cost_le` bound one level.
- `balance_left`, `balance_right`, `exponent_lt_four_thirds`, `exponent_half`, `exponent_third`, `exponent_three_eighths`: the choice t = n^{1/(1+γ)} and the exponents 4/3, 5/4, 14/11; the exponent is below 4/3 exactly when γ < 1/2.
- `DivisorCover`, `divisorCover_factorial`, `not_divisorCover_same`: the covering condition of D(α, β) with nonzero differences is satisfiable, and with equal one-element sets it fails.
The module `lean/PolyFactorMain.lean` (library `PolyFactorMain`) proves the correctness of the reduction and the total cost:

- `few_factors`, `frobenius_order_dvd_lcm`, `small_factor_divides`: a squarefree monic f over a finite field all of whose irreducible factors have degree greater than t has at most deg f / t of them; the Frobenius order of every element of K[X]/(f) divides the lcm of the degrees; and if g is irreducible of degree dividing s − s', then g divides x^{q^s} − x^{q^{s'}} for the corresponding powers.
- `smallPart_dvd`, `small_factor_in_smallPart`, `rest_correct`, `reduction_correct`: if the covering condition `DivisorCover` holds for S and T, the small part g of f (built from S and T) contains every irreducible factor of degree at most t, and the rest h = f / g is monic and squarefree with all irreducible factors of degree greater than t, at most n/t of them, and a ^ (q ^ L) = a on K[X]/(h) for some 0 < L < 2^ℓ with ℓ = ell n t, so ℓ bits suffice for order finding.
- `total_cost`: with t = ⌈n^{1/(1+γ)}⌉ and at most ⌊log₂ n⌋ + 1 levels, the cost is at most λ(n) · n^{1+γ/(1+γ)} · (C_x 2^γ + C_o + C_f) (⌊log₂ n⌋ + 2)², under the three cost hypotheses `ExtractionBound`, `OrderFindingBound` and `FactorBound`.
- `theorem1`: correctness and cost together.
- `PolyFactorFix`: the cost statements with a per-n order-finding cost `OrderFindingBoundN` (`orderFindingBoundN_of_old`, `orderFindingBoundN_not_old`: no monotonicity of `lam` is needed), `level_cost_leN`, `algCost_leN`, `total_costN`, `theorem1N` and `theorem1_of_N`; non-vacuity `theorem1N_content`, `rest_correct_content_rest'` (the conclusion of `rest_correct` for a concrete instance) and `theorem1N_cost_needs_extraction`.
- Non-vacuity: `theorem1_cost_content` (an explicit instance of all hypotheses with n = 4, t = 2), `rest_correct_content_small`, `rest_correct_content_rest` and `smallPart_content` (instances of the correctness statements with a nontrivial small part and a nontrivial rest), `few_factors_needs_hbig` (the degree condition cannot be dropped).
- Non-vacuity: `hyps_hold` (the cost hypotheses hold for concrete cost functions), `validLevel_exists` (a valid level exists), `cost_bound_nontrivial` (n^{5/4} < n^{4/3} for n > 1).

- Modules `U05T1_Depth`, `U05T1_Cost`, `U05T1_Main`, `U05T1_Content` (`theorem1_tree`, `sum_degs_eq`): the recursion tree of the distinct-degree stage. A node carries the order of a power of the Frobenius map and the list of irreducible degrees; a child either keeps s and drops every prime exponent of the order, or at least doubles s. The depth is at most 2 log₂ n and the levels are valid levels (`PolyFactor.ValidLevel`). Each node costs order finding, the factorization of the order and one gcd per prime divisor of the order plus two, at most ℓ prime divisors. For every well-formed tree whose root lists the degrees of the rest h, the total cost (squarefree stage, extraction, the recursion, the equal-degree stage) is at most λ(n) · n^{1+γ/(1+γ)} · B with B polylogarithmic, under the named cost hypotheses `GcdBound`, `SquarefreeBound`, `EqualDegreeBound`. Non-vacuity: a concrete well-formed tree, a chain violating the step condition that is deeper than the bound, and a cost exceeding the bound once the gcd hypothesis is dropped. The step relation is part of the well-formedness predicate and is not derived from an executable model of the algorithm; the case with no factor above t is the extraction cost alone.
- `lean/Units/T02_Cost_depth_constant` (the total cost with a depth constant) and `lean/Units/T03_Ell_real` (the number of bits ℓ for order finding as in Section 2).


## Scope

- `PolyFactorCorrect`: correctness of the recursion of Theorem 1 as a theorem (`factorAlg_correct`: for a squarefree f the returned factors are pairwise coprime irreducible polynomials whose product is f; `factor_correct_and_cost`: correctness and the cost bound in one statement, with the number of levels of the recursion as a hypothesis `hdepth`), from the correctness forms of the four subroutines (extraction of the small part, order finding, factorization of the order, equal-degree factorization), which exist over every finite field (`exists_subroutines`); with the instance `factor_correct_and_cost_content` and the failure case `factorAlg_needs_squarefree`. The bound on the number of levels of the recursion tree is taken from [1, Lemma 7] and not shown to apply to this recursion; the cost of the gcd computations and of the equal-degree factorization is not in the cost model, and randomization is not modelled.
- Lean: the correctness of the reduction, the cost model and the counting steps above. The correctness and cost of the cited subroutines are taken from [1], [2], [3].
- Scope of the Lean cost statement: it is the deterministic bookkeeping bound for abstract cost functions that satisfy the cited cost hypotheses (the number of levels is not derived from the factorization of the input polynomial); the quantum model, expected time, the average case and the poly(log q) factors, and `lam = n^{o(1)}` are not part of the Lean statement. The hypothesis `DivisorCover` is the covering clause of D(α, β) only, and the size and structure clauses enter through the separate cost hypothesis `ExtractionBound`. `OrderFindingBound` is stated for all n ≥ m with an order-finding cost independent of n. The sets S, T of `PolyFactorMain` may contain 0.
- Assuming: [1, Algorithm 1, Algorithm 3, Lemma 7, Propositions 8 and 9], [2, Lemma 4.2, Lemma 4.3, Theorem 2.1, Theorem 4.8], [3] for γ = 1/2, and D(α, β) for Corollary 2.
- D(α, β) is a hypothesis. The version of [2] in which S − T is replaced by a single arithmetic progression of length t^{2β} is false for α < 1/2 and β < 3/8, in particular at (1/3, 1/3) [4]. The sumset form used here is not covered by [4]. A single progression of positive integers of length t^{3/4+o(1)} with elements at most exp(t^{3/8+o(1)}) is not excluded by [4]; through [2, Proposition 3.4], with S and T shifted by a common constant so that all elements are positive, it would give D(3/8, 3/8) and the exponent 14/11.
- Bit operations; F_q is given as F_p[y]/(h(y)); modular composition in n^{1+o(1)} poly(log q) time [3].

Modules `lean/U05C2_*` (Lean: cost model with named primitive costs): Corollary 2 under the divisor hypothesis `D(α, β)` (`U05C2_Defs`, `DivisorHyp`), with `γ = max α β`: the expected number of bit operations for degree n ≥ 2 over a field with q elements is at most `n^(1 + γ/(1+γ) + ε(n)) (log₂ q + 2)^C0` with ε(n) → 0 and C0 independent of q, n and the input (`U05C2_Main`). The primitives are named hypotheses on the costs of arithmetic, Frobenius powers, multipoint evaluation, distinct-degree factoring, order computation, the step bound, the factoring of the order, squarefree and equal-degree factoring and the fallback (`ArithBound`, `FrobPowerBound`, `MultipointBound`, `DdfBound`, `OrderBound`, `StepBound`, `FactorOrderBound`, `SqEdfBound`, `FallbackBound`). The modules `U05C2_Levels`, `U05C2_Stages`, `U05C2_Cost`, `U05C2_Sizes`, `U05C2_Final1` to `U05C2_Final3` and `U05C2_Asymp` compute the cost over the levels of the recursive splitting at `t = ⌈n^(1/(1+γ))⌉`; `U05C2_Correct` covers the composition and `U05C2_Content` gives a satisfiable instance.

Modules `lean/U05CM_*` (Lean: cost model with named primitive costs): Theorem 1 (expected cost of the plain and capped recursions, and the typical cost on all coefficient vectors outside the exceptional set, `U05CM_Main.theorem1`) and Corollary 2 under the uniform strong divisor hypothesis (`U05CM_Main.corollary2`), with the shape distribution and random centres (`U05CM_Average`, `U05CM_RandomCentres`), the branching bound (`U05CM_Branching`), the per-trial success probability and its cap (`U05CM_Cost`), the levels of the recursion (`U05CM_Levels`) and a satisfiable instance (`U05CM_Content`). The primitives are named hypotheses: small-degree extraction with a check [3] and [2, Theorem 4.8]; polynomial arithmetic [3]; squarefree and equal-degree factorization [1, Theorem 1]; order finding [1, Algorithm 1, Proposition 2] and power sequences and splitting [1, Algorithm 3, Lemma 7, Proposition 8, Theorem 10]; the shape distribution [1, Theorem 4]; the uniform strong divisor hypothesis [2, Conjecture 3.3]; Frobenius powers, multipoint evaluation and leaf factorization [2, Proposition 1.2, Lemma 4.3, Theorem 4.8]; smooth integer factorization [1, Proposition 9] and classical factorization for bounded degree.

## References

1. J. Doliskani. Toward an optimal quantum algorithm for polynomial factorization over finite fields. Quantum Information and Computation 19 (2019). arXiv:1807.09675.
2. C. Umans, S. Wang. A number-theoretic conjecture implying faster algorithms for polynomial factorization and integer factorization. ISAAC, LIPIcs. arXiv:2511.10851.
3. K. S. Kedlaya, C. Umans. Fast polynomial factorization and modular composition. SIAM Journal on Computing 40(6) (2011).
4. X. He, A. Sahai. Refuting a conjecture of Umans and Wang on arithmetic-progression divisor covers. arXiv:2608.06681 (2026).

## Use of AI

The results, proofs and text were produced with Claude Opus 5.5.
