# Quantum polynomial factoring over finite fields below exponent 4/3, conditional on a divisor hypothesis

Date: 2026-12-14

## Problem

Factor a monic polynomial f ∈ F_q[x] of degree n into irreducibles. Squarefree factorization and equal-degree factorization take n^{1+o(1)} poly(log q) bit operations, so the cost is set by distinct-degree factorization (DDF). Classically the best exponent is 3/2 [3]. The quantum algorithm of [1] runs in expected n^{1+o(1)} poly(log q) for all but a negligible fraction of inputs and in n^{4/3+o(1)} poly(log q) in the worst case.

## Results

**Theorem 1 (reduction).** Let 0 ≤ γ ≤ 1/2. Suppose a classical algorithm, given a monic squarefree f of degree n and t ≤ n, outputs a factor g | f that contains every irreducible factor of f of degree at most t, together with the DDF of g, in time n^{1+o(1)}·t^γ·poly(log q). Then there is a randomized quantum algorithm that factors every polynomial of degree n over F_q in expected

  n^{1 + γ/(1+γ) + o(1)} · poly(log q)

bit operations, and keeps the expected n^{1+o(1)} poly(log q) bound of [1] for all but a negligible fraction of inputs.

With γ = 1/2, given by the baby-step giant-step method of [3], this is the n^{4/3} bound of [1].

**Divisor Hypothesis D(α, β).** For every sufficiently large t there are sets S, T of positive integers such that every integer in [1, t] divides s − s' for some s ∈ S, s' ∈ T; |S|, |T| ≤ t^{β+o(1)}; every element is at most exp(t^{α+o(1)}); and S and T are each a sumset of at most t^{o(1)} arithmetic progressions. This is the Strong (α, β)-Divisor Conjecture of [2, Conjecture 3.3], required for all sufficiently large t.

**Corollary 2.** Under D(α, β), with γ = max(α, β), polynomials of degree n over F_q factor on a quantum computer in expected n^{1 + γ/(1+γ) + o(1)} poly(log q) bit operations, in the worst case. This is below n^{4/3} whenever max(α, β) < 1/2, the same range in which [2] gives a classical exponent below 3/2. At α = β = 1/3 the bound is n^{5/4+o(1)} poly(log q), against the classical n^{4/3+o(1)} poly(log q) that [2] obtains under the same hypothesis.

| | Previous best bound | Here |
|---|---|---|
| Quantum, worst case, unconditional | n^{4/3+o(1)} poly(log q) [1] | same (Theorem 1, γ = 1/2) |
| Quantum, worst case, under D(α, β) | n^{4/3+o(1)} poly(log q), implied by [1] | n^{1+γ/(1+γ)+o(1)} poly(log q), γ = max(α, β) |
| Quantum, worst case, under D(1/3, 1/3) | n^{4/3+o(1)} poly(log q), implied by [1] | n^{5/4+o(1)} poly(log q) |
| Classical, under D(α, β) | n^{1+γ+o(1)} poly(log q) [2] | |

## Algorithm

1. **Small degrees, classically.** Run the given algorithm with parameter t. Under D(α, β) it comes from [2]: the polynomials x^{q^s} − x^{q^{s'}} (s ∈ S, s' ∈ T) are ordered as in [2, Eq. (1)]. Compute g = gcd(f, ∏ (x^{q^s} − x^{q^{s'}}) mod f) as one interval product [2, Lemma 4.2, Lemma 4.3], then split g by the recursive splitting of [2, Theorem 2.1] with [2, Theorem 4.8] at the leaves. The costs in these statements depend only on |S|, |T| and the magnitude of the elements, so sets for range t give time n^{1+o(1)} t^{max(α,β)} poly(log q). Every irreducible factor of degree at most t divides some s − s', so it lies in g.
2. **Large degrees, quantumly.** The rest f̃ = f/g has only irreducible factors of degree greater than t, so it has r < n/t of them. The order of the Frobenius map of F_q[x]/(f̃), and of each of its powers, divides the least common multiple of the factor degrees, which is at most n^r. Run the DDF of [1, Algorithm 3]. In place of [1, Algorithm 2], call the order finding of [1, Algorithm 1] directly with ℓ = ⌈(n/t) log₂ n⌉ + 1 bits. A call on a factor of degree m costs ℓ·m^{1+o(1)} poly(log q). The factors at one level of the recursion are disjoint, and the recursion has depth O(log n) [1, Lemma 7], so step 2 costs n^{2+o(1)}/t · poly(log q). The power sequences [1, Proposition 8] and the factorization of the order [1, Proposition 9] stay within the same bound.
3. **Balance.** The total is n^{1+o(1)}(t^γ + n/t) poly(log q). Take t = n^{1/(1+γ)}. To keep the average case of [1], first run [1, Algorithm 1] with ℓ = log² n and fall back to steps 1 and 2 when it fails. Equal-degree factorization finishes, and the squarefree part is handled as in [1].

## Scope

- Claim: written proof, not formalized.
- Assuming: [1, Algorithm 1, Algorithm 3, Lemma 7, Propositions 8 and 9], [2, Lemma 4.2, Lemma 4.3, Theorem 2.1, Theorem 4.8], [3] for γ = 1/2, and D(α, β) for Corollary 2.
- D(α, β) is a hypothesis. The version of [2] in which S − T is replaced by a single arithmetic progression of length t^{2β} is false for α < 1/2 and β < 3/8, in particular at (1/3, 1/3) [4]. The sumset form used here is not covered by [4]. A single progression of length t^{3/4+o(1)} with elements at most exp(t^{3/8+o(1)}) is not excluded by [4]; through [2, Proposition 3.4] it would give D(3/8, 3/8) and the exponent 14/11.
- Bit operations; F_q is given as F_p[y]/(h(y)); modular composition in n^{1+o(1)} poly(log q) time [3].

## References

1. J. Doliskani. Toward an optimal quantum algorithm for polynomial factorization over finite fields. Quantum Information and Computation 19 (2019). arXiv:1807.09675.
2. C. Umans, S. Wang. A number-theoretic conjecture implying faster algorithms for polynomial factorization and integer factorization. ISAAC, LIPIcs. arXiv:2511.10851.
3. K. S. Kedlaya, C. Umans. Fast polynomial factorization and modular composition. SIAM Journal on Computing 40(6) (2011).
4. X. He, A. Sahai. Refuting a conjecture of Umans and Wang on arithmetic-progression divisor covers. arXiv:2608.06681 (2026).

## Use of AI

The results, proofs and text were produced with Claude Opus 5.5.
