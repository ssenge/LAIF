# Learning d-regular graph states with adaptive Pauli measurements: Ω(d^(3/2) log(n/d)/√(log d)) copies

2026-12-14

## Problem

A learner receives N copies of an unknown n-qubit graph state |G⟩, where G is a simple d-regular graph on [n], and must output G with probability at least 2/3 for every such graph. Every qubit of every copy is measured in the X, Y or Z basis. An adaptive learner may choose the setting of each copy as a function of the outcomes of all earlier copies. R_{n,d} denotes the set of simple d-regular graphs on [n].

| learner on R_{n,d} | copies |
|---|---|
| arbitrary joint measurements [1, 2] | Θ(d log n) |
| nonadaptive X/Y/Z [1, Theorem 1] | Θ(d² log n) |
| adaptive X/Y/Z, previous best lower bound | Ω(d log n) [2] |
| adaptive X/Y/Z, Corollary B | Ω(d^(3/2) log(n/d)/√(log d)) |

In [1, Section 7] the adaptive rate on R_{n,d} is left open, together with the question of whether adaptivity helps there at all. Corollary B shows that adaptive Pauli learners cannot reach the rate Θ(d log n) of arbitrary measurements on R_{n,d}.

## Results

For a setting of one copy, let W be the set of qubits measured in X or Y, and let Λ be the diagonal 0/1 matrix with Λ_vv = 1 when v is measured in Y. The other qubits are measured in Z. By [1, Lemma 4], the outcome is then uniform on an affine subspace of F₂ⁿ of dimension n − nul(A_G[W, W] + Λ), where A_G is the adjacency matrix and the nullity is taken over F₂.

**Theorem A.** Let G be uniform on R_{n,d}, with nd even, 11 ≤ d and d = o(n^(1/2)). Let c_d = 2 ln 18 + 2 + ln d and s* = ⌈n √(c_d/d)⌉ + 1. Then for all large enough n, with probability at least 1 − e^(−n),

max over W ⊆ [n] and diagonal Λ of nul(A_G[W, W] + Λ) ≤ s*.

So the maximum is O(n √(log d / d)).

**Corollary B.** In the range of Theorem A, for large enough n, every adaptive X/Y/Z learner that identifies every G ∈ R_{n,d} with probability at least 2/3 uses

N ≥ log₂((2/3 − e^(−n)) |R_{n,d}|) / (s* − 1),   ln|R_{n,d}| ≥ (nd/2) ln((n−1)/d) − n ln(3√d) − ln 2,

copies, so N = Ω(d^(3/2) log(n/d)/√(log d)). Counting alone gives the same expression with n in place of s* − 1. For large n the gain over counting is the factor n/(s* − 1) → √(d/c_d), which is 2.3 at d = 64, 4.4 at d = 256 and 8.3 at d = 1024.

For d = Θ(log n), Corollary B gives Ω(log^(5/2) n/√(log log n)), against Θ(log³ n) for nonadaptive learners [1].

## Proofs

**A fact on symmetric matrices.** Over any field, a symmetric matrix M of rank R has a nonsingular principal submatrix M[B, B] with |B| = R, and M = M[:, B] M[B, B]⁻¹ M[B, :]. Let B index a basis of the row space. Then M = C M[B, :] for some C, so by symmetry M = M[:, B] Cᵀ, hence M[B, :] = M[B, B] Cᵀ and M[B, B] has rank R.

**Proof of Theorem A.** First let G be drawn from G(n, p) with p = d/(n − 1) ≤ 1/2. Suppose nul(A_G[W, W] + Λ) ≥ s. Take B ⊆ W as in the fact above, applied to M = A_G[W, W] + Λ, and a set S ⊆ W ∖ B of size s. The off-diagonal part of A_G[S, S] is then the off-diagonal part of A_G[S, B] M[B, B]⁻¹ A_G[B, S]. This is a graph F on S that depends only on the pairs of vertices that meet B and on Λ restricted to B. The pairs inside S are disjoint from these, so conditioned on them, the pairs inside S are independent Bernoulli(p) and P(G[S] = F) ≤ (1 − p)^C(s,2). There are at most 3ⁿ choices of B with Λ restricted to B, and at most C(n, s) choices of S, so

P_{G(n,p)}(max nul ≥ s) ≤ 3ⁿ C(n, s) (1 − p)^C(s,2).

Conditioned on being d-regular, G(n, p) is uniform on R_{n,d}. By the enumeration of [3], P_{G(n,p)}(G is d-regular) ≥ (3√d)^(−n)/2 for large n. Hence the probability under the uniform law on R_{n,d} is at most 2 · 3ⁿ C(n, s) (3√d)ⁿ e^(−p s(s−1)/2), which is at most e^(−n) for s = s*. The same enumeration gives the stated lower bound on ln|R_{n,d}|, since ln|R_{n,d}| = ln P(d-regular) + (nd/2) ln(1/p) + (C(n,2) − nd/2) ln(1/(1 − p)).

**Proof of Corollary B.** Call G good if every nullity nul(A_G[W, W] + Λ) is below s*. By [1, Lemma 4], for a good G every outcome of one copy in any setting has probability at most 2^(s*−1−n). Fix the coins of the learner, so that it is a decision tree with N levels whose branches are labelled by outcomes in F₂ⁿ. Summing the success probability over the good graphs, level by level, gives at most (2^(s*−1−n) · 2ⁿ)^N = 2^((s*−1)N), since each leaf outputs one graph. Averaging over the coins, and counting the graphs that are not good (at most e^(−n)|R_{n,d}| by Theorem A) with success probability 1, gives (2/3)|R_{n,d}| ≤ 2^((s*−1)N) + e^(−n)|R_{n,d}|.

## Scope

- The learner adapts between copies. Within one copy, every qubit is measured in a basis fixed before that copy is measured.
- Exact recovery of G is required.
- The enumeration of d-regular graphs in [3] enters as a classical result, valid for d = o(n^(1/2)), so both statements hold for large n.
- The constant in Theorem A is not optimized. The largest nullities found by local search on random d-regular graphs (n = 120, d = 3 to 8) do not exceed the independence number, which is of order n log d/d.

## Lean

The library `GsAdaptive` (folder `lean/`) proves Theorem A, Corollary B and the lower bound on |R_{n,d}| with the standard axioms only (`lean/axioms.txt`). Two results of other work enter as named hypotheses:

- `RegEnumBound n d`: G(n, p) with p = d/(n − 1) is d-regular with probability at least (3√d)^(−n)/2, the consequence of the enumeration in [3] used above.
- `PauliOutcomeBound K`: every outcome of one copy in the setting (W, Λ) has probability at most 2^(nul(A_G[W, W] + Λ))/2ⁿ, from [1, Lemma 4].

Modules:

- `Fact1.lean`: the fact on symmetric matrices over any field (`exists_principal_isUnit`, `entry_eq`).
- `Gnp.lean`: the weight of G(n, p) and the bound (1 − p)^|I| for an event whose coordinates in I are determined by the others (`wt_determined`).
- `Count.lean`: the reconstruction of A_G[S, S] from the pairs that meet B (`mem_event_of_nul`) and P_{G(n,p)}(max nul ≥ s) ≤ 3ⁿ C(n, s) (1 − p)^C(s,2) (`gnp_nul_bound`).
- `Scalars.lean`: the bound 2 · 3ⁿ C(n, s) (3√d)ⁿ (1 − p)^C(s,2) ≤ e^(−n) for s ≥ n √(c_d/d) + 1 (`failure_bound`).
- `Learner.lean`: adaptive strategies as decision trees and the bound a |R| ≤ (c |O|)^N + |R ∖ good| for mixtures of strategies (`learner_bound`).
- `Main.lean`: equal G(n, p) weight of all d-regular graphs, the transfer to the uniform law, `theoremA`, `corollaryB` and `card_regGraphs_lower`.

Non-vacuity: `regEnumBound_five_two` shows that all hypotheses of `theoremA` hold at n = 5, d = 2 (a single 5-cycle carries enough weight), `pauliOutcomeBound_uniform` gives a kernel satisfying `PauliOutcomeBound`, `learner_bound_content` shows that the learner bound is attained, and `sstar_lt_content` shows s* < n at d = 100, n = 201. The asymptotic range d = o(n^(1/2)) of [3] is not formalized: the Lean statements hold for every n and d at which `RegEnumBound n d` holds.

## Simulations

- `sim/fact1_check.py`: checks the fact on symmetric matrices over F₂, including the reconstruction formula, on 300 random symmetric matrices with random diagonals.
- `sim/constants.py`: evaluates the failure bound of Theorem A at s = s* in log space, checks that s* < n for d ≥ 11, and evaluates Corollary B against the counting bound.

## Status

Lean: Theorem A and Corollary B, assuming the enumeration bound of [3] and the outcome bound of [1, Lemma 4] as stated hypotheses.

## References

1. M. De Francesco. Learning sparse graph states with local Pauli measurements: tight nonadaptive bounds and an adaptive separation. arXiv:2611.16456, 2026.
2. Y. Ouyang and M. Tomamichel. Learning quantum graph states with product measurements. IEEE International Symposium on Information Theory (ISIT), 2022.
3. B. D. McKay and N. C. Wormald. Asymptotic enumeration by degree sequence of graphs with degrees o(n^(1/2)). Combinatorica 11, 1991.
