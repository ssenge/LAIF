# Module lattices over cyclotomic rings of conductor 2^a·m

Written 1 Dec 2026.

In [1], quasi-polynomial quantum algorithms are given for module lattices of polylogarithmic rank over the power-of-two cyclotomic rings Z[x]/(x^n + 1): the canonical filtration (Theorem A of [1]) and the shortest vector, shortest independent vectors and closest vector problems within factors O(kn) (Theorem B of [1]). Other cyclotomic fields are not treated in Theorems A to D of [1] ([1, Section 9.6]). Starting from the remark in [1, Section 9.2] that (Λ, ζ²) is a module lattice of half the ring degree and twice the rank, the same restriction of scalars carries Theorems A and B to every cyclotomic conductor divisible by 4 whose odd part m has small φ(m). This includes the rings x^n − x^{n/2} + 1 and the ring x^768 − x^384 + 1. A second statement records lower bounds on the work of these algorithms at the parameter sets of ML-KEM, ML-DSA and Falcon, from the explicit sampling ranks in [1]. A different cyclotomic generalization, of a quantum sieve for coset and quantum LWE states with prime-power moduli, is given in [2].

## Results

**Setting.** For a conductor c with φ(c) = n, a module lattice of conductor c and rank k is a Euclidean lattice Λ of rank kn over Z, with rational inner products, together with an isometry ζ of Λ with Φ_c(ζ) = 0. For c = 2^a this is Definition 9.3 of [1]. The finitely generated Z[ζ_c]-submodules of K^ℓ, K = Q(ζ_c), with the canonical norm divided by √n, are examples.

**Lemma 1.** Let c = 2^a·m with a ≥ 2 and m odd, and n' = 2^{a−1}. If (Λ, ζ) is a module lattice of conductor c and rank k, then (Λ, ζ^m) is a module lattice over Z[y]/(y^{n'} + 1) of rank k·φ(m) in the sense of [1, Definition 9.3], with the same underlying Euclidean lattice. Its encoding is computed from that of (Λ, ζ) in polynomial time.

*Proof.* ζ^m is an isometry. Over C, ζ is diagonalizable (it is an isometry) and its eigenvalues are primitive c-th roots of unity. Their m-th powers are primitive 2^a-th roots of unity, so (ζ^m)^{n'} = −1. The rank over Z is kφ(c) = k n' φ(m). The matrix of ζ^m in the given basis is a power of the matrix of ζ. ∎

**Theorem 1 (conductors 2^a·m).** Let c = 2^a·m with a ≥ 2 and m odd, n = φ(c), and k' = k·φ(m). For module lattices of conductor c and rank k, the statements of Theorems A and B of [1] hold with (n', k') in place of (n, k): the canonical filtration is computed, and SVP, SIVP and CVP are solved within the approximation factors of [1, Theorem B] for rank k' and ring degree n' (these factors are O(k'n') = O(kn)). The numbers of steps are those of [1] for (n', k'), which are quasi-polynomial in n when k·φ(m) ≤ log^{O(1)} n. The terms of the canonical filtration are Z[ζ_c]-submodules.

*Proof.* Apply Theorems A and B of [1] to (Λ, ζ^m) (Lemma 1). The canonical filtration, the minima, the normalized determinants, distances and discrete Gaussians are defined by the Euclidean lattice alone ([1, Section 9.2]), so the outputs answer the questions for (Λ, ζ). The terms of the canonical filtration are fixed by every isometry of Λ, in particular by ζ. ∎

Examples (k = 1, 2, ... fixed, n growing):

| Conductor c | Ring | φ(m) | Rank used in [1] |
|---|---|---|---|
| 3·2^a | Z[x]/(x^n − x^{n/2} + 1), n = 2^a | 2 | 2k |
| 9·2^a | Z[x]/(x^n − x^{n/2} + 1), n = 3·2^a, e.g. x^768 − x^384 + 1 | 6 | 6k |
| 5·2^a, 17·2^a, 257·2^a, 65537·2^a | Φ_c, Fermat primes | 4, 16, 256, 65536 | φ(m)·k |
| 15·2^a | Φ_c | 8 | 8k |

More generally any fixed odd m, or m with φ(m) ≤ log^{O(1)} n, gives a quasi-polynomial bound. For rank one, ideals of all cyclotomic fields are covered in [1, Theorem 26.3] within n^{O(1)} times the root discriminant; Theorem 1 gives the factor O(n) for the conductors above and adds every rank k ≥ 2.

**Proposition 2 (work at standard parameter sets).** In [1, Remark 23.9], every terminating execution of the algorithm of Theorem A of [1] on a module lattice of ring degree n and rank k calls the Gaussian sampler on lattices of rank over Z greater than n^{52k²}. Writing down one vector of such a lattice takes at least that many steps. For the module lattices of rank k = d + m + 1 through which [1] treats Module-LWE of rank d with m samples ([1, Section 9.6]), and for the rank-two NTRU module lattices, this gives the following lower bounds on the work of these algorithms (implied by [1]):

| Parameter set | n | k | Steps of the algorithm of [1] at least |
|---|---|---|---|
| ML-KEM-512 | 256 | 5 | 2^10400 |
| ML-KEM-768 | 256 | 7 | 2^20384 |
| ML-KEM-1024 | 256 | 9 | 2^33696 |
| ML-DSA-44 | 256 | 9 | 2^33696 |
| ML-DSA-65 | 256 | 12 | 2^59904 |
| ML-DSA-87 | 256 | 16 | 2^106496 |
| Falcon-512 (rank-two module) | 512 | 2 | 2^1872 |
| Falcon-1024 (rank-two module) | 1024 | 2 | 2^2080 |

These are lower bounds for the algorithms of [1] only, not for other algorithms. The value for ML-KEM-512 is the one given in [1, Section 9.6]. As stated in [1, Section 9.6], the keys of Falcon and the rounded samples of ML-DSA are outside the hypotheses of the theorems of [1], and its families of ML-KEM-like and ML-DSA-like parameters have growing n.

## Scope

- Theorem 1 covers Theorems A and B of [1]. The Module-LWE, Module-SIS and NTRU statements of [1] (Theorems C and D) are not claimed for other conductors: a uniform matrix over Z[ζ_c]/(q) is not uniform as a matrix over the power-of-two subring, so these need their own proofs.
- Conductors not divisible by 4, such as prime conductors (the rings of NTRU-HPS and NTRU-HRSS) and powers of 3, are not covered, and neither are non-cyclotomic rings such as Z[x]/(x^p − x − 1).
- The approximation factors are stated for the Euclidean norm of [1, Definition 9.3], that is, the canonical norm divided by √n.

## Checks

- [sim/restriction_check.py](sim/restriction_check.py): for c = 12, 20, 24, 36, 40, 48, 60, 72, 96 and 120 it checks with exact integer matrices that (ζ^m)^{n'} = −1 on Z[ζ_c], numerically that ζ^m preserves the canonical inner product, and the rank count n = n'φ(m) (asserts).
- [sim/paper_bounds.py](sim/paper_bounds.py) computes the table of Proposition 2 and asserts the value 2^10400 for ML-KEM-512 given in [1].

**Not formalized:** Lemma 1, Theorem 1 and Proposition 2 are Claims. Theorem 1 inherits all hypotheses and bounds of [1, Theorems A and B].

## References

1. Anthropic. Galactic quasi-polynomial quantum algorithms for integral and module lattices. November 2026. https://github.com/anthropics/formal-math/tree/main/lattices (commit 487d559, papers/01).
2. M. Boucher, P.-A. Fouque, Y. Shen. Cyclotomic cosets: hidden subgroup and quantum sieving algorithm for prime-power moduli. arXiv:2609.34996 (2026).
