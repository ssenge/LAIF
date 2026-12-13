# Quantum query bounds for approximate submodular minimization

Written 13 Dec 2026.

A set function f: 2^[n] → [−1, 1] is submodular if f(S) + f(T) ≥ f(S ∪ T) + f(S ∩ T) for all S, T. An ε-minimizer is a set S with f(S) ≤ min f + ε. With an evaluation oracle, the best classical algorithm uses Õ(n/ε²) queries [1]. The best quantum algorithm known to us uses Õ(n^{5/4}/ε^{5/2}) queries [2]. To our knowledge, no quantum lower bound has been stated.

| # | Result | Status |
|---|---|---|
| 1 | Every quantum algorithm for ε-minimizers needs Ω(√N) queries, N = Θ(min{n, 1/ε}). Classical algorithms need Ω(N) queries on the same instances | Claim, instances checked by script |
| 2 | If the minimizer has at most one element, an exact minimizer takes Θ(√n) quantum queries against Θ(n) classical queries | Claim |
| 3 | Modular f with real weights: O(log(n/ε)) quantum queries suffice, while classical algorithms need Ω(n/log n) queries at ε = 1/16 | Claim, algorithm checked by exact simulation |

## Model

The values of f lie in 2^{−b}ℤ. A quantum query maps |S⟩|y⟩ to |S⟩|y ⊕ f(S)⟩ on b + 2 bits. A classical query returns f(S). An algorithm must output an ε-minimizer with probability at least 2/3 for every submodular f of the class.

## Theorem 1 (lower bound)

Let 0 < ε ≤ 1/4 and let N be the largest power of 2 with N ≤ min{n, 1/(4ε)}. Every quantum algorithm for ε-minimizers of submodular f: 2^[n] → [−1, 1] makes Ω(√N) queries, and every randomized classical algorithm makes Ω(N) queries. The values of the hard instances lie in (2N)^{−1}ℤ.

*Proof.* Fix B = {1, ..., N}, δ = 1/(2N) and a hidden i* ∈ B, and set

  f(S) = min{1, |S ∩ (B ∖ {i*})|} − δ |S ∩ B|.

The first term is a concave function of a modular function, so it is submodular. The second term is modular, so f is submodular. Its values lie in [−δN, 1] = [−1/2, 1]. The value is −δ when S ∩ B = {i*} and 0 when S ∩ B = ∅. Otherwise S ∩ B is a single element j ≠ i* or has at least two elements, and f(S) ≥ 1 − δN = 1/2. So min f = −δ, and every set with S ∩ B ≠ {i*} exceeds the minimum by at least δ ≥ 2ε. An ε-minimizer therefore reveals i*.

The value f(S) depends only on |S ∩ B| and, when S ∩ B = {i} is a single element, on the bit x_i = [i = i*]. One query to f is therefore simulated by two queries to the oracle of x: compute x_i, write f(S), uncompute x_i. An algorithm with q queries to f thus finds the marked element of an unstructured N-element search problem with 2q queries and probability 2/3. Search needs Ω(√N) quantum queries [5] and Ω(N) classical randomized queries. ∎

## Corollary 2 (minimizers with at most one element)

Under the promise that some minimizer has at most one element, an exact minimizer takes Θ(√n) quantum queries and Θ(n) classical queries.

*Proof.* Upper bounds: the minimum of f over ∅ and the n singletons is min f, and minimum finding [4] takes O(√n) quantum queries. Lower bounds: the instance of Theorem 1 with N the largest power of 2 with N ≤ n has the minimizer {i*}, and an exact minimizer is an ε-minimizer for ε < 1/(2n). ∎

## Theorem 3 (modular functions)

Let f(S) = c + Σ_{i∈S} w_i. Set ℓ = ⌈4/ε⌉ + 1, M = 2^m with m = ⌈log₂(32nℓ/ε)⌉. Then 4m + 4 quantum queries find an ε-minimizer with probability at least 3/4. Every randomized classical algorithm makes at least ((1 − H(1/8))n − log₂(3/2))/log₂(2n + 1) ≥ 0.45 n/log₂(2n + 1) − 1 queries at ε = 1/16, where H is the binary entropy.

*Algorithm.* This is the gradient algorithm of [3] for the linear function S ↦ f(S) − c. For weights ±1/n it is the quantum version of coin weighing, where one query suffices [7].

1. Query c = f(∅). Let h(S) = f(S) − c = Σ_{i∈S} w_i.
2. For each i, prepare an m-qubit register z_i in uniform superposition over {0, ..., M − 1}. For j = 0, ..., m − 1 let S_j = {i : bit j of z_i is 1}. Compute h(S_j), multiply by the phase e^{2πi·2^j h(S_j)/8}, and uncompute (2 queries each). The stored value is exact, so the phase is a dyadic rotation. As Σ_j 2^j h(S_j) = Σ_i z_i w_i, the state becomes ⊗_i M^{−1/2} Σ_z e^{2πi z θ_i} |z⟩ with θ_i = w_i/8.
3. Apply the inverse quantum Fourier transform to each register, measure, and read the outcome k_i as an estimate of θ_i in [−1/2, 1/2). Output S = {i : estimate < 0}.
4. Run steps 1 to 3 twice and keep the output with the smaller value of f.

*Analysis.* The excess of a set S is Σ_{i∈S, w_i>0} w_i + Σ_{i∉S, w_i<0} |w_i|. Also Σ_i |w_i| = f(P) − f(Q) ≤ 2, with P = {i : w_i > 0} and Q = {i : w_i < 0}, so |θ_i| ≤ 1/4. By the phase estimation bound of [6], the estimate is off by more than ℓ/M with probability at most 1/(2(ℓ − 1)) ≤ ε/8. A sign can be wrong only on this event or if |w_i| ≤ 8ℓ/M ≤ ε/(4n). The expected excess of one run is therefore at most n·ε/(4n) + 2·ε/8 = ε/2. By Markov's inequality one run fails with probability at most 1/2, and two runs fail with probability at most 1/4. A run uses 2m + 1 queries, and comparing the two outputs uses 2 more.

*Classical bound.* Let n′ be the smallest power of 2 with n′ ≥ n, so n′ < 2n. Take c = 0 and w_i = σ_i/n′ with σ uniform in {±1}^n. The excess of S is the number of wrong signs divided by n′, so an output at ε = 1/16 lies within Hamming distance n′/16 < n/8 of σ. Every answer f(S) is one of 2n + 1 values. This is the classical coin-weighing setting. By Yao's principle, a deterministic algorithm with q queries has at most (2n + 1)^q leaves, and each leaf covers at most 2^{H(1/8)n} sign vectors. Success probability 2/3 forces (2n + 1)^q · 2^{H(1/8)n} ≥ (2/3)·2^n. ∎

## Checks

`sim/check.py` (Python with NumPy, a few seconds):

- For n ≤ 6, every N ≤ n and every i*, the instance of Theorem 1 is submodular, lies in [−1, 1] and has the gap δ (exact rational arithmetic). The value is the stated function of |S ∩ B| and x_i.
- For the algorithm of Theorem 3, it computes the exact outcome distribution of each phase estimation and checks that the expected excess is at most ε/2 for random weights, including weights close to 0, at n ∈ {4, 8, 16, 32}.
- It evaluates the classical bound of Theorem 3.

## Scope

- The quantum complexity of ε-minimization for general submodular f stays between Ω(√min{n, 1/ε}) and the classical Õ(n/ε²) [1].
- Theorem 3 uses that the oracle returns exact values. With a noisy oracle the analysis does not apply.
- For minimizers with at most s elements and integer values in [−M, M], Õ(sM²) classical queries suffice [1]. Scaled by 2N, the instances of Theorem 1 have integer values with M = 2N.

## References

1. B. Axelrod, Y. P. Liu, A. Sidford. Near-optimal approximate discrete and continuous submodular function minimization. SODA 2020, arXiv:1909.00171.
2. Y. Hamoudi, P. Rebentrost, A. Rosmanis, M. Santha. Quantum and classical algorithms for approximate submodular function minimization. arXiv:1907.05378 (2019).
3. S. P. Jordan. Fast quantum algorithm for numerical gradient estimation. Physical Review Letters 95, 050501 (2005). arXiv:quant-ph/0405146.
4. C. Dürr, P. Høyer. A quantum algorithm for finding the minimum. arXiv:quant-ph/9607014.
5. C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani. Strengths and weaknesses of quantum computing. SIAM J. Comput. 26 (1997) 1510. arXiv:quant-ph/9701001.
6. R. Cleve, A. Ekert, C. Macchiavello, M. Mosca. Quantum algorithms revisited. Proc. R. Soc. Lond. A 454 (1998) 339. arXiv:quant-ph/9708016.
7. B. M. Terhal, J. A. Smolin. Single quantum querying of a database. Physical Review A 58 (1998) 1822.

## Use of AI

The results, proofs and scripts in this folder were developed with Claude Opus 5.5.
