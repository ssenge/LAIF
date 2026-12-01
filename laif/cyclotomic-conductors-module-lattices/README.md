# Module lattices over cyclotomic rings of other conductors

Written 1 Dec 2026.

In [1], quasi-polynomial quantum algorithms are given for module lattices of polylogarithmic rank over the power-of-two cyclotomic rings Z[x]/(x^n + 1): the canonical filtration (Theorem A of [1]) and the shortest vector, shortest independent vectors and closest vector problems within factors O(kn) (Theorem B of [1]). Other cyclotomic fields are not treated in Theorems A to D of [1] ([1, Section 9.6]). Starting from the remark in [1, Section 9.2] that (Λ, ζ²) is a module lattice of half the ring degree and twice the rank, the same restriction of scalars carries Theorems A and B to every cyclotomic conductor divisible by 4 whose odd part m has small φ(m). This includes the rings x^n − x^{n/2} + 1 and the ring x^768 − x^384 + 1. Redoing Part 3 of [1] over real cyclotomic rings with a tower of subfields of small degree in place of the quadratic tower gives the same results for every conductor whose largest prime factor is polylogarithmic in n, such as the powers of 3. A second statement records lower bounds on the work of these algorithms at the parameter sets of ML-KEM, ML-DSA and Falcon, from the explicit sampling ranks in [1]. A different cyclotomic generalization, of a quantum sieve for coset and quantum LWE states with prime-power moduli, is given in [2].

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

### Smooth conductors

Theorem 1 needs a factor 4 in the conductor and charges the rank with φ(m). The following statement removes both conditions at the price of the largest prime factor of c. It redoes Part 3 of [1] over the real cyclotomic ring Z[ζ_c + ζ_c^{−1}], with the quadratic tower of [1] replaced by a tower of subfields of small degree.

**Notation.** Let c ≥ 3, n = φ(c), P(c) the largest prime factor of c, and r = P(c). Write c = d_t and choose divisors d_{i−1} = d_i/p_i with p_i a prime dividing d_i, down to d_0 ∈ {1, 2}. Put E_i = Q(ζ_{d_i})^+ and O_i = Z[ζ_{d_i} + ζ_{d_i}^{−1}], the ring of integers of E_i [5, Proposition 2.16], and drop the steps with E_i = E_{i−1}. Then E = E_t = Q(ζ_c)^+ has degree N = n/2, each E_i/E_{i−1} is Galois of degree p_i, p_i − 1 or (p_i − 1)/2, so at most r, and O_i = O_{i−1}[θ] with θ = ζ_{d_i} + ζ_{d_i}^{−1} is free over O_{i−1} with basis 1, θ, ..., θ^{r_i − 1}, r_i = [E_i : E_{i−1}]. For a field F of the chain of degree N_F put c_F = (|Δ_F|/N_F^{N_F})^{1/(2N_F)}. Lattices over O_F, metrics, degrees and slopes (normalized by N_F) are those of [1, Part 3], and Res = Res_{F/F'} is the restriction of scalars to a smaller field F' of the chain, with the form h' = (1/[F:F']) Tr_{F/F'} ∘ h as in [1, Lemma 23.1]. A module lattice of conductor c and rank k is a lattice of rank 2k over O_E, with ζ + ζ^{−1} acting as θ_1, and its canonical filtration as a Euclidean lattice is its canonical filtration over O_E (as in [1, Definition 15.6, Lemma 15.7], which use only that ζ is an isometry).

**Theorem 3 (conductors with small prime factors).** There is a constant C, which may depend on the constant c_s of [1, Definition 9.5], such that for every conductor c ≥ 3 the following holds for module lattices of conductor c and rank k, given by at most β bits, with

m* = ⌈(2n)^{C(k+r)²} · 2^{C(k+r)⁴}⌉, r = P(c).

(a) Canonical filtration. The statements (a) to (c) of [1, Theorem A] hold with this m*, except that the expected number of steps with a Gaussian sampling oracle is at most 2^{C log(2n) · log m*}(m*β)^C. Under the hypothesis (Sampler) of [1] (a consequence of [1, Corollary 1.5]) the canonical filtration is computed with zero error within 2^{C log² m*}β^C quantum steps.

(b) Decoding, SIVP, CVP and Gaussian sampling. Under (Sampler), parts (b), (c) and (d) of [1, Theorem B], and part (a) for γ > 2, hold for these module lattices with the same approximation factors (for rank kn over Z) and with m* formed with k + 1 in place of k.

The bounds are quasi-polynomial in n exactly when k + P(c) ≤ log^{O(1)} n.

Examples (k ≤ log^{O(1)} n):

| Conductor c | Ring Z[ζ_c] | r = P(c) |
|---|---|---|
| 3^b | Z[x]/(x^{2·3^{b−1}} + x^{3^{b−1}} + 1) | 3 |
| 2^a·3^b, e.g. x^768 − x^384 + 1 | Z[x]/(x^n − x^{n/2} + 1) | 3 |
| 3^b·5^e | Φ_c | 5 |
| p^b, p fixed | Φ_{p^b}(x) = Φ_p(x^{p^{b−1}}) | p |
| products of the primes up to B, B ≤ log^{O(1)} n | Φ_c | B |

For c = 2^a·3^b with b growing, Theorem 1 uses the rank 2·3^{b−1}·k, while Theorem 3 uses r = 3.

The proof follows Part 3 of [1] with the lemmas below.

**Lemma 4 (restriction of scalars).** Let F' ⊂ F be fields of the chain, r' = [F : F'], and O' ⊂ O their rings of integers.

(a) For every lattice X over O_F, μ(X) = μ_Z(Res_{F/Q} X) + ln c_F, where Res_{F/Q} X carries the form (1/N_F) Σ_v h_v. In particular μ(Res M) = μ(M) + ln(c_{F'}/c_F) ≤ μ(M) + ½ ln r' for every lattice M ≠ 0 over O, and N_F^{−1/2} ≤ c_F ≤ √2.

(b) If Y is a semistable lattice over O', then Y ⊗_{O'} O, with the form h'_{v'} at every place v above v', is semistable over O and has the same slope.

(c) μmax(Res M) ≤ μmax(M) + ½ ln r' for every lattice M ≠ 0 over O.

(d) For every lattice L of rank one over O, μmin(Res L) ≥ deg L − 2 ln c_F + ln c_{F'} − ½ ln N_F ≥ deg L − ln n.

*Proof.* (a) For X = O_F with h_v = 1 the left side is 0, and Res_{F/Q} O_F has covolume |Δ_F|^{1/2} N_F^{−N_F/2} for the form (1/N_F)Tr, so the right side is −ln c_F + ln c_F = 0. Replacing X = a·e by an ideal multiple and scaling the weights changes both sides by −(1/N_F) ln Nm a − ½ mean_v ln w_v ([1, Lemma 10.5, (Index) and (Scaling)]). Every lattice has a filtration by saturated submodules with quotients of rank one, degrees are additive along it, and quotient metrics commute with Res, so (a) holds in every rank. Applied to M over O and to Res M over O' (the composite of the forms is again (1/N_F) Σ_v h_v) this gives the formula for μ(Res M), and (c_{F'}/c_F)² = r' rd_{F'}/rd_F ≤ r', as |Δ_{F'}|^{r'} divides |Δ_F|. Finally 1 ≤ rd_F ≤ rd_K, and rd_K = ∏_{p^e ∥ c} p^{e − 1/(p−1)} ≤ ∏_{p^e ∥ c} p^{e−1}(p − 1) = n = 2N, because (p/(p − 1))^{p−1} < e ≤ p for p ≥ 3; the same argument for the subfield Q(ζ_d)^+ gives rd_F ≤ 2N_F, so c_F² = rd_F/N_F ∈ [1/N_F, 2].

(b) The degree of a rank-one lattice a·e is preserved by ⊗O (Nm_F(aO) = Nm_{F'}(a)^{r'}, and the weight at v is that at v'), so slopes are preserved. The Galois group of F/F' acts semilinearly on Y ⊗ O, permutes the places above each v' and preserves the forms, so it preserves degrees. Hence the first term W of the canonical filtration of Y ⊗ O is Galois-stable. By Galois descent W ⊗ Q = W' ⊗_{F'} F for an F'-subspace W' of Y ⊗ Q, and W = (Y ∩ W') ⊗ O, since (Y ∩ W') ⊗ O is saturated in Y ⊗ O (O is projective over O') and has the same span. If W ≠ Y ⊗ O, then μ(Y ∩ W') = μ(W) > μ(Y ⊗ O) = μ(Y), which contradicts semistability.

(c) Let X1 be the first term of the canonical filtration of Res M; it is semistable. The map f: X1 ⊗ O → M, y ⊗ a ↦ a y, is O-linear and nonzero. At a place v above v' it sends y ∈ (X1)_{v'} ⊂ ⊕_{w | v'} M_w to its component y_v, and h_v(y_v, y_v) ≤ Σ_w h_w(y_w, y_w) = r' h'_{v'}(y, y), so mean_v ln‖f‖_v ≤ ½ ln r'. By (b) and the slope inequality [1, Lemma 10.6], μmax(M) ≥ μ(X1) − ½ ln r'.

(d) Write L = a·y0 with weights w, so deg L = −(1/N_F) ln Nm a − ½ mean_v ln w_v. For the form (1/N_F) Tr(w x x') the dual lattice of a is N_F w^{−1}(a D_F)^{−1}, with D_F the different. This is isometric to the rank-one lattice (a D_F)^{−1} with weights N_F²/w, of degree −deg L + ln rd_F − ln N_F = −deg L + 2 ln c_F. By (c) for F' = Q and (a), μmax_Z((Res_{F/Q} L)^∨) ≤ −deg L + 2 ln c_F + ½ ln N_F, so μmin_Z(Res_{F/Q} L) ≥ deg L − 2 ln c_F − ½ ln N_F. Every quotient of Res_{F/F'} L over O' is a quotient over Z, and by (a) its slope over O' exceeds its slope over Z by ln c_{F'}. This gives the first inequality, and the second follows from c_F ≤ √2, c_{F'} ≥ N_{F'}^{−1/2} and N_F, N_{F'} ≤ n/2. ∎

**Lemma 5 (rank-one submodules from the first term).** Let F' ⊂ F, r' = [F : F'], M a lattice of rank two over O with deg M = 0, and X1 the first term of the canonical filtration of Res M. If μ(X1) > ½ ln r', then F·X1 is a line, ℓ0 = M ∩ F·X1 is a saturated submodule of rank one, X1 ⊆ Res ℓ0, and deg ℓ0 ≥ μ(X1) − ½ ln r'.

*Proof.* Let f be the map of the proof of Lemma 4(c). By that proof μmax(M) ≥ μ(X1) − ½ ln r' > 0, so M has a saturated rank-one submodule ℓ0 of positive degree D0, and M/ℓ0 has degree −D0 < 0. The composite of f with M → M/ℓ0 obeys the same norm bound, and μ(X1) − ½ ln r' > −D0, so it is zero by [1, Lemma 10.6]. Hence X1 ⊆ Res ℓ0 and F·X1 = F·ℓ0, and [1, Lemma 10.6] for X1 ⊗ O → ℓ0 gives D0 ≥ μ(X1) − ½ ln r'. ∎

**Lemma 6 (the rank-one branch).** Let F' ⊂ F, r' = [F : F'], M a lattice of rank two over O with deg M = 0, ℓ0 ⊆ M a saturated submodule of rank one, and D0 = deg ℓ0.

(a) μmax(Res(M/ℓ0)) ≤ −D0 + ½ ln r' and μmin(Res ℓ0) ≥ D0 − ln n.

(b) If D0 > ½ ln n + ¼ ln r' + 3/16, then Res ℓ0 is a term of the canonical filtration of Res M, and the slopes of the canonical polygon of Res M on the two sides of its rank differ by more than 3/8.

(c) Let W be a chain of terms of the canonical filtration of Res M that contains every term at which the slopes differ by more than 3/8 (such as the chain returned by Approx with η = 1, [1, Theorem 14.1(a)]), Y1 its first nonzero element, and κ ≥ 0. If Y1 ≠ Res M and μ(Y1) > κ + ½ ln n + ln r' + 1, then ℓ = M ∩ F·Y1 is a saturated submodule of rank one with deg ℓ > κ.

*Proof.* (a) is Lemma 4(c) for the rank-one lattice M/ℓ0 of degree −D0 (Res commutes with quotient metrics, since h' is a mean of the h_v), and Lemma 4(d) for ℓ0. (b) By (a), μmin(Res ℓ0) − μmax(Res M/Res ℓ0) ≥ 2D0 − ln n − ½ ln r' > 3/8. A saturated submodule whose minimal slope exceeds the maximal slope of the quotient is a term of the canonical filtration ([1, Theorem 10.7]), and the two slopes of the polygon next to its rank are bounded by these two numbers. (c) Let X1 be the first term of the canonical filtration of Res M. Then μ(X1) = μmax(Res M) ≥ μ(Y1) > ½ ln r', and Lemma 5 gives ℓ0 = M ∩ F·X1 with D0 ≥ μ(Y1) − ½ ln r' > κ + ½ ln n + ½ ln r' + 1. By (b), Res ℓ0 lies in W. As Y1 is the least nonzero element of the chain W, Y1 ⊆ Res ℓ0, so F·Y1 = F·ℓ0, ℓ = ℓ0 and deg ℓ = D0 > κ. ∎

**Lemma 7 (descent of forms).** Let F' ⊂ F, r' = [F : F'], O = O'[θ] as in the notation, d the conductor of F (d = d_i for F = E_i), and b_0, ..., b_{r'−1} the basis of F dual to 1, θ, ..., θ^{r'−1} for Tr_{F/F'}. Let T' be a symmetric O'-bilinear form on Res M with values in O'. Then

T(x, y) = d² Σ_{j,l} T'(θ^j x, θ^l y) b_j b_l

is a symmetric O-bilinear form on M with values in O, and T_v = d² T'_{v'}|M_v at every place v above v'. In particular, if c1 h' ≤ T' ≤ c2 h', then (d² c1/r') h ≤ T ≤ (d² c2/r') h.

*Proof.* The relations Tr_{F/F'}(b_j θ^i) = δ_{ij} say that the matrices (σ_w(b_j)) and (σ_w(θ)^i), over the places w above v', are inverse to each other, so Σ_j σ_v(b_j) σ_w(θ)^j = δ_{vw}. For x = Σ_w x_w in (Res M)_{v'} = ⊕_{w | v'} M_w this gives Σ_j σ_v(b_j) θ^j x = x_v, hence σ_v T(x, y) = d² T'_{v'}(x_v, y_v). This formula shows that T is symmetric and O-bilinear, and, as h'_{v'}(x_v, x_v) = (1/r') h_v(x_v, x_v), it gives the bounds. The b_j lie in the inverse different D_{F/F'}^{−1} ⊆ D_{F/Q}^{−1}. The element Φ_d'(ζ_d) generates the different of Q(ζ_d) and divides d (differentiate x^d − 1 = Φ_d(x) g(x)), so d D_{F/Q}^{−1} lies in Z[ζ_d] ∩ F = O. Hence d b_j ∈ O and T has values in O. ∎

**Lemma 8 (Gaussian sums over cosets).** Let F be a totally real field of degree N_F with ring of integers O, tr(x²) = mean_v x_v², w0 ∈ F ⊗ R and s > 0. Then

Σ_{x ∈ w0 + O} exp(−π tr(x²)/s²) ≤ e^{π/(4s²)} (√2 s)^{N_F} / V(½) ≤ e^{π/(4s²)} (1.6 s (N_F/2 + 1)^{1/2})^{N_F},

where V(½) is the volume of the ball of radius ½ for tr.

*Proof.* For x ≠ x' in w0 + O the arithmetic and geometric mean give tr((x − x')²) ≥ |Nm(x − x')|^{2/N_F} ≥ 1, so the balls B(x, ½) are disjoint. For y ∈ B(x, ½), tr(x²) ≥ ½ tr(y²) − tr((x − y)²) ≥ ½ tr(y²) − ¼. Averaging over B(x, ½) and summing over x bounds the sum by e^{π/(4s²)} V(½)^{−1} ∫ exp(−π tr(y²)/(2s²)) dy = e^{π/(4s²)} (√2 s)^{N_F}/V(½). Finally 1/V(½) = Γ(N_F/2 + 1)(2/√π)^{N_F} ≤ (N_F/2 + 1)^{N_F/2}(2/√π)^{N_F}, and 2√2/√π < 1.6. ∎

**Lemma 9 (a prime of small norm).** For every c ≥ 3 there is a prime ideal p of O_E with O_E/p ≅ F_ℓ for a rational prime ℓ ≤ c^{O(1)}, and it is found deterministically in time polynomial in c.

*Proof.* By the theorem on the least prime in an arithmetic progression [3] there is a prime ℓ ≡ 1 mod c with ℓ ≤ C c^L for absolute constants C and L (one may take L = 5.2 [4]). It splits completely in Q(ζ_c), hence in E. Search the primes ℓ ≡ 1 mod c in increasing order, choose a ∈ F_ℓ^* of order c, and put α = a + a^{−1} and p = (ℓ, θ_1 − α). For c = p^b one may instead take the prime of O_E above p, which is totally ramified, of norm p. ∎

**Changes to the proof of [1].** Here F is any field of the chain, N = [F : Q], d its conductor, and r' the degree of the step below F. The proof of Theorem 3 is that of [1, Part 3] with the following changes.

1. [1, Definition 15.6, Lemma 15.7]: θ_1 acts as ζ + ζ^{−1}; the constant of (15.1) is c_E.
2. [1, Lemma 15.2(a)]: 1, θ_1, ..., θ_{N−1} with θ_j = ζ^j + ζ^{−j} is a Z-basis of O_F (not orthogonal); |θ_{j,v}| ≤ 2 still holds.
3. [1, Lemma 15.2(b)], used in Lemma 19.2, the proof of Lemma 22.9 and Proposition 25.4: d O_F^♯ ⊆ O_F (proof of Lemma 7), so the factor 4 becomes d² and 2 becomes d. Proposition 25.4 enters only through [1, Corollaries 24.8 and 24.9].
4. [1, Lemma 15.5(a)]: the determinant of O_F^r is (|Δ_F|/N^N)^{r/2}, and nd(M) = c_F e^{−μ(M)}.
5. [1, Lemma 19.2(a), Proposition 19.3]: the sampling instance uses d² in place of 4 and S = 2⁴ d² N G; Θ0(N, m_Z) becomes (d/2)Θ0(N, m_Z). All later uses enter through ln Θ0.
6. [1, Proposition 19.7]: J = ⌈log₂ N⌉ in place of log₂ N.
7. [1, proof of Lemma 22.9]: the two Gaussian sums are bounded by Lemma 8; with d in place of 2 the final bound gains a factor e^{π/2}(C N d²)^N.
8. [1, proof of Lemma 22.13(3)]: b = d² tr ∘ (q + χ²) in place of 4 tr ∘ (q + χ²), with the widths that bound Φ from below scaled by d/2, as in item 7.
9. [1, Definition 22.2]: Δ = 2^{δ² + r²} d N log D. Every new factor (N d² in item 7, a0 in item 12) is absorbed by Θ ≃ Δ^{C_Θ}, and the order of choice of the constants in [1, Remark 23.7] is unchanged. With this, [1, Theorem 14.1] holds over O_F with ln m* ≤ Cδ²(ln(2N/η) + δ² + r²).
10. [1, Lemma 23.1(a) to (c)]: O = O'[θ] with the power basis of the notation, h' = (1/r') Tr ∘ h, and (c) is replaced by Lemma 4(a).
11. [1, Lemma 23.1(e)]: replaced by Lemma 7.
12. [1, Lemma 23.2, Construction 23.4, Proposition 23.5]: Approx runs over O' on Res Π of rank 2r'. The rank-one branch uses the threshold κ'' with e^{2κ''} the least power of two at least 8 n r'² e^{2κ} and returns M ∩ F·Y1 (Lemma 6(c)); the form branch returns T of Lemma 7, with pW(1) ≤ κ'', so that a0 ≃ C_a d² n r'² e^{C r'²} Θ0(N)⁴.
13. [1, Lemma 23.6, Remark 23.9]: the recursion has depth at most log₂ N; each level runs Approx at rank 2r' ≤ 2r, with ln m* ≤ C(r² ln 2n + r⁴).
14. [1, Lemma 15.3, Theorem 24.5, Construction 24.6]: the prime of norm 2 is replaced by the prime of Lemma 9. The number of lattices U_S is less than 4δ ℓ^{δ²/4}, and η_U = 1/(3N) < ½ ln ℓ / N.
15. [1, Appendix C, (C.1), Lemmas C.3(b) and C.4(b)]: coordinates are computed with the trace-dual basis of item 2; only bit lengths change, by factors polynomial in N.

*Proof of Theorem 3.* (a) A module lattice of conductor c and rank k is a lattice of rank δ = 2k over O_E with the same canonical filtration. The rank-two algorithms over the fields of the chain are built from the bottom: over Q by Gauss reduction ([1, Construction 23.4] for N = 1), and over E_i by item 12 with the algorithm over E_{i−1} as rank-two oracle. Their correctness is [1, Proposition 23.5(a)] with Lemmas 6 and 7. Approx over O_E is [1, Theorem 14.1] with items 1 to 9 and 15, and Find and Verify are [1, Construction 24.6] with item 14. For the bounds, item 9 gives ln m* ≤ C k²(ln 2n + k² + r²) for the outer Approx and item 13 gives ln m* ≤ C(r² ln 2n + r⁴) inside the rank-two algorithms. Both are at most C((k + r)² ln 2n + (k + r)⁴), and the rank-two algorithms are always called at rank two, so the ranks do not compound. Unrolling the recursion of item 13 as in [1, Lemma 23.6] gives the number of steps; the quantum statement follows as [1, Corollary 9.9]. (b) [1, Sections 11 and 13] use the ring only through the isometry ζ ([1, Definition 11.9 and the remark after it]), except the list decoding of [1, Corollary 11.17] for γ ≤ 2. The algorithms of [1, Theorem B] reduce to canonical filtrations of module lattices of conductor c and ranks k and k + 1, to which (a) applies. ∎

## Scope

- Theorem 1 covers Theorems A and B of [1]. The Module-LWE, Module-SIS and NTRU statements of [1] (Theorems C and D) are not claimed for other conductors: a uniform matrix over Z[ζ_c]/(q) is not uniform as a matrix over the power-of-two subring, so these need their own proofs.
- Theorem 3 covers Theorems A and B of [1], the latter in parts (b) to (d) and in part (a) for γ > 2. Part (a) of [1, Theorem B] for 1 < γ ≤ 2, which uses the chain of subrings of index 2 in [1, Corollary 11.17], and the Module-LWE, Module-SIS and NTRU statements of [1] (Theorems C and D) are not covered for these conductors. The bounds grow with P(c), so conductors with a large prime factor, including prime conductors (the rings of NTRU-HPS and NTRU-HRSS) and prime conductors c with smooth c − 1, are not covered, and neither are non-cyclotomic rings such as Z[x]/(x^p − x − 1).
- The approximation factors are stated for the Euclidean norm of [1, Definition 9.3], that is, the canonical norm divided by √n.

## Checks

- [sim/restriction_check.py](sim/restriction_check.py): for c = 12, 20, 24, 36, 40, 48, 60, 72, 96 and 120 it checks with exact integer matrices that (ζ^m)^{n'} = −1 on Z[ζ_c], numerically that ζ^m preserves the canonical inner product, and the rank count n = n'φ(m) (asserts).
- [sim/paper_bounds.py](sim/paper_bounds.py) computes the table of Proposition 2 and asserts the value 2^10400 for ML-KEM-512 given in [1].
- [sim/conductors_check.py](sim/conductors_check.py): for E = Q(ζ_c)^+, c = 7, 9, 11 and 27, it checks that c times the trace-dual basis lies in O_E, the values of c_E, Lemma 8 on random cosets, Lemma 4(a) for O_E² with the metrics g_{ρ,t} of [1, Definition 17.7], Lemma 4(c) and Lemma 5 on candidate sublattices, Lemma 6(a) for the destabilizing line, and Lemma 7 for F' = Q and for the step Q(ζ_27)^+ over Q(ζ_9)^+ (asserts). The sublattices tested are spans of short vectors, not all sublattices.

**Not formalized:** Lemma 1, Theorem 1, Proposition 2, Theorem 3 and Lemmas 4 to 9 are Claims. Theorems 1 and 3 inherit all hypotheses and bounds of [1, Theorems A and B].

## References

1. Anthropic. Galactic quasi-polynomial quantum algorithms for integral and module lattices. November 2026. https://github.com/anthropics/formal-math/tree/main/lattices (commit 487d559, papers/01).
2. M. Boucher, P.-A. Fouque, Y. Shen. Cyclotomic cosets: hidden subgroup and quantum sieving algorithm for prime-power moduli. arXiv:2609.34996 (2026).
3. U. V. Linnik. On the least prime in an arithmetic progression. I. The basic theorem. Mat. Sbornik 15 (1944).
4. T. Xylouris. On the least prime in an arithmetic progression and estimates for the zeros of Dirichlet L-functions. arXiv:0906.2749.
5. L. C. Washington. Introduction to Cyclotomic Fields. Second edition, Springer, 1997.
