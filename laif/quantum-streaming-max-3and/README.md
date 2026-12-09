# Quantum streaming approximation of Max-3AND and Max-4AND

2026-12-08

An instance of Max-3AND has n Boolean variables and m clauses. Each clause is the AND of three literals on three distinct variables. OPT is the largest number of clauses that one assignment satisfies. In the one-pass streaming model the clauses arrive one at a time in an arbitrary order, and an algorithm that outputs a value V with ρ·OPT ≤ V ≤ OPT is a ρ-approximation. Space is counted in bits, and for a quantum algorithm in qubits and bits. As in [1, 2], the algorithm knows n and m before the stream starts and reads public random bits that are not counted as space.

The sketching approximability of Max-3AND is 2/9 [3]: a (2/9 − ε)-approximation needs O(log n) space, while every linear sketch with ratio 2/9 + ε needs Ω(√n) space. For general streaming algorithms, the padded one-wise pair (D_Y, D_N) = ((0.45, 0, 0, 0.55), (0, 0.45, 0.45, 0.1)) of [3, Observation 2.13], with the streaming lower bound of [4, Theorem 2.11], shows that ratio 0.23619 + ε needs Ω(√n) space (the value is computed below). That bound is proved by distinguishing two input distributions, so it also holds for classical algorithms with free public random bits.

## Result

| Problem | Previous best bound | Quantum bound |
|---|---|---|
| Max-3AND, one pass, polylog(n) space | ratio 2/9 − ε classical [3]; ratio above 0.23619 needs Ω(√n) classical space [3, 4]; no quantum result known to us | ratio 0.2416, O(log⁵ n) qubits and bits (Theorem 1) |
| Max-4AND, one pass, polylog(n) space | ratio above 0.11907 needs Ω(√n) classical space [4]; no quantum result known to us | ratio 0.1205, O(log⁵ n) qubits and bits (Theorem 2) |

**Theorem 1.** There is a one-pass quantum streaming algorithm that, on every Max-3AND instance with n variables and m ≤ poly(n) clauses, outputs V with 0.2416·OPT ≤ V ≤ OPT with probability at least 2/3, using O(log⁵ n) qubits and O(log⁵ n) classical bits.

Since 0.2416 > 0.23619, every classical streaming algorithm with the same guarantee needs Ω(√n) space, so Theorem 1 is an exponential quantum space advantage for Max-3AND.

**Classical value.** For a padded one-wise pair the bound of [4, Theorem 2.11] is the ratio β(D_N)/γ(D_Y), where D is a distribution on the number w ∈ {0, 1, 2, 3} of planted-true literals of a clause. The pair is padded with τ = 0.1 and D_0 = (0, 0, 0, 1): D_Y = τD_0 + (1 − τ)(1/2, 0, 0, 1/2) and D_N = τD_0 + (1 − τ)(0, 1/2, 1/2, 0), and both remainders give every literal bias 0. Then γ(D_Y) = D_Y(3) = 0.55, and β(D_N) = max over p of Σ_w D_N(w) p^w (1 − p)^{3−w} = max over p of 0.45 p(1 − p) + 0.1 p³. The maximum is at p = (3 − √3)/2, with value 0.45(√3 − 3/2) + 0.1 p³ = 0.129904, so the ratio is 0.236189.

## Method

The snapshot method of [5, 2] and its quantum estimation [2, 1] reduce the problem to a finite linear program. Fix bucket edges −1 = a_1 < b_1 = a_2 < ... < b_L = 1 and rounding probabilities r_1, ..., r_L. The bias of a variable v is b_v = (p_v − q_v)/(p_v + q_v), with p_v and q_v its numbers of positive and negative occurrences, and i(v) is the bucket of b_v. A literal gets the label α = (s, i(v)) with its sign s ∈ {+, −}. Setting every variable v to 1 independently with probability r_{i(v)} makes a literal with label α true with probability q_α = r_i for s = + and 1 − r_i for s = −.

The one-endpoint coordinates count the clauses whose literal in position j has label α, and the two-endpoint coordinates count the clauses whose literals in positions j < t have labels α, β. A score is a linear function of these counts,

  L = Σ_C H(α_1(C), α_2(C), α_3(C)),  H(α_1, α_2, α_3) = c + Σ_j u(α_j) + Σ_{j<t} p(α_j, α_t),

with u and p symmetric.

**Lemma A (certificate).** For the bucket edges and rounding probabilities in [sim/profile_L20.json](sim/profile_L20.json), rounded to multiples of 1/1000 as in [sim/verify3and.py](sim/verify3and.py), there are rational c, u, p, λ^lo_{i,τ}, λ^up_{i,τ} ≥ 0 (i ≤ L = 20, τ ∈ {0, 1}) and ρ_L ≥ 0.24165 with

1. H(α_1, α_2, α_3) ≤ q_{α_1} q_{α_2} q_{α_3} for all labels;
2. for every record c = (s_j, i_j, τ_j)_{j ≤ 3}, H(α(c)) − ρ_L·o(c) + Σ_{i,τ} (λ^lo_{i,τ} g^lo_{i,τ}(c) + λ^up_{i,τ} g^up_{i,τ}(c)) ≥ 0,

where o(c) = 1 exactly when every literal is true under the values τ (s_j = + and τ_j = 1, or s_j = − and τ_j = 0), g^lo_{i,τ}(c) = Σ_{j: i_j = i, τ_j = τ} (a_i − χ(s_j)), g^up_{i,τ}(c) = Σ_{j: i_j = i, τ_j = τ} (χ(s_j) − b_i), and χ(±) = ±1.

The script solves the linear program and checks every constraint in exact rational arithmetic.

*Proof of Theorem 1.* Constraint 1 gives L ≤ E[number of satisfied clauses] ≤ OPT, since the three variables of a clause are distinct and rounded independently. For an optimal assignment x*, group the clauses by their record with τ_j = x*_{v_j}; then OPT = Σ_c n_c o(c), and the bucket bounds a_i ≤ b_v ≤ b_i give Σ_c n_c g^lo_{i,τ}(c) ≤ 0 and Σ_c n_c g^up_{i,τ}(c) ≤ 0 as in [1, Claim 1], so constraint 2 gives L ≥ ρ_L·OPT. These are the two properties of [1, Lemma 1], with the AND predicate in place of OR. The proofs of [1, Lemma 2, Lemma 3, Theorem 4] use only these two properties, the bucket bounds and the linearity of the score, and give, for every ε > 0, a pseudo-snapshot score L′ with ρ_L·OPT − γ_1 εm ≤ L′ − γ_0 εm ≤ OPT with probability 1 − O(ε). The quantum algorithm of [1, Lemma 4], built on the sketches of [2], estimates L′ within εm with O_ε(log⁵(n + m)) qubits and classical bits. A uniformly random assignment satisfies each clause with probability 1/8, so OPT ≥ m/8 and the additive errors are at most 8(γ_1 + 2)ε·OPT. Output V = L̂′ − (γ_0 + 1)εm; then V ≤ OPT and V ≥ (ρ_L − 8(γ_1 + 2)ε)·OPT, where ρ_L ≥ 0.24165 is the value certified in Lemma A. Since ρ_L > 0.2416, a constant ε with 8(γ_1 + 2)ε ≤ ρ_L − 0.2416 gives ratio 0.2416, and for ε small enough the success probability 15/16 − O(ε) is at least 2/3. ∎

## Max-4AND

In Max-4AND every clause is the AND of four literals on four distinct variables.

**Theorem 2.** There is a one-pass quantum streaming algorithm that, on every Max-4AND instance with n variables and m ≤ poly(n) clauses, outputs V with 0.1205·OPT ≤ V ≤ OPT with probability at least 2/3, using O(log⁵ n) qubits and O(log⁵ n) classical bits. Every classical streaming algorithm with ratio 0.11907 needs Ω(√n) space, so Theorem 2 is an exponential quantum space advantage for Max-4AND.

**Classical value.** Take τ = 3/50, D_0 the point mass at w = 4, D_Y = τD_0 + (1 − τ)(1/2 at w = 0, 1/2 at w = 4) and D_N = τD_0 + (1 − τ)·(point mass at w = 2). Both remainders give every literal bias 0, so (D_Y, D_N) is a padded one-wise pair, and [4, Theorem 2.11] shows that ratio β(D_N)/γ(D_Y) + ε needs Ω(√n) space. Here γ(D_Y) = 53/100 and β(D_N) = max over p of (47/50) p²(1 − p)² + (3/50) p⁴, attained at p = (141 − √1081)/200, so the ratio is 0.1190611 < 0.11907.

**Lemma B (certificate).** Lemma A holds for clauses of four literals, with H(α_1, ..., α_4) = c + Σ_j u(α_j) + Σ_{j<t} p(α_j, α_t), the product of four probabilities in constraint 1, records c = (s_j, i_j, τ_j)_{j ≤ 4} in constraint 2, the profile in [sim/profile_K4_L14.json](sim/profile_K4_L14.json) (L = 14, edges sign(x)|x|³ for x uniform on [−1, 1], r_i = (1 + 1.2 m_i)/2 at the bucket midpoints m_i, rounded to multiples of 1/1000 as in [sim/verifyk.py](sim/verifyk.py)) and ρ_L ≥ 0.12053.

*Proof of Theorem 2.* As for Theorem 1, with four distinct variables per clause in constraint 1 and OPT ≥ m/16, so that the additive errors are at most 16(γ_1 + 2)ε·OPT. The estimation of [1, Lemma 4] covers the two-endpoint counts of clauses of any fixed length. Since ρ_L > 0.1205, a constant ε gives ratio 0.1205. ∎

## Scope

- Theorem 1 is a Claim. Lemma A is checked in Lean (below) and by a script in exact arithmetic; the rest uses [1, Lemmas 2 to 4 and Theorem 4] with the predicate changed, as described above.
- The classical bounds are those of [3, 4] as stated there; 0.23619 is the value of one padded one-wise pair and an upper end of classical streaming approximability, not its exact value.
- The space bound O(log⁵ n) is the one of [1, Lemma 4] for constant ε and m ≤ poly(n), with n and m known in advance and free public random bits.
- Theorem 2 is a Claim in the same way. Lemma B is checked in Lean (below) and by a script in exact arithmetic. 0.11907 is the value of one padded one-wise pair, rounded up.

## Checks

- [sim/lp3and.py](sim/lp3and.py) builds the linear program of Lemma A for any bucket profile, with or without the two-endpoint terms. As a consistency check with [3], its value with one-endpoint terms only stays below 2/9 on every profile tried.
- [sim/opt2.py](sim/opt2.py) optimizes sign-symmetric rounding profiles by coordinate ascent on buckets with edges sign(x)|x|^{2.2}, x uniform on [−1, 1].
- [sim/verify3and.py](sim/verify3and.py) rounds the profile to rationals, solves the linear program with a margin, rounds the solution to rationals and checks constraints 1 and 2 exactly; it asserts that the certified ratio exceeds 2/9 and that the one-endpoint value on the same profile stays below 2/9.
- [sim/lpk.py](sim/lpk.py) and [sim/verifyk.py](sim/verifyk.py) are the same linear program and exact check for clauses of k literals (k from the environment variable KAND); `KAND=4 python verifyk.py 14 11906/100000` certifies Lemma B with ratio 0.120531.
- [sim/classical_exact.py](sim/classical_exact.py) computes the padded one-wise values for k = 4 and k = 5 exactly over the real roots of the derivative and asserts 0.1190611 < 0.11907 for k = 4.

## Lean

[lean/](lean/) has no dependencies beyond the Lean core (version in `lean/lean-toolchain`). [lean/Max3AND/Data.lean](lean/Max3AND/Data.lean) holds the certificate of Lemma A as integers (edges and rounding probabilities in units of 1/1000, coefficients and multipliers in units of 10^-9), written by [sim/export_lean.py](sim/export_lean.py), which first checks the same inequalities in Python integers. [lean/Max3AND/Check.lean](lean/Max3AND/Check.lean) proves by kernel evaluation:

- `certificate_ok`: the edges increase from −1 to 1, the rounding probabilities lie in [0, 1], all multipliers are nonnegative, constraint 1 holds for all label triples, and constraint 2 holds for all records with ratio ρ_L = 0.24165 (`edges_ok`, `lam_ok`, `triples_ok`, `records_ok`);
- `rho_gt_classical`: 0.24165 > 0.23619;
- `records_fail_above`: the record check fails for a ratio above the value of one satisfied record, so the check has content.

[lean/Max4AND/Data.lean](lean/Max4AND/Data.lean) holds the certificate of Lemma B in the same units, written by [sim/export4_lean.py](sim/export4_lean.py), which first checks the inequalities in Python integers; in constraint 1 the product of four probabilities is in units of 10^-12, so the check is 1000 · H ≤ q_1 q_2 q_3 q_4. [lean/Max4AND/Check.lean](lean/Max4AND/Check.lean) proves by kernel evaluation:

- `certificate_ok`: the edges increase from −1 to 1, the rounding probabilities lie in [0, 1], all multipliers are nonnegative, constraint 1 holds for all multisets of four labels, and constraint 2 holds for all multisets of four record elements with ratio ρ_L = 0.12053 (`edges_ok`, `lam_ok`, `quads_ok`, `records_ok`);
- `rho_gt_classical`: 0.12053 > 0.11907;
- `records_fail_above`: the record check fails for a ratio above the value of one satisfied record.

[lean/axioms.txt](lean/axioms.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. Not formalized: the reductions from Lemmas A and B to Theorems 1 and 2 ([1, Lemmas 2 to 4 and Theorem 4]) and the classical bounds of [3, 4].

## Use of AI

The result, the scripts and this page were produced with Claude Opus 5.5.

## References

1. H. Wang, G. Yang. Exponential quantum space advantage for approximating Max-kSAT in the streaming setting. arXiv:2606.05366.
2. J. Kallaugher, O. Parekh, N. Voronova. Exponential quantum space advantage for approximating maximum directed cut in the streaming model. STOC 2024. arXiv:2311.14123.
3. J. Boyland, M. Hwang, T. Prasad, N. Singer, S. Velusamy. On sketching approximations for symmetric Boolean CSPs. arXiv:2112.06319.
4. C.-N. Chou, A. Golovnev, M. Sudan, S. Velusamy. Approximability of all Boolean CSPs with linear sketches. arXiv:2102.12351.
5. R. R. Saxena, N. G. Singer, M. Sudan, S. Velusamy. Improved streaming algorithms for maximum directed cut via smoothed snapshots. FOCS 2023, 855-870.
