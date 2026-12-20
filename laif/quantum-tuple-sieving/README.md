# Quantum k-tuple sieving with nested search and product codes

Written 25 Nov 2026.

Heuristic sieving algorithms for the Shortest Vector Problem in dimension d keep a list of 2^{md} lattice vectors and combine k of them at a time into shorter ones. The time of one sieving step is 2^{td}, and larger k trades time for memory. For k = 3, a quantum algorithm of [1] reaches t = 0.2846 at the minimal 3-tuple memory m = 0.1887. It nests amplitude amplification in the form of two-oracle search and restricts each search to the bucket of a random product code. In [1, Section 1.3] it is asked whether these techniques improve 4-tuple sieving. Quantum 3- and 4-sieves with a tailored filtering step before the search, and their trade-offs between time and memory, are given in [3], with concrete circuits and re-optimized parameters in [4].

Here the method of [1] is carried to k − 1 nested levels, one random product code per level, with free inner products in the configuration of the k-tuple.

**Theorem 1 (heuristic).** In the model of [1] (classical memory readable in superposition, 2^{o(d)} qubits), under the heuristics of [1, Section 4]:

1. 4-tuple sieving runs in time 2^{0.304496d + o(d)} with the minimal 4-tuple memory 2^{0.172370d + o(d)} (the memory exponent is 0.172369 up to 10⁻⁶). This concerns k = 4; with larger k, less time is possible at this memory (part 2 and [2, Table 2]).
2. For every memory exponent m in [0.1625, 0.1887), k-tuple sieving with some k ∈ {4, 5, 6} runs in time 2^{t(m)d + o(d)}, where t(m) is the entry of the table of Section 3 at the largest listed memory not above m. In particular t(m) < 0.2989 on this range.

Status: Claim (heuristic). The cost formula is evaluated and optimized by script, and the script reproduces the exponent 0.284551 of [1]; its derivation is the written argument of Sections 1 and 2. The exponents of Theorem 1 and the comparison with the previous best are checked in Lean, with the cost formula derived in a cost model from the cited primitives and the random-vectors heuristic (Section 6).

## Before and after

| Problem | Previous best bound | This work |
|---|---|---|
| Quantum 4-tuple sieving at the minimal memory 0.1724 | time 0.3178 [2, Table 3] | time 0.3045 |
| Quantum sieving with memory 2^{md}, m ∈ [0.1625, 0.1887) | time 0.2989, from the k-sieve at memory 0.1395 [2, Table 2] | t(m) from 0.2983 (m = 0.1625) to 0.2874 (m = 0.1846) |

## 1. The algorithm

A k-tuple solution is built along a chain: x₁; then x₂ with ⟨x₁, x₂⟩ ≈ cos t₁; then, for i ≥ 2, x_{i+1} with ⟨s_i/‖s_i‖, x_{i+1}⟩ ≈ cos t_i, where s_{i+1} = s_i − x_{i+1}, up to ‖s_k‖ ≤ 1. With list size 2^{md}, the expected number of chains is 2^{(km + Σ_i log₂ sin t_i)d}, and the memory is the smallest m with at least 2^{md} solutions, m = −Σ_i log₂ sin t_i/(k − 1).

Each level i has its own random product code C_i, whose centres lie at angle a_i from the vectors they hold, and a table of the list sorted by centre in classical memory readable in superposition, as in [1, Section 3.3]. A chain is found in one repetition when consecutive elements share a centre at every level, which happens with probability Π_i W(a_i, a_i | t_i)/p(a_i) for independent codes, with p and W the cap and wedge volumes of [1, Lemmas 2.7, 2.8]. The search is nested two-oracle search [1, Section 2.3.3]: the outer level looks for pairs (x₁, x₂) that share a centre, its check looks for x₃ in the bucket of s₂/‖s₂‖, and so on, with Grover search over the last bucket.

## 2. Cost

All quantities below are log₂(·)/d. With ℓ = Σ_i (p(a_i) − W(a_i, a_i | t_i)) repetitions, S = m − ℓ ≥ 0 solutions per repetition, T₀ = 2m + p(a₁) pairs in shared buckets and T₁ = 2m + W(t₁, a₁ | a₁) of them at the right angle, the time is

max(ℓ + m, ℓ + S + max(T₀ − S, T₁ − S + 2c₂)/2),

where c_i is the cost of completing a prefix at level i: c_{k−1} = (m + p(a_{k−1}))/2 for the last bucket, and c_i = max(0, m + W(t_i, a_i | a_i))/2 + max(m + p(a_i), 2c_{i+1})/2 for the levels in between: an amplification over the bucket with the angle test, nested in an amplification over the vectors at the right angle with the next check. The formula is used when a prefix has at most one completion in expectation, which holds at every configuration reported here; the scripts reject other configurations. For k = 3 this is equation (4) of [1].

At the minimal 4-tuple memory, cos tᵢ = (1/4, 1/√6, √(3/8)) and the optimal cos aᵢ = (0.232941, 0.421080, 0.421080) give ℓ = 0.132126, S = 0.040243, buckets of 2^{0.1321d}, 2^{0.0316d} and 2^{0.0316d} vectors, and equal preprocessing and search costs of 0.3044954.

## 3. Trade-off

| Memory m | Best k | Time t(m) |
|---|---|---|
| 0.1625 | 6 | 0.298262 |
| 0.1650 | 6 | 0.296819 |
| 0.1675 | 6 | 0.295704 |
| 0.1700 | 5 | 0.294325 |
| 0.1725 | 5 | 0.292943 |
| 0.1750 | 5 | 0.292125 |
| 0.1775 | 4 | 0.289575 |
| 0.1800 | 4 | 0.288099 |
| 0.1825 | 4 | 0.287459 |
| 0.1846 | 4 | 0.287314 |
| 0.1900 | 3 | 0.280649 |
| 0.1925 | 3 | 0.279693 |
| 0.1929 | 3 | 0.279680 |

Each entry for memory 0.1625 to 0.1846 is the time of a configuration found by numerical optimization, rounded up to six decimals so that it is an upper bound for that memory; the optimizer's own six-decimal values in `sim/curve.csv` are lower by 9·10⁻⁶ to 26·10⁻⁶. The three entries for k = 3 (memory 0.1900 to 0.1929) lie outside the range [0.1625, 0.1887) of Theorem 1, part 2, and are not part of the certified table of Section 6. They are the algorithm of [1] with other inner products in the configuration, which [1, Lemma 3.16] covers; they are implied by [1] and listed for comparison, with the optimizer's six-decimal values.

## 4. Measurements

- [`sim/k3_reproduce.py`](sim/k3_reproduce.py): the cost formula with the angles of [1, proof of Theorem 3.1] gives 0.284551, and optimizing the angles returns the same point.
- [`sim/k4_chain.py`](sim/k4_chain.py): the cost for general k; for k = 4 at the minimal memory it checks the chain count m⁴ p(t₁)p(t₂)p(t₃) = m and finds 0.304495.
- [`sim/k4_explicit.py`](sim/k4_explicit.py): the closed form of Section 2 for k = 4, which agrees with the recursive one, with the count of chains per repetition equal to S.
- [`sim/k_general.py`](sim/k_general.py) and [`sim/curve.py`](sim/curve.py): free chain angles and the table of Section 3, written to `curve.csv`.
- [`sim/envelope.py`](sim/envelope.py): compares the table with the lower envelope of the quantum points of [2, Tables 2, 3 and Figure 1], [1] and [3, Tables 4, 5], [4, Table 2], and of the quantum 2-sieves at memory 0.2075, extended to larger memory, with the k = 3 entries counted as known; the entries for k ≥ 4 lie below it for every memory bound from 0.1625 to 0.1875.

Run each with `python <script>` in `sim/` (SciPy needed).

## 5. Limits

- The bounds are heuristic, under the assumptions of [1, Section 4] on the list vectors, and hold up to 2^{o(d)} factors.
- The argument of [1, Lemma 3.16] is carried to more levels, where the expected number of good vectors in a bucket per prefix is at most one; only upper bounds on these counts enter.
- Memory is classical memory readable in superposition, with unit cost per access, as for all the exponents compared here. With an access cost that grows with the list size, the exponents change, see [4, Section 3.4].
- The exponents of the table come from numerical optimization and are not claimed optimal.
- Lean covers the arithmetic of Theorem 1 and the derivation of the cost formula from the nested search in an abstract cost model, with the cited primitives and the random-vectors heuristic of [1] as named hypotheses (see Section 6). Operation counts of the sieve program with polynomial overhead factors are bounded by 2^{(t+ε)d} for large d under the search bound of [5, Theorem 3] (modules `U09W1_*`).

## 6. Lean

`lean/` (Lean 4.36.0-rc1, Mathlib revision pinned in `lean/lakefile.toml`; only `propext`, `Classical.choice` and `Quot.sound`, listed in `lean/axioms.txt`). The sieve predicate `Ach k m t` says that k-tuple sieving runs with memory exponent m and time exponent t. The hypothesis `NestedSearchCost Ach` states that every admissible configuration of chain cosines and bucket cosines achieves the time given by the cost formula of Section 2 (the algorithmic model and heuristics of [1], carried to k − 1 nested levels); `AchMono Ach` states that more memory and more time are allowed.

- `TupA`: the cap and wedge exponents and the cost formula, with the exponent 0.284551 of [1] at k = 3 (`k3_reproduces`).
- `TupB`: the 4-tuple configuration at the minimal memory: `memExp4` lies in (0.172368, 0.172370), the chain count 4m + Σ p(t_i) = m, and the cost formula is enclosed in [0.3044949, 0.3044954] (`time4_enclosure`, `time4_lt_previous`).
- `TupC1`, `TupC1Enc`, `TupC2`: the certified time bounds of the table rows for k = 4, 5, 6 and k = 3, 4.
- `TupMain`, `U09T1_*`, `U09X_Main` use the optimizer's six-decimal values of the table (`TupMain.table`, with `U09T1.tableTol` adding 10⁻⁶); the entries of Section 3 above are the rounded-up entries `U09T2.tPlus` of the modules `U09T2_*` below.
- `TupMain`: `theorem1_part1` (memory exponent 0.172369 ± 10⁻⁶ and time 0.3045), `theorem1_part2` and `theorem1_part2_table` (for every m in [0.1625, 0.1887) there are k in {4, 5, 6} and a time t < 0.2989 with `Ach k m t`, with the table entry up to the six-decimal tolerance), `compare_part1`, `table_lt_prev` (the comparison with the previous best: 0.3045 < 0.3178 and every table entry below 0.2989).
- Non-vacuity: `NestedSearchCost_content`, `theorems_instance`, `theorem1_part1_needs_hypothesis`, `theorem1_part2_needs_hypothesis`, `time4_bad_gt` (another 4-tuple configuration exceeds the bound).

- `TupE`: the derivation of the cost formula. The nested search is a program (`sieveProg`: repetitions of the table build and a two-oracle search whose check is completed by nested searches) in a cost model (a search over 2^{Nd} candidates with 2^{Sd} marked elements costs 2^{((N+S)/2 + c)d}, sequential parts cost the maximum, repetitions add). `nestedSearchCost_derived` proves `NestedSearchCost` for the model, and `theorem1_part1_derived`, `theorem1_part2_derived` are the theorems of `TupMain` with no hypothesis on the cost formula; `stdModel_hyp`, `part1_std`, `part2_std` give the standard model. Non-vacuity: `nestedSearchCost_fails_without_grover`, `part1_fails_without_grover`, `achMono`.

`TupMin` proves the minimality: every valid strategy with three levels (4-tuples), including the chain-closing condition, has memory exponent at least the value at the configuration (1/4, 1/√6, √(3/8)), which lies in (0.172368, 0.172370) (`min_memory_valid`, `min_memory_interval`, `theorem1_part1_minimal`), the minimum being attained (`minimal_instance`); the chain-closing condition is necessary (`open_chain_below`); and the table of part 2 is stated with its tolerance (`part2_tolerance`, `part2_tolerance_model`, with the exact form `part2_exact_below` and the instance `part2_exact_instance`). The Lean statement of part 1 is for the configuration (1/4, 1/√6, √(3/8)) with memory exponent 0.172369 ± 10⁻⁶ and time 0.3045; that no 4-tuple configuration has smaller memory and the o(d) terms are not modelled. The table entries of part 2 hold with a tolerance of 5·10⁻⁶ in the memory and in the time. In `TupE`, a strategy is counted by `Ach` only if its chain closes (the chain-closing condition is part of `Valid`; `valid_cfg4` is the k = 4 configuration, `not_valid_open_chain` and `not_ach_open_chain` show that an open chain is not counted). `GroverRule` is restricted to 0 ≤ S ≤ N and c ≥ 0, and for cosines in (0, 1) the guard wq < 1 of `WedgeVolume` already implies the range condition |α − β| ≤ θ ≤ α + β of [1, Lemma 2.8] (range lemma in `TupE`). `TupAxioms` lists `#print axioms` for every main theorem.

**Assuming:** the cost formula holds in the model of `TupE` under four named hypotheses: `GroverRule` (amplitude amplification and the two-oracle search of [1, Sec. 2.3.3]), `CapVolume` ([1, Lemma 2.7]), `WedgeVolume` ([1, Lemma 2.8]) and `RandomLike` (the heuristic of [1, Sec. 4] that the list vectors behave like random vectors). The sieve of Theorem 1 is heuristic in this sense, as in [1]. `TupMain` states the theorems for an abstract `NestedSearchCost`, and `TupE` instantiates it. For Theorem 1.2 the statement `U09M1.theorem1_2_derived` takes only these four rules (`TupE.ModelHyp`) as its assumed premise: `NestedSearchCost` and `AchMono` are derived from them there and are not arguments.

Modules `U09T1_Main`, `U09T1_Rows`, `U09T1_NonVac` (`theorem1`, `theorem1_part2_exact_table`, `tableTol_lt_prev`): Theorem 1 in the form of its statement, with the cost formula of the nested two-oracle search carried to k − 1 levels (`TupMain.NestedSearchCost`) as a named hypothesis. The minimal memory exponent of the 4-tuple configuration (`MinimalMemory4`, the smallest memory among all closing chains of four unit vectors with cosines in (0, 1), as in the k-sieve of [2]) is proved in Lean as `U09X.minimalMemory4`: the memory exponent is minus one sixth of the binary logarithm of the product of the three squared sines, and the product is maximal at the cosines (1/4, 1/√6, √(3/8)). The forms `U09T1.theorem1` and `theorem1_canon` take it as the argument `hmin`, which `U09X.minimalMemory4` supplies; `U09X.theorem1` has no such argument. Both parts hold at the listed memories with time tolerance 10⁻⁶ (one unit in the last place of the six-decimal table); rows 8 to 10 of the table (memories 0.18, 0.1825, 0.1846) are certified at memory at most the listed value, with logarithms enclosed by rational intervals decided by the kernel. Non-vacuity: the chain with cosines (1/4, 1/√6, √(3/8)) closes with norm 1, the memory bound fails without the closing condition, the sieve conclusions fail without `NestedSearchCost`, and both parts hold for the canonical sieve predicate. Not modelled in Lean: the o(d) terms (exponents are real numbers), and the link of the constants 0.2989 and 0.3178 of [2], which enter as numerals.

Modules `U09T2_Interval`, `U09T2_Regime`, `U09T2_Rows`, `U09T2_Main` (`U09T2.theorem1_2`): Theorem 1.2 for the memory range [0.1625, 0.1887). Under the cost hypothesis of the nested search (`TupC2.NestedSearchCost`) and monotonicity of the sieve predicate (`U09T2.theorem1_2` takes both as arguments; `U09M1.theorem1_2_derived` below derives both from the four model rules), for every memory m in the range there is k ∈ {4, 5, 6} with a sieve of memory 2^{md+o(d)} running in time 2^{t⁺(m)d+o(d)}, where t⁺(m) is the table entry at the largest listed memory not above m and t⁺(m) ≤ 0.298262 < 0.2989. Every table row is a configuration of chain cosines and bucket cosines with seven decimals; the regime conditions of the cost formula (the chain closes with all squared norms in [0.99, 2], chain cosines at most 0.596, positive cap counts, positive first wedge count, negative later wedge counts, positive number of solutions per repetition, the second moment condition on the sums of the cap exponents) and the bound on the value of the cost formula are certified by rational interval arithmetic with soundness lemmas (`U09T2_Interval`, `U09T2_Regime`, `U09T2_Rows`), with two exact identities of the exponents. The derivation that the nested (k − 1)-level search attains the cost formula is the hypothesis `TupC2.NestedSearchCost`, which `U09T2.theorem1_2` takes as an argument; `TupE.nsc_c2` derives it for the cost model `Ach M` from the four named hypotheses of `TupE`.

Modules `U09M1_Main`, `U09M1Axioms` (`U09M1.theorem1_2_derived`): Theorem 1.2 for every model of the four rules. For every model M of the primitives with `TupE.ModelHyp M` (`GroverRule`, `CapVolume`, `WedgeVolume`, `RandomLike`) and every memory exponent m with 0.1625 ≤ m < 0.1887, kOf m is in {4, 5, 6}, `TupE.Ach M (kOf m) m (tPlus m)` holds, and tPlus m ≤ 0.298262 < 0.2989. The cost hypothesis of the nested search comes from `TupE.nsc_c2` and the monotonicity of the sieve predicate from `TupE.achMono`, so neither `NestedSearchCost` nor `AchMono` is an argument. `theorem1_2_std` is the statement for the standard model (search cost (N + S)/2 + c, cap and wedge volumes, expected counts m + v), with the instance `theorem1_2_std_instance` at m = 0.17, where kOf = 5 and tPlus = 0.294325 (`table_at_017`). `tPlus_monotone_table` checks the ten listed memory thresholds: tPlus equals the proved value there, and the six-decimal entry of `TupMain.table` lies below it by at most 2.6·10⁻⁵ for every m. Failing cases: `badModel_no_sieve` (for the model with search cost 1000, no strategy of time below 1000 exists), `conclusion_fails_badModel` (the conclusion of Theorem 1.2 fails for it at m = 0.17), `badModel_violates_grover_only` (this model violates `GroverRule` and satisfies the other three rules) and `conclusion_needs_model_rules`.
Modules `lean/Units/T09_Conc_a` (upper tail of the number of list vectors in a region), `T09_Row08` and `T09_Row09` (table rows of Theorem 1, part 2, at the memories 0.18 and 0.1825, with the exact memory bound).


Modules `lean/U09X_*` (Lean: cost model with named primitive costs): Theorem 1 in `U09X_Main.theorem1`. The minimum memory exponent over closing four-chains is proved in `minimalMemory4` (`memory4_lower`: for every valid chain the exponent is at least the value 0.172369 of the optimal chain, with the memory exponent written as minus one sixth of the binary logarithm of the product of the three squared sines, `memExp4_log`), the time exponent 0.3044954 of the minimum-memory chain and the table of the memories in [0.1625, 0.1887) with the listed time and tolerance 10⁻⁶ follow, with time below 0.2989 at every memory of the table. The nested search cost is derived from the algorithm in `nestedSearchCost`. The primitives are named hypotheses: `GroverRule` for search [1, Section 2.3.3], `CapVolume` and `WedgeVolume` for spherical volumes [1, Lemmas 2.7 and 2.8] and `RandomLike` for expected counts [1, Section 4]. `minimalMemory4_nonvac` (the extremal chain closes, and three cosines 1/10 give a smaller memory only without closing), `nestedSearchCost_nonvac` and `theorem1_nonvac` give instances in which the primitive hypotheses hold, and a constant search exponent of 1000 precludes both bounds.

Module `U09Q_Main` (`U09Q.theorem1_2`): the rounded form of Theorem 1, part 1. For every model `M` of the cost model of `TupE` satisfying the four primitive hypotheses `GroverRule` [1, Section 2.3.3], `CapVolume` and `WedgeVolume` [1, Lemmas 2.7 and 2.8] and `RandomLike` [1, Section 4], `theorem1_2` gives `Ach M 4 0.1724 0.3045`: 4-tuple sieving with memory exponent 0.1724 and time exponent 0.3045. It follows from `U09X.theorem1` (memory exponent 0.172369 < 0.172370, time exponent 0.3044954) by monotonicity of `Ach`. `theorem1_2_prev` states 0.3045 < 0.3178 [2, Table 3], and that the minimal memory exponent lies below 0.1724; `theorem1_2_mem_lower` shows that no closing 4-chain with cosines in (0, 1) has memory exponent at most 0.1723. `theorem1_2_nonvac` is the instance for the standard model `stdModel`, in which the four hypotheses hold. `theorem1_2_fails_badModel` gives a model with a search exponent of 1000, in which `CapVolume`, `WedgeVolume` and `RandomLike` hold, `GroverRule` fails, and `Ach badModel 4 0.1724 0.3045` fails. The same module compares each row of the six-decimal table (`rowNN_cmp`, rows 1 to 10, memory 0.1625 to 0.1846) with `U09T1.tableTol` and with the rounded-up entries `U09T2.tPlus`. The rows with memory 0.1900 to 0.1929 are outside the range of these tables (`row11_outside`, `row12_outside`, `row13_outside`).

Modules `U09W1_Discrete`, `U09W1_Sieve`, `U09W1_Main` and `U09W1Axioms` (standard axioms only): discrete operation counts of the sieve program. In the modules above the cost of a search is an exponent, and the polynomial factors in d are dropped. Here a search over N candidates with S marked elements and check cost c is a function g d N S c of the dimension d, and `costD g d P` is the operation count of a program P. The search bound enters as the named classical hypothesis `GroverD g`: there are C > 0 and k with g d N S c ≤ C (d+1)^k √(N S) c for 1 ≤ S ≤ N and c ≥ 1 (the expected number of iterations of the search with an unknown number t ≤ 3N/4 of marked elements is at most (9/2)√(N/t) [5, Theorem 3], applied O(1) times per marked element to find all of them; two-oracle search [1, Section 2.3.3]). The hypothesis `GroverPos g` says that a search costs at least one operation (1 ≤ g d N S c); it holds for g = √(N S) c (`gSqrt_pos`). `costD_le_exp`: under `GroverD g` and `GroverPos g`, for every well-formed program P and every ε > 0 there is D0 such that costD g d P ≤ 2^{(cost M0 P + ε) d} for all d ≥ D0 (`costD_nonneg` gives 1 ≤ costD). `sieve_discrete`: for a model M with `ModelHyp M`, `Ach M k m t` and ε > 0, there is a list L of sieve levels with memory at most m such that the operation count of the sieve program of L is at most 2^{(t+ε)d} for all large d; well-formedness of the program follows from the validity of L (`wf_sieve`), and `cost_eq_M0` identifies the exponent cost of the program with its cost in the model M0 under `GroverRule`. `GroverD` stays a named hypothesis (its content is the classical search bound of [5, Theorem 3]). Instances: `gSqrt_D`, `nonvac_one_level` (exponent 1/2, cost 2^{d/2}), `nonvac_two_level` (exponent 5/2) and `sieve_discrete_instance` (the standard model at memory exponent 0.17, search family √(N S) c, operation count at most 2^{(tPlus(0.17)+ε)d}). Failing cases: `gLin_not_D` and `lin_exponent_fails` (the linear search cost g = N S c is not bounded by `GroverD`, and its cost 2^{2d} exceeds 2^{1.5d}) and `no_lower_bound_counterexample` (a search function with `GroverD` and a nested search with cost-zero inner search, so that costD is 2^{10d} against exponent 0: `GroverPos` is needed in `costD_le_exp`).

## References

1. L. Engelberts, Y. Chen, A. S. Gilani, M.-I. van Hoof, S. Jeffery, R. de Wolf. An improved quantum algorithm for 3-tuple lattice sieving. arXiv:2510.08473.
2. E. Kirshanova, E. Mårtensson, E. W. Postlethwaite, S. Roy Moulik. Quantum algorithms for the approximate k-list problem and their application to lattice sieving. ASIACRYPT 2019, IACR ePrint 2019/1016.
3. A. Chailloux, J. Loyer. Classical and quantum 3 and 4-sieves to solve SVP with low memory. PQCrypto 2023, IACR ePrint 2023/200.
4. M. Khajeian. Concrete quantum circuit implementations and resource estimates for the quantum 3 and 4-sieves. IACR ePrint 2026/2895.
5. M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschritte der Physik 46, 1998. arXiv:quant-ph/9605034.

## Use of AI

The algorithm, the analysis, the scripts and this text were produced with the help of Claude Opus 5.5.
