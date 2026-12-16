# Quantum listing of all collisions of a function

Written 8 Dec 2026.

**Setting.** A function f : [N] → [M] is given by queries x ↦ f(x). A *class* is a value u with c_u ≥ 2 preimages; L is the number of classes and K = Σ_u C(c_u, 2) the number of colliding pairs. The task is to output every class with all its preimages. As in [1], a quantum algorithm may use a quantum random access memory (QRAM) that reads classical data written during the run, and time counts queries, elementary gates and QRAM operations.

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | list all collisions of an arbitrary f | Õ(N^{2/3} (1+L)^{2/3} + √N Σ_u √c_u), implied by [2] (a new walk for each class); Õ(N^{2/3} K^{1/3}) for random functions [1] | Õ(N^{2/3} (1+K)^{1/3} + N^{1/2} K^{3/4} + √N Σ_u √c_u) time; the minimum of both bounds by running the two algorithms alternately | Lean, assuming [1, 3, 4, 5, 6] as hypotheses: cost accounting of Theorem 1 and Corollary 2, Lemmas 2 to 4, expected cost of one search; checked by script |
| Cor 2 | the same, with the promise that every class has two elements | Õ(N^{2/3} (1+K)^{2/3}), implied by [2] | Θ̃(N^{2/3} K^{1/3}) queries and time for 1 ≤ K ≤ N^{2/5} pairs, with the lower bound implied by [4, Theorem 12] | Lean, assuming the lower bound [4, Theorem 12]; upper-bound arithmetic and lower-bound constants in Lean |

The algorithm of [1] reuses the state of a quantum walk after each collision it outputs, and its analysis uses that f is random. Corollary 2 gives the same bound for every function whose classes have two elements, and Theorem 1 extends it to all functions, by removing each class completely from the domain of the walk and by keeping the marked fraction of every walk bounded away from 1.

## 1. One walk

Let D ⊆ [N] be stored in QRAM, given by its complement, with |D| ≥ N/2. The walk of [2] runs on the Johnson graph J(D, r) of r-subsets of D, and a subset is *marked* if two of its elements have the same value. With the search framework of [3] it has setup O(r) queries, update O(1) queries and spectral gap Ω(1/r). The quantum radix tree of [1, Section 5] keeps the subset with the counts of its values, handles a domain given by its complement, and makes updates and checks take Õ(1) time with QRAM. Write q = r(r−1)/(|D|(|D|−1)), and for a class with c ≥ 2 elements in D let μ_c = C(c, 2) q, the expected number of its pairs in a random r-subset. The marked fraction is ε ≤ Σ_c μ_c.

**Lemma 2.** If L' ≥ 1 classes have at least two elements in D, then ε ≥ min{1, L'q}/2.

*Proof.* Fix two elements of D in each such class, which gives L' disjoint pairs, and let X be the number of these pairs inside a uniformly random r-subset. A fixed pair lies in it with probability q, and two disjoint pairs with probability at most q². So E X = L'q and E X² ≤ L'q + (L'q)², and ε ≥ P(X > 0) ≥ (E X)²/E X² ≥ min{1, L'q}/2. ∎

**Lemma 3.** Let r ≤ |D|/2 and η = 1/1500. If a uniformly random r-subset of D is marked with probability at most 2η, then Σ_c μ_c ≤ 1/32.

*Proof.* Let K_c be the number of elements of class c in the random subset, and p_c = P(K_c ≥ 2). The counts of a sample without replacement are negatively associated [5], and the indicators of K_c ≤ 1 are non-increasing functions of disjoint coordinates, so 1 − 2η ≤ P(all K_c ≤ 1) ≤ Π_c (1 − p_c) ≤ exp(−Σ_c p_c), and Σ_c p_c ≤ 4η < 1/352. Write λ_c = c r/|D|. If λ_c ≤ 1, let Y = C(K_c, 2). Then E Y = μ_c ≥ λ_c²/8, and from C(K, 2)² = C(K, 2) + 6 C(K, 3) + 6 C(K, 4) and E C(K_c, j) ≤ λ_c^j/j! we get E Y² ≤ μ_c + λ_c³ + λ_c⁴/4 ≤ 11 μ_c, so p_c ≥ (E Y)²/E Y² ≥ μ_c/11. If λ_c > 1, a subset of ⌊|D|/r⌋ ≥ 2 elements of the class has λ ∈ [1/2, 1], so p_c ≥ 1/352 by the first case and monotonicity, which is impossible. Hence Σ_c μ_c ≤ 11 Σ_c p_c ≤ 44η ≤ 1/32. ∎

## 2. Chained walks

**Lemma 4.** Let |ψ⟩ be the uniform superposition over the marked r-subsets of D. For a marked S let X(S) be the elements of S whose value occurs at least twice in S, let U(S) be their values, and let D' be D without all elements whose value lies in U(S). Measuring X(S) gives some X, and leaves the uniform superposition over the unmarked (r − |X|)-subsets of D'.

*Proof.* For fixed X with values U, the map S ↦ S \ X is a bijection from the marked S with X(S) = X onto the unmarked (r − |X|)-subsets of D'. It is well defined: S \ X has no repeated value, since every repeated value of S is in U, and S \ X contains no element with a value in U, since such an element would be in X. It is onto: for an unmarked S' ⊆ D' of size r − |X|, the set S' ∪ X is marked and its repeated values are exactly U, so X(S' ∪ X) = X. It is injective since S = S' ∪ X. All amplitudes are equal. ∎

A search that fails leaves the uniform superposition over the unmarked r-subsets, since the check is measured [1, Section 4]. In both cases the next search starts from the uniform superposition |U⟩ over the unmarked vertices of the current Johnson graph. From |U⟩ the search runs by phase estimation of the search iterate of [3], whose two eigenvectors in the plane of |U⟩ and the marked state have eigenphases ±2θ with sin² θ = ε and give |U⟩ with equal weight. If ε ≤ 1/2, then 0 < θ ≤ π/4 and the two eigenphases are 4θ apart, and estimating the phase with precision 2^{−i} for i = 1, 2, …, each level twice, and measuring the check finds a marked vertex with probability at least 1/3 once 2^{−i} < θ/4; otherwise the check returns |U⟩. This takes O(ε^{−1/2} √r) expected time, and when no class is left a precision r/(8N) certifies this with error N^{−3} after O(log N) repetitions, in Õ(N/√r) time.

## 3. Listing

**Theorem 1.** All classes of f, with all their preimages, can be listed, correctly with high probability, in Õ(N^{2/3} (1+K)^{1/3} + N^{1/2} K^{3/4} + √N Σ_u √c_u) expected time, and with the promise that every class has two elements in Õ(N^{2/3} (1+K)^{1/3} + N^{1/2} K^{3/4}) expected time. Running this algorithm and the one with a new walk for each class alternately, with doubling time budgets, gives the minimum of the two bounds; neither bound is smaller for all f, since one class of N^{0.3} elements favours the second.

*Proof.* If N < 12, read f. Otherwise start with D = [N]. For a guess g = 1, 2, 4, … of K, set r_g = min{⌈N^{2/3} g^{1/3}⌉, ⌈N/√g⌉, ⌊N/4⌋}; if g ≥ N^{2/3}, read the rest of f in O(N) time and finish, and otherwise r_g ≥ 2 and a stage runs. It starts with a test: draw O(log N/η) uniformly random r_g-subsets of D classically, in Õ(r_g) time; if more than a fraction 3η/2 of them are marked, double g and start again. Otherwise, with high probability, the hypothesis of Lemma 3 holds; set up the walk on J(D, r_g) and repeat the search of Section 2. After each find with outcome X and values U, find the remaining preimages of every u ∈ U by Grover search over [N], one at a time [6] (O(√(N c_u)) time for all of them and a final search that finds nothing; with the promise, X already holds both preimages and nothing is searched), output the class, and remove all its preimages from D, with their entries in the walk's state as in Lemma 4. A stage ends when no class is left, which ends the run, or after 2g classes, which starts the next stage with 2g. When the walk's subsets shrink below r_g/2 elements, the walk is set up again on the current D in O(r_g) time. If D drops below N/2, more than N/2 elements lie in classes; since c ≤ 2C(c, 2) for c ≥ 2, this gives N ≤ 4K, and reading the rest of f in O(N) = O(N^{1/2} K^{1/2}) time finishes the run.

Let D_0 be the set D at the start of a stage. Within the stage D keeps at least N/2 ≥ |D_0|/2 ≥ 6 elements and the walk's subsets have at most r_g elements, so q grows by a factor at most 12 and, by Lemma 3, ε ≤ 12 Σ_c μ_c ≤ 3/8 for every search of the stage, as Section 2 requires. A test fails only if ε > η for the r_g-subsets, and ε ≤ Σ_c μ_c ≤ K · 8 r_g²/N² ≤ 32 K/g by ⌈N/√g⌉ ≤ 2N/√g, so tests fail only for g ≤ 32 K/η. In particular g reaches N^{2/3} only after a failed test or after a stage that found 2g classes, so then K = Ω(N^{2/3}) and reading f in O(N) = O(N^{1/2} K^{3/4}) time is within the bound. A stage that is not ended by its last search finds 2g ≤ 2L ≤ 2K classes. So the run ends with g = O(K + 1), and failed tests cost Õ(r_g) each, within the cost of their stage.

In a stage with guess g, at most 2g classes are found, the classes are found while l = L', L' − 1, … classes are left, and by Lemma 2 the l-th find from the end costs O(√r_g + N/√(r_g l)) expected time. Since Σ_{l ≤ k} l^{−1/2} ≤ 2√k, a stage costs O(r_g + g√r_g + N √(g/r_g)) including its set-ups, its last search Õ(N/√r_g), and set-ups after shrinking, at O(r_g) per r_g/2 removed elements. With r_g as chosen, this is O(N^{2/3} g^{1/3}) when g ≤ N^{2/5} and O(N^{1/2} g^{3/4}) otherwise, so the stages add up to Õ(N^{2/3} (1+K)^{1/3} + N^{1/2} K^{3/4}). The Grover searches for the remaining preimages cost Σ_u O(√(N c_u)), and nothing with the promise. With error N^{−c} for each of the poly(N) steps, at a further factor O(log N), the run is correct with high probability. ∎

**Corollary 2.** With the promise that every class has two elements and that there are at most K ≤ N^{2/5} colliding pairs, K ≥ 1, all collisions can be listed in Õ(N^{2/3} K^{1/3}) time, and Ω(N^{2/3} K^{1/3}) queries are needed.

*Proof.* The upper bound is Theorem 1 with the promise, since N^{1/2} K^{3/4} ≤ N^{2/3} K^{1/3} for K ≤ N^{2/5}. For the lower bound, let f : [N] → [M] be uniformly random with M = ⌈N²/K⌉, and let Z be its number of colliding pairs. The pair indicators are pairwise independent, so Z has mean μ = C(N, 2)/M ∈ [K/4, K/2] (for N ≥ 4K) and variance at most μ. The expected number of triples with equal values is at most N³/M² ≤ K²/N ≤ N^{−1/5}. We show that with probability at least a constant c > 0, j ≤ Z ≤ K and all classes have two elements, where j = ⌈K/8⌉ for K ≥ 64 and j = 1 otherwise:
- K ≥ 64: by Chebyshev, P(Z < μ/2) ≤ 4/μ ≤ 16/K and P(Z > K) ≤ μ/(K − μ)² ≤ 2/K, so c = 1/2 − o(1).
- 3 ≤ K < 64: P(Z ≥ 1) ≥ μ²/E Z² ≥ μ/(1 + μ) ≥ K/(K + 4) and, by Markov, P(Z > K) ≤ μ/(K + 1) ≤ K/(2K + 2), so c ≥ 3/7 − 3/8 − o(1).
- K ∈ {1, 2}: P(Z ≥ 1) ≥ μ/(1 + μ) ≥ K/(K + 4), and P(Z ≥ K + 1) ≤ E C(Z, K + 1) ≤ μ^{K+1}/(K + 1)! + o(1), where the main term counts K + 1 disjoint pairs, and K + 1 pairs that share elements span v elements in c' < v/2 groups of equal values, which happen with probability M^{c' − v} among at most N^v choices, so they add O(1/N); so c ≥ 1/5 − 1/8 − o(1) for K = 1 and c ≥ 1/3 − 1/6 − o(1) for K = 2.

An algorithm for Corollary 2 that is correct with probability 2/3 therefore finds j 2-collisions of a random function into a set of size M with probability at least 2c/3, and this needs Ω(j^{2/3} M^{1/3}) = Ω(N^{2/3} K^{1/3}) queries by [4, Theorem 12], which is applied here to random functions from a domain of size N to a range of size M; that this regime is covered by the statement of [4, Theorem 12] is part of the hypothesis `LiuZhandry`. ∎

## Scripts

`sim/reuse_check.py` checks Lemma 4 and Lemma 2 exhaustively for 400 random functions on 3 to 11 elements and every subset size r: for every outcome X of the extraction, the sets S \ X over the marked S with X(S) = X are exactly the unmarked (r − |X|)-subsets of D', each once (75,249 outcomes in 2,924 instances), and the marked fraction lies between min{1, L'q}/2 and the number of colliding pairs times q.

`sim/lemma3_check.py` checks the per-class steps of Lemma 3 exactly with hypergeometric counts, for all sets of up to 120 elements, class sizes c ≥ 2 and 2 ≤ r ≤ N/2 (279,070 cases): E C(K, j) ≤ λ^j/j! for j = 3, 4, μ_c ≥ λ²/8, and P(K ≥ 2) ≥ μ_c/11 for λ ≤ 1 and ≥ 1/352 for λ > 1. For random class structures with up to 3,000 elements it computes the marked fraction exactly and asserts Σ_c μ_c ≤ 1/32 whenever the fraction is at most 2η.

## Lean

`lean/CollList` (Lean 4, Mathlib revision pinned in `lean/lakefile.toml`) checks Lemmas 2, 3 and 4, the expected cost of one search, and counting steps.

- `lemma2`: Lemma 2, for every finite domain D and 2 ≤ r ≤ |D|.
- `lemma3`: Lemma 3, assuming `NegAssocSample`, the negative association of a random r-subset [5, Theorem 2.11].
- `lemma4`: the bijection of Lemma 4, as an equality of the numbers of subsets on both sides, with the map S ↦ S \ X.
- `search_expCost`: the search of Section 2, with levels i = 1, 2, … run twice each, has expected cost at most 136 κ (⌊√s⌋ + 1)/√ε for a marked fraction 0 < ε ≤ 1/2 of the s-subsets, where a level costs κ 2^i (⌊√s⌋ + 1). It assumes `PhaseSearchSpec`: a level with 2^{−i} < θ/4 and sin² θ = ε fails with probability at most 2/3.
- Non-vacuity: `lemma2_content`, `lemma4_content`, `phaseSpec_content` and, for r = 0, `negAssoc_zero` give instances of the hypotheses, and `lemma3_needs_marked`, `lemma4_needs_admissible`, `negAssoc_needs_monotone` and `searchLoop_needs_spec` show that the conclusions can fail without them.

The counting steps:

- `pair_prob`: r²/(4P²) ≤ r(r − 1)/(P(P − 1)) for 2 ≤ r ≤ P, the lower bound on the probability q that a fixed pair lies in a random r-subset.
- `second_moment`: min{1, x}/2 ≤ x/(1 + x) for x ≥ 0, the last step of Lemma 2.
- `choose_two_sq`: C(k, 2)² = C(k, 2) + 6 C(k, 3) + 6 C(k, 4) for every k, the identity in Lemma 3.
- `second_moment_class`: if 0 ≤ λ ≤ 1 and μ ≥ λ²/8, then μ + λ³ + λ⁴/4 ≤ 11 μ, the bound E Y² ≤ 11 μ_c of Lemma 3.
- `sum_le_of_exp`: if 0 ≤ η ≤ 1/4 and 1 − 2η ≤ exp(−S), then S ≤ 4η, the bound Σ_c p_c ≤ 4η of Lemma 3.
- `eta_constants`: 4η < 1/352 and 44η ≤ 1/32 for η = 1/1500, and 12/32 ≤ 3/8 ≤ 1/2, the constants of Lemma 3 and Theorem 1.
- `inv_sqrt_step` and `reuse_sum`: Σ_{l ≤ k} l^{−1/2} ≤ 2√k, the sum over the chained searches in Theorem 1.
- Non-vacuity: `second_moment_class_content` shows that the hypotheses of `second_moment_class` hold for λ = 1 and μ = 1/8, and that the factor 11 cannot be replaced by 10 there.

`lean/CollListMain.lean` (standard axioms only) checks the cost accounting of Theorem 1 and Corollary 2, on top of `lean/CollList`:

- `stage_cost`: one stage with guess g, 1 ≤ g < N^{2/3}, costs at most 60 · N^{2/3} g^{1/3} for g ≤ N^{2/5} and 60 · N^{1/2} g^{3/4} otherwise, from the walk cost r_g + g √r_g + N √(g/r_g) with the optimal r_g (`rg_bounds`, `balance_identities`, `cost_comparison`).
- `stages_sum`: the stages g = 1, 2, 4, …, 2^G add up to at most 8 (N^{2/3} (2^G)^{1/3} + N^{1/2} (2^G)^{3/4}).
- `listing_total_cost`: if stage i costs at most C₀ times the stage cost, 2^I < N^{2/3} and 2^I ≤ 4(K + 1), the total is at most 1000 C₀ (N^{2/3} (K + 1)^{1/3} + N^{1/2} (K + 1)^{3/4}).
- `listing_cost`: the expected cost of the chain of stages followed by the recovery of the preimages, in the query model of `lean/QueryModel.lean`, is at most 56 · 96000 · 5C (N^{2/3} (K + 1)^{1/3} + N^{1/2} (K + 1)^{3/4}) + B √N Σ_u √c_u. It assumes `RadixCost` (set-up cost of the radix tree [1]), a walk cost bounded by `walkBudget` (the walk of [1] with the phase search of [3], see `find_expCost`, `find_sum`, `restart_cost`) and `GroverCost` (the search for the preimages of a class [6]).
- `failed_test_bound`, `search_marked_bound`, `pairProb_upper`, `pairProb_growth`: the marked fraction of a stage stays bounded after the classes found so far are removed, and a failed test is rare.
- `cor2_upper`: N^{1/2} K^{3/4} ≤ N^{2/3} K^{1/3} for 1 ≤ K ≤ N^{2/5}, and `cor2_stage_sum`: the two terms of Theorem 1 are at most 4 N^{2/3} K^{1/3} there.
- `cor2_chebyshev`, `cor2_mid`, `cor2_prob`, `demand_lower`, `lower_scale`, `cor2_lower`: the constants of the lower bound of Corollary 2. For K ≥ 64 and K/4 ≤ μ ≤ K/2, V ≤ μ: 4V/μ² + V/(K − μ)² ≤ 20/K; a positive constant 1/28 remains after a loss of at most 1/56; and the lower bound N^{2/3} K^{1/3} up to a factor 16 follows from the bound for finding j disjoint 2-collisions of a random function [4, Theorem 12], which enters as the hypothesis `LiuZhandry`.
- Non-vacuity: `stage_cost_content`, `stages_sum_content`, `listing_total_cost_content`, `listing_cost_content` (an explicit program for which `RadixCost` and `GroverCost` hold), `failed_test_bound_content`, `cor2_upper_content`, `cor2_lower_content` (`LiuZhandry` holds for an explicit instance and fails with zero queries), `MNRSIterateCost_content`; `cor2_upper_needs_range` and `listing_total_cost_needs_cost` give inputs outside the stated range where the conclusion fails.

`lean/axioms.txt` lists the axioms of the printed theorems: only `propext`, `Classical.choice` and `Quot.sound`.

`lean/Units/` (standard axioms only, `lean/axioms.txt`, each module with its `*Axioms` file) holds the steps of Theorem 1 and Corollary 2 for the run, in the model of `QueryModel` and `CollListMain`: `T01_Link_Classes` (the number K of colliding pairs counts the pairs a < b with f a = f b; a set of classes has at most K elements and total size at most 2K; removing the values of an admissible extraction removes exactly those classes and the pairs inside them), `T02_Stage_Guess` (the guess of stage i is 2^i, the domain has at least N/2 elements, and the guesses follow the number of colliding pairs), `T03_Test_Sampling` (the classical test of a stage: n independent random r-subsets, passing when at most 3ηn/2 are marked, with Chernoff bounds on both sides of the threshold), `T04b_Lift_Cost` (lifting a program over the level queries to the queries of a run preserves the expected cost), `T06_Empty_Search` (the final search that certifies that no class is left: each level fails with probability at most 2/3, so n levels fail with probability at most (2/3)^{2n}), `T07_Termination_Scans` (the three endings of a run by reading f in O(N) time are within the bound of Theorem 1), `T10_Adaptive_Stop` (adaptive number of stages: stages past the point where every reachable state is done cost nothing), `T11_Whp_Amplification` (every query is answered correctly with probability at least 1 − δ, the union bound over at most m queries, amplification of a step with success probability at least 2/3 by an odd number of repetitions), `T12_Cor2_Moments` (for a uniform f, the pair indicators are pairwise independent with probability 1/M, the number of colliding pairs has mean C(N,2)/M and variance at most the mean, and the expected number of equal triples is at most N³/M²), `T18_AlgB_Arithmetic` (the cost h r + h√r + N√(h/r) of a stage of the second algorithm with a new walk for each class).

**Assuming:** negative association [5], the walk and its search iterate [1, 3] (`MNRSIterateCost`, `PhaseSearchSpec`), the set-up cost of the radix tree [1] (`RadixCost`), Grover search [6] (`GroverCost`) and the lower bound [4, Theorem 12] (`LiuZhandry`).

`CollListFix` restates two assumptions. The walk cost is `MNRSWalkCost` (setup, update and check costs and the gap `δ`), from which the cap `LevelCostCap` on one level follows (`walkCost_levelCap`, `level_cost_bound_walk`; `levelCostCap_needs_kappa` and `walkCost_needs_budget` show it can fail). The lower bound of [4, Theorem 12] is `LiuZhandryModel` over an abstract query model `CollModel` with a regime `Reg` and one universal constant `c`, and `cor2_lower_model` is Corollary 2 from it (`linModel_LZ`: the hypothesis holds in a model; `badModel_not_LZ`: it fails in another; `cor2_lower_model_content`). `CollListFixNA` gives an instance of negative association with r = 4 (`negAssoc_range4_two`), besides the case r = 0. The regime `Reg` is left abstract: that the regime |X| < |Y| is covered by [4, Theorem 12] is an assumption.

Module `CollListG` (directory `CollListG/`): the link K = Σ C(c_u, 2) between the collision count and the class sizes (`collPairs_card`, `classes_card_le_collPairs`, `classElems_le`); the stage hypotheses `hprev` and `hk` as the invariant `StageInv`, kept by `stage_safe` from the sampling test and the certification; and correctness with high probability in a finite probability model of the stage loop with a random number of finds (`listing_correct`: the failure probability is at most the number of stages times the queries per stage times the error of one search), with non-vacuity `listing_correct_instance` and `goodAnswers_needs_grover`.

Modules `CollListCor`, `CollListCorUp`, `CollListCorProb`: Corollary 2 for K collisions with the promise that every class has two elements: the upper bound as the instance of the listing cost with classes of size at most two (`cor2_listing_cost`), the reduction from an algorithm that lists all collisions to the quantities of the lower bound (`cor2_lower_alg`; the loss from three equal values is at most 1/56 under 56 K² ≤ N, the o(1) term of the statement), with the Chebyshev and Markov steps proved in a finite probability model (`CollListCorProb`: `pr_cheb_low`, `pr_cheb_high`, `pr_markov`, `good_prob`) and the lower bound [4, Theorem 12] as the named hypothesis `LiuZhandryModel` over an abstract query model; instances and failure cases `cor2_lower_alg_content`, `cor2_lower_alg_needs_LZ`, `cor2_lower_alg_needs_listing`. That the model covers quantum algorithms is the content of the hypothesis `LiuZhandryModel` with its regime.

**Not formalized:** the expected-cost bound of Theorem 1 for the whole run as one statement over this loop, the second algorithm (a walk per class) and the alternating run, the reduction from an algorithm to the quantities μ, V, p and the loss of Corollary 2 (these are free reals in `cor2_lower`) together with the Chebyshev and Markov steps; the Lean statements `RadixCost`, `GroverCost` and `listing_cost` are for the O-version without polylog factors, `MNRSIterateCost` is a cost cap on the walk iterate (an assumption on the implementation, with the gap of the walk as in [1, 3]), and `LiuZhandry` is an implication on free reals with a per-instance constant, to be read with the domain and range conditions of [4, Theorem 12]. The instance of `NegAssocSample` in `Content.lean` is the case r = 0. The quantum-state description of the walk, the stages and tests as an algorithm on quantum states (the Lean statement is about the expected cost of a classical-control program over oracle queries), and the statement of Lemma 4 on quantum states beyond the bijection.

## Use of AI

Claude Opus 5.5 (Anthropic) was used to develop the algorithm and proofs, to write the check scripts and the Lean file, and to draft the text.

## References

[1] X. Bonnetain, A. Chailloux, A. Schrottenloher, Y. Shen. Finding many collisions via reusable quantum walks. EUROCRYPT 2023. arXiv:2205.14023.

[2] A. Ambainis. Quantum walk algorithm for element distinctness. SIAM J. Comput. 37(1), 2007. arXiv:quant-ph/0311001.

[3] F. Magniez, A. Nayak, J. Roland, M. Santha. Search via quantum walk. SIAM J. Comput. 40(1), 2011. arXiv:quant-ph/0608026.

[4] Q. Liu, M. Zhandry. On finding quantum multi-collisions. EUROCRYPT 2019. arXiv:1811.05385.

[5] K. Joag-Dev, F. Proschan. Negative association of random variables, with applications. Annals of Statistics 11(1), 1983.

[6] M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschr. Phys. 46(4-5), 1998. arXiv:quant-ph/9605034.
