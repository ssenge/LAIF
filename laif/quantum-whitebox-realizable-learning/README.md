# Realizable learning with a state-preparation unitary and its inverse: no logarithmic factors for intersection-closed classes, and many labels

Written 13 Dec 2026.

**Setting.** A countable domain X, a concept class C of subsets of X (equivalently, functions X → {0, 1}), a target c ∈ C and a distribution D on X are given. As in [1, 2], the learner gets a unitary U with U|0⟩ = Σ_x √D(x) |x, c(x)⟩ and may apply U and U†; the cost is the number of applications. The learners below use only this action of U on |0⟩, so they work for every such U, and lower bounds are for learners that succeed for every such U. A realizable (ε, δ)-learner outputs, with probability at least 1 − δ, a hypothesis h with err(h) = D(h ≠ c) ≤ ε. With classical examples, with copies of U|0⟩ and with U alone, Θ((d + log(1/δ))/ε) is necessary and sufficient for VC dimension d [2]. With U and U†, O((d + log(1/δ)) log⁹(1/ε)/√ε) suffices for every class and Ω(d/√ε) is necessary [1]. Removing the polylogarithmic factor is stated as open in [1].

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | realizable learning with U, U† of any class closed under intersections (or, by Remark 3, under unions), VC dimension d (intervals, axis-parallel boxes, conjunctions, k-CNF, linear subspaces, thresholds) | O((d + log(1/δ)) log⁹(1/ε)/√ε) [1] | O(d log(1/δ)/√ε), by a proper learner | Lean for finite domains, with the law of an amplification trial [4] as the cost model; simulated |
| Cor 2 | the same, every sufficiently small constant δ | Ω(d/√ε) [1] | Θ(d/√ε) | Claim; upper bound in Lean as for Thm 1, lower bound of [1] |
| Thm 4 | realizable learning with U, U† of every class of VC dimension d | O((d + log(1/δ)) log⁹(1/ε)/√ε) [1] | O((d + log(log(2/ε)/δ)) log^{5/4}(2/ε)/√ε), by boosting by majority with amplified filtering | Claim; simulated; potential, skipping and sum steps in Lean |
| Thm 5 | multi-class realizable learning with U, U†, k ≥ 2 labels, Natarajan dimension d_N (stated open in [7]) | Ω(d_N/ε) and Õ(d_N log k/ε) with examples or copies [6] | O(L^{3/2} (d_N L + log(L log(2L/ε)/δ)) log^{5/4}(2L/ε)/√ε) with L = ⌈log₂ k⌉ | Claim; simulated counting steps; digit and VC-arithmetic steps in Lean |
| Thm 6 | the same, d_N ≥ 2, every sufficiently small constant δ | | Ω(d_N/√ε) | Lean, assuming the binary bound of [1, Theorem 6.3] |

So for classes closed under intersections the query complexity with U and U† is d/√ε up to a constant, with no factor depending on log(1/ε). For every class the factor log⁹(1/ε) drops to log^{5/4}(1/ε), and the quadratic advantage holds for k labels.

## 1. Closure learner

C is closed under arbitrary intersections. For a set T of points contained in some member of C, its closure cl(T) is the intersection of all members of C that contain T; it lies in C. The closure learner keeps the set S of points seen with label 1 and outputs h = cl(S). Since c contains S, h ⊆ c, the error region is c \ h, and adding points to S only shrinks it, so the error never increases. A point changes h only if it lies in c \ h.

**Lemma 1 (spanning).** If S is finite and no proper subset of S has the same closure, then S is shattered by C, so |S| ≤ d. A point x of S is *essential* if cl(S \ {x}) ≠ cl(S). Every essential point lies in every subset of S with the same closure, so S has at most d essential points.

*Proof.* Let T ⊆ S and s ∈ S \ T. If s ∈ cl(T), then s ∈ cl(S \ {s}), so S ⊆ cl(S \ {s}) and cl(S \ {s}) = cl(S), a contradiction. Hence cl(T) ∩ S = T. If an essential x were missing from a subset M of S with cl(M) = cl(S), then cl(S) = cl(M) ⊆ cl(S \ {x}) ⊆ cl(S). Take M of least size. ∎

**Lemma 2 (leave-one-out from any state).** Start the closure learner from any finite set S₀ of positive points and feed it independent x₁, ..., x_n drawn from D. The probability that x_n changes the hypothesis is at most d/n.

*Proof.* If x_n changes the hypothesis, then x_n ∈ c and x_n ∉ cl(S₀ ∪ {x₁, ..., x_{n−1}}) (positive points among them), so x_n is essential in S₀ ∪ {x₁, ..., x_n}. By Lemma 1 at most d of the n exchangeable points x₁, ..., x_n are essential. ∎

For S₀ = ∅ this is the classical leave-one-out bound for the closure algorithm [3].

**Lemma 3 (time to error s).** Let T_s be the first step of the iid stream at which err(h) < s. Then E T_s ≤ 6d/s for d ≥ 1 and 0 < s ≤ 1.

*Proof.* By Lemma 2 and Markov's inequality, from any state the error after n = ⌈2d/s⌉ more points is at least s with probability at most 1/2. Restarting every n steps gives E T_s ≤ 2n ≤ 6d/s. ∎

## 2. Counterexamples by amplitude amplification

For a hypothesis h with error e > 0, mark the basis states |x, 1⟩ with x ∉ h. The marked part of U|0⟩ is proportional to Σ_{x ∈ c \ h} √D(x) |x, 1⟩, so a successful amplitude amplification returns x distributed as D restricted to c \ h, whatever the number of iterations. A randomized trial with budget B uses a number of Grover iterations uniform in {0, ..., B − 1}, each with one application of U and one of U†. With sin²θ = e it succeeds with probability 1/2 − sin(4Bθ)/(4B sin 2θ), which is at least 1/4 once B sin 2θ ≥ 1 [4, Lemma 2]; this holds for every B ≥ 1 if e ≥ 1/4, and for B ≥ 1/√(3e) otherwise. The success probability is at most 4B²e for every B.

**Lemma 4 (stream time).** Feeding the closure learner these counterexamples produces a sequence of hypotheses h₁, h₂, ... with errors e₁ ≥ e₂ ≥ ... that has the same law as the sequence of distinct hypotheses of the closure learner on an iid stream from D. On the stream, hypothesis t lasts a number of steps that is geometric with mean 1/e_t. Hence, for f ≥ 0, E Σ_t f(e_t) = E Σ_τ e_τ f(e_τ), the second sum over stream steps. With Lemma 3,

E Σ_{t: e_t ≥ ε} 1/e_t = E T_ε ≤ 6d/ε,  E Σ_{t: e_t ≥ ε} e_t^{−1/2} = √ε E T_ε + ∫_ε^1 E T_s/(2√s) ds ≤ 12d/√ε.

## 3. The learner

**Theorem 1.** Let C be closed under arbitrary intersections, with VC dimension d ≥ 1. For every ε, δ ∈ (0, 1) there is a proper realizable (ε, δ)-learner for C with O(d log(2/δ)/√ε) applications of U and U†.

*One run.* Set V = 0 and h = cl(∅). For the current h, run levels i = 0, 1, 2, ... with budget B_i = 2^i and k = 6 randomized trials per level. After each trial add B_i² to V; if V ≥ m = K d/ε for a suitable constant K, stop and output h. When a trial returns a counterexample x, add x to S, set h = cl(S) and restart at level 0.

*Error.* A run outputs a hypothesis with error at least ε only if the virtual time V reaches m while e ≥ ε. Since (3/4)^k · 2² < 1, the virtual time W_t spent on a hypothesis with error e_t satisfies E[W_t | e_t] ≤ C_V/e_t, so by Lemma 4 the expected virtual time spent on hypotheses with error at least ε is at most 6C_V d/ε. Markov's inequality makes the failure probability at most 1/10 for K = 60 C_V.

*Cost.* Within one hypothesis the budgets double, so its cost is at most a constant times √W_t, and E[cost_t | e_t] = O(e_t^{−1/2}). By Lemma 4 the hypotheses with error at least ε cost O(d/√ε) in expectation. For the hypotheses with error below ε, the success bound 4B²e gives E[min(W_t, m) | past] ≥ 1/(16ε), so by Wald's identity their expected number J satisfies E J = O(mε) = O(d), while their total virtual time is at most (2 + 2²)m. By the Cauchy-Schwarz inequality their cost is O(√(E J · m)) = O(d/√ε). A run that exceeds ten times the bound on its expected cost is stopped and counted as failed.

*Confidence.* Make L = O(log(2/δ)) independent runs and output cl(S₁ ∪ ... ∪ S_L), the closure of all positive points seen. It lies in C, contains the output of every run and lies in c, so its error is at most the smallest error of the runs, and it fails only if every run fails. The runs can also be chained, each one starting from the points of the previous one: the bounds for one run hold from every set of positive points, so L chained runs fail with probability at most 10^{−L}. ∎

**Corollary 2.** For every class closed under intersections with VC dimension d ≥ 2 and every sufficiently small constant δ, the query complexity of realizable learning with U and U† is Θ(d/√ε): the upper bound is Theorem 1 and the lower bound is [1, Section 6].

**Remark 3 (classes closed under unions).** If C is closed under arbitrary unions, the class of complements {X \ c : c ∈ C} is closed under intersections and has the same VC dimension. Applying a NOT gate to the label qubit after U (and before U†) turns U into the state-preparation unitary for the complemented target, so Theorem 1 and Corollary 2 hold for C as well.

Plugging the closure learner into the equivalence-query reduction of [1] prices every counterexample at O(1/√ε) and needs Ω(log(1/ε)) counterexamples already for thresholds; pricing each counterexample at O(e_t^{−1/2}) and counting stream time removes this factor.

## 4. Every class: boosting by majority with amplified filtering

**Theorem 4.** Let C have VC dimension d ≥ 1 and let T = ⌈8 ln(2/ε)⌉. There is an (ε, δ)-learner for C that, with probability at least 1 − δ, uses O((d + log(T/δ)) T^{5/4}/√ε) applications of U and U†. It outputs a majority vote of T members of C.

*Boosting by majority* [8] with γ = 1/4. For a point x let r_t(x) be the number of hypotheses among h_0, ..., h_{t−1} that are correct at x. Let β_t(r) be the probability that r + Bin(T − t, 3/4) ≤ T/2, so β_T(r) = 1[r ≤ T/2] and β_t(r) = (3/4) β_{t+1}(r + 1) + (1/4) β_{t+1}(r), and let α_t(r) = β_{t+1}(r) − β_{t+1}(r + 1) = P(Bin(T − t − 1, 3/4) = ⌊T/2⌋ − r) ∈ [0, 1]. With the potential Φ_t = E_D β_t(r_t(x)) and μ_t = E_D α_t(r_t(x)), a short computation gives

Φ_{t+1} − Φ_t = μ_t (3/4 − P_{x∼D_t}(h_t(x) = c(x))),  where D_t(x) = α_t(r_t(x)) D(x)/μ_t.

So a round in which h_t has error at most 1/4 under D_t does not increase Φ, and any round increases it by at most μ_t. The final majority vote errs only where r_T ≤ T/2, so its error is at most Φ_T, and Φ_0 = P(Bin(T, 3/4) ≤ T/2) ≤ e^{−T/8} ≤ ε/2 by Hoeffding's inequality.

*Amplified filtering.* The number r_t(x) is computable from the register |x, c(x)⟩ and the earlier hypotheses. Let A_t = max_r α_t(r). Rotating an ancilla to amplitude √(α_t(r_t(x))/A_t) and marking it turns U into a state-preparation unitary whose marked part has squared norm μ_t/A_t and, after measurement, gives a sample from D_t with its label. Amplitude estimation decides with O(√(A_t/τ) log(T/δ)) applications whether μ_t ≥ τ/2 or μ_t < τ, where τ = ε/(2T); in the second case the round is skipped (h_t = h_{t−1}, or a fixed member of C if t = 0), which costs at most τ in potential. Otherwise each sample is drawn by randomized amplification trials with O(√(A_t/τ)) iterations each; since μ_t ≥ τ/2, every trial succeeds with probability at least 1/4, so by a Chernoff bound m = O(d + log(T/δ)) samples need O(m + log(T/δ)) trials with probability 1 − δ/(4T), and the round is skipped if a fixed cap of that order is exceeded. Any consistent member of C has error at most 1/4 under D_t with probability 1 − δ/(4T) [9]. Hence Φ_T ≤ ε/2 + Tτ = ε, and all rounds stay within their caps, with probability at least 1 − δ.

*Cost.* The largest probability of Bin(n, 3/4) is at most 1/√n for n ≥ 1 (a standard consequence of Stirling's formula; √n times the largest probability tends to (3π/8)^{−1/2} ≈ 0.921), so A_t ≤ (T − t − 1)^{−1/2} for t < T − 1, and Σ_t √A_t ≤ 1 + Σ_{n=1}^{T} n^{−1/4} ≤ 2 + (4/3) T^{3/4}. The total is O((m + log(T/δ)) √(2T/ε) Σ_t √A_t) = O((d + log(T/δ)) T^{5/4}/√ε). ∎

The reduction in [1] prices every equivalence query of a classical learner at 1/√ε. Here amplitude amplification prepares the reweighted distributions of boosting directly, and the weak learner works at constant accuracy, so no factor log(1/ε) enters through it; the remaining factor T^{5/4} comes from the number of rounds and the peaks of the weights α_t.

## 5. Multi-class learning

Labels now lie in [k] = {0, ..., k − 1} with k ≥ 2, written in L = ⌈log₂ k⌉ binary digits, and U|0⟩ = Σ_x √D(x) |x, c(x)⟩ for a target c in a class C ⊆ [k]^X of Natarajan dimension d_N ≥ 1. The error is D(h ≠ c). This is the setting of [6] with access to U and U†, asked about in [7, Open Problem 11].

**Theorem 5.** There is an (ε, δ)-learner for C with O(L^{3/2} (d_N L + log(L log(2L/ε)/δ)) log^{5/4}(2L/ε)/√ε) applications of U and U†.

*Digit classes.* For j < L let B_j = {x ↦ digit j of c(x) : c ∈ C}. If B_j shatters a set S of size m ≥ d_N, then 2^m ≤ |C restricted to S| ≤ Σ_{i ≤ d_N} C(m, i) C(k, 2)^i ≤ (e m k²/(2 d_N))^{d_N} [5]. With t = m/d_N this gives 2^t ≤ 2 t k², so t ≤ 4 log₂ k + 6 and VC(B_j) ≤ d_B := d_N (4 log₂ k + 6).

*Learner.* Two labels with equal digits are equal, so the error region of h = (h_0, ..., h_{L−1}) is the union of the digit error regions {h_j ≠ c_j}, and D(h ≠ c) ≤ Σ_j D(h_j ≠ c_j). For each j, run the learner of Theorem 4 for B_j with error ε/L and confidence δ/L. It uses U with digit j of the label register as the label; the other digits are a function of x and do not affect the marking or the samples. Summing the costs of Theorem 4 over the L digits gives the bound. ∎

**Theorem 6.** For d_N ≥ 2 and every sufficiently small constant δ, Ω(d_N/√ε) applications are necessary.

*Proof.* Let S of size d_N be Natarajan-shattered, with witnesses f_0, f_1 that differ at every point of S, and for b ∈ {0, 1}^S pick c_b ∈ C with c_b(x) = f_{b(x)}(x) on S. For D supported on S, the permutation |x, b⟩ ↦ |x, f_b(x)⟩ of basis states (extended to a unitary) turns the state-preparation unitary of the binary target b into that of c_b, one application for one application, and errors are equal. A learner for C thus learns the full binary cube on S, and the lower bound of [1, Section 6] for VC dimension d_N gives Ω((d_N − 1)/√ε). ∎

So the quadratic advantage of [1] carries over to k labels, with factors polylogarithmic in k and 1/ε.

## Scripts

- `sim/closure_eq.py` runs one run of the learner (without the confidence step), with the exact success probabilities of randomized trials and counterexamples drawn from D restricted to c \ h. It covers intervals on 400 points and axis-parallel rectangles on a 30 × 30 grid under random skewed distributions, and the class of all subsets of 16 light points next to one heavy point. Over ε = 10⁻², 10⁻³ and 10⁻⁴ it asserts that the failure rate stays below 1/10 and that the cost divided by d/√ε stays within a factor 1.5. The observed ratios are about 26 to 34 (intervals), 18 to 20 (rectangles) and 9 to 10 (subsets), with no failures. The script uses a smaller virtual-time constant than the proof.

- `sim/boost_filter.py` runs the learner of Theorem 4 with exact distributions: intervals on 2000 points and parities on {0, 1}^9 (VC dimension 9, not closed under intersections) under random heavy-tailed distributions, 20 runs each for ε = 10⁻², 10⁻³, 10⁻⁴, with m = 4(d + 3) samples per round. It asserts that the error is at most ε in at least 90% of the runs (observed: all runs, with error at most 0.05ε), that the potential never increases in a round whose weak hypothesis has error at most 1/4 under D_t, that the largest probability of Bin(n, 3/4) is at most 1/√n for n ≤ 10⁵, and that the cost divided by (d + 3) T^{5/4}/√ε stays below 20 (observed: 3.6 to 4.5 for intervals, 1.5 to 1.6 for parities).
- `sim/multiclass_checks.py` checks the counting bound of [5] on 300 random multi-class classes (domain up to 4 points, up to 5 labels), the bound VC(B_j) ≤ d_N(4 log₂ k + 6), the union of digit error regions, and a class with Natarajan dimension 1 whose digit class has VC dimension 2.

## Lean

Theorem 1 is proved in Lean for a finite domain X, with the randomized amplification trial of Section 2 as the cost model: a trial with budget B makes 2B calls, succeeds with probability (1/B) Σ_{t<B} sin²((2t + 1)θ) for sin²θ = e, and on success returns a point of c \ h drawn from D restricted to c \ h. This law is built into the definition of a run. The files are `GroverTrial.lean`, `Chain.lean` and `Run.lean` in `lean/WhiteboxPAC`.

- `closure_learner`: for C closed under nonempty intersections, VC dimension at most d with d ≥ 1, and 0 < ε ≤ 1, let a run stop before its virtual time passes m ≥ 2280 d/ε or its number of calls passes cap ≥ 50400 d/√ε. Then L chained runs, started from any set of positive points, end with error at least ε with probability at most 10^{−L}.
- `calls_le`: a run never makes more than cap calls. So L = ⌈log₁₀(1/δ)⌉ runs with cap = ⌈50400 d/√ε⌉ make O(d log(2/δ)/√ε) calls.
- `reach_sub`: every point kept by a run lies in c, so by `cl_mem` the output is a member of C (the learner is proper).
- `fail_le`: from any state, the failure probability of a run is at most the sum of the expected virtual time divided by m and the expected number of calls divided by cap, both counted while the error is at least ε and bounded by explicit potentials. This replaces the separate treatment of the hypotheses with error below ε in Section 3.
- `loo`: the expected error after n independent points from any state is at most d/(n + 1) (Lemma 2).
- `chain_time`, `ch_step`, `chain_sqrt`: the bound 6d/s of Lemma 3, the stream identity of Lemma 4 and the bound 60 d/√ε on the sum of e_t^{−1/2}, in terms of the chain of hypotheses.
- `trialProb_eq`, `trial_quarter`, `trial_le`, `trial_zero`: the closed form 1/2 − sin(4Bθ)/(4B sin 2θ), the lower bound 1/4, the upper bound 4B² sin²θ, and success probability 0 at error 0.
- Non-vacuity: `closure_learner_content` gives a class, a target and a distribution that satisfy the hypotheses and for which the failure value without runs is 1. `chain_time_content` shows that the chain value is at least 1 while the error is at least s.

`lean/WhiteboxPAC/Steps.lean` checks the combinatorial and arithmetic steps:

- `shattered_of_minimal`: in a class closed under nonempty intersections, a set with no smaller spanning subset is shattered.
- `essential_mem`, `essential_card`: essential points lie in every spanning subset, and a finite set has at most d of them (Lemma 1).
- `grover_trial`: 1/2 − sin(4Bθ)/(4B sin 2θ) ≥ 1/4 when B sin 2θ ≥ 1.
- `time_bound`: 2⌈2d/s⌉ ≤ 6d/s for d ≥ 1 and 0 < s ≤ 1 (Lemma 3).
- `cost_integral`: √ε · 6d/ε + ∫_ε^1 3d s^{−3/2} ds ≤ 12d/√ε (Lemma 4).
- `union_closure`: the closure of the union of the positive sets contains each run's output and lies in c (confidence step).
- Non-vacuity: `essential_content` shows the bound d = 2 is attained for all subsets of a two-point set, `union_content` that the union can be strictly larger, `grover_content` and `time_content` that the two inequalities fail without their conditions, and `cost_content` that the left side of the integral bound is not small.

`lean/WhiteboxPAC/Boost.lean` checks the steps of Theorems 4 and 5:

- `potential_step`: with β_t(r) = (3/4) β_{t+1}(r + 1) + (1/4) β_{t+1}(r) and α = β_{t+1}(r) − β_{t+1}(r + 1), the change β_{t+1}(r + I) − β_t(r) equals (3/4 − I) α for I ∈ {0, 1}.
- `potential_skip`: that change is at most α, so a skipped round raises the potential by at most μ_t.
- `quarter_sum`: Σ_{n=1}^{N} n^{−1/4} ≤ 1 + (4/3) N^{3/4}.
- `ne_subset_bits`: the error region of a multi-class hypothesis lies in the union of its digit error regions.
- `bit_vc_bound`: 2^t ≤ 2 t k² with t ≥ 0 and k ≥ 1 implies t ≤ 4 log₂ k + 6.
- Non-vacuity: `potential_content` (a correct vote lowers the potential when α > 0), `quarter_content` (the sum exceeds N^{3/4} for N = 16), `bits_content` (1 and 3 differ only in digit 1), `bit_vc_content` (the premise fails at t = 20, k = 2).

`lean/WhiteboxPAC/QCircuit.lean` is a model of query circuits: fixed unitaries on an oracle register and a workspace, calls to the oracle or its inverse controlled by the workspace, and a final measurement. The oracle acts on the oracle register and an ancilla of any finite size. `lean/WhiteboxPAC/LowerBound.lean` proves Theorem 6 in this model, for a finite domain and a finite label set:

- `multiclass_lower_bound`: if C Natarajan-shatters S with |S| ≥ 2, every realizable (ε, δ)-learner for C with ε ≤ ε₀ and δ ≤ δ₀ makes at least κ(|S| − 1)/√ε calls, assuming `CubeLowerBound κ ε₀ δ₀`, the lower bound of [1, Theorem 6.3] for the class of all binary functions on a finite set. A learner must succeed for every target, every distribution and every unitary whose column at the start basis element is Σ_x √D(x) |x, c(x)⟩ times the start state of the ancilla, as in [1, Lemma 6.2].
- `binLearner_learns`, `Usim_admissible`, `run_sim`: the multi-class learner, run with the simulated oracle (the binary oracle followed by a permutation of basis states), is a binary learner with the same number of calls.
- Non-vacuity (`lean/WhiteboxPAC/LowerBoundContent.lean`): `exists_admissible` (an admissible oracle exists for every target and distribution), `zero_calls_fail` (a learner without calls does not learn the binary cube for ε < 1 and δ < 1/2), `nshatters_example` (the hypotheses on the class hold for all maps from two points to two labels).

`lean/axioms.txt` lists the axioms of every theorem; all are standard.

Not formalized: for Theorem 1, countably infinite domains and the circuit that implements an amplification trial with the stated law [4]; Corollary 2 and Remark 3 as statements; boosting by majority beyond the potential step, amplitude estimation and the ε-net theorem [9] in Theorem 4; the binomial peak bound (checked numerically for n ≤ 10⁵); the counting bound of [5]; and the lower bound of [1], which Theorem 6 takes as the hypothesis `CubeLowerBound`.

## Use of AI

The results, proofs, scripts and Lean files were produced with Claude Opus 5.5.

## References

1. W. Salmon, S. Strelchuk, T. Gur. Provable advantage in quantum PAC learning. COLT 2024, arXiv:2309.10887.
2. N. Isogai, S. Yoshida, M. Murao. Advantage of sample complexity in quantum PAC learning requires inverse access to state-preparation unitaries. arXiv:2609.38403.
3. D. Haussler, N. Littlestone, M. K. Warmuth. Predicting {0, 1}-functions on randomly drawn points. Information and Computation 115 (1994).
4. M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschritte der Physik 46 (1998).
5. S. Ben-David, N. Cesa-Bianchi, D. Haussler, P. M. Long. Characterizations of learnability for classes of {0, ..., n}-valued functions. Journal of Computer and System Sciences 50 (1995).
6. A. Mohan, A. Tewari. Quantum learning theory beyond batch binary classification. arXiv:2302.07409.
7. The Quantum Learning Menagerie (a survey on quantum learning for classical concepts). arXiv:2602.01054.
8. Y. Freund. Boosting a weak learning algorithm by majority. Information and Computation 121 (1995).
9. A. Blumer, A. Ehrenfeucht, D. Haussler, M. K. Warmuth. Learnability and the Vapnik-Chervonenkis dimension. Journal of the ACM 36 (1989).
