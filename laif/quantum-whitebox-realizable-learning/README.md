# Realizable learning with a state-preparation unitary and its inverse, without logarithmic factors in 1/ε

Written 13 Dec 2026.

**Setting.** A countable domain X, a concept class C of subsets of X (equivalently, functions X → {0, 1}), a target c ∈ C and a distribution D on X are given. As in [1, 2], the learner gets a unitary U with U|0⟩ = Σ_x √D(x) |x, c(x)⟩ and may apply U and U†; the cost is the number of applications. A realizable (ε, δ)-learner outputs, with probability at least 1 − δ, a hypothesis h with err(h) = D(h ≠ c) ≤ ε. With classical examples, with copies of U|0⟩ and with U alone, Θ((d + log(1/δ))/ε) is necessary and sufficient for VC dimension d [2]. With U and U†, O((d + log(1/δ)) log⁹(1/ε)/√ε) suffices for every class and Ω(d/√ε) is necessary [1]. Removing the polylogarithmic factor is stated as open in [1].

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | realizable learning with U, U† of any class closed under intersections (or, by Remark 3, under unions), VC dimension d (intervals, axis-parallel boxes, conjunctions, k-CNF, linear subspaces, thresholds) | O((d + log(1/δ)) log⁹(1/ε)/√ε) [1] | O(d log(1/δ)/√ε), by a proper learner | Claim; simulated; spanning, essential-point, Grover-trial, time, cost-integral and confidence steps in Lean |
| Cor 2 | the same, every sufficiently small constant δ | Ω(d/√ε) [1] | Θ(d/√ε) | Claim |

So for classes closed under intersections the query complexity with U and U† is d/√ε up to a constant, with no factor depending on log(1/ε).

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

*Confidence.* Make L = O(log(2/δ)) independent runs and output cl(S₁ ∪ ... ∪ S_L), the closure of all positive points seen. It lies in C, contains the output of every run and lies in c, so its error is at most the smallest error of the runs, and it fails only if every run fails. ∎

**Corollary 2.** For every class closed under intersections with VC dimension d ≥ 2 and every sufficiently small constant δ, the query complexity of realizable learning with U and U† is Θ(d/√ε): the upper bound is Theorem 1 and the lower bound is [1, Section 6].

**Remark 3 (classes closed under unions).** If C is closed under arbitrary unions, the class of complements {X \ c : c ∈ C} is closed under intersections and has the same VC dimension. Applying a NOT gate to the label qubit after U (and before U†) turns U into the state-preparation unitary for the complemented target, so Theorem 1 and Corollary 2 hold for C as well.

Plugging the closure learner into the equivalence-query reduction of [1] prices every counterexample at O(1/√ε) and needs Ω(log(1/ε)) counterexamples already for thresholds; pricing each counterexample at O(e_t^{−1/2}) and counting stream time removes this factor.

## Scripts

- `sim/closure_eq.py` runs one run of the learner (without the confidence step), with the exact success probabilities of randomized trials and counterexamples drawn from D restricted to c \ h. It covers intervals on 400 points and axis-parallel rectangles on a 30 × 30 grid under random skewed distributions, and the class of all subsets of 16 light points next to one heavy point. Over ε = 10⁻², 10⁻³ and 10⁻⁴ it asserts that the failure rate stays below 1/10 and that the cost divided by d/√ε stays within a factor 1.5. The observed ratios are about 26 to 34 (intervals), 18 to 20 (rectangles) and 9 to 10 (subsets), with no failures. The script uses a smaller virtual-time constant than the proof.

## Lean

`lean/WhiteboxPAC/Steps.lean` checks the combinatorial and arithmetic steps:

- `shattered_of_minimal`: in a class closed under nonempty intersections, a set with no smaller spanning subset is shattered.
- `essential_mem`, `essential_card`: essential points lie in every spanning subset, and a finite set has at most d of them (Lemma 1).
- `grover_trial`: 1/2 − sin(4Bθ)/(4B sin 2θ) ≥ 1/4 when B sin 2θ ≥ 1.
- `time_bound`: 2⌈2d/s⌉ ≤ 6d/s for d ≥ 1 and 0 < s ≤ 1 (Lemma 3).
- `cost_integral`: √ε · 6d/ε + ∫_ε^1 3d s^{−3/2} ds ≤ 12d/√ε (Lemma 4).
- `union_closure`: the closure of the union of the positive sets contains each run's output and lies in c (confidence step).
- Non-vacuity: `essential_content` shows the bound d = 2 is attained for all subsets of a two-point set, `union_content` that the union can be strictly larger, `grover_content` and `time_content` that the two inequalities fail without their conditions, and `cost_content` that the left side of the integral bound is not small.

`lean/axioms.txt` lists the axioms of every theorem; all are standard.

Not formalized: the probabilistic statements (exchangeability in Lemma 2, the restart argument of Lemma 3, the stream-time identity of Lemma 4, Wald's identity and the Markov and Cauchy-Schwarz steps), the success probability formula of randomized trials [4], and the lower bound of [1].

## Use of AI

The results, proofs, scripts and Lean files were produced with Claude Opus 5.5.

## References

1. W. Salmon, S. Strelchuk, T. Gur. Provable advantage in quantum PAC learning. COLT 2024, arXiv:2309.10887.
2. N. Isogai, S. Yoshida, M. Murao. Advantage of sample complexity in quantum PAC learning requires inverse access to state-preparation unitaries. arXiv:2609.38403.
3. D. Haussler, N. Littlestone, M. K. Warmuth. Predicting {0, 1}-functions on randomly drawn points. Information and Computation 115 (1994).
4. M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschritte der Physik 46 (1998).
