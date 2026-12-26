# Randomized online scheduling of equal-length intervals: a lower bound of 1.69625

Posted 2026-12-26.

## Result

| Question | Result | Status |
|---|---|---|
| Lower bound on the competitive ratio of randomized online scheduling of equal-length intervals (objective: completed weight) | every randomized algorithm has ratio at least 1.69625 (exactly 1.6962585...); previous lower bound 1 + ln 2 + 10⁻⁶ = 1.693148 [1] | Proof.paper, with an exact rational certificate (two files, `cert/`) |

The best ratio known to be achievable is 29258/15279 < 1.915 [1]; the optimal ratio is not determined. The result raises the lower end from 1.693148 to 1.69625.

Scope. Lower bound only; the upper bound is not improved. The reduction below is a paper proof and is not formalized in Lean; the certificate is checked in exact arithmetic by two independent programs.

## Model

As in [1]: jobs of unit length, each with a release time r ≥ 0 and a weight w ≥ 0, arrive online on one machine; a job must be started at its release or lost, the running job may be aborted
(then it earns nothing), and only completed jobs earn their weight. A randomized algorithm has ratio at most c if, on every input fixed in advance, its expected completed weight is
at least 1/c times the weight of every set of pairwise non-conflicting jobs. A job ends one unit of time after its release.

## The argument

Suppose an algorithm has ratio c. Multiply all its probabilities by c ("scaled" probabilities): at any time the scaled probabilities of the running jobs add up to at most c, and at the end
of every input the scaled expected completed weight is at least the optimum.

1. **The shortfall.** At a time, the shortfall is the optimum of the jobs that have ended minus the scaled expected weight completed so far. Let s be the least number such that the shortfall
   is at most s·x at every time and for every input, whenever all jobs that have not ended have weight at most x. Stopping the input at any time gives 0 ≤ s ≤ c. The supremum defining s need not be attained;
   a tiny slack ε is carried and disappears in the finite linear program.
2. **The start.** All weights can be multiplied by a constant, so we may take a time at which the shortfall is at least (s − ε)·x with x = 1. The jobs that are alive then have weight at most 1:
   pool them into one job of weight 1 whose mass is at most c and which earns no credit in the optimum. This only helps the algorithm.
3. **The tree.** From that time, release a finite tree of the words of [1]: a word is a sequence of pairs (dᵢ, mᵢ) with 0 ≤ d₁ ≤ d₂ ≤ ... and dᵢ < i, standing for an input with weights mᵢ in which exactly the first dᵢ jobs
   have ended when job i is released; the optimum of the first i jobs is Fᵢ = max(F_{i−1}, F_{dᵢ} + mᵢ). Every word is realized by release times chosen strictly between max(t_{i−1}, t_{dᵢ} + 1) and t_{dᵢ+1} + 1 (no upper
   limit if dᵢ = i − 1); the interval is never empty and depends only on the prefix, so words can share variables. The first (pooled) job takes the role of an old job; new jobs with d = 0 are released before the first old job ends.
4. **The constraints.** With hᵤ,ⱼ the scaled probability that job j is running or completed after the word u, for every word u of length i: hᵤ,ⱼ ≤ hᵤ′,ⱼ for j < i (u′ is u without its last pair);
   the running probabilities add up to at most c; the scaled expected weight is at least the optimum: Σⱼ mⱼ hᵤ,ⱼ − s ≥ Fᵢ (the old job earns no credit); and the constraint that is new here:
   for every end time e (dᵢ ≤ e < i, e ≥ 1), when exactly the jobs 1, ..., e have ended and x is the largest weight among the jobs e + 1, ..., i, the shortfall is at most s·x:
   Σⱼ≤e mⱼ hᵤ,ⱼ + (x − 1)·s ≥ F_e. This row is the definition of s applied at the end time of job e, which makes small trees strong.
5. **The lines.** A nonnegative combination of these rows together with 0 ≤ h ≤ c gives, for every s (no sign assumption), a line c ≥ A + B·s. Two certificates:
   c ≥ 1.71706531 − 0.04011030·s (`cert/cert_a.json.gz`, 26,502 multipliers, words of up to 92 jobs) and c ≥ 1.65359821 + 0.08223844·s (`cert/cert_b.json.gz`, 28,175 multipliers).
   The slopes have opposite signs, so the larger line is at least the crossing value for every s; the lines cross at s = 0.518739, where c = 1.6962585.

## Verification

Unpack the two certificates with `gunzip` and run `python sim/verify.py cert_a.json cert_b.json` (standard library, exact fractions, about 15 seconds): it prints both lines, the crossing and `exact test c>=1.696: True`.
`sim/verify_independent.py` is a second program that shares no code with the first: it turns every word into explicit release times, computes ended and alive sets, frozen variables and optima from those times
in integer arithmetic, and reports zero violations for both files (it also detects a damaged certificate). In the multipliers a few positive leftover coefficients of size about 10⁻⁶ from rounding are charged with h ≤ c.

## Hint at the true value (not claimed)

Linear programs over the same words with weights 2^(k/n) give at the best s the values 1.6728 (n = 6), 1.6909 (n = 12) and 1.6974 (n = 24), above the single-cluster values 1.6546, 1.6735 and 1.6832 (which tend to
1 + ln 2). The certified lines use weights 2^(k/24) (n = 24); larger trees were not solved.

## References

[1] The best randomized ratio for scheduling equal-length intervals online is below 2, preprint, 23 Dec 2026 (Zenodo 25579780).
