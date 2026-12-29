# Online learning of smooth functions: the rate for p and q between 1 and 2

_29 December 2026_

Limits: the rate is determined up to constant factors; the sharp constants are open. There is no Lean proof.

## Problem

Let F_q be the class of all absolutely continuous functions f: [0,1] → ℝ with ∫₀¹ |f′(x)|^q dx ≤ 1. A learner knows F_q but not f. In trial t = 0, 1, …, m it receives a point x_t in [0,1], predicts a value ŷ_t, and then sees the true value f(x_t). Its loss is

Σ_{t=1}^{m} |ŷ_t − f(x_t)|^p.

Trial 0 is free, because nothing is known about the additive constant of f before the first value is seen. Let opt_p(F_q) be the smallest loss that a learner can guarantee for all f in F_q, all numbers of trials m and all sequences of points. The number of trials does not enter the bound.

The model is from [949] and was studied further in [950, 948, 947]; see also the single-variable bounds of [952]. It is known that opt_p(F_q) is finite exactly when p > 1 and q > 1 [947]. The question is how fast it grows as p and q approach 1. We write p = 1+δ and q = 1+ε with δ, ε in (0,1). For this range [947] gives an upper bound and names matching upper and lower bounds as a natural next step.

## Previous best bounds

| Range | Lower bound | Upper bound |
|---|---|---|
| p = 1+δ, q ≥ 2 | Ω(δ^(−1/2)) [948, 952] | O(δ^(−1/2)) [948, 952]; before that O(1/δ) [949] |
| p = 2, q = 1+ε | Ω(1/ε) [948] | 1/ε [948] |
| p = 1+δ, q = 1+ε, ε ≤ δ | Ω(1/ε), Theorem 2.2 of [948] | 6/ε [947] |
| p = 1+δ, q = 1+ε, δ < ε | Ω(max(1/ε, δ^(−1/2))), Theorem 2.2 and Corollary 2.23 of [948], Corollary 2.5 of [952] | 6/δ [947] |

Theorem 2.2 of [948] gives opt_p(F_q) ≥ q / (p · 2^p · exp(1) · log 2 · (q−1)) for all p > 1 and q in (1,2), with a bisection adversary in the spirit of [949]. Together with the upper bound of [947] it settles the order 1/ε for ε ≤ δ. For δ < ε the two sides in the last row differ. This range belongs to the cases that [948] leaves open at the end, and [947] names bounds that match up to a constant factor as a next step.

## Result

**Theorem.** For all δ, ε in (0,1),

opt_{1+δ}(F_{1+ε}) = Θ( (ε · min(δ, ε))^(−1/2) ).

| Range | Lower bound | Upper bound | Status |
|---|---|---|---|
| δ ≤ ε | 0.038 · (δε)^(−1/2) | 19 · (δε)^(−1/2) | Proof.paper; new for δ < ε, to our knowledge |
| ε ≤ δ | 1/(32ε) | 8/ε, self-contained; 6/ε is in [947] | Proof.paper; the rate 1/ε is known from [947] (upper) and [948] (lower) |

The lower bound 1/(32ε) holds for all δ, ε in (0,1).

**What is known.** For ε ≤ δ the rate Θ(1/ε) is known: the upper bound is Theorem 2.8 of [947], and the lower bound is Theorem 2.2 of [948], which holds for every δ and has a better constant than 1/(32ε). The page includes self-contained proofs of 8/ε and 1/(32ε) for completeness.

**What is added.** The new content, to our knowledge, is the case δ < ε:

- the upper bound 19 · (δε)^(−1/2), where [947] has O(1/δ). The learner is the same as in [947, 948, 949], linear interpolation; the analysis is finer;
- the lower bound 0.038 · (δε)^(−1/2), with its joint dependence on δ and ε;
- hence the matching rate in this range.

For fixed ε and δ → 0 the lower bound δ^(−1/2) is already in [948] (Corollary 2.23) and [952] (Corollary 2.5), so there only the upper bound improves the order. The new lower bound improves the order when ε and δ/ε both tend to 0. When ε/δ is bounded by a moderate constant, the bound of Theorem 2.2 of [948] can be numerically larger.

**The two ends fit together.** At δ = ε both cases give 1/ε. As q tends to 2, that is ε → 1, the rate becomes δ^(−1/2), in agreement with the known rate for q ≥ 2 [948, 952]. As p tends to 2 it becomes 1/ε, in agreement with the known rate for p = 2 [948]. So linear interpolation has the optimal rate for all p and q in (1,2).

**Polynomials.** By Theorem 1.3 of [947], polynomials in F_q are as hard to learn as all of F_q. So the same rate holds for the class of polynomials in F_{1+ε}.

## Idea of the proof

**Upper bound.** The learner interpolates linearly between the known points. Each new point raises the energy ∫|f′|^q of the interpolant, and the total energy is at most 1. If the error is large compared with the current slope times the distance d to the nearest known point, the energy grows by at least a constant times ε · error^q / d^ε. The factor d^(−ε) matters: points that are far from all earlier points are rare, and the numbers of points at each distance scale give a sum that is controlled through the scales. If the error is small, the energy grows by at least a constant times ε · error² / (slope^(2−q) · d), and a second potential, the variation of the interpolant weighted by the lengths of its pieces, controls the sum of slope times d^(1+η). As in earlier proofs for this learner [947, 948], Hölder's inequality joins the bounds, here where the energy gives the factor ε^(−1/2) and the number of scales gives δ^(−1/2) when the error is small.

**Lower bound for δ ≤ ε.** The adversary starts with a line and halves all intervals in about 1/δ rounds. On each interval with slope s the two halves receive the slopes s(1+g) and s(1−g), in the order that is worse for the learner, with g = (δ/ε)^(1/2). One round multiplies the energy by at most 1 + εg² = 1+δ, so 1/δ rounds are affordable. Each round costs the learner a constant times g^(1+δ), and the sum is of order g/δ = (δε)^(−1/2). Adversaries that work on dyadic grids in stages are used in [950] and [948] (Theorem 2.22); here the change of slope is proportional to the current slope, with a factor that depends on both δ and ε.

**Lower bound 1/ε.** As in Theorem 2.2 of [948], the adversary bisects: the function rises by a fixed amount h ≥ 1/2 on one interval, and the learner does not know in which half. After 1/ε halvings the energy is still at most 1, and each halving costs the learner at least (h/2)^p.

## Proof

See [proof.md](proof.md).

## Scope and open questions

- The class is the unit ball of the seminorm ‖f′‖_q on [0,1]. The setting is realizable: all revealed values are exact values of one function in the class. The bounds do not depend on the number of trials, and trial 0 is free.
- The constants are explicit but not optimized. The sharp constants are open.
- The case p ≥ 2 is not treated here. For q > 1 and p ≥ 2 + 1/(q−1) the value is exactly 1 [948]. In the range 2 ≤ p < 2 + 1/(q−1) with q in (1,2) the exact value is not determined; it is larger than 1 for fixed p when q is close to 1 (for p = 2 it is of order 1/ε), and [947] leaves the range open.
- Noisy feedback and functions of several variables are not treated here.
- The preprint [951] treats the analogous classes on the whole real line, with restrictions on far queries. There the quantity is infinite for p < q (Theorem 4.8 of [951]), and finite values are proved only for p ≥ q ≥ 2. Since the quantity on [0,1] is at most the one on the line (its Observation 3.5), these statements give no bound on [0,1] for p and q in (1,2).

## Status and checks

Proof.paper: complete written proofs of all bounds in [proof.md](proof.md). No part is formalized in Lean.

The constants and inequalities are verified numerically by a script, [code/verify.py](code/verify.py), which uses the Python standard library only and takes a few seconds. The script also tests the bounds in simulated games: both adversaries play against five learners, and linear interpolation plays against these adversaries and against random functions. All observed losses agree with the bounds. The output is in [code/verify.log](code/verify.log).
