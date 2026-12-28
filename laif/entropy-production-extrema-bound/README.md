# Mean entropy production and path extrema: the bound is not attained by martingales in general

## Problem
A small system driven out of equilibrium produces entropy along each random path. Let S_t be the entropy produced up to time t; it can be negative for a while, but its mean is not.
Put M_t = exp(-S_t). In a steady state M is a positive martingale: whatever happened so far, its expected future value is its present value. It starts at 1, so the mean of M_T is 1.
The running extrema are the lowest value L and the highest value H that M takes up to the time T. A low L means that much entropy was produced at some moment, a high H that entropy was consumed.
If only the joint law of L and H is known, how large can the mean entropy production E[-ln M_T] be? The known bound U_ext [1] is the largest mean allowed by this joint law if one demands only L <= M_T <= H and E M_T = 1. It is "attained" if some process with the same joint law of L and H has exactly this mean. The question is whether a martingale can do that.

## Previous best
- [1] proves the bound U_ext. It uses only L <= M_T <= H and E M_T = 1, and among all processes with these two properties it is attained.
- For martingales, version 1 of [1] states without proof that U_ext is in general not attained; version 2 calls the question open. One-step martingales attain it.
- Which joint laws of maximum, minimum and terminal value are possible is known exactly: for stopped lattice walks [3], and for continuous martingales in an unrefereed preprint [2, Theorem 5.1]. There it is also shown that the laws of pairs do not decide this [2, Proposition 7.1].

## Result
1. An explicit law of (L,H) for which no martingale, with or without jumps, attains U_ext. The exact maximum over all martingales is S_max = (1/4) ln(4/3) + (8/19) ln 4 - (3/38) ln 5 = 0.5286, and U_ext is larger by more than 0.006 (numerically 0.0315).
2. The three-state cycle of [1] in its steady state, at every time T > 0: no martingale with the same law of (L,H) attains U_ext, whatever its jumps.
3. A driven particle on a ring in its steady state, at every T > 0: no continuous martingale with the same law of (L,H) attains U_ext.
4. For continuous martingales the sharp bound is a linear programme; this is a short consequence of the known exact condition. The simpler first-passage identities alone (after M first reaches a level, its mean stays at that level) can give a strictly larger value.
5. The two-stage example in [1] does not itself show non-attainment: another martingale with the same law of (L,H) reaches U_ext.

## Idea of the proof
The bound U_ext is reached only if every path ends at one of its two extrema, and the choice follows a fixed rule: end at L when ln(H/L)/(H-L), the entropy gained per unit of mean given up, is above a threshold, and at H when it is below (at the threshold either is allowed).
A martingale cannot always follow this rule. Once M has come down to a small level l, its later mean is at most l, so it can end at a high value only with a probability of order l.
In the cycle, paths that go down to l and have also been moderately high are much more frequent than that, and the rule sends all of them to H. For continuous paths a similar argument works at high levels.
In the explicit example, L has a smallest value and H a largest value, each taken with positive probability. There every martingale must end at that extremum, which fixes part of the end values against the rule.

## Scope and limits
- In 2 and 3 only the law of (L,H) comes from the steady state. The competing martingales are arbitrary and need not be steady-state processes. Which means are possible under fixed dynamics is a different question, not treated here.
- The proof of 2 gives a strict but very small gap: numerically, one of its inequalities guarantees only about 1e-40 to 1e-11, for rates 3 and 1 and T = 0.25 to 2. The true gap may be larger.
- Open: the ring in 3 with competitors that jump; the size of the gap in 2 and 3; a closed formula for the sharp bound; the sharp bound when only the separate laws of L and H are known.
- The proofs are by hand. The programs only illustrate them.
- How far the sources were read: [1] version 2 completely; of version 1 the quoted sentences only; the journal text was not compared; [2] the introduction, Theorem 5.1 with its proof, Proposition 7.1 and Remark 10.6; [3] the main theorem and its proof.
- Not peer reviewed. To our knowledge results 1, 2, 3, the strict gap in 4, and 5 are new. The bound U_ext, the exact condition for joint laws and the first-passage identities are not ours.

## Files
- PROOF.md: complete proofs.
- sim/check.py: numbers of the explicit example, the martingale in 5, and a first-exit formula in exact fractions (numpy).
- sim/levels.py: the same condition at all levels up to 32, in long precision, and the lower bounds for the gap (mpmath).
- sim/cycle.py: U_ext for the three-state cycle and the level at which the martingale condition fails (numpy).

## References
[1] Path-extrema upper bounds on mean entropy production. Physical Review E, 2026, doi:10.1103/kgcp-w9td. arXiv 2605.17074.
[2] Martingale extrema, finite barrier prices and complete record histories. Unrefereed preprint, 2026. doi:10.5281/zenodo.25467083.
[3] The joint law of the extrema, final value and signature of a stopped random walk. Lecture Notes in Mathematics, 2015, doi:10.1007/978-3-319-18585-9_15. arXiv 1403.0220.
