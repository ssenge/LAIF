# How much can randomization help to compute a supremum? The conjectured lower bound for nonadaptive algorithms, and a partial bound for adaptive ones

## Problem
Let F be a convex and symmetric class of bounded functions on a set D. An algorithm may use n function values of an unknown f ∈ F and should return S(f) = sup f. Let e_n^det and e_n^ran be the smallest worst-case errors of deterministic and of randomized algorithms; adaptive algorithms may choose each point after seeing the earlier values. The Bernstein width b_k(F) is the largest radius of a (k+1)-dimensional ball in the sup norm that lies inside F.

Conjecture 1.4 of [1]: there are absolute constants c > 0 and C with

e_n^ran(S,F) >= (c/√n)·b_{Cn}(F) for all such F and all n.

Logarithmic factors, or an index n^{1+o(1)} in place of Cn, would be just as interesting for the comparison of deterministic and randomized errors, according to [1]. The conjecture would show that randomization gains at most a factor of order n^{3/2}.

## Previous best
- **[1], all classes, adaptive algorithms**: e_n^ran(S,F) >= b_{4n−1}(F)/(700 n) for n >= 50, and a gain of at most 22400·n² with 8n − 1 deterministic function values.
- **[1], examples**: classes with a gain of order n^{3/2}/log n, for every number of deterministic function values. The factor n^{−1/2} in the conjecture cannot be improved.
- [1] states no case of the bound with n^{−1/2} as proved, also not for nonadaptive algorithms.

## Result
All bounds hold for arbitrary linear measurements, not only for function values.

1. **Nonadaptive algorithms: the conjecture holds** (Theorem A). For every F and every n >= 1, e_n(S,F) >= 1.7·10⁻⁶·n^{−1/2}·b_{4n−1}(F). So randomization without adaption gains at most 2·10⁷·n^{3/2}, if the deterministic algorithm may use 8n − 1 function values. We do not claim that this exponent is attained without adaption.
2. **Adaptive algorithms, larger index** (Theorem B). e_n^ran(S,F) >= 10⁻⁶·n^{−1/2}·b_m(F) for every m >= 1.6·10⁶·n^{5/3}. The factor is the conjectured one, the index is not.
3. **Gain of randomization, adaptive** (Theorem C). e_m^det(S,F) <= 1.5·10¹¹·n^{11/6}·e_n^ran(S,F) for every m >= 1.6·10⁶·n^{5/3}. With so many deterministic function values, the best exponent lies between 3/2 and 11/6, up to the logarithm above. The upper bound with exponent 11/6 also holds for finding a maximizer, with a larger constant and with n − 1 in place of n on the right-hand side (n >= 2); the lower end 3/2 is not known for that problem.
4. **Adaptive algorithms at index Cn, special classes** (Theorem D). The conjectured bound holds for F if the span of a Bernstein ball at index Cn carries a Gaussian vector whose norm has a relative variance (variance divided by squared mean) of at most 1/(3200 n); for the sup norm of f instead of sup f, 1/(1600 n) is enough. This covers, for example, classes whose Bernstein balls have Euclidean sections of proportional dimension, with C depending on the distance to a Euclidean space and on the proportion.

## Idea of the proof
- **Nonadaptive.** Choose a Gaussian input in a position in which every direction contributes equally to the norm. Half of the norm then sits in the part that the n measurements do not see. Enlarging this part by a factor 1 + c/√n is statistically almost invisible, but it changes the norm by a relative amount of order 1/√n.
- **Adaptive.** An adaptive rule can look for the directions that matter most. We choose the position of the Gaussian input by a fixed-point argument for the given algorithm: directions which it reads too often get almost no variance. All other directions are rarely read. Then either a large hidden spike in such a direction escapes the algorithm, or the norm is concentrated enough for the scaling argument.

## Scope and limits
- **The conjecture for adaptive algorithms stays open.** The index n^{5/3} is the limit of this proof. PROOF.md, Section 7, says what was tried for n^{1+o(1)}.
- An index of order n² with the factor n^{−1/2} follows quickly from standard tools (Proposition 0). So the new part of result 2 is the step from n² to n^{5/3}.
- Result 3 does not improve the exponent 2 of [1] for m between 8n and the order n^{5/3}. It does not follow from result 2.
- All statements are about orders of growth. The constants are not optimised: for n >= 50, where the bounds of [1] are stated, the bound of result 1 is larger than that of [1] only for n > 7·10⁵, and the bound of result 3 is smaller than that of [1] only for n > 9·10⁴⁰.
- Known tools: Gaussian position, concentration, comparison of a Gaussian input with a slightly enlarged one, hidden spikes, and a revealment inequality (Lemma 6), which is a Gaussian form of a known theorem on Boolean functions. Result 4 is a routine argument.
- How far the sources were read: [1] in full; [2] introduction and main theorems; [3] abstract only. [2] studies how many measurements with Gaussian noise are needed, also for adaptive rules, and notes that results for exact measurements do not give its rates; we found no statement on exact measurements there that overlaps with ours. [3] concerns adaptive measurements and finite sets of linear functions, so an overlap with results 2 or 4 cannot be excluded from its abstract. Zenodo was covered only through OpenAlex. The texts of two standard theorems (PROOF.md, references [R] and [E]) were not read again.
- Sketching: for a fixed norm, the number of linear measurements that gives it up to a constant factor or a factor 1 ± ε is well studied [4, 5]. Those questions concern relative accuracy and single norms or families of norms. Our bounds concern an additive error of order n^{−1/2} on the unit ball, for every norm. For the Euclidean norm this order is standard. Of [4] and [5] only the abstracts were read.
- To our knowledge result 1 is new, and so are results 2 and 3 apart from a possible overlap with [3]. The programs are support only and no part of a proof. Not peer reviewed.

## Files
- PROOF.md: complete proofs, what [1] covers, consequences, open points.
- sim/check.py, sim/check_lemmas.py: arithmetic of the constants and numerical tests of Lemmas 5 and 6 (numpy, scipy; a few seconds).

## References

- [1] Randomized versus deterministic optimization for convex and symmetric input classes. arXiv 2611.37642v1 (2026).
- [2] Optimal-value estimation in linear bandits: geometry, randomization, and adaptivity. arXiv 2612.11476 (2026).
- [3] Estimating the best linear value with arbitrary adaptive measurements. Zenodo 25545038 (2026).
- [4] Sketching and embedding are equivalent for norms. SIAM Journal on Computing, doi 10.1137/15m1017958.
- [5] Near-optimal bounds for sketching the Schatten norms. arXiv 2608.22247 (2026).
