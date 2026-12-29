# Which symmetries can a random jump process have? Examples in all fifteen classes

## Problem
A Markov generator is the matrix L of transition rates of a random process that jumps between n states and has no memory: off-diagonal entries are rates (not negative), every column sums to zero. Subtract the mean of the diagonal, L' = L - (tr L/n) 1. A symmetry is a fixed real invertible matrix that turns L' or its transpose into L' or -L':
- S L' S^-1 = -L',
- R+ L'^T R+^-1 = L',
- R- L'^T R-^-1 = -L'.

Each of them has a sign: S^2 = +1 or -1, and R+, R- are symmetric (sign +) or antisymmetric (sign -). A process has none, one or all three of them. This gives fifteen classes [1], called by labels from random-matrix theory such as AI or BDI; here a label only stands for the list of signs.

[1] gives examples in eleven classes and leaves open whether the other four exist. They are the following, with the signs of (R+, R-, S) and 0 for "absent":
- BDI: (0, +, 0)
- BDI+-: (-, +, +)
- BDI-+: (+, +, -)
- BDI--: (-, +, -)

## Previous best
- [1] (2025): five classes by explicit families, six by a numerical search, four open. Its classification is stated for generators for which no commuting unitary symmetry exists: every unitary matrix that commutes with L is a multiple of 1; otherwise [1] restricts to the block containing the stationary state.
- [2], [3] (16 December 2026): machine-checked proofs that a generator with this property exists for BDI+- and for BDI--, with one and the same matrix with six states.
- [5] (2026): for the class DIII† (only R+, antisymmetric) the whole spectrum is twofold degenerate (as in [1]), so the class lies outside ergodic systems, that is, processes that can go from every state to every other.
- [6] (review, 26 December 2026) describes the existence of the four classes as an open problem, citing [1].

## Result
1. **All four missing classes occur.** Existence for BDI+- and BDI-- was shown in [2], [3]. Here: BDI and BDI-+, for which we know of no earlier example, and one method for all classes. This answers the question of Section 6 of [1] for all four classes, two of them together with [2], [3]. The method covers all fifteen classes, with a special arrangement of states for the five classes in 2: start from a simple matrix with uniform rates, add a small matrix with the wanted symmetry on the decaying modes, then change the basis slightly without changing the total probability. The generators satisfy the condition of [1] on unitary matrices. In ten classes all rates can be strictly positive.
2. **The other five need several stationary states.** If R+ is antisymmetric (DIII†, BDI+-, CI++, BDI--, CI-+), the process always has at least two closed groups of states, groups it cannot leave. So these classes never have a unique stationary state. Our examples have two closed groups fed by transient states, that is, states the process leaves for good. If one insists on a unique stationary state, this is a no-go theorem for these five classes, among them BDI+- and BDI--.
3. **A clarification: the class is a property of a family.** One matrix can carry several labels, even under the condition of [1]. The smallest example has two states with rates 1 and 2: with different choices of S, R+, R- it belongs to four classes with all three symmetries at once (BDI++, BDI-+, CI+-, CI--). The label becomes unique if it is attached to all generators that share the fixed matrices S, R+, R-, and if these generators have no further symmetry type or sign in common. This definition is ours. Our examples satisfy both conditions, the one of [1] and this one.
4. **Why a random search does not find them.** Conservation of probability forces the sum of all entries of R- to be zero. A symmetric R- drawn at random has this property with probability zero; without it, the measure of violation used in the search of [1] is at least 1/(4n) (for an orthonormal basis of solutions). This concerns exactly the five classes in which [1] reports that the search gets stuck. For the three classes where [1] reports a slow approach without arrival, we prove that a random R+ admits no generator with probability one, for n = 4, 6 and 8 states.
5. **A simple physical family.** Take two independent units with two states each, for example two independent switches or ion-channel gates. All such pairs share a symmetric R-, and conversely every four-state generator with this R- is such a pair. This is a family of class BDI. For every process with S or R- symmetry, let c be the mean rate of leaving a state. The relaxation rates lie symmetrically about c (known from [1]); in addition the fastest one is always exactly 2c, and e^(ct) times the sum of all return probabilities is an even function of time.
6. **Sizes.** Numbers of states n for which the family definition in 3 is satisfied:

| class | n |
|---|---|
| BDI | exactly n >= 3 |
| BDI-+ | exactly even n >= 6 |
| BDI+-, BDI-- | exactly even n >= 10 |
| DIII† | exactly even n >= 6 |
| AI, BDI† | n >= 3 |
| AI+ | n >= 4 |
| BDI++ | n >= 5 |
| CI, CI+-, CI-- | even n >= 4 |
| AI- | even n >= 6 |
| CI++ | even n >= 8 |
| CI-+ | multiples of 4 from 8 on |

"Exactly" means that no other n is possible under this definition; in the other rows smaller n are open. Under the condition of [1] alone smaller sizes occur: n = 2 for BDI and BDI-+, n = 6 for BDI+- and BDI-- [2], [3].

## Idea of the proof
- The row vector (1, ..., 1) is always a left eigenvector of L'. Together with the symmetries it fixes one, two or four directions; the rest, the decaying modes, is free, and any small matrix with the wanted symmetry can be placed there without making a rate negative.
- The family has no further symmetry because the matrices on the decaying modes commute only with multiples of 1.
- A commuting unitary matrix keeps every eigenvector, and eigenvectors that are not orthogonal get the same factor. A small change of basis makes the stationary state non-orthogonal to all other modes, so the unitary matrix is a multiple of 1.
- For small n the matrices on the decaying modes are too few: they always share one more symmetry.

## Scope and limits
- Open: the smallest n for ten classes; the smallest n under the condition of [1] alone for BDI+- and BDI--; the statement on random R+ in 4 for other n; natural models for BDI-+ and for the five classes with antisymmetric R+, where our generators are existence examples.
- [1] uses "commuting symmetry" partly without the word "unitary". Read without it, no generator with two or more states qualifies, because L commutes with itself.
- Known before: reflection of the spectrum and its time-reversal relation for S [1]; the twofold degeneracy of all eigenvalues for antisymmetric R+ [1], from which result 2 also follows; the similarity of every matrix to its transpose by a symmetric matrix [4].
- Computer-assisted: the statement on random R+ in 4 uses exact rational matrices found and checked by the program. All other proofs are written out by hand; the program checks one generator per class in exact arithmetic.
- How far the sources were read: [1] Sections 1 to 6, appendices in part; [2], [3] statements and matrices, the machine-checked proofs were not run by us; [5] and [6] the passages on symmetry classes; [4] is cited as a standard source and was not read.
- To our knowledge the results are new, apart from the parts credited above. Not peer reviewed.

## Files
- PROOF.md: complete proofs, explicit constructions, open points.
- sim/check.py: exact checks (Python standard library, about a second). It writes sim/generators.json again.
- sim/generators.json: one generator per class with its matrices S, R+, R-, exact fractions.

## References
- [1] Symmetry classes of classical stochastic processes. J. Stat. Phys. 192, 41 (2025), doi 10.1007/s10955-025-03423-y. arXiv 2406.17955.
- [2] Markov realization of the BDI plus minus symmetry class. Machine-checked proof, 16 December 2026, github.com/lean4human/L4H-20261211-182734-F429-MarkovRealizationOfTheBdiPlusMinusSymmetryClass.
- [3] Markov generator for the double minus BDI class. Machine-checked proof, 16 December 2026, github.com/lean4human/L4H-20261211-182803-6C7B-MarkovGeneratorForTheDoubleMinusBdiClass.
- [4] On the similarity transformation between a matrix and its transpose. Pacific J. Math. 9, 893 (1959).
- [5] Classification of topological phases of matter in stochastic systems. Preprint (2026). arXiv 2609.38171.
- [6] The many faces of random Markov generators. Preprint (2026). arXiv 2612.42745.
