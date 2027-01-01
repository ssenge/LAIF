# With a learned linear skip connection, local minima with positive loss remain possible in dimension three

Written 23 Dec 2026.

A two-layer ReLU student with a learned linear term b·x is trained on a ReLU teacher. For teacher neurons in a plane, every local minimum of the population loss with non-negative output weights is an exact fit once the student is as wide as the teacher [1]. This statement does not extend to dimension three: there is a teacher with five neurons in R³ for which a local minimum with positive loss exists at every student width m ≥ 5 (Theorem 1). For orthonormal teachers with any number of neurons and a student of the same width every local minimum is an exact fit, in every dimension (Theorem 3). In training with random starts the learned skip still helps a lot and, for 16 and 32 teacher neurons, more than one additional neuron with the same number of parameters (see Experiment).

## Setting

The teacher is f*(x) = Σ_{j≤k} σ(v_j·x) with σ = ReLU, the student is f(x) = b·x + Σ_{i≤m} σ(w_i·x) with free b ∈ R^d and w_i ∈ R^d, and the loss is ½ E (f − f*)² for standard Gaussian x. A positive output weight can be absorbed into the length of its row, so the results hold for positive output weights and unit directions. The examples of Theorem 1 are also local minima for non-negative output weights. A linear term in the teacher changes nothing. The statements also hold for every rotation-invariant input with finite nonzero second moment.

For the best b the loss is ⅛ E (Σ_i |w_i·x| − Σ_j |v_j·x|)², so the question is one about sums of absolute values ([1], and PROOF.md).

For this absolute-value model with d orthonormal teacher neurons in R^d and positive output weights of comparable size, training a ReLU network of polynomial width by truncated gradient descent from random initialization reaches a small population loss with high probability [2]. For any teacher with sufficiently separated directions and every student width at least that of the teacher, gradient descent converges to zero loss once the loss is below a threshold [3]. The theorems below are about local minima and hold for every width in the stated range.

## Theorem 1

Let the teacher have the five rows (0, 0, 1), (1, −1, 1), (−1, 2, 3), (2, 1, 0), (−2e, e, 0).

- **e = 1/100:** for every width m ≥ 5 the loss has a local minimum with positive loss, about 3.37·10⁻⁶. It comes from a strict local minimum with four rows by dividing the first row into m − 3 parallel rows of any positive lengths with the same sum.
- **e = 3/200:** at width m = 5 the loss has a strict local minimum with positive loss, about 7.55·10⁻⁶, where no two student rows are parallel.
- Both statements hold in every dimension d ≥ 3, with the teacher rows extended by zeros. For d ≥ 5 there is also such a teacher with linearly independent rows, which differs from the one above by two entries 10⁻¹⁰⁰.

The proof is in [PROOF.md](PROOF.md). It uses finitely many rational inequalities, which [`sim/certify.py`](sim/certify.py) checks in integer arithmetic with outward rounding.

## Theorem 2

Let the teacher rows be orthonormal, k ≤ d and m ≥ k. A local minimum is an exact fit if one of these conditions holds:

- After changing signs of student rows and of the coordinate axes given by the teacher, all student coordinates along these axes are non-negative.
- For unit vectors u_1, ..., u_n along the distinct lines of the nonzero student rows, the Gram matrix differs from the identity by at most 10⁻⁵ in operator norm. Several student rows may lie on one line.

The proof is in PROOF.md.

## Theorem 3

Let the teacher rows be orthonormal, k ≤ d and m ≥ k.

- **Rank:** at every local minimum the student rows span exactly the space of the teacher rows. So there are at least k distinct student lines. By the next part a local minimum with positive loss has at least k + 1, so none arises by dividing the rows of a network with at most k distinct lines.
- **Matched width:** every local minimum with at most k distinct student lines is an exact fit. This includes every local minimum for m = k, for all k and d.
- **One more line, rows on few coordinates:** for every k and every m > k, no local minimum has exactly k + 1 distinct student lines if each of them has at most two nonzero coordinates along the teacher rows. For k = 3 there is also none with four lines if the set of lines is invariant under all changes of coordinate signs.
- **Blocks:** if the teacher rows split into groups of one or two and each student row lies in the span of one group, every local minimum is an exact fit.

The proof of the second part is in [PROOF_MATCHED.md](PROOF_MATCHED.md), with finite inequalities checked in rational arithmetic by [`sim/certify_matched.py`](sim/certify_matched.py). The first part is proved in [PROOF_ORTHONORMAL.md](PROOF_ORTHONORMAL.md), which also has separate proofs of the second part for k = 3 and for symmetric configurations with 3 ≤ k ≤ 8. The last two parts are proved in [PROOF_EXTRA_LINES.md](PROOF_EXTRA_LINES.md). The finite calculations of PROOF_ORTHONORMAL.md use integer arithmetic with outward rounding, in [`sim/certify_orthonormal.py`](sim/certify_orthonormal.py) and [`sim/certify_symmetric.py`](sim/certify_symmetric.py).

## Theorem 4

Let the teacher rows be orthonormal, 1 ≤ k ≤ d, and let the student have any width. Put τ = 0.234 / max(k, 3). At every stationary point with positive loss, in particular at every local minimum with positive loss,

- the loss is larger than 0.014 τ³, and
- for some teacher row, every student row makes an angle larger than arctan τ with the line of that teacher row.

For k ≥ 3 the bound on the loss is about 1.8·10⁻⁴ / k³. So a stationary point below it is an exact fit. The existence of such a threshold, inverse polynomial in k and independent of the student width, follows from [3] for every separated teacher; Theorem 4 gives explicit constants for orthonormal ones. For k = 3 the constants are much larger:

- In R³ every stationary point with positive loss has loss larger than 0.0004, and some teacher line makes an angle with tangent larger than 0.195 with every student row.
- The same bounds hold for local minima in every dimension d ≥ 3, since their rows lie in the span of the teacher rows by Theorem 3.

The proof of the case k = 3 is in [PROOF_GAP_3.md](PROOF_GAP_3.md), with one-variable inequalities checked by [`sim/certify_gap_3.py`](sim/certify_gap_3.py) in integer arithmetic with outward rounding. The proof for every k is in [PROOF_GAP.md](PROOF_GAP.md), with scalar inequalities checked in rational arithmetic by [`sim/certify_gap.py`](sim/certify_gap.py).

## Experiment

Teachers with k unit rows in R^k, orthonormal or drawn uniformly at random (a new teacher for every start), are learned with Adam and the exact population gradient: 10000 steps, step size 0.01 with linear decay over the second half, output weights 1, student rows drawn from N(0, I/k), b = 0 at the start. A run counts as solved if the final loss is below 10⁻⁶ times the variance of the teacher output. The skip has k parameters, as many as one additional neuron. Number of solved runs out of 50:

| Teacher | k | no skip, m = k | no skip, k + 1 | no skip, k + 2 | learned skip, k | learned skip, k + 1 | fitted skip, k | fitted skip, k + 1 | frozen skip, k | frozen skip, k + 1 |
|---|---|---|---|---|---|---|---|---|---|---|
| orthonormal | 8 | 44 | 50 | 50 | 50 | 50 | 0 | 0 | 12 | 13 |
| orthonormal | 16 | 11 | 42 | 50 | 50 | 50 | 0 | 0 | 1 | 3 |
| orthonormal | 32 | 0 | 8 | 50 | 50 | 50 | 0 | 0 | 0 | 0 |
| random | 8 | 38 | 44 | 46 | 49 | 50 | 0 | 0 | 2 | 3 |
| random | 16 | 8 | 34 | 36 | 49 | 50 | 0 | 0 | 0 | 0 |
| random | 32 | 1 | 12 | 19 | 50 | 50 | 0 | 0 | 0 | 0 |

- Learned skip at width k against no skip at width k + 1, with the same number of parameters: for k = 16 and 32 and both kinds of teachers the 95 % Wilson intervals of the success rates are disjoint, in favour of the skip. For k = 8 they overlap.
- For orthonormal teachers two additional neurons also solve all runs. For random teachers with k = 32 they solve 19 of 50.
- "Fitted skip" is the least-squares linear fit of the teacher, held fixed. With it a zero loss would need student rows that sum to zero, which these widths do not allow in general. "Frozen skip" is learned during the first 1000 steps and then held fixed.

The minima of Theorem 1 are shallow, and training rarely ends in them. For the two teachers of the theorem, 200 random starts and 100000 steps at width 5, one run ends at the minimum for e = 1/100 and none at the strict minimum for e = 3/200. Two runs for e = 1/100 and 13 runs for e = 3/200 reach an exact fit. The others are still at a small positive loss, about 1.5·10⁻⁷ and 3.3·10⁻⁷ times E f*² in the median, where the landscape is very flat. These end points are not claimed to be local minima. The numbers for width 8 are in [`sim/trap_training.txt`](sim/trap_training.txt).

## Files

- [PROOF.md](PROOF.md): proofs of Theorems 1 and 2.
- [PROOF_MATCHED.md](PROOF_MATCHED.md): proof of Theorem 3 at matched width, with `sim/certify_matched.py` (standard library only).
- [PROOF_ORTHONORMAL.md](PROOF_ORTHONORMAL.md): proof of the first part of Theorem 3 and of two special cases of the second, with `sim/certify_orthonormal.py` and `sim/certify_symmetric.py` (standard library only).
- [PROOF_EXTRA_LINES.md](PROOF_EXTRA_LINES.md): proof of the last two parts of Theorem 3.
- [PROOF_GAP.md](PROOF_GAP.md): proof of Theorem 4, with `sim/certify_gap.py` (standard library only).
- [PROOF_GAP_3.md](PROOF_GAP_3.md): proof of the stronger bounds for k = 3, with `sim/certify_gap_3.py` (standard library only).
- [`sim/certify.py`](sim/certify.py), `center.txt`, `split_center.txt`: the certificate for Theorem 1. Run `python3 certify.py`, standard library only.
- [`sim/skip_experiment.py`](sim/skip_experiment.py), `skip_experiment.json`: the experiment with fixed seeds and all final losses.
- [`sim/trap_training.py`](sim/trap_training.py), `trap_training.txt`: end points of training for the teachers of Theorem 1.

## Scope

- Theorem 1 gives teachers with five neurons. It makes no statement about typical teachers or about fewer than five neurons.
- For orthonormal teachers only the cases of Theorems 2 and 3 are covered. Local minima with more than k distinct student lines, which need m > k, are covered only under the conditions of Theorem 2 and of the last two parts of Theorem 3.
- The experiment uses the population gradient, output weights 1 and k ≤ 32.
- The proofs are written out in full and are not formalized in Lean.

## Use of AI

The proofs and the scripts were developed with the help of Claude (Anthropic).

## References

1. J. P. Zimmermann, A. Balakin, M. Grillo, G. Loho. Removing spurious minima for planar features by skip connections. arXiv:2610.01728.
2. Y. Li, T. Ma, H. R. Zhang. Learning Over-Parametrized Two-Layer Neural Networks beyond NTK. COLT 2020, PMLR 125, 2613-2682.
3. M. Zhou, R. Ge, C. Jin. A Local Convergence Theory for Mildly Over-Parameterized Two-Layer Neural Network. arXiv:2102.02410.
