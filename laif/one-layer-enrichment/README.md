# Can one layer make separated points nearly orthogonal?

29 December 2026. Status: written proofs, with numerical checks.

## Question

The memory capacity of deep threshold and ReLU networks is studied in [1]. A central step there is *enrichment*: layers with random weights that turn unit vectors with pairwise distances at least δ into nearly orthogonal ones. It takes two layers. The first makes the vectors o(1)-orthogonal, the second O(1/√n)-orthogonal, up to a factor ln²(nK). This holds for δ ≥ C√(ln ln n / ln n) and K ≤ exp(c n^{1/5}), so for every fixed δ once n is large. Section 2.5 of [1] asks: "can enrichment be always achieved in one step instead of two?", that is, whether one layer of n units can map any given δ-separated set, say for δ = 0.01, to O(1/√n)-orthogonal vectors.

## Setting

- A set of unit vectors is δ-separated if all distances are at least δ. We take 0 < δ < √2.
- One layer of m units is a map x → φ(Vx - b) with any matrix V and vector b, for the threshold function φ(t) = 1{t > 0} or for ReLU, φ(t) = max(t, 0). A common factor λ ≥ 0 may be applied.
- As in [1], images v_1, ..., v_K are η-orthogonal if all norms are at least 1/2 and all inner products of different images are at most η.

## Results

**1. The answer is no for large sets.** Fix 0 < δ < √2. For large m, and n at least a constant times ln² m, there is a δ-separated set of K = m^{4/(4-δ²)} · polylog(m) unit vectors in R^n such that *every* layer of m threshold or ReLU units that makes it η-orthogonal has

η ≥ m^{-δ²/4} / polylog(m).

The weights may be chosen with full knowledge of the set. For δ = 0.01 and m = n this is a set of n^{1.000025...} polylog(n) vectors, and the overlap is at least n^{-0.000025} up to logarithmic factors, far above 1/√n.

**2. The exponent δ²/4 is optimal.** For every δ-separated set of K vectors, one layer of m units reaches

η ≤ (ln(2K)/m)^{δ²/4} · polylog(mK),

for both activation functions, by random Gaussian weights with a common threshold, whenever this bound is at most 1.

**3. How separated the points have to be.** So for sets of polynomial size, starting at the size in result 1, and n at least a constant times ln² m, one layer guarantees overlap m^{-δ²/4} up to logarithmic factors and not better. Overlap m^{-1/2} up to logarithmic factors from one layer requires δ → √2, that is, points that are already nearly orthogonal. More precisely, for n = m, if one layer reaches it for all sets of m³ unit vectors with inner products at most ρ, then ρ = O(ln ln m / ln m).

**4. Small sets.** For K ≤ m, one layer gives exactly orthogonal images.

## Idea

Take random pairs of points at distance exactly δ. A unit is active on a half-space. If this half-space holds a fraction p of the points, then both points of a random pair lie in it with probability about p^{4/(4-δ²)}. There are two constraints. A unit that is active on many points must have a small output, since some pair sees it twice. With only m units of small output, the norm of the images then needs units with large p. But such units contribute to the average overlap of the pairs. Balancing the two gives the exponent δ²/4. The set works for all half-spaces at once, since half-spaces can be approximated by a finite net whose size has a logarithm small enough for a union bound.

## What it means for the method of [1]

For the intermediate goal of O(1/√n)-orthogonal vectors on every δ-separated set of the size in result 1, with δ < √2 fixed and n large, a second layer is needed if each layer has n units. This says nothing about the memory capacity itself, which might be reached by a proof that does not pass through this goal. The statement is for the worst case: random points, for example, are nearly orthogonal from the start.

## Related work

In [2] the number of neurons for memorization with threshold networks depends almost linearly on 1/δ, instead of exponentially on 1/δ² as in [1], with a first layer of random weights whose width grows with 1/δ. In [3] the width is determined at which one random layer gives images of full rank, for points separated by a given angle, together with lower bounds on the smallest eigenvalue of their Gram matrix. Results 1 and 2 concern a different quantity, the largest inner product of two images at a given width m, which can be far below the number K of points, while full rank needs m ≥ K.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): Theorems A and B with explicit constants
- `sim/check.py`: Lemmas 1 and 2 numerically, all constants, one instance of result 2, the case K ≤ m

## Scope

The explicit constants are very small, so result 1 is a statement about growth rates, not about networks of moderate size. Sets with K between m and m^{4/(4-δ²)}, up to logarithmic factors, are not covered by result 1. The notion of orthogonality is that of [1], with a lower bound on the norms. If only the angles between the images matter, without a common scale for the norms, the bound for a layer of threshold units is m^{-δ²/(4-δ²)} up to logarithmic factors. This still gives the answer no for δ < 2/√3, which includes δ = 0.01. For ReLU units this version is not covered.

## Importance

To our knowledge, this answers the question in Section 2.5 of [1] for sets of size m^{4/(4-δ²)} polylog(m) and more, with the optimal exponent for one layer.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## References

1. R. Vershynin. Memory capacity of neural networks with threshold and ReLU activations. SIAM Journal on Mathematics of Data Science 2, 2020. arXiv:2001.06938
2. S. Rajput, K. Sreenivasan, D. Papailiopoulos, A. Karbasi. An Exponential Improvement on the Memorization Capacity of Deep Threshold Networks. NeurIPS 2021. arXiv:2106.07724
3. Luca Becchetti, Matteo Russo, Ruben Skorupinski. Dimension-Free Rank Lifting from Random Hyperplane Arrangements. 2026. arXiv:2609.39855
