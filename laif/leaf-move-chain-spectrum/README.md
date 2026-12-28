# The leaf-move chain on cladograms: full spectrum and exact spectral gap

Status: complete written proofs. Not peer reviewed. To our knowledge the results are new.

## Problem
A cladogram is an unrooted binary tree with n labelled leaves. One step of the chain removes a uniformly chosen leaf and reattaches it at a uniformly chosen edge of the remaining tree.
The uniform distribution is stationary. What are the eigenvalues of this chain, how large is its spectral gap, and do the labels or the shape of the tree decide the speed?

## Previous best
- The relaxation time and the mixing time are both of order n^2 [1, 2, 3].
- The chain on unlabelled shapes is an instance of the theory of up-down chains [4, Theorem 4.1; 5, Theorem 1.1 and Proposition 5.8], which gives its spectrum with multiplicities.
  In particular 1 - 42/(n(2n-5)) is an eigenvalue for n >= 6, so the bound "relaxation time at least n(2n-5)/42" was available from there.
- For the labelled chain we found no earlier spectrum; [1, Section 1.4] describes the passage from shapes to labels as a step that was not carried out.

## Result
1. **Full spectrum of the labelled chain** (Theorem 2). The eigenvalues are 1 and

   [n(n-4) - m(m-4) + 2(diag(la) - diag(nu))] / (n(2n-5)),

   where 4 <= m <= n, nu is a partition of m that occurs in an explicitly defined representation K_m of the symmetric group, la is a partition of n such that la/nu is a horizontal strip, and diag is the sum over the boxes of (column - row).
   The multiplicities are the sums of k_nu f_la, where f_la is the dimension of the irreducible representation la, and the multiplicity k_nu of nu in K_m follows from a generating identity.
2. **Exact spectral gap** (Theorem 3). For every n >= 4 the gap is min{4n-4, 2n+15, 42}/(n(2n-5)). So the relaxation time is exactly n(2n-5)/42 for n >= 14.
   For n >= 84 this value also follows from the shape spectrum together with the argument of result 4; the full spectrum is needed for smaller n.
3. **Exact label gap** (Corollary 3.1). On the functions that are orthogonal to all functions of the shape, the gap is min{4n-4, 2n+15}/(n(2n-5)) for every n >= 4. So the labels relax in time of order n, the shape in time of order n^2.
4. **Effect of the labels on the distance** (Theorem 1). For every n >= 4, every starting tree and every time T, the total variation distance of the labelled chain exceeds the distance of the shape chain by at most (1/2)(exp(n^2 e^(-T/(4n))) - 1)^(1/2).
   So the labels are mixed after O(n log n) steps, and this order is right (Proposition 1').

## Idea of the proof
- *Results 1 to 3.* Inserting and deleting coloured leaves, together with recolouring, generate the Lie algebra gl(d+1). A half-integer in its weights makes all modules that occur irreducible, and a Casimir element gives the eigenvalues.
  The gap is then the minimum of a quadratic expression over the partitions that really occur. The basic relation is close to the one for the random-to-random card shuffle [7].
- *Result 4.* A leaf that lands on the edge of another leaf forms a cherry with it, and the tree does not change if these two labels are swapped.
  The pairs that occur are independent uniform transpositions, so the labels are shuffled at least as well as by random transpositions at a constant rate.

## Scope and limits
- To our knowledge the results are new. Not peer reviewed.
- All four results are proved by hand; no computation is part of a proof.
- Discrete time, uniform leaf and uniform edge. If every pair of a leaf and an edge has rate 1, the generator is n(2n-5)(P - I) and its gap is min{4n-4, 2n+15, 42}.
- The representations K_m are determined by a generating identity; a direct combinatorial description is open. The best constant in the order n log n of result 4 is open as well.
- The limit of the distance to stationarity at time c n^2 is not treated here, and nothing is claimed about it.
- Computations, as a check only: the complete spectrum with multiplicities for 4 to 9 leaves (135,135 trees for 9 leaves); the bound of result 4 for 4 to 7 leaves; the three gap values for 6 to 14 leaves on functions of trees with two marked leaves
  (this confirms that the values occur, not that no other function has a smaller gap; that is part of the proof).
- Not read in full: [2] (theorem and closing remarks), [4] (Theorem 4.1), [5] (Theorem 1.1, Sections 1.4 and 5.6). [3] is cited after [1] and [2]. [6] was read as an abstract, and [7] was seen only through search results.

## Files
- PROOF.md: all proofs.
- sim/full_spectrum.py: complete spectrum for 4 to 7 leaves against Theorem 2. sim/small_cases.py: spectrum of the shape chain up to 11 leaves (exact), and the bound of Theorem 1 for 4 to 7 leaves (floating point).
- sim/gap_check.py: smallest gaps on trees with two marked leaves.
- sim/clado.py, sim/iso.py, sim/compare.py, sim/labelled.py: a second set of programs, written from the definition of the chain. iso.py n writes a file that labelled.py reads, so run iso.py for 4, ..., n-1 before labelled.py n.

## References
[1] The Aldous chain on cladograms mixes in order n^2 steps. arXiv 2609.16955v2, 2026.
[2] An O(n^2) bound for the relaxation time of a Markov chain on cladograms. Random Structures and Algorithms 20 (2002) 59-70. doi 10.1002/rsa.1029.
[3] Mixing time for a Markov chain on cladograms. Combinatorics, Probability and Computing 9 (2000) 191-204. doi 10.1017/S096354830000417X.
[4] Commutation relations and Markov chains. Probability Theory and Related Fields 144 (2009) 99-136. arXiv 0712.1375.
[5] Up-down chains and scaling limits: application to permuton- and graphon-valued diffusions. arXiv 2512.20338.
[6] arXiv 1805.12057, on the diffusion limit of the chain. Annals of Probability 48, 2020. Used only for the remark on continuous time in PROOF.md.
[7] Spectral analysis of random-to-random Markov chains. arXiv 1509.08580.
