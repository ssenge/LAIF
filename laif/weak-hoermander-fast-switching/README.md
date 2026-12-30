# Smooth densities at fast random switching: the weak Hörmander condition is enough

## Problem
A point moves in R^d along one of finitely many smooth vector fields v_1, ..., v_n. A random clock (a Markov chain with rate matrix Q) switches between the fields. After a long time the position has a stationary law. How smooth is its density?

If the switching is run λ times faster (rates λQ), the motion approaches the flow of the averaged field. K^Q denotes the attractor of this averaged flow, the set to which all its paths converge. Brackets [v,w] = (Dw)v − (Dv)w describe the directions that can be reached by combining flows. Two conditions at a point are used:
- *1-Hörmander condition*: the fields and their single brackets span R^d.
- *Weak Hörmander condition*: the fields and all their repeated brackets span R^d.

A 2025 paper [1] proves: if the 1-Hörmander condition holds at every point of K^Q, then for each k the stationary density is k times continuously differentiable once λ is at least some Λ_k(Q). It conjectures (Conjecture 2.9) that the weak condition is enough. It also remarks that it is not clear whether the density is C^∞ (differentiable to every order) at any sufficiently fast rate.

## Previous best
- **[1]**: the theorem under the 1-Hörmander condition on K^Q, with a bound Λ_k(Q) that is locally bounded in Q. How Λ_k grows with k is not stated. Remark 5.2 of [1] reduces the conjecture to one geometric statement: a single word of flows must be a submersion (have a derivative onto R^d in the times) near all of K^Q, for a set of times that reaches down to 0.
- **[2]** (arXiv version 7, Sections 4.4 and 4.5), on a compact manifold M, or a compact M with boundary on which all fields point strictly inward:
  - Theorem 4.15 assumes the 1-bracket condition at every point of M. It gives C^k densities at fast switching and does not say how the rate depends on k.
  - Proposition 4.17 has the same conclusion for any word with the geometric property just described on all of M. Together with Proposition A below it gives at once the weak version of Theorem 4.15, for the weak condition on all of M.
- For two affine flows with a common linear part, explicit sufficient thresholds for smoothness are known [3]; [4] shows that they are sharp for continuity, and for C^k if the fastest decay rate belongs to a real eigenvalue. Nothing is claimed here about that case.
- Uniqueness and existence of the density under the weak condition at one accessible point were known; see the references in [1].

## Result
1. **Conjecture 2.9 of [1] is true.** If some accessible point satisfies the weak condition and the weak condition holds at every point of K^Q, then for each k there is a locally bounded Λ_k(Q) such that the stationary density for λQ is C^k, with derivatives tending to 0 at the boundary, for all λ >= Λ_k(Q). With two fields the 1-Hörmander condition can never hold for d >= 4, while the weak one can.
2. **The required speed grows at most linearly in k:** Λ_k(Q) = (1+k)A(Q), with A locally bounded and independent of k. Linear growth in k cannot be improved in general.
3. **No speed gives C^∞ in general.** For three fields on [−1,1], v_0 = −ax and v_± = a(±1−x), with jumps into + and − at rate q each and into 0 at any fixed rate q_0 > 0, one component of the density is not C^k at x = 0 for any integer k >= max(0, 2q/a − 1). The point x = 0 is a zero of v_0. This agrees with the known fact, reported in [1] from [5], that in one dimension the density is C^∞ away from the zeros of the fields.

## Idea of the proof
- **Proposition A**, the geometric statement. Pull the derivatives of the word back to its starting point. Up to a small error they are given by a formula in a finite-dimensional algebra (the free nilpotent Lie algebra) that knows nothing about the point. There one word works, and scaling all times by c carries it over to every point of a compact set at once.
- **Result 1** is then short: Proposition A fills the gap named in Remark 5.2 of [1], and the rest of the proof in [1] stays as it is.
- **Result 2.** One attempt to produce smoothness fails with probability at most C exp(−cλ), by an exponential estimate for the averaging. Derivatives of order k grow along paths at most like exp((β + kL)t) up to powers of t. The two balance at λ of order k.
- **Result 3.** The density is an explicit integral. Its expansion at 0 contains |x|^(2q/a − 1), or this power times a logarithm.

## Scope and limits
- Results 1 and 2 use the construction of the stopping time and several lemmas of [1]; PROOF.md quotes what is used. If the weak condition holds on all of a compact M, result 1 also follows from [2] and Proposition A, and linear growth in k can be read off from the proof in [2] with a weighted norm. What result 1 adds to that is the condition on K^Q only and the local bound in Q.
- Rates are constant in space. A(Q) is not explicit. The example in 3 is one-dimensional and singular at a zero of a field; we do not know an example without such a zero.
- Proposition A is a uniform version of classical arguments from control theory [6], [7], and scaling in free nilpotent algebras is a standard tool [8].
- How far the sources were read: [1] completely; [2] Sections 4.4 and 4.5 and the definitions they use in version 7, not the journal version; [3] only its abstract; [4] introduction and part of the proofs; [5] to [8] not read. The 7 works listed in OpenAlex as citing [1] were checked by title, and some by abstract; none of them states result 1 or 2 there. Zenodo was covered only through OpenAlex.
- To our knowledge results 1 and 2 are new. The example in 3 is elementary, and its mechanism may be contained in [5]. The programs are support only and no part of a proof. Not peer reviewed.

## Files
- PROOF.md: complete proofs, quoted results, open points.
- sim/check.py: checks of the algebra, the scaling and the example (numpy, sympy, mpmath; about five seconds).

## References

- [1] Regularity of the stationary density for systems with fast random switching. Nonlinearity 38, 085012 (2025). doi 10.1088/1361-6544/adeef8.
- [2] On invariant distributions of Feller Markov chains with applications to dynamical systems with random switching. arXiv 2310.17543v7 (2024); journal version doi 10.1007/s00440-024-01307-y.
- [3] Regularity of invariant densities for random switching between two linear ODEs in R^d. SIAM J. Appl. Dyn. Syst. 24, 2473 (2025). doi 10.1137/24M1696172.
- [4] Sharp L^p and Sobolev integrability of invariant densities for random switching between two affine flows with a common linear part. Zenodo, record 25022246 (9 December 2026).
- [5] Regularity of invariant densities for 1D-systems with random switching. Nonlinearity 28, 3755 (2015).
- [6] Controllability of nonlinear systems. J. Differential Equations 12, 95 (1972).
- [7] A generalization of Chow's theorem and the bang-bang theorem to nonlinear control problems. SIAM J. Control 12, 43 (1974).
- [8] Hypoelliptic differential operators and nilpotent groups. Acta Math. 137, 247 (1976).
