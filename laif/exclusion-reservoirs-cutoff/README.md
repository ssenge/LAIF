# When does an exclusion process with reservoirs forget its start?

2 January 2027. Status: written proofs, with numerical checks.

## Question

Each vertex of a connected weighted graph with n vertices is empty or holds one particle. Every edge has a random clock, and when it rings, the contents of its two ends are swapped. Some vertices are in contact with a reservoir: at random times the content of such a vertex v is replaced by a new one, which is a particle with probability h_v. This is the symmetric exclusion process with reservoirs. If the densities h_v differ, the process is not reversible and there is a flow of particles through the graph.

How long does it take until the law of the process is close to its stationary law? For equal densities, a necessary and sufficient condition for an abrupt transition (cutoff) is known on every graph [2], and for a segment with two densities the cutoff is known as well [3]. For general graphs and densities it is shown in [1] that the mixing time lies between order τ/log n and order τ·log n, where τ is the largest mean time that a random walk needs to be absorbed by a reservoir. It is noted in [1] that cutoff is not established there.

## Results

Let u_t(x) be the probability that a random walk from x is not absorbed up to time t, let S(t) be the sum of u_t(x)² over all vertices x, and let λ be the smallest eigenvalue of the generator of the absorbed walk (with a minus sign). Distances are in total variation.

1. **Mixing time up to a factor 2 in each direction.** For all graphs, rates and densities, the largest distance D(t) between the laws from two starts satisfies S(t)/(1 + S(t)) ≤ D(t) ≤ S(t/2). If T is the first time with S(T) ≤ 1/4, the mixing time (at distance 1/4) lies between T/2 and 2T. It is also at least τ/2 and at most τ·log(4n), so the lower bound in [1] holds without the logarithm. Both orders, τ and τ·log n, occur.
2. **Cutoff on every graph.** Let all reservoir densities lie in [q/2, 1 - q/2] for a fixed q > 0. Then D(t) ≤ √(C·S(t)) + (10/3)·C·S(t) with an explicit constant C that depends only on q. So the distance to the stationary law falls around the time t* with S(t*) = 1 in a window of order 1/λ, from near 1 to near 0 if λ·t* is large. A sequence of such systems has cutoff if and only if λ times the mixing time tends to infinity.

The time t* depends only on the graph, the rates and the places of the reservoirs, and not on the densities.

## Idea

*Result 1.* The content of a vertex can be followed back in time along a random walk. It depends on the start only if this walk is not absorbed. For the lower bound one weighs the vertex x with u_t(x) and uses that the contents of different vertices are negatively correlated. For equal densities this lower bound is in [2], and the proof here follows the same lines.

*Result 2.* Begin with the start in which every vertex is occupied with probability 1/2, independently. The Fisher information of the law at time t with respect to the start densities is bounded by revealing the contents of the vertices one by one in random order. This needs control of third-order correlations: for three coordinates of a law with the strong Rayleigh property, the third cumulant κ satisfies κ² ≤ 4·|c₁₂·c₁₃·c₂₃|, where the c are the covariances. This follows from the theory of real stable polynomials. A fixed start is reached in the end because the probability of each final state is a real stable polynomial in the start densities, and its logarithm is then close to a linear function between the centre and every corner.

## Scope

- In result 2 the densities are bounded away from 0 and 1. For densities equal to 0 the location t* can be wrong: for n vertices with reservoirs of rate 1 and density 0, joined by edges of very small rate, the transition is at log n and t* is (1/2)·log n.
- The constant C is explicit but very large for small q, of the form exp(O((1/q)·log(1/q))).
- The proofs use the theorem that swaps and refreshes keep the strong Rayleigh property [4], the symmetric homogenization of such laws [4] and the characterization of real stable multiaffine polynomials in [5].
- The numerical checks are matrix-exponential computations in floating-point arithmetic on graphs with up to 5 vertices. They test the main inequalities of the proofs, but not the size of the constant C.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks

## References

1. L. J. Schulman, A. Sinclair. Mixing times and spectra of non-equilibrium symmetric exclusion processes on general graphs. 2026. arXiv:2607.22991
2. J. Salez. Universality of cutoff for exclusion with reservoirs. Annals of Probability 51, 2023. arXiv:2201.03463
3. H.-Q. Tran. Cutoff for the non reversible SSEP with reservoirs. Electronic Journal of Probability 28, 2023. arXiv:2211.14687
4. J. Borcea, P. Brändén, T. M. Liggett. Negative dependence and the geometry of polynomials. Journal of the American Mathematical Society 22, 2009
5. P. Brändén. Polynomials with the half-plane property and matroid theory. Advances in Mathematics 216, 2007
