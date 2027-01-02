# How short can the longest walk be when walkers fill a graph?

2 January 2027. Status: written proofs, with numerical checks.

## Question

There are n particles at one vertex of a connected graph with n vertices. One after the other, each particle does a random walk until it meets a vertex that is not occupied, and settles there. The dispersion time is the largest number of steps of a particle, and t_seq is its expected value, maximized over the start vertex.

Conjecture 7.1 of [1] says that t_seq is at least of order n for every connected graph with n vertices. In [1] this is shown for trees and for graphs where the largest degree is at most a constant times the average degree, and the general lower bound there is of order log n.

## Results

Let m be the number of edges. Logarithms are natural.

1. **Graphs with a much smaller dispersion time.** For every large n there is a connected graph with n vertices and t_seq ≤ 700·√n·log² n. So Conjecture 7.1 does not hold in general.
2. **A lower bound for every graph.** For every connected graph with n ≥ 2 vertices, t_seq ≥ √m/(92(1 + log n)). As m ≥ n - 1, this is at least of order √n/log n.

So the smallest dispersion time of a connected graph with n vertices is √n, up to a factor of order log³ n. If m is at least a constant times n², result 2 gives order n/log n, so the conjecture holds for these graphs up to a logarithm.

The bound O(√n·log³ n) also holds for the process in which all particles move at the same time, by the general comparison in [1].

## Idea

*Result 1.* Take a hub with about n leaves and two cliques with about √n vertices each. About √n/log n vertices of each clique are joined to the hub. A walk from the hub finds a given leaf only after order n steps, but it finds a given clique vertex after order √n·log n steps. While the leaves fill up, only a fraction of each clique is used, except for a clique that contains the start. So, with probability close to 1, there is a free vertex in a clique until the end, and every particle stops soon, in the clique or earlier. The leaves are slow to find, but no particle has to find a particular leaf.

*Result 2.* A walk needs at least about m/d steps to find a vertex of degree d, for a suitable start vertex. So a short dispersion time needs a last free vertex of high degree. But a vertex with degree far above √m·log n has many neighbours of low degree. Each of them, once it is occupied, lets walks through to this vertex, and this makes it unlikely that the vertex stays free until the end.

## Scope

- The logarithms between the two bounds are open.
- Result 1 is for large n. The numerical check simulates a graph of this kind with other constants: from 10⁴ to 10⁷ leaves, the mean dispersion time divided by n falls from 2.10 to 0.21. The bounds themselves are not tested by this.
- Nothing on this page is formalized in Lean.

To our knowledge both results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks

See also [dispersion-time-parallel](../dispersion-time-parallel/) and [dispersion-time-grid](../dispersion-time-grid/).

## References

1. N. Rivera, T. Sauerwald, A. Stauffer, J. Sylvester. The dispersion time of random walks on finite graphs. SPAA 2019. Theorem and conjecture numbers are those of the arXiv version, arXiv:1808.09219
