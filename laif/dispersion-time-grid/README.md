# How long until the last walker finds a free place on a grid?

2 January 2027. Status: written proofs, with numerical checks.

## Question

There are n particles at one vertex of a connected graph with n vertices. Each particle does a random walk until it meets a vertex that is not occupied, and settles there. In the sequential process the particles walk one after the other, in the parallel process all unsettled particles move at the same time. The dispersion time is the largest number of steps of a particle. Let t_seq and t_par be its expected values, maximized over the start vertex.

In [1] the order of the dispersion time is found for many graphs. The exception is the two-dimensional grid or torus with n vertices, where it is shown to lie between n·log n and n·log² n, up to constants. To determine it is Open Problem 1 in [1], and the order n·log² n is suggested there.

## Result

**Theorem.** For the torus (Z/N)² and for the grid {0, ..., N - 1}² with n = N² vertices, both dispersion times are of order n·log² n:

c·n·log² n ≤ t_seq ≤ t_par ≤ C·n·log² n,

with constants c, C > 0 that do not depend on n. So Open Problem 1 of [1] is settled for the torus and the grid up to constants. The new part is the lower bound. The upper bound is from [1]. The lower bound also holds with probability tending to 1, for every start vertex of the torus and for a start in a corner of the grid.

The proof also shows where the last free vertices are: when about n^0.6/log n of them are left, all of them lie, with probability close to 1, in a square of side of order n^0.3 around the point opposite to the start.

## Idea

*Where the last free vertices are.* Let f be the function with Laplacian n at the start vertex and -1 everywhere, with minimum 0. It grows quadratically around the opposite point, and this is shown with an explicit Fourier series. For a vertex z outside a small square around the opposite point, one compares the number of walks that visit z before they enter the square with the number of visits that happen after the walker has settled. The function f shows that the first number is larger on average, and both numbers are close to sums of independent terms. So z is visited by a walker that has not settled, and z is occupied. This is the classical argument for the inner bound of internal diffusion limited aggregation, here with walks that are stopped in a square at the opposite point.

*Why this takes n·log² n steps.* More than n^0.55 walkers still have to find a place in the small square. Each of them needs order n·log n steps to reach it, and this time has an exponential tail. The walks are independent, so the longest of them is longer by a factor of order log n.

## Scope

- The proof uses classical facts on the simple random walk in two dimensions: the resistance between two vertices is of order at most log n, the lazy walk mixes in order n steps, and the usual bounds for its transition probabilities.
- The constants are not explicit. The sharp constant, and whether t_par/t_seq tends to 1, are open.
- For the grid, the statement with probability tending to 1 is for a start in a corner.
- The numerical checks cover the estimates for f on tori and grids with side up to 101 and simulations with side up to 128. They do not show the asymptotic statement.
- Nothing on this page is formalized in Lean.

To our knowledge the lower bound is new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks

See also [dispersion-time-parallel](../dispersion-time-parallel/) for the largest ratio of t_par and t_seq.

## References

1. N. Rivera, T. Sauerwald, A. Stauffer, J. Sylvester. The dispersion time of random walks on finite graphs. SPAA 2019. Theorem and problem numbers are those of the arXiv version, arXiv:1808.09219
