# Periods of parallel chip-firing on directed graphs

Date: 2 January 2027

**Status.** Written proofs in [proofs/PROOFS.md](proofs/PROOFS.md), exact checks in [sim/check.py](sim/check.py). Not formalized in Lean.

## Setting

Chips lie on the vertices of a directed graph. In each round every vertex that has at least as many chips as outgoing edges sends one chip along each of them, all at the same time. The number of chips does not change, so every game becomes periodic. Its period is T. Let τ(n) be the largest period over all games on orientations of the complete graph K_n, and τ(a,b) with a ≤ b the same for the complete bipartite graph K_{a,b}.

In [1] it is shown that τ(n) is at least of order (n-1)! and τ(a,b) at least of order a!. Three conjectures are stated there:

- Conjecture 3.8: τ(n) is of order (n-1)!.
- Conjecture 3.13: τ(a,b) is of order a!.
- Conjecture 5.1: for every directed graph there is one T that is a possible period for every sufficiently large number of chips.

For a strongly connected directed graph let k* be the largest entry of the primitive positive integer vector in the kernel of the Laplacian. By [2, Corollary 3.3] no period other than 1 is smaller than k*, and if k* occurs for some number of chips, then it also occurs with one more chip.

## Results

1. **Complete graphs.** For every n ≥ 4 there is an explicit strongly connected tournament on which every game that does not die out has period at least c·(n/2)^(n-1)/n, with an absolute constant c > 0. So the order in Conjecture 3.8 of [1] does not hold: this exceeds (n-1)! by a factor of order n^(-3/2)·(e/2)^n. On the other side k* ≤ (n/2)^(n-1) for every tournament, so the largest k* is known up to a factor of order n.
2. **Complete bipartite graphs.** Here too the periods are longer than the order in Conjecture 3.13 of [1].
   - For all 2 ≤ a ≤ b an explicit strongly connected orientation of K_{a,b} has period at least (a-1)!·(b-1)!/(b-a)! in every game that does not die out. For a = b this is ((a-1)!)², and for fixed a it is of order b^(a-1).
   - For even a = b there is a strongly connected orientation with period at least (a/2)^(2a-1) up to a factor of order a³, and no orientation has a larger k* than e·(a/2)^(2a-1).
   - For fixed a and b → ∞ the largest k* has exact order b^(a-1), with constants that depend on a.
3. **Many chips.** Conjecture 5.1 holds. On a strongly connected directed graph the period k* occurs for every number of chips from an explicit bound on: put all chips on a vertex where the kernel vector is largest. For many chips every period is a multiple of k*, and the set of all possible periods no longer changes when chips are added. For general directed graphs the same holds with the smallest k* of a sink component as the smallest possible period.
4. **An upper bound.** Every game on a strongly connected directed graph has period at most (3n³Δ²P²)^(n-1), with Δ the largest total degree and P the product of the out-degrees of all vertices except one where the kernel vector is largest. So τ(n) ≤ n^((2+o(1))·n²).

## Idea

The numbers of times that the vertices fire in one period form a multiple of the primitive kernel vector, and a vertex fires at most once per round. So the period is at least k*. By the matrix tree theorem the kernel vector counts the spanning trees directed to each vertex, divided by their greatest common divisor g. Tournaments with equal degrees have about (n/2)^n such trees, far more than (n-1)!, but by symmetry all counts are equal and k* = 1. One or two extra vertices break the symmetry. An explicit product over roots of unity gives the counts, and a computation modulo each prime shows that g = 1.

For the third conjecture all chips start on a vertex v where the kernel vector is largest. If v fires in every round, the other vertices can fall behind their average rate only by a bounded amount. So with enough chips v never runs out, and the remaining chips on v play no role.

## Scope

- The true order of τ(n) is open between (n/2)^(n-1)/n and the upper bound in result 4. Games with few chips can have periods above k*.
- Whether all games with many chips on a strongly connected directed graph have the same period is open. For graphs that are not strongly connected this is not so.
- The checks are exact: the tournaments of result 1 for n up to 25, the orientations of K_{a,b} for b up to 9 and of K_{a,a} for even a ≤ 16, and result 3 on random directed graphs with up to 6 vertices.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): exact checks, with the helper files in the same folder

## References

1. D. Ji, M. Li, D. Wang. Periods and atomic firing sequences of parallel chip-firing games on directed graphs. Annals of Combinatorics, 2025. arXiv:2407.15889
2. E. Prisner. Parallel chip firing on digraphs. Complex Systems 8, 1994, 367-383
