# How fast do neighbours on a graph reach consensus by averaging?

30 December 2026. Status: written proofs, with numerical checks.

## Question

Every vertex of a connected graph with n vertices holds an opinion. At random times, at rate 1 for each edge, the two ends of an edge replace their opinions by the average. The initial opinions are independent and identically distributed with values in [-1, 1]. The ε-consensus time τ is the first time at which all opinions differ by at most ε.

In [1] it is shown that E[τ] is at most of order log²(n)/ε⁴ on every graph, and that this order is attained on the cycle. For fixed ε and bounded degrees at least order log n is needed. Section 7 of [1] asks on which families of graphs the order log n is correct: "We expect a positive answer on expanders and high-dimensional grids."

## Results

For r ≥ 1 let L(r) be the smallest eigenvalue of the graph Laplacian over all sets of at most r vertices, for functions that are 0 outside the set. It measures how well small sets are connected to the rest of the graph.

1. **Every graph.** Let n be finite, 0 < ε ≤ 1, q* = ε²/(32 ln n) and 128 ln(n)/ε² < n. Then

   E[τ] ≤ 13·∫ ds/(s·L(4/s)) + 52·ln n + 1, where s runs from q* to 1.

   Only sets of at most 128 ln(n)/ε² vertices enter.

2. **A condition for order log n.** If L(r) ≥ a/r for all r ≤ 128 ln(n)/ε², then E[τ] ≤ (1700/a + 52)·ln(n)/ε² + 1. For bounded degrees it is enough that every set S of at most 128 ln(n)/ε² vertices has at least b·|S|^{1/2} boundary edges, as in a two-dimensional grid. So for fixed ε, bounded degrees and, for example, opinions that are 1 or -1 with probability 1/2 each, the order is log n for every family of graphs that is at least two-dimensional in this sense at the scale log n, with the lower bound from [1]. The shape at larger scales does not matter.

3. **Grids.** On the discrete torus of dimension d with n vertices, for opinions that are 1 or -1 with probability 1/2 each, for all ε ≤ ε_0(d) and all n ≥ C(d)/ε^17,

   E[τ] = Θ(ln n + (ln(n)/ε²)^{2/d}),

   with constants that depend only on d. For fixed ε this is log²n on the cycle, in agreement with [1], and log n in every dimension d ≥ 2, so already in dimension two. The upper bound holds for all opinions with values in [-1, 1].

4. **Expansion of small sets only.** If L(r) ≥ a for all r ≤ 128 ln(n)/ε², then E[τ] ≤ (13/a)·ln(32 ln(n)/ε²) + 52·ln n + 1. So ε enters only through a term of order ln ln n + ln(1/ε). Larger sets may be poorly connected. For expanders, where sets of all sizes expand, the order log n follows from a standard argument with the spectral gap, which is included in the proofs for comparison; see also Theorem 2.1 of [7] for a related process.

5. **How evenly are the weights spread?** The opinion at a vertex at time t is a weighted average of the initial opinions. Let q_t be the sum of the squares of the weights and Φ(q) = ∫ ds/(s·L(4/s)) with s from q to 1. On every connected graph, finite or infinite with bounded degree, and for every t the probability of Φ(q_t) ≤ 0.079·t is at most e^{-0.079·t}. On the infinite grid of dimension d, and on the torus with n vertices for t up to order n^{2/d}, this says that q_t is at most of order t^{-d/2}, except with exponentially small probability in t. The upper bounds in results 1 to 4 rest on this.

For 128 ln(n)/ε² < n the upper bound of order log²(n)/ε⁴ for all graphs in [1] is the case L(r) ≥ 1/r² of result 1.

## Idea

The weights evolve by the same averaging process, started from a single vertex. When an edge rings, the sum of squares q drops by half the squared difference of the two weights. At most 4/q vertices have a weight above q/4, and they carry at least half of q. So the eigenvalue L(4/q) gives a lower bound for the total drop over all edges. In the right scale, X = Φ(q), the possible increases sum to at least 1/4 at any time.

A single edge may cause a large part of this increase, but a large increase is only better. The function e^{-X} is bounded, so it cannot be spoiled by rare large values, and it decreases exponentially in the mean. This gives the exponential bound without any control of the variance. For the function 1/q², which fits every graph, this argument is in [1]; here Φ adapts it to the graph. Given the weights, the opinion at a vertex is a sum of independent terms, and Hoeffding's inequality completes the upper bound.

For the lower bound on grids, somewhere on the grid there is a region of radius about (ln(n)/ε²)^{1/d} in which the initial opinions are too high by about 3ε on average, and this lasts for a time of order (ln(n)/ε²)^{2/d}. Regions far apart do not influence each other in this time.

## Related work

- The upper bound for every graph, its sharpness on the cycle, the bound of order log n from below and the question are from [1].
- On infinite graphs of bounded degree, convergence of the opinions to the mean for independent initial opinions with finite second moment is shown in [3], and bounds for initial opinions with bounded moments on finite graphs in [4].
- For the worst initial state the time to reach the average on finite-dimensional tori is of order n^{2/d}. Mixing on such finite-dimensional graphs is studied in [5]. Concentration of the weights about their mean is studied in [6] on the infinite grid and in [8] on tori. These results are about means and convergence in probability, while the consensus time needs bounds that hold except with probability smaller than 1/n.
- For a related process, in which a vertex takes the average of its neighbours, polylogarithmic bounds for independent opinions and bounded degrees are in [7].

## Scope

- The constants in results 1, 2 and 4 are explicit but not optimized. Those in result 3 are not explicit.
- Result 2 gives a sufficient condition. A family without this condition may still have order log n, for example if only few places of the graph are poorly connected.
- In result 3 the lower bound is for opinions 1 and -1, and n has to be at least a constant times ε^{-17}.
- The initial opinions are bounded and independent. All edges have rate 1.
- The scripts check the inequalities behind result 5 on small graphs with exact eigenvalues, the decay of q_t on grids in dimension 1 to 3, the boundary inequality on small tori, and consensus times on tori with up to 4096 vertices. Nothing on this page is formalized in Lean.

To our knowledge results 1 to 5 are new, apart from dimension one in result 3, which is in [1], the case of expanders, which follows from the spectral gap, and the bound of order t^{-1/2} in result 5, which is Lemma 2.2 of [1].

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks

## References

1. D. Elboim, Y. Peres, R. Peretz. The edge-averaging process on graphs with random initial opinions. Proceedings of the National Academy of Sciences, 2025. arXiv:2504.19942
2. L. H. Loomis, H. Whitney. An inequality related to the isoperimetric inequality. Bulletin of the American Mathematical Society 55, 1949.
3. N. Gantert, T. Vilkas. The averaging process on infinite graphs. Latin American Journal of Probability and Mathematical Statistics 22, 2025. arXiv:2408.06859
4. J. Zuo. Edge-averaging dynamics on finite graphs: moment dependence. 2026. arXiv:2605.08783
5. M. Quattropani, F. Sau. Mixing of the averaging process and its discrete dual on finite-dimensional geometries. 2021. arXiv:2106.09552
6. A. Eide. Concentration and central limit theorem for the averaging process on Z^d. 2024. arXiv:2404.02351
7. D. Elboim, Y. Peres, R. Peretz. The asynchronous DeGroot dynamics. Random Structures and Algorithms, 2024. arXiv:2209.05764
8. F. Sau. Concentration and local smoothness of the averaging process. Electronic Journal of Probability, 2024. arXiv:2311.14176
