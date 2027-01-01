# The consensus time of the asynchronous DeGroot dynamics on graphs of bounded degree

1 January 2027. Status: written proofs, with numerical checks of the lemmas.

## Question

Every vertex of a connected graph with n vertices holds an opinion and has a Poisson clock of rate 1. When the clock of a vertex rings, its opinion is replaced by the average of the opinions of its neighbours. At the start the opinions are independent random numbers in [0, 1] with the same law and mean μ. Let τ_ε be the first time at which all opinions lie within ε of each other. How large is the expected value of τ_ε?

In [1] it is shown that E τ_ε ≤ (log n / ε)^C on all graphs of bounded degree, for large n, with a universal constant C that is not specified. On the cycle, for normally distributed opinions, E τ_ε is at least of order ε⁻⁴ log² n [1, Claim 6.3].

## Results

Let all degrees be at most D.

1. **Consensus time.** E τ_ε ≤ C(D) · ε⁻⁴ · log² n for every connected graph with n ≥ 2 vertices and every ε in (0, 1]. Let a₀ = C₀ √(D log n / n) with a certain absolute constant C₀. For ε < a₀ ≤ 1 there is also the bound C(D) · n² · (1 + log(a₀/ε)), which is better for small ε.

2. **This order is attained.** On the cycle, with opinions 0 and 1 of probability 1/2 each, E τ_ε ≥ c · ε⁻⁴ · log² n for large n and n^(-1/9) ≤ ε ≤ 1/16. So neither the power 2 of log n nor the power 4 of 1/ε can be improved for the class of all graphs with a fixed bound on the degrees.

3. **One opinion.** On an infinite connected graph with degrees at most D, for every vertex o, every t ≥ 36 and every ε in (0, 1],

   P(|f_t(o) − μ| ≥ ε) ≤ 3 exp(−c ε² √t / D),

   where f_t(o) is the opinion of o at time t and c > 0 is an absolute constant. On the infinite line the order ε²√t of the exponent is attained, for ε ≤ 1/16 and ε²√t above an absolute constant. On finite graphs √t is replaced by t/(3√t + 2t/n).

| | Upper bound for E τ_ε | On the cycle, from below |
|---|---|---|
| Before | (log n / ε)^C, C not specified [1] | order ε⁻⁴ log² n, normal opinions [1] |
| Here | order ε⁻⁴ log² n | order ε⁻⁴ log² n, opinions 0 and 1 |

## Idea

The opinion f_t(o) is a weighted average of the initial opinions. The obvious way is to show that the sum of the squared weights is small, and then to use a standard bound for sums of independent variables. This loses powers of log n: if a binary tree with k vertices hangs on a long line and k is large enough, then with probability at least e^(-Ck) the weights in the tree collect in its root, and at that time the sum of the squares is large.

But the weights do not stay collected. Read the clocks backwards from time t, and measure the weights by a quadratic form of the graph Laplacian. This form is at most of order √t at the start, and each ring lowers it by about the square of the weight that is moved, up to a small error. So at some random time s ≤ t the sum of the squares is at most of order 1/√t, except with probability e^(-c√t) (on a finite graph, for t up to order n²). From this time on the dynamics is read forwards. The average of the opinions with these weights has an exponential moment, taken over the remaining rings and the initial opinions, that is bounded by the sum of the squares alone, however long the remaining time is. For this a second term is added to the exponent, which measures how rough the weighted opinions are.

## Related work

- The model, the polylogarithmic bound and the lower bound on the cycle for normal opinions are from [1]. The bound of [1] also covers directed Eulerian graphs.
- For the variant in which the two ends of an edge average, the bound of order ε⁻⁴ log² n for all connected graphs, the bound 3 exp(−ε²√t/12) for one opinion on infinite graphs, and the sharpness of both on the cycle are shown in [2]. Results 1 to 3 are the counterparts for the DeGroot dynamics. There one step does not increase the sum of the squares of the weights. In the DeGroot dynamics it can increase.
- For opinions without a bound, the consensus time of edge averaging under moment conditions is studied in [3].
- For starts chosen in the worst way, the consensus time of the DeGroot dynamics is governed by the relaxation time of the walk [1], and nonlinear versions are studied in [4].
- The weight of a single vertex is treated on the page [degroot-weight-tail](../degroot-weight-tail/).

## Scope

- The results are for undirected graphs and for bounded opinions. Result 1 depends on D; some condition on the degrees is needed, since without one the consensus time can be polynomial in n [1].
- Result 2 is about the cycle. On other graphs the consensus time can be shorter.
- The constants are explicit but far from the true values (c is about 1/133 000 in result 3).
- The script checks the lemmas behind results 1 and 3 on graphs with 40 to 63 vertices. The consensus time itself is not simulated. Nothing on this page is formalized in Lean.

To our knowledge results 1 and 3 are new, and so is result 2 for bounded opinions.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks (`python sim/check.py`)

## References

1. D. Elboim, Y. Peres, R. Peretz. The asynchronous DeGroot dynamics. Random Structures and Algorithms 65, 2024. arXiv:2209.05764
2. D. Elboim, Y. Peres, R. Peretz. The edge-averaging process on graphs with random initial opinions. Proceedings of the National Academy of Sciences, 2025. arXiv:2504.19942
3. J. Zuo. Edge-averaging dynamics on finite graphs: moment dependence. 2026. arXiv:2605.08783
4. C. Gan. Consensus time for asynchronous ℓ^p relaxation: graph dependence. 2026. arXiv:2609.03856
