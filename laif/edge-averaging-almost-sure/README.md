# When does repeated averaging on an infinite graph converge almost surely?

1 January 2027. Status: written proofs, with numerical checks of some lemmas.

## Question

Every vertex of an infinite connected graph of bounded degree holds a number, its opinion. Every edge has a Poisson clock of rate 1, and when it rings, the opinions at its two ends are replaced by their average. At the start the opinions are independent random numbers with the same law and a finite mean μ. Does the opinion f_t(v) of every vertex converge to μ almost surely?

This was called a natural conjecture in [1] and stated as an open question in [2]. In [2] it is shown that f_t(v) converges to μ in L^p if the initial opinions are in L^p, for every p ≥ 1, and that it converges almost surely if they are in L^p for some p > 4.

## Results

1. **Yes on grids.** On Z^d, for every d ≥ 1, a finite mean is enough. The same holds on every graph on which balls of radius r have at most C·r^d vertices and the heat kernel has the matching bound C·t^(-d/2)·exp(−c·dist/√t), for example on Cayley graphs of finitely generated groups of polynomial growth.

2. **Two moments are almost enough on every graph.** On every infinite connected graph of bounded degree f_t(v) converges to μ almost surely if E f_0² (log⁺|f_0|)³ is finite. So every p > 2 suffices.

3. **No in general.** For every p < 2 there are a connected graph of bounded degree, a vertex o and a law in L^p with nonnegative values such that f_t(o) is unbounded in t almost surely. In particular there are such examples with a finite mean, so the conjecture does not hold on all graphs of bounded degree. A graph with degrees at most 5 works for every p up to 1.19.

4. **Non-amenable graphs.** On a non-amenable graph of bounded degree, for example a regular tree of degree at least 3, it is enough that E|f_0| log⁺|f_0| is finite.

| Condition on the initial opinions | Before | Here |
|---|---|---|
| Z^d | p > 4 [2] | finite mean |
| every graph of bounded degree | p > 4 [2] | p > 2, and no p < 2 suffices for all graphs |

So for the class of all graphs of bounded degree the critical exponent is 2.

## Idea

*Result 1.* The opinion at time t is a weighted average of the initial opinions, with random weights. On Z^d almost surely, for all large t, every weight at distance r from the vertex is at most C·t^(-d/2)·min(1, (r/√t)^(-d-1)). Then the strong law of large numbers on balls bounds the average of |f_0| with these weights, and truncation reduces the question to bounded opinions.

*Result 2.* The problem is the supremum over the many times in an interval [T, 2T]. An energy argument shows that the opinion of a vertex changes between the times s and s + r by an amount with second moment at most Var(f_0)·(r + 2)/(2s). Summing over dyadic blocks controls the supremum up to a factor of order log T.

*Result 3.* A ray starts at o. Trees with branching number b and growing depth hang on it, and each leaf of a tree is a vertex of its own copy of Z². A very large initial value near a leaf keeps the opinion of the leaf large for a long time of order T. In this time the n edges on the path from the leaf to o ring at least once in the right order without a disturbance, and then o receives a fraction 2^(-n) of the large value. A tree of depth L has b^L leaves, and for b ≥ 3 this gains more than the factor 2^L that is lost on the way. On a grid there are not enough places for such values.

## Related work

- The conjecture is from [1], which shows convergence in L² for initial opinions with two moments. Convergence in L^p and almost sure convergence for p > 4 are from [2].
- On Z^d the distribution of the weights is studied in [3], with a central limit theorem in probability.
- Consensus times on finite graphs for opinions with p moments are studied in [4].
- Almost sure convergence on Z^d for bounded stationary ergodic initial opinions, which need not be independent, is the subject of [5].

## Scope

- The averages are full averages (both ends get the mean). In [1] the ends may also move only a part of the way.
- The graph of result 3 is built for this purpose and is not transitive. For each p < 2 a graph with a large enough degree is used; the degree grows as p approaches 2.
- Open here: p = 2 on all graphs, p ≤ 2 on amenable transitive graphs that are not covered by result 1, and a finite mean alone on non-amenable graphs.
- The script checks the second-moment bounds on small graphs, a bound for a killed walk on Z² and the transfer along a path of a small tree. Results 1 and 3 are not simulated as a whole. Nothing on this page is formalized in Lean.

To our knowledge results 1 to 4 are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks (`python sim/check.py`)

## References

1. N. Gantert, T. Vilkas. The averaging process on infinite graphs. Latin American Journal of Probability and Mathematical Statistics 22, 2025. arXiv:2408.06859
2. D. Elboim, Y. Peres, R. Peretz. The edge-averaging process on graphs with random initial opinions. Proceedings of the National Academy of Sciences, 2025. arXiv:2504.19942
3. A. Eide. Concentration and central limit theorem for the averaging process on Z^d. 2024. arXiv:2404.02351
4. J. Zuo. Edge-averaging dynamics on finite graphs: moment dependence. 2026. arXiv:2605.08783
5. Almost sure consensus for bounded stationary ergodic lattice opinions. 2026. Zenodo record 24804961, https://zenodo.org/records/24804961
