# A majority vote after the voter model: when is it sensitive to noise?

1 January 2027. Status: written proofs, with exact and numerical checks.

## Question

The vertices of a connected graph with n vertices hold opinions +1 or -1, at the start independent fair coins. At rate 1 in each direction of each edge, a vertex copies the opinion of its neighbour. After a fixed time T the majority of the opinions is taken. Now change the dynamics a little: each clock tick is deleted with probability ε, and new ticks are added at rate ε. The start stays the same. The vote is called sensitive to noise if, for every fixed ε > 0, the covariance of the two outcomes tends to 0 as n → ∞.

For T = 0 the vote is not sensitive. For T = ∞ it is the consensus opinion, which is sensitive on every sequence of graphs [1]. In [1, Section 4] it is asked how large T has to be, and it is expected that the answer depends on the graph.

## Results

Let n be odd, or let ties be broken by coins that are independent for the two runs. The graphs are simple.

1. **Every graph.** If T_n → ∞, however slowly, then the vote is sensitive to noise, on every sequence of connected graphs and uniformly over them. There is no condition on the degrees. For fixed ε the covariance is, up to logarithms and a constant that depends on ε, at most

   min(n, √T)^(-α/4), with α = ε/(2 - ε).

   The same holds for a vote in which the vertices have arbitrary real weights, if ties are broken by independent coins for every n.

2. **Necessity.** Sensitivity needs d_n·T_n → ∞, where d_n is the average degree. So for graphs with bounded average degree the vote is sensitive if and only if T_n → ∞.

3. **Dense graphs need less time.** If the smallest degree is at least a constant times the average degree, as for regular graphs, the vote is sensitive if and only if d_n·T_n → ∞. On the complete graph this is n·T_n → ∞, so T_n may tend to 0.

4. **Cycle, vanishing noise.** If ε_n may tend to 0, the covariance on the cycle tends to 0 if and only if ε_n·min(√T_n, n) → ∞.

5. **The tie rule and the bias matter.** In two variants of the question T_n → ∞ is not sufficient on every graph: for fair opinions and even n if a tie always counts as +1, and for opinions with a bias, P(+1) = p ≠ 1/2, with n odd. In the examples a few large cliques are joined by single edges, T_n grows more slowly than the cliques, and the last clock tick of one vertex decides how the cliques are counted. If a tie counts as +1, T_n → ∞ is still sufficient in these cases: d_n·T_n = o(n); consensus by time T_n with probability tending to 1; and bounded degrees if every set of n/2 vertices has a number of boundary edges that tends to infinity, as for expanders and for grids and tori of dimension 2 or more with all sides growing.

| graphs | the vote is sensitive, ε fixed |
|---|---|
| bounded average degree | if and only if T_n → ∞ |
| regular graphs of degree d_n | if and only if d_n·T_n → ∞ |
| complete graph | if and only if n·T_n → ∞ |
| any graph | T_n → ∞ is sufficient, d_n·T_n → ∞ is necessary |

## Idea

Read backwards in time, the vertices follow coalescing random walks, and the vote is the sign of Σ N_v ξ_v, where ξ_v is the initial opinion of v and N_v is the number of walks that end at v. If two large classes balance each other, a small class decides, and one has to exclude that it has the same origin v in both runs.

The main estimate does this for every rule by which an origin may be selected, even if the rule sees all clock ticks. Let ψ be a function of the clocks that vanishes unless N_v > 0. Then E[ψ(P)·ψ(P^ε)] ≤ λ·E[ψ(P)²], where P and P^ε are the clocks of the two runs and λ tends to 0 when T and n tend to infinity. For the proof, the set of vertices that hold the opinion of v is followed in both runs. The square root of the conditional expectation of ψ², times a suitable function of the size of this set, gives a supermartingale when it is multiplied with its noisy version. Only the numbers of boundary edges enter, and a step up and a step down of the size are always equally likely.

The estimate shows that the largest classes have different origins in the two runs, and that the remaining weights have small overlap. A splitting into large and small classes then gives the signs.

## Scope

- Result 1 is for fair opinions. If a tie always counts as +1, graphs with bounded degrees and a small boundary between two halves are open, apart from the cycle, for times T_n of order n or more before consensus.
- For graphs with very uneven degrees and bounded T_n the exact condition is open.
- The exponent α/4 is not claimed to be the best possible. For ε_n → 0 the general bound only gives ε_n·log min(T_n, n) → ∞ as a sufficient condition, which is far from the condition on the cycle.
- The scripts check the main estimate exactly on graphs with 4 and 5 vertices for a few functions ψ, the steps of the splitting on random weights, and simulate the cycle, the complete graph and the examples of result 5 at finite size. Nothing on this page is formalized in Lean.

To our knowledge the results are new.

Related pages: [voter-model-reordered-updates](../voter-model-reordered-updates), [glauber-one-dimensional-graphs](../glauber-one-dimensional-graphs).

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check_main.py](sim/check_main.py): checks of the main estimate and the splitting
- [sim/check.py](sim/check.py): exact checks of Lemmas 1 to 4, and simulations

## References

1. G. Amir, O. Angel, R. Baldasso, R. Peretz. Dynamical noise sensitivity for the voter model. Electronic Communications in Probability 27 (2022), article 42. arXiv:2111.12354
