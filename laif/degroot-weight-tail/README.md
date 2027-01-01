# How long can one opinion dominate in the asynchronous DeGroot dynamics?

30 December 2026. Status: written proofs, with numerical checks.

## Question

In the asynchronous DeGroot dynamics every vertex of a graph holds an opinion and has a Poisson clock of rate 1. When the clock of a vertex rings, its opinion is replaced by the average of the opinions of its neighbours. The opinion of a vertex o at time t is a weighted average of the initial opinions. Its weights m_t(v) follow a fragmentation process: one unit of mass starts at o, and when the clock of a vertex rings, its mass is divided equally among its neighbours.

On an infinite graph the weights spread out. In [1] it is shown, under a mild assumption that covers all connected graphs of bounded degree, that for large t some vertex has weight at least ε with probability at most exp(-t^β), with a small universal β > 0. Conjecture 3.4 of [1] states that the probability is at most e^{-ct} with some c = c(ε) > 0; here it is read for large t and under the same assumption.

## Results

1. **The rate depends on the graph.** There is an infinite connected graph with all degrees at most 4 such that, for every start o and every ε in (0, 1), the probability is at least (3/8)·exp(-456·√t/(1-ε)²) at a sequence of times t tending to infinity. So on this graph the conjectured bound does not hold as stated, for any c > 0, and β cannot exceed 1/2 in general.

2. **The exponent 1/2 is attained by all reversible chains under the assumption of [1].** Let the chain be reversible with a bounded ratio of its stationary weights, and let its k-step transition probabilities be at most C₀/√k, as assumed in [1]. An example is simple random walk on an infinite connected graph of bounded degree. Then the probability is at most exp(-c·ε²·√t) for all t ≥ t_0. Here c depends only on C₀ and the ratio (for simple random walk, only on the maximal degree), and t_0 also on ε.

3. **The conjectured rate holds on many graphs.** The probability is at most e^{-ct} for all t ≥ t_0
   - on every graph of bounded degree on which the expected number of returns of the walk is bounded uniformly in the starting vertex, with c of order ε²; this covers the grids of dimension d ≥ 3;
   - on the infinite line and on the two-dimensional grid, with c of order ε⁴ and ε²;
   - more generally under a condition on return probabilities, which is stated in the proofs.

   The rate e^{-ct} cannot be improved, since o does not ring up to time t with probability e^{-t}.

## Idea

*Result 1.* Attach a binary tree with n vertices to a long line. The mass that has entered the tree stays there for a time of order n², since the line is thin. Any mass in the tree reaches the root within time of order n. If the root does not ring for a time of order n, then almost all of the mass collects at the root. This has probability e^{-Cn}, and at time t of order n² this is e^{-C'√t}. Larger and larger trees along one line give a single graph.

*Results 2 and 3.* Read backwards in time, the weight at v is an opinion in the DeGroot dynamics that starts from opinion 1 at v and 0 elsewhere. Its energy, the sum of the squared differences over the edges, decreases at each ring. Its sum of squares N may grow, but N passes a level K with probability at most 2e^{-cK}, and while N ≤ K the energy falls to order K/t with high probability. A large opinion then needs K of order √t in general, and of order t if the returns of the walk are bounded. On the line and in the plane a second step shows that N, once small compared with this level, remains so.

The vertex with the large weight can be any of a very large number of vertices. This costs only a factor of order t, since the sequence of vertices visited by the walk is independent of the clocks.

## Related work

- The model, the fragmentation process, the bound exp(-t^β) and the question are from [1]. That bound also covers chains that are not reversible.
- For the variant in which the two ends of an edge average, the largest weight is at least a fixed ε with exponentially small probability on every infinite graph of bounded degree; this follows from Lemma 2.2 of [2]. So the two processes differ in this respect.

## Scope

- Result 1 concerns a graph built for this purpose, and the bound holds at a sequence of times.
- Results 2 and 3 are for reversible chains with a bounded ratio of the stationary weights. For other chains under the assumption of [1] every exponent below 1/4 is reached, see [degroot-second-moment](../degroot-second-moment/); the best exponent is open.
- It is open which graphs exactly have the rate e^{-ct}, and what the correct power of ε is.
- The constants 456 and 3/8 are not optimized.
- The scripts check the identities and drift inequalities on random finite graphs, and the collection of mass at the root of a single tree with up to 511 vertices. Result 3 is a proof; the scripts test its lemmas and do not simulate it as a whole. Nothing on this page is formalized in Lean.

To our knowledge results 1 to 3 are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks

## References

1. D. Elboim, Y. Peres, R. Peretz. The asynchronous DeGroot dynamics. Random Structures and Algorithms 65, 2024. arXiv:2209.05764
2. D. Elboim, Y. Peres, R. Peretz. The edge-averaging process on graphs with random initial opinions. Proceedings of the National Academy of Sciences, 2025. arXiv:2504.19942
