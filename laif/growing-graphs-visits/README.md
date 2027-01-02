# Random walk on growing graphs: adding edges costs at most a logarithm

Date: 2 January 2027

**Status.** Written proofs in [proofs/PROOFS.md](proofs/PROOFS.md), exact checks on small graphs in [sim/check.py](sim/check.py). Not formalized in Lean.

## Setting

A graph G_t gains edges and vertices over time and never loses any. At each time t the walk moves to a uniformly random neighbour in G_t. A second graph G'_t grows in the same way and contains G_t at every time. Both walks start at the same vertex v₀. All degrees are at most D, and the growth is fixed in advance.

For graphs that do not change, adding edges cannot turn a transient walk into a recurrent one if the degrees are bounded. In [1, Conjecture 1.8] it is conjectured that this also holds for growing graphs: if the walk on G returns to v₀ only finitely often, then so does the walk on G'. The conjecture is stated again in [2, Conjecture 7.1].

Known cases: the walk on G' is transient if G₀ is already transient, and recurrent if the limit of G' is recurrent [2, 3]. In [4] the conjecture is shown if G has nested sets with good edge expansion at the diffusive scale.

## Results

Let N_T and N'_T be the expected numbers of visits to v₀ up to time T on G and on G'.

1. **Comparison up to a logarithm.** For all T, N'_T ≤ 2N_T + 12D·N_T·⌈log₂((T+1)/N_T)⌉. There is no condition on the shape or the speed of growth. Only the degree of v₀ has to be bounded.
2. **Consequence for the conjecture.** If the walk on G is transient, then N'_T = O(log T). So the conjecture holds for every pair for which N'_T/log T is unbounded: there both walks are recurrent. In every pair that is not covered, the visits on the larger graph grow at most like log T.
3. **Cases without the logarithm.** If all edges that G ever gets are present in G' at some finite time s, then the walk on G' has at most s + 12D·N_∞ expected visits, however G' grows later. So the conjecture holds in this case. If G' changes only K-1 times up to T, then N'_T ≤ 12KD·N_T.
4. **An edge head start.** If G' at time s contains G at time s^(1+η) for some η > 0 and all large s, the factor log T in result 1 becomes of order log log T.
5. **Later starts.** On one growing graph, a walk that starts at v₀ at a later time has up to time T at most 4D times the expected visits of the walk that starts at time 0.

The proofs also give that the walk returns infinitely often almost surely if and only if the expected number of visits is infinite, if the degree of v₀ stays bounded. This was shown earlier in [4].

## Idea

Let p_t be the law of the walk at time t. Divided by the degrees it is the potential of an electrical flow, and since edges are only added, the flows of all steps up to time t can be added to one flow from v₀ to p_t in G_t whose energy is at most twice the expected number of visits so far. This holds although the degrees change with time. The energy of the function "expected number of visits up to a horizon" for the walk on G' is also at most twice its value at v₀, up to the degree of v₀.

Testing the flow of G against this function of G' bounds the visits on G' in every block of times [a, 2a] by a constant times N_T. About log T blocks cover all times up to T. If G' already contains the later states of G, longer blocks can be used.

## Scope

- The full conjecture, a bound without the logarithm, is not shown here.
- The graphs are fixed in advance and do not react to the walk.
- The constants are not optimized.
- The checks are exact computations on graphs with 2 to 6 vertices and at most 11 steps. They test the inequalities and not the growth in T.
- Nothing on this page is formalized in Lean.

To our knowledge results 1 to 5 are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs, also for weighted graphs and lazy walks
- [sim/check.py](sim/check.py): exact checks of the inequalities

## References

1. A. Dembo, R. Huang, V. Sidoravicius. Walking within growing domains: recurrence versus transience. Electronic Journal of Probability 19, 2014. arXiv:1312.4610
2. R. Li, J. Park. Recurrence and transience of random walks in monotonically changing environments. 2026. arXiv:2609.28848
3. N. A. Moumeni. Recurrence and transience of random walks: non-decreasing conductances and growing domains. 2026. arXiv:2611.15999
4. Z. Liu. Recurrence and occupation times on growing graphs. Preprint, version 2, 2026. https://github.com/ffxrqyzby954-create/Random-Walks-on-Growing-Graphs
