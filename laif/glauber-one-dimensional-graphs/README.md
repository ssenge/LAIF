# Zero-temperature Ising dynamics on one-dimensional graphs: every spin flips forever, at every density

1 January 2027. Status: written proof, with numerical checks.

## Question

The vertices of an infinite graph are the integers, the graph is connected, has bounded degree, and does not change under a shift by some L ≥ 1. Examples are the line with edges between all integers at distance 1 or 2, and ladders. Each vertex has a spin +1 or -1. At the start the spins are independent, with density p of +1. Each vertex looks at its neighbours at random times (rate 1) and takes the spin of the majority. At a tie it takes one of the two spins with probability 1/2 each. This is the Ising model at temperature zero.

Does every spin settle, or does every spin flip infinitely often? A graph has the *shrink property* if every finite set S of vertices contains a vertex with at least as many neighbours outside S as inside. Without this property some finite sets can freeze. In [1] it is shown that with this property almost surely every spin flips infinitely often if p = 1/2, and this is conjectured for every p between 0 and 1. On the line with edges between neighbours only, it is known for every p [2] (see [1]).

## Result

**The conjecture of [1] holds.** On every graph of this class with the shrink property, and for every p with 0 < p < 1, almost surely every spin flips infinitely often. Even more, every finite set of vertices is entirely +1 at arbitrarily late times, and entirely -1 at arbitrarily late times.

Together with the other direction from [1], for every p in (0,1): all spins flip infinitely often if and only if the graph has the shrink property.

| Graphs | Density p | Source |
|---|---|---|
| the line, edges between neighbours | all p | [2] |
| all graphs of the class with the shrink property | p = 1/2 | [1] |
| all graphs of the class with the shrink property | all p | here |

## Idea

If +1 is the rare spin, can it still reach a given place at late times? Take a long interval of +1 in a sea of -1. Its two ends are interfaces with the smallest possible number of edges across. Such an interface only moves by ties, and each move and its reverse have the same rate, so it has no drift, whatever p is. The shrink property says that it can always move in both directions.

So the width of the interval is close to a fair game: an interval of fixed size grows to width M with a probability of order 1/M, and it reaches a place at distance M with a probability of the same order. Since such intervals are present at the start with a positive density, the expected number of those within distance Q that reach a given place grows like log Q. Two intervals move independently until they come close to each other, and this is enough to show that the number is also large with a probability that does not depend on Q. Intervals from far away arrive late. So the place is visited at arbitrarily late times, and by monotonicity other +1 spins can only help.

In the proof an interval is given up as soon as it becomes too short. So it is never needed to follow how small sets split or vanish.

## Related work

- The class of graphs, the role of the shrink property, the theorem for p = 1/2 and the conjecture are from [1].
- On the line with edges between neighbours the interfaces are coalescing random walks, and the result for all p is from [2].
- For planar graphs with a planar form of the shrink property, every spin flips infinitely often if p = 1/2 [3]. In [3] it is also shown for every p, in every dimension, that with the shrink property the connected cluster of equal spins that contains a given vertex grows without bound. This leaves open whether all spins settle at the more frequent value.

## Scope

- The theorem is about the long-time behaviour and gives no rates.
- It covers graphs that are periodic in one direction. Graphs in two or more dimensions are not covered.
- The checks enumerate the minimal interfaces of 40 graphs exactly and simulate one interval on one graph. The estimate for two intervals is not simulated by the script and rests on the proof. Nothing on this page is formalized in Lean.

To our knowledge the result for p different from 1/2 is new, except on the line with edges between neighbours.

## Use of AI

Claude Opus 5.6 was used to find and write the proof and the script.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): the theorem with its proof
- [sim/check.py](sim/check.py): numerical checks (`python sim/check.py`)

## References

1. E. De Santis. Zero-temperature stochastic Ising model on one-dimensional quasi-transitive graphs. 2026. arXiv:2607.08330
2. S. Nanda, C. M. Newman, D. L. Stein. Dynamics of Ising spin systems at zero temperature. In: On Dobrushin's way. From probability theory to statistical physics. American Mathematical Society Translations 198, 2000, 183-194
3. E. De Santis, L. Lelli. Zero-temperature stochastic Ising model on planar quasi-transitive graphs. Journal of Statistical Physics 190, 169, 2023. arXiv:2306.16816
