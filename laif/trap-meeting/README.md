# Two walks meet before one of them hits a frozen trap

Date: 2 January 2027

**Status.** Written proof in [proofs/PROOFS.md](proofs/PROOFS.md) and [proofs/CLASSES.md](proofs/CLASSES.md), numerical checks in [sim/](sim/). Not formalized in Lean.

## Setting

P is the transition matrix of a finite, irreducible and reversible Markov chain with stationary law π. Two walks X and Y move independently in continuous time at rate 1 according to P. A trap Z does not move. X, Y and Z start independently from π. How likely is it that X and Y meet before one of them hits the trap? A meeting at time 0 counts, also at the trap.

In [1] this probability is shown to be at least 1/4 for transitive chains, and 1/3 is conjectured for all reversible chains (Conjecture 1.5). It is noted there that any uniform lower bound c > 0 for all reversible chains would be a new result. The bound 1/3 is known for chains with at most four states [2].

## Results

**Theorem 1 (all reversible chains).** For every finite irreducible reversible chain the two walks meet before one of them hits the trap with probability at least 1/8.

- If Σ π(z)² < 3/8, the same bound holds for a meeting strictly before the trap is hit.
- The bound 1/8 holds for all speeds of X and Y that are not both 0, as long as the trap does not move.

If only one of the two walks moves, the sharp constant is 7/16, attained exactly when π is uniform on four states.

**Theorem 2 (the conjectured constant for birth and death chains).** For every birth and death chain, that is, every reversible chain on a path with arbitrary rates and weights, the probability is at least 1/3 + (2/3)·Σ π(z)³. The bound 1/3 holds for all speeds of X and Y that are not both 0. The constant 1/3 cannot be improved in this class. The bound with the term (2/3)·Σ π(z)³ is the form of the conjecture proposed in [2] for all reversible chains.

The conjecture is proved here for all birth and death chains. It is open in general.

**Theorem 3 (transitive chains).** For transitive chains, and for the walk on walk-regular graphs, the probability is at least 23/80 = 0.2875.

## Idea

Stop the walks at an independent exponential time T.

1. Two moving walks meet by time T at least as likely as one walk hits a random stationary target. This follows from the convexity of the resolvent, since the generator of the pair is an average of the generators in which only one walk moves.
2. From every starting point m, the ratios P_m(z is hit by T) / P_π(z is hit by T) have mean exactly 1 when z is drawn from π. So no starting point is close to many targets that are hard to hit.
3. Give the collisions of X and Y weights such that from every collision the expected total weight up to time T is 1. Then the probability of a meeting before the trap is at least the expected weight collected before the trap is hit. Run backwards from a collision at m, the two walks are independent walks from m, and step 2 bounds the chance that one of them has hit the trap.

With T chosen such that one walk hits a random target by time T with probability 3/8, these steps give (3/8)·(1/3) = 1/8.

On a path the three starting points are ordered u < v < w. If the trap is at w, the ratio (s(v)-s(u))/(s(w)-s(u)), with s the harmonic scale of the chain, can only go down in the mean while the walks move, so it bounds the probability that the walk from v is trapped before the meeting. The two bounds for a trap at w and a trap at u add up to 1. So for every three points the meeting probabilities for the three choices of the trap add up to at least 1.

## Scope

- For general reversible chains the conjectured constant 1/3 is not reached, and 1/8 is not claimed to be optimal. For transitive chains 1/3 stays open as well.
- A moving trap is not covered. There is no uniform bound when one walk stands still and the trap moves [1, Theorem 1.4].
- Reversibility is needed [1, Remark 1.6]. The state space is finite.
- Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proof and the script.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): the proof of Theorem 1
- [proofs/CLASSES.md](proofs/CLASSES.md): Theorems 2 and 3, and a bound in terms of the ratio of the Green function on the diagonal
- [sim/check.py](sim/check.py): each lemma and the theorem on random reversible chains with 2 to 7 states
- [sim/check_classes.py](sim/check_classes.py): the statements of CLASSES.md on random chains, paths, circulants and cubes

## References

1. L. Addario-Berry, R. I. Oliveira, Y. Peres, P. Sousi. Random walks colliding before getting trapped. Electronic Journal of Probability 21, 2016. arXiv:1506.07845
2. Y. Shmalo. Two random walks meeting before a frozen trap: chains on at most four states. Zenodo, 2026. doi:10.5281/zenodo.24707987
