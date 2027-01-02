# Two walks meet before one of them hits a frozen trap

Date: 2 January 2027

**Status.** Written proof in [proofs/PROOFS.md](proofs/PROOFS.md), numerical check in [sim/check.py](sim/check.py). Not formalized in Lean.

## Setting

P is the transition matrix of a finite, irreducible and reversible Markov chain with stationary law π. Two walks X and Y move independently in continuous time at rate 1 according to P. A trap Z does not move. X, Y and Z start independently from π. How likely is it that X and Y meet before one of them hits the trap? A meeting at time 0 counts, also at the trap.

In [1] this probability is shown to be at least 1/4 for transitive chains, and 1/3 is conjectured for all reversible chains (Conjecture 1.5). It is noted there that any uniform lower bound c > 0 for all reversible chains would be a new result. The bound 1/3 is known for chains with at most four states [2].

## Result

**Theorem.** For every finite irreducible reversible chain the two walks meet before one of them hits the trap with probability at least 1/8.

- If Σ π(z)² < 3/8, the same bound holds for a meeting strictly before the trap is hit.
- The bound 1/8 holds for all speeds of X and Y that are not both 0, as long as the trap does not move.

If only one of the two walks moves, the sharp constant is 7/16, attained exactly when π is uniform on four states.

## Idea

Stop the walks at an independent exponential time T.

1. Two moving walks meet by time T at least as likely as one walk hits a random stationary target. This follows from the convexity of the resolvent, since the generator of the pair is an average of the generators in which only one walk moves.
2. From every starting point m, the ratios P_m(z is hit by T) / P_π(z is hit by T) have mean exactly 1 when z is drawn from π. So no starting point is close to many targets that are hard to hit.
3. Give the collisions of X and Y weights such that from every collision the expected total weight up to time T is 1. Then the probability of a meeting before the trap is at least the expected weight collected before the trap is hit. Run backwards from a collision at m, the two walks are independent walks from m, and step 2 bounds the chance that one of them has hit the trap.

With T chosen such that one walk hits a random target by time T with probability 3/8, these steps give (3/8)·(1/3) = 1/8.

## Scope

- The conjectured constant 1/3 is not reached, and 1/8 is not claimed to be optimal.
- A moving trap is not covered. There is no uniform bound when one walk stands still and the trap moves [1, Theorem 1.4].
- Reversibility is needed [1, Remark 1.6]. The state space is finite.
- Nothing on this page is formalized in Lean.

To our knowledge the result is new.

## Use of AI

Claude Opus 5.6 was used to find and write the proof and the script.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): the proof
- [sim/check.py](sim/check.py): each lemma and the theorem on random reversible chains with 2 to 7 states

## References

1. L. Addario-Berry, R. I. Oliveira, Y. Peres, P. Sousi. Random walks colliding before getting trapped. Electronic Journal of Probability 21, 2016. arXiv:1506.07845
2. Y. Shmalo. Two random walks meeting before a frozen trap: chains on at most four states. Zenodo, 2026. doi:10.5281/zenodo.24707987
