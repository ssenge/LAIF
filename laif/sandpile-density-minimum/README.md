# The abelian sandpile has the smallest density among stochastic sandpiles with p-topplings

## Problem
Particles sit on the vertices of a finite connected multigraph without loops; one extra vertex is a sink. A vertex is unstable when it holds at least as many particles as it has edges. In a p-toppling an unstable vertex sends one particle along each of its edges, independently with probability p;
particles that reach the sink disappear. Particles are added one at a time and the configuration is stabilised after each addition. For p = 1 this is the abelian sandpile.
Let rho(p) be the mean number of particles per vertex in the stationary state. Conjecture 5.2 of [1] says that rho(p) > rho(1) for all p in [0,1): the abelian sandpile has the smallest density. Conjecture 5.1 of [1] says that rho is strictly decreasing in p.
The value p = 0, where nothing moves and no stationary law exists, is left out here.

## Previous best
- The exact stationary law on intervals for p = 1/2 [1].
- Simulations on two-dimensional boxes that support both conjectures [1].
- The model with parameter p was introduced in [4], with a description of the recurrent states for every graph; on a tree only the full stable state is recurrent [4]. The stationary probabilities are named there as an open topic.
- On the integer line, the shape that grows from a single source is known for every p [5]; the stationary density is not treated there.

## Result
Let rho_max be the density of the full stable state (every vertex holds one particle less than its number of edges).
1. For every finite connected multigraph without loops and all 0 < p <= 1: rho(p) - rho(1) >= (1-p) (rho_max - rho(1)). So Conjecture 5.2 holds for every graph that is not a tree (sink included); on trees the density is constant.
2. On large boxes of Z^2, with every edge leaving the box joined to the sink, the lower limit of rho(p) is at least 3 - 7p/8, by the known abelian value 17/8 [2, 3]. For every d >= 2 and 0 < p < 1 the gap to the abelian density is uniform in the size of the box.
3. If the graph without its sink is a forest, the mean height at every vertex is known exactly for every p, and the density is an affine function of p. So Conjecture 5.1 holds for these graphs, trees excepted. On an interval of n sites with both ends joined to the sink, each state with one hole has probability p/(n+1).
4. The bound in 1 holds for a larger class of toppling rules, with p replaced by a correlation parameter theta; for a uniformly random k-subset of the edges on a d-regular graph, theta = (k-1)/(d-1).

## Idea of the proof
A quadratic function of the heights, built with the Green function of the graph, expresses the density by one quantity: how far the heights exceed the threshold at the moments of toppling. Removing a vertex gives an exact recursion for this excess.
All terms of the recursion scale simply in p except one, the excess at the removed vertex. It is never negative, and it is zero for the abelian sandpile, because there an avalanche splits into waves in which every vertex topples at most once.

## Scope and limits
- Conjecture 5.1 is open for graphs that contain a cycle avoiding the sink. PROOF.md gives a sufficient condition. If every vertex has its own probability, the density is not monotone in each of them; PROOF.md has an example.
- The proofs are by hand. The programs only check the statements on small graphs, in exact fractions.
- The density of the abelian sandpile on Z^d is taken from the literature.
- Not peer reviewed. To our knowledge the results are new.
- The works [1], [4] and [5] were read in the relevant parts; [2] and [3] are used for the abelian density only and are known to us from their abstracts and summaries.

## Files
- PROOF.md: complete proofs.
- sim/verify_exact.py, sim/verify_recursion.py, sim/verify_subset_laws.py: exact checks of the identities and of the main bound (they use sim/bundle.py and sim/verify_core.py; numpy and scipy are needed).
- sim/check.py: a separately written check from the definition (python-flint is needed). By default it treats up to two vertices besides the sink; `python3 check.py 3 4` treats up to three with four processes.

## References
[1] Stochastic sandpiles with uniform toppling rule on the line. arXiv 2603.16304, 2026.
[2] Return probability for the loop-erased random walk and mean height in the Abelian sandpile model: a proof. Journal of Statistical Mechanics, 2011, P10004. arXiv 1106.5453.
[3] The looping constant of Z^d. Random Structures & Algorithms, 2014. arXiv 1106.2226.
[4] A natural stochastic extension of the sandpile model on a graph. Journal of Combinatorial Theory, Series A 120, 2013. arXiv 1209.2038.
[5] Limit shape of single-source stochastic sandpiles with p-topplings on Z. Electronic Communications in Probability, 2026. arXiv 2605.10361.
