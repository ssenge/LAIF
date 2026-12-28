# Exponential absorption time in the mixed Moran process, and a dichotomy by degrees

Status: complete written proofs. Not peer reviewed. To our knowledge the results are new.

## Problem
In the lambda-mixed Moran process on a connected undirected graph, each step is a birth-death step with probability lambda and a death-birth step otherwise [1]. Mutants have fitness r, residents
fitness 1. How long does it take, in the worst case over graphs with n vertices, until one type has taken over?

## Previous best
- lambda = 0 and lambda = 1 (pure rules): O(n^4) steps on every graph for r != 1 (see [1] and the references there; for the pure death-birth rule [3, Theorem 1]).
- At r = 1: O(n^6) for the pure birth-death and O(n^5) for the pure death-birth rule (quoted in [2, Section 3.1]); for every lambda, a bound in terms of the smallest stationary probability of a random walk follows from [5, Theorem 2].
- lambda = 1/2: O_r(n^4) on every graph [1, Theorem 3.3].
- Other lambda: O_r(n^4) on regular, almost regular (r at least the squared degree ratio) and suitable random graphs [1, Theorems 4.1, 4.3, 4.7]; O_r(n^4 alpha^2) for r != 1 and O(n^4 alpha^4) for r = 1 on
  graphs with two degrees of ratio alpha [1, Theorem 5.3]; polynomial fixation time for r above the squared degree ratio [2, Theorem 3.13].
- General graphs were left as a question [1, Section 7, item 1].
- For voters who each prefer one of the two opinions, exponential consensus time on a line-like graph is known [4, Theorem 3]. In the present model no vertex has a preference.

## Result
Let lambda in (0,1), lambda != 1/2, be fixed.
1. For every n >= 26 there are trees of maximum degree 4 on n vertices whose expected absorption time at r = 1 is at least (1/4)exp(lambda(1-lambda)|1-2lambda|(n-25)/162) from a suitable starting set, so exp(Omega(n)).
   For infinitely many n the exponential bound also holds from one uniformly random mutant. In the other direction, every connected graph has time at most (n^4/8) rho^(2(n-1)) at r = 1, with rho = max(lambda/(1-lambda), (1-lambda)/lambda).
   (The upper bound combines [5, Theorem 2] with a bound on the stationary weights.)
2. The exponential lower bounds also hold for all r in a (small) interval around 1, for infinitely many n, and there some vertices have exponentially small fixation probability, also for slightly advantageous mutants.
3. Dichotomy. If the vertices of degree at least 2 have at most two different degrees, the time is O(n^4) for every fixed r. The constant obtained here depends on lambda and r, not on the degrees; it grows without bound as lambda -> 0 or 1 and as r -> 1 from either side, while r = 1 itself has its own finite constant.
   (At r = 1 this part follows from [5, Theorem 2] once the stationary weights are bounded.)
   If three different degrees are allowed, exponential time occurs for r = 1 and for r near 1. So maximum degree 3 is always polynomial and maximum degree 4 is not.
4. On trees at r = 1 the largest possible time is exp((kappa(lambda)/2 + o(1)) n), where kappa(lambda) is an explicit optimum over cyclic degree sequences of order lambda(1-lambda)|1-2lambda|.
5. At r = 1, on every graph, the time from the worst starting set lies between 1/4 and O(n log n) times the mixing time of a single random walk (the walk that traces the origin of a type backwards).

## Idea of the proof
At r = 1 the origin of a vertex's type performs a random walk. Across an edge with degrees a and b the walk prefers one side by the factor (lambda a+(1-lambda)b)/(lambda b+(1-lambda)a). For lambda in {0,1/2,1} these factors
cancel along any closed sequence of degrees; for all other lambda they do not cancel for three different degrees a, b, c. A long path whose degrees repeat a, b, c therefore pushes the walk steadily in one direction.
Two such paths that push apart keep the two ends of a tree separated for exponentially many steps.

## Scope and limits
- To our knowledge the results are new. Not peer reviewed.
- The proofs are written out in full and use no computation. The programs only support them: items 3 and 5, the upper bound in item 1 and the steps of item 2 were checked numerically on small cases (PROOF.md, Section 9).
  For the degrees 2, 20, 200 the exponential growth was also seen in a computation with up to 8762 vertices.
- For r != 1 the exponential bound is proved near r = 1 only; for r at least the squared degree ratio the time is polynomial [1, Theorem 4.3]. The range between is open.
- The exact exponent is proved for trees; for all graphs only the order exp(Theta(n)) at r = 1.
- For one random mutant the exponential mean is proved through two special starting vertices, each chosen with probability 1/n. Nothing is claimed about a typical starting vertex.
- The comparison with the mixing time (item 5) combines standard tools for voter models, see also [5], and is not claimed as new.
- The bounds are asymptotic. For degrees 2, 3, 4 the explicit bound in item 1 exceeds n^3 only for n above about 58,000, and the proved interval around r = 1 in item 2 is very small.

## Files
- PROOF.md: all definitions, theorems and proofs; list of the numerical checks in Section 9.
- sim/: theorems_small.py, exact_small.py, general_graph_bound.py, tree_bound.py (small graphs), constant_234.py and ratio_check.py (exact and symbolic checks), section7.py (item 2), kappa_check.py (item 4),
  grow.py, part1_one.py and caterpillar.py (long trees).

## References
[1] The Mixed Birth-death/death-Birth Moran Process. arXiv 2511.18252v3; extended abstract at ITCS 2026.
[2] Mixed updating in structured populations. arXiv 2512.11164v3; PLOS Computational Biology 2026.
[3] Invasion Dynamics in the Biased Voter Process. arXiv 2201.08207; IJCAI 2022.
[4] Biased voting and the democratic primary problem. WINE 2008, LNCS 5385, 639-652. The statement was read, its proof was not checked.
[5] The Linear Voting Model. ICALP 2016, doi 10.4230/LIPIcs.ICALP.2016.144. Theorems 1 and 2 and Lemma 6 were read.
