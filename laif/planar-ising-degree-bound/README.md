# How hot can a planar magnet stay ordered? A better bound for q neighbours

## Problem
Take the Ising model on a periodic lattice (simple graph, no double bonds) drawn in the plane without crossings. All bonds have the same strength J > 0, and no spin has more than q neighbours. Let M(q) be the largest possible critical temperature k_B T_c/J of such lattices (supremum).
How does M(q) grow with q?

## Previous best
- Upper bounds. A planar graph of maximum degree q has adjacency spectral radius at most sqrt(8q-16) + 7.75 for q >= 10 [1]. Since correlations are bounded by sums over walks, this already gives limsup M(q)/sqrt(q) <= sqrt(8), about 2.8284, although [1] does not speak about the Ising model.
 The constant 1 + sqrt(2), about 2.4142, is given in [2] (preprint, not peer reviewed); another preprint has weaker constants [6].
- Lower bound. liminf M(q)/sqrt(q) >= sqrt(e), about 1.6487, also in [2].
- For fixed q there is an explicit upper bound that grows linearly in q and is sharp for some lattices [3]. A logarithmic law was conjectured in [4]; the lower bound in [2] contradicts it.
- The value of the limit, and whether it exists, is left open in [2].

## Result
**limsup M(q)/sqrt(q) <= 3/sqrt(2), about 2.1213.**

The same method shows that on a simple periodic planar graph of maximum degree q the number of self-avoiding walks of n steps grows at most like ((3/sqrt(2) + o(1)) sqrt(q))^n as q grows.

## Idea of the proof
Correlations are bounded by a sum over self-avoiding walks. A planar graph splits into a part with few edges at every vertex, which does not matter for large q, and a part in which every vertex has at most two "parents" and up to q "children".
A walk that goes down to a child and later comes back up seems to have two choices of a parent at each step up. The earlier bound uses only that a walk does not turn back at once.
Here we show that, for large q, such a return has only one choice that counts: if two choices were frequent, three vertices would be joined through at least three separate connections, and a planar graph does not allow this (it contains no K_{3,3}).
With one choice instead of two, the total weight w of all returns solves w = lambda/(1-w), where lambda = q tanh^2(J/k_B T). The sum over all walks stays finite for lambda < 2/9, and this is the constant 3/sqrt(2).

## Scope and limits
- The result is only for large q. The size q_0 from which it takes effect is not computed, so nothing is claimed for a given small q.
- The limit stays open; if it exists, it lies between sqrt(e) and 3/sqrt(2). We expect sqrt(e), but have no proof.
- The lattices are simple graphs (no double bonds) with equal ferromagnetic couplings and no field.
- One cited theorem is used: weak colouring numbers of planar graphs are bounded [5]. Only finiteness is needed. Everything else about the upper bound, including the constant 1 + sqrt(2), is proved in PROOF.md.
- The lower bound sqrt(e) is taken from [2] and not improved.
- The programs are floating-point cross-checks on small graphs and not part of the proof.
- [3] and [4] were read as abstracts only, [6] only in its description and stated bounds. One further record on the question has been withdrawn from its repository and could not be read.
- Not peer reviewed. To our knowledge the result is new.

## Files
- PROOF.md: definitions and complete proofs.
- sim/check.py: checks of formulas and of the splitting lemma (standard library only).
- sim/check_words.py: counts walks from the definition on small planar graphs and compares them with the lemmas (numpy and networkx needed).

## References
[1] Spectral radius of finite and infinite planar graphs and of graphs of bounded genus. Journal of Combinatorial Theory, Series B 100, 2010. arXiv 0907.1591.
[2] Counterexamples to the Apollonian Ising temperature bound. Preprint, not peer reviewed, 2026. doi 10.5281/zenodo.25183411.
[3] Exact critical-temperature bounds for two-dimensional Ising models. Physical Review E 113, 064113, 2026. arXiv 2601.02502.
[4] Families of planar lattices with arbitrarily high T_c for the ferromagnetic Ising model. Physical Review E 114, 024133, 2026. arXiv 2605.10017.
[5] On the generalised colouring numbers of graphs that exclude a fixed minor. European Journal of Combinatorics 66, 2017. arXiv 1602.09052.
[6] Refuting Apollonian Ising optimality for every coordination number q_max >= 8. Preprint, not peer reviewed, 2026. doi 10.5281/zenodo.25194727. It gives the weaker lower constant 0.779 and upper constant sqrt(8).
