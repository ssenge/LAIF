# When does planning towards an encoded goal need an asymmetric cost?

Written 27 Dec 2026.

Latent world models plan by minimizing the distance |h(s) − h(g)| between an encoded state and the encoded goal. Distances are symmetric. If actions cannot be undone, the number of steps from s to g is not. Whether an asymmetric goal term is then required is stated as open in [1, Section 5.1]. This page answers it for finite deterministic worlds with an exact model.

- Irreversibility alone does not require it. In a world without directed cycles some encoder has a distance that ranks all states correctly for every goal.
- One-way loops do, if the lookahead is short. If the shortest directed cycle in a strongly connected component has γ steps, every symmetric cost needs a lookahead of at least γ/2 (for a planner that completes each chosen path). Half the largest diameter of a component, rounded down, plus one is always enough for some encoder.
- With one-step planning on a one-way loop of N ≥ 3 states, a symmetric cost serves at most the fraction 3/4 + 1/(4N) of all pairs of start and goal if N is odd, and 3/4 + 1/(4(N − 1)) if N is even. Both values are attained. Drawing the loop as a circle serves only about half.
- Adding a potential u(s) + v(g) to the distance does not make any further world solvable. A linear map on the encoded goal, |h(s) − W h(g)|, makes every world solvable with one-step planning.

These are statements about which encoders exist, not about what training finds.

## Setting

A world is a finite directed graph without self-loops on n states. D(s, g) is the number of steps of a shortest path, ∞ if there is none. A *component* is a strongly connected component. A symmetric cost is a function c(s, g) = c(g, s), for example |h(s) − h(g)| for an encoder h.

*Planner with lookahead H.* At state s with goal g it considers all states x with D(s, x) ≤ H, including s itself, picks one with minimal c(x, g), goes there by a shortest path and repeats. A pair (s, g) with s ≠ g and D(s, g) < ∞ is *served* if g is reached under every choice among ties and among shortest paths. Staying at s ≠ g counts as failure, and passing through g counts as reaching it. A cost *works at H* if all such pairs are served.

**Fact.** Every ranking of the unordered pairs of n ≥ 2 states, ties allowed, is realized by the distances of n points in ℝⁿ⁻¹: take squared distances 1 + ε·rank with small ε. So up to the dimension, distances of injective encoders and symmetric costs whose values at s = g are below all other values give the same rankings.

## Results

**Proposition 1 (exact ranking).** Draw an arc {a, g} → {b, g} between pairs of states whenever D(a, g) < D(b, g).
(a) Some encoder satisfies |h(s) − h(g)| < |h(s′) − h(g)| whenever D(s, g) < D(s′, g) if and only if these arcs have no directed cycle.
(b) This holds for a world if and only if it holds for each of its components. In particular it holds for every world without directed cycles, and it fails for every one-way loop of N ≥ 3 states.

**Proposition 2 (lower bound).** If a symmetric cost works at H, then H ≥ ⌈γ/2⌉ for every component with at least two states, with γ the length of its shortest directed cycle. In particular one-step planning needs a two-way edge in each of them.

**Theorem 3 (upper bound).** Let d be the largest diameter of a component. Some encoder works at H = ⌊d/2⌋ + 1. In a strongly connected world the planner then needs at most H(2H − 1) steps.

**Corollary 4 (one-way loop).** For the directed cycle of N ≥ 3 states the least lookahead is exactly ⌈N/2⌉. The encoder h(k) = angle 2πk/N on a circle needs N − 1.

**Theorem 5 (one-step planning on the loop).** On the directed cycle with N ≥ 2 states and H = 1, every symmetric cost fails on at least ⌊(N − 1)²/4⌋ of the N(N − 1) pairs, and some symmetric cost fails on exactly that many.

**Proposition 6 (which asymmetry helps).** (a) For symmetric σ the cost σ(s, g) + u(s) + v(g) orders the states for each goal as the symmetric cost σ(s, g) + u(s) + u(g) does. So the lower bounds (the "only if" part of Proposition 1 (a), Proposition 2 and Theorem 5) hold for it as well, and if such a cost works at H, then some encoder distance works at H. This covers |h(s) − h(g) − b| with a fixed shift b, and |h(s) − W h(g)| with symmetric W.
(b) For every finite world there are h with values in ℝⁿ and a matrix W such that D(s, g) < D(s′, g) implies |h(s) − W h(g)| < |h(s′) − W h(g)|. So one-step planning follows shortest paths.

A potential can still lower the dimension. A star with 6 or more leaves and two-way edges has no exact ranking by a plain distance in ℝ², but has one with a potential.

**Scope.** Finite deterministic worlds, exact model, complete search of the window. Nothing was trained, and whether W is easy to learn is not studied. The lower and upper bounds can be far apart: a loop of N states with one additional reversed edge has γ = 2, while the least H is ⌊N/2⌋ for N = 5, ..., 15 (computed). In Proposition 2 the planner completes the chosen path. A planner that replans after every step can do better if the component has exits: for the loop 0 → 1 → 2 → 3 → 4 → 0 with a further state 5 and edges 0 → 5 and 2 → 5, a symmetric cost works at H = 2. For a component without exits the bound holds for that planner too: the window of a stays in the component, so a itself is a cheapest state and the planner may stay there.

**Related results.** If some step cannot be undone, no symmetric distance equals the number of steps on all pairs [4, Proposition 1]. Planning only needs the order of the states for each goal, which is a weaker requirement. In stochastic worlds a symmetric time-to-goal that satisfies the triangle inequality and is at most one between consecutive states adds only a bounded cost to an irreversible failure, so a planner can prefer the risky route [2]. This concerns the values of a metric fitted to step counts. Here the cost is any symmetric function and only the resulting order of the states matters, which is why worlds without directed cycles cause no problem. Experiments in [3] show that planning with latent distances is reliable only if the goal is within or slightly beyond the imagined trajectory, also with a perfect simulator.

## Proofs

### Proposition 1

(a) Along a directed cycle of arcs the distance would strictly increase. Without cycles, rank the pairs along a linear extension and use the Fact.

(b) Shortest paths between states of one component stay in it, so one direction is clear. Number the components topologically and let idx(x) be the number of the component of x. For an arc {a, g} → {b, g} we have D(a, g) < ∞, so idx(a) ≤ idx(g). So the larger index of the two states of a pair equals idx(g) at the tail and is at least idx(g) at the head. Around a cycle it is constant, say the index of the component C, and all goals used lie in C. A pair {x, g} with x outside C can only be used with the goal g on both of its arcs. So along a stretch of such pairs the goal is constant and D(·, g) strictly increases. If all pairs are of this kind, the cycle returns with a constant goal, a contradiction. Otherwise replace each stretch from {c, g} to {c′, g} with c, c′ in C by one arc. This gives a cycle in C.

On a one-way loop of N ≥ 3 states let a, b, c be three states in this cyclic order. Then D(a, b) < D(c, b), D(b, c) < D(a, c) and D(c, a) < D(b, a), so {a, b} → {b, c} → {c, a} → {a, b}. ∎

### Proposition 2

Let {a, b} have minimal c among the pairs of the component C. As D(a, b) + D(b, a) ≥ γ, one direction, say from a to b, takes at least ⌈γ/2⌉ steps. If H < ⌈γ/2⌉, then b is not in the window of a. The states of C in the window cost at least c(a, b), and from the states outside C one cannot reach b. So the planner may stay at a, or it leaves C and never reaches b. ∎

### Theorem 3

*Strongly connected case.* Here d ≤ 2H − 1. For a pair let m ≤ M be its two directed distances. Let A_k be the set of pairs with m ≤ k and B_k the set of pairs with M ≤ H + k. Give each pair the position of the first set containing it in the list B_0, A_1, B_1, A_2, ..., A_{H−1}, B_{H−1}. The last set contains all pairs. It suffices that for every pair (s, g) with D(s, g) > H the window of s contains x ≠ g with {x, g} in an earlier set.

(i) Let {a, b} be in A_{k+1} and not in B_k, 0 ≤ k ≤ H − 2, with D(a, b) = m ≤ k + 1 ≤ H and D(b, a) = M > H + k. Only the start b needs a step. On a shortest path from b to a let y be the state after j = M − H − k steps, 1 ≤ j ≤ H − 1 − k. Then D(y, a) = H + k and D(a, y) ≤ m + j ≤ (k + 1) + (2H − 1) − H − k = H. So {y, a} is in B_k.

(ii) Let {a, b} be in B_k, k ≥ 1, with a direction of length p, H < p ≤ H + k. After j = p − k ≤ H steps on a shortest path the remaining distance is k, so the new pair is in A_k.

Each move goes down at least one of the 2H − 1 levels or ends at g, and costs at most H steps. Ties within a level do no harm, since a strictly lower state is in the window.

*General case.* Order the components topologically and give each a block of values. A pair inside a component C gets the order above, in the block of C. If x and y lie in different components and one reaches the other, the pair is placed in the block of the later component, after its inner pairs, in increasing order of the finite distance. All other pairs come last. For a goal g in C, every state x with c(x, g) in the block of C reaches g, and every state that cannot reach g costs more. From outside C one step of a shortest path lowers the cost, and inside C the first part applies. The Fact turns this cost into an encoder distance. ∎

### Corollary 4

γ = N and d = N − 1, so Proposition 2 and Theorem 3 give ⌈N/2⌉ from both sides. On the circle the state just after the goal is as near to the goal as any other state. The goal is N − 1 steps away from it, so for H < N − 1 the planner may stay there. ∎

### Theorem 5

With H = 1 the pair (s, g) is served if and only if c(·, g) strictly decreases along the path from s to g. So for each g the served starts are those with D(s, g) ≤ k_g.

*Some k_g ≤ ⌊N/2⌋.* Otherwise all pairs with D ≤ k = ⌊N/2⌋ + 1 are served. Take (x, g) with D(x, g) = k. For the goal x, the state g is N − k < k steps before x, and the state x − k is k steps before x, so c(x − k, x) > c(g, x). Now D(x − k, x) = k again, and repeating the step gives an infinite strictly increasing sequence with finitely many values.

*Induction.* So some goal g has at least N − 1 − ⌊N/2⌋ = ⌊(N − 1)/2⌋ starts that are not served. Remove the state g from the cycle. The restricted cost serves every remaining pair that was served. Down to N = 2 this gives Σ_{i=3}^{N} ⌊(i − 1)/2⌋ = ⌊(N − 1)²/4⌋.

*Attained.* Let q = ⌈N/2⌉ and split the states into {0, ..., q − 1} and {q, ..., N − 1}. Put c(i, j) = |i − j| inside a block and c(i, j) = 2N − i − (j − q) for i < q ≤ j. A pair fails exactly if both states are in one block and the goal comes before the start, which gives q(q − 1)/2 + (N − q)(N − q − 1)/2 = ⌊(N − 1)²/4⌋ pairs. ∎

### Proposition 6

(a) The difference v(g) − u(g) does not depend on s. The three proofs do not use that a cost is smallest at s = g, so they apply to c(s, g) = σ(s, g) + u(s) + u(g). Now let c work at H, and lower all values c(g, g) below all other values. While g is outside the window the planner has the same choices as before. Under c every run reaches g, so at some point g is in the window, and from there the new planner goes to g. So the new cost works at H, and by the Fact an encoder distance does. For the special cases take squares: the mixed term is −2⟨b, h(s) − h(g)⟩ for a shift, and −2⟨h(s), W h(g)⟩ for symmetric W.

(b) Let D′ be D with ∞ replaced by one more than the largest finite value, and e_s the unit vectors. Put h(s) = −ε(D′(s, x))_x + ηe_s. For all but finitely many η these vectors are linearly independent, so a matrix W with W h(g) = e_g exists. Then |h(s) − W h(g)|² = 1 + 2εD′(s, g) + O(ε²) + O(η), and different values of D′ differ by at least 1. Choose ε small and then η small.

*Star.* A plain distance needs |b − g| < |a − g| for the centre b and all leaves a ≠ g. So all angles at b between leaves exceed 60 degrees, and at most 5 leaves fit in ℝ². With b = 0, the leaves on the unit circle, and |h(s) − h(g)|² + u(s) with u(b) = −1/2 and u = 1/2 − ε on the leaves, all states are ranked correctly. ∎

Related facts: the optimal number of steps is a quasimetric, D(s, g) = max_x (D(s, x) − D(g, x)) in a strongly connected world, which is the classical Kuratowski form.

## Reproduce

`python sim/check.py` checks Proposition 1 (b) and Theorem 3 on all worlds with up to 4 states and on random larger ones, Proposition 2 there on random costs, Corollary 4 and the attaining cost of Theorem 5 for N = 3 to 15, the optimum of Theorem 5 for N = 3 and 4, Proposition 6 (b) on random worlds, the star, the example with exits, and the least H for the loop with a reversed edge. It needs numpy and takes a few seconds.

## References

1. The SIGReg objective as variational free energy: a theoretical active-inference account of JEPA world models. arXiv:2607.13612.
2. Contingency planning with latent world models under irreversible outcomes. arXiv:2611.38195.
3. The planning limits of latent world models. arXiv:2609.39235.
4. Reinforced planning with latent world models. arXiv:2608.18669.
