# Voter model with reordered updates: the maximum degree does not set the threshold

1 January 2027. Status: written proofs, with a numerical check.

## Question

In the voter model on a connected graph with n vertices and edge set E, each step picks a random directed edge a→b, and b copies the opinion of a. In the end all vertices agree. Now disturb the order of the steps: each two neighbouring entries of the update sequence are swapped at rate one up to time t. Does the final opinion stay the same?

In [1] it is shown that it changes with probability at most 3t·nΔ/|E|, where Δ is the maximum degree. Conjecture 1.7 of [1] says that this is the correct scale: if t_n·nΔ_n/|E_n| → ∞, the final opinions before and after the disturbance should become uncorrelated, and if this quantity has a positive finite limit, the final opinion should be neither stable nor sensitive.

## Results

1. **A bound with the sum of squared degrees.** Let λ be the smallest positive eigenvalue of the graph Laplacian. For every connected graph and every t > 0 the final opinion changes with probability at most

   (4t/λ) · Σ_v d_v² / |E|.

   One vertex of large degree contributes to this sum only once.
2. **Graphs that do not follow the conjectured scale.** Take a 4-regular expander and join one further vertex to D_n of its vertices, where D_n → ∞ and D_n/n → 0. For these graphs there are times t_n with t_n·nΔ_n/|E_n| → ∞ such that the final opinion changes with probability tending to 0. The same holds for times at which t_n·nΔ_n/|E_n| has a positive finite limit.
3. **Stability with unbounded nΔ/|E|.** If in addition D_n ≤ √n, the final opinion is stable in the sense of [1] (for every δ there is a t that works for all n), although nΔ_n/|E_n| is unbounded.
4. **An exact formula.** The expected number of neighbouring pairs whose swap changes the final opinion is a weighted sum of expected meeting times of two walkers that start at adjacent vertices or at two neighbours of a vertex.

## Idea

A swap of two neighbouring entries matters only if the entries share a vertex, if the vertex whose opinion finally wins sits there, and if the two candidates for its origin have different opinions. Traced backwards, the last condition says that two random walkers have not met. In an expander two walkers meet after about n² steps from any start. So a vertex of degree d contributes about d²/n² · n², divided by n for the position of the winning vertex. For one vertex of degree √n this is of order one, while nΔ/|E| is of order √n.

## Scope

- Results 2 and 3 concern the second and third part of Conjecture 1.7 and the sentence before it. The first part, stability for t_n·nΔ_n/|E_n| → 0, is a theorem in [1].
- The bound in result 1 is an upper bound. The correct scale for a general graph, and sensitivity for any sequence of graphs, are not treated. For a star the bound of [1] and the bound here have the same order.
- The disturbance with Brownian motions in [1] is not treated.
- The script computes the formula of result 4 exactly on graphs with up to 49 vertices, compares it with a direct count, and simulates the disturbance on graphs with 9 and 17 vertices. Nothing on this page is formalized in Lean.

To our knowledge these results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): exact formula, bounds and simulation

## References

1. G. Amir, O. Angel, R. Baldasso, D. de la Riva. Voter model stability with respect to conservative noises. 2025. arXiv:2509.02717. Also part of: D. de la Riva Massaad. Noise sensitivity and percolation beyond the classical framework. Thesis, University of British Columbia, 2026. doi:10.14288/1.0453260
2. J. Friedman. A proof of Alon's second eigenvalue conjecture and related problems. Memoirs of the American Mathematical Society 195, 910, 2008
