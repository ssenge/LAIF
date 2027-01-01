# Consensus by ℓ^p averaging: the maximum degree in the lower bound

1 January 2027. Status: written proofs, with numerical checks of the lemmas.

## Question

Every vertex of a connected graph with n vertices holds a real number. In each step a random vertex is chosen, and its number is replaced by the value that minimizes the sum of |x - y|^p over the numbers y of its neighbours. For p = 2 this is the mean, and for p = ∞ it is the midrange, the average of the largest and the smallest number. Let τ_p(ε) be the number of steps until all numbers lie within ε of each other.

Let f₀ be the start, R the difference between its largest and smallest number, and ψ the largest change of a single number if all vertices are updated at once. In [1, Theorem 5.1] it is shown that E τ_p(ε) is at least a constant times nR/(Δψ) for ε ≤ R/2, where Δ is the maximum degree. In [1, Open question 9.1] it is asked whether the factor Δ can be removed, for each p ≠ 2 with 1 < p ≤ ∞: is E τ_p(ε) ≥ c_p·nR/ψ on every connected graph?

## Results

1. **For every finite p the answer is yes.** Let 1 < p < ∞. On every finite connected graph, for every start that is not constant and 0 < ε ≤ R/2,

   E τ_p(ε) ≥ c_p · nR/ψ with c_p = 1/(16e·K_p),

   where K_p = e + 6/(p-1) for p < 2 and K_p = (p-1)·6^(p-2) + e^(p-1) for p ≥ 2.

2. **For p = ∞ the answer is no.** There are trees with maximum degree Δ → ∞ and starts f₀ with

   E τ_∞(R/2) ≤ C · (nR/ψ) · (log log Δ)^(3/2) / √(log Δ).

   The loss is at most of order √Δ: on every connected graph E τ_∞(ε) ≥ nR/(16e·√Δ·ψ) for 0 < ε ≤ R/2.

3. **The constants for large p.** The best constants c_p tend to 0 as p → ∞. So no constant works for all finite p at once.

4. **Trees.** For 1 < p < ∞ and trees of any degree, the expected time until all numbers lie within 1/2 of each other, from the worst start with values in [-1, 1], is, up to constants that depend on p and powers of log n, equal to n·T, where T is the parameter of the tree defined in [1, (60)]. This combines result 1 with the start and the upper bound of [1, Section 7].

| factor lost against nR/ψ | before | here |
|---|---|---|
| 1 < p < ∞, p ≠ 2 | at most order Δ [1] | none, up to a constant that depends on p |
| p = ∞, at most | order Δ [1] | order √Δ |
| p = ∞, at least | | order √(log Δ)/(log log Δ)^(3/2) |

## Idea

For finite p, the influence of a single neighbour on the ℓ^p mean depends on the present numbers, and the neighbours that have already changed could have most of it. Result 1 avoids this. If the neighbours change by amounts h_v, in units of ψ, then the mean rises by at most log(K_p·Σ α_v·e^(h_v)), with weights α_v that sum to 1 and depend on the start only. The same bound for the falling direction follows by changing all signs. So the changes are bounded by the logarithm of a linear process with fixed weights. The expected value of this process grows by at most a constant factor per round, whatever the degrees are.

For p = ∞ there are no such weights. Read backwards in time, a midrange update is one round of a game: a fair coin decides whether we choose the next vertex among the neighbours or must move to the neighbour with the smallest number. In a tree in which every vertex has many children there is always one child that was updated unusually often in the recent past, and we choose it. So the game runs faster than one round per unit of time, and all numbers rise to nearly the largest value early.

## Scope

- The constant c_p in result 1 is not claimed to be optimal. It is of order p - 1 for p → 1 and exponentially small in p for p → ∞. Whether the best constants tend to 0 for p → 1 is open.
- For p = ∞ the exact loss is open between the two orders in the table.
- Result 2 is asymptotic. With the constants in the proof the trees need astronomically large degrees, and the effect is not visible in simulations of small graphs. It uses the upper bound for the consensus time of [2, Theorem 1.3(a)] on an event of small probability.
- The scripts check the lemmas and the comparison processes on samples and small graphs. Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS_FINITE_P.md](proofs/PROOFS_FINITE_P.md): results 1 and 4 with proofs
- [proofs/PROOFS.md](proofs/PROOFS.md): results 2 and 3 with proofs
- [sim/check_finite_p.py](sim/check_finite_p.py), [sim/check.py](sim/check.py): numerical checks

## References

1. C. Gan. Consensus time for asynchronous ℓ^p relaxation: graph dependence. 2026. arXiv:2609.03856
2. G. Amir, F. Nazarov, Y. Peres. Convergence rate of ℓ^p-energy minimization on graphs: sharp polynomial bounds and a phase transition at p = 3. 2025. arXiv:2508.19411
