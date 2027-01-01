# Consensus by midrange updates: the maximum degree in the lower bound

1 January 2027. Status: written proofs, with numerical checks of the lemmas.

## Question

Every vertex of a connected graph with n vertices holds a real number. In each step a random vertex is chosen, and its number is replaced by the value that minimizes the sum of |x - y|^p over the numbers y of its neighbours. For p = 2 this is the mean, and for p = ∞ it is the midrange, the average of the largest and the smallest number. Let τ_p(ε) be the number of steps until all numbers lie within ε of each other.

Let f₀ be the start, R the difference between its largest and smallest number, and ψ the largest change of a single number if all vertices are updated at once. In [1, Theorem 5.1] it is shown that E τ_p(ε) is at least a constant times nR/(Δψ) for ε ≤ R/2, where Δ is the maximum degree. In [1, Open question 9.1] it is asked whether the factor Δ can be removed, for each p ≠ 2 with 1 < p ≤ ∞: is E τ_p(ε) ≥ c_p·nR/ψ on every connected graph?

## Results

1. **For p = ∞ the answer is no.** There are trees with maximum degree Δ → ∞ and starts f₀ with

   E τ_∞(R/2) ≤ C · (nR/ψ) · (log log Δ)^(3/2) / √(log Δ).

2. **The square root of Δ is enough.** For p = ∞, every connected graph, every start that is not constant and 0 < ε ≤ R/2,

   E τ_∞(ε) ≥ nR / (16e·√Δ·ψ).

3. **Large finite p.** If c_p is the best constant for a finite p (possibly 0), then c_p → 0 as p → ∞. So no constant works for all p at once.

| factor lost against nR/ψ, for p = ∞ | |
|---|---|
| upper bound, before [1] | order Δ |
| upper bound, here | order √Δ |
| lower bound, here | order √(log Δ)/(log log Δ)^(3/2) |

## Idea

Read backwards in time, a midrange update is one round of a game: a fair coin decides whether we choose the next vertex among the neighbours or must move to the neighbour with the smallest number. Whatever we do, the expected number found at the end is a lower bound for the present number.

For result 1 the graph is a deep tree in which every vertex has many children, and the start rises slowly from the root to the leaves. Among many children there is always one that was updated unusually often in the recent past. We always choose such a child. The other player has to go back through the same vertex or helps us by moving to a child. So the game runs faster than one round per unit of time, by a factor that grows with the number of children, and all numbers rise to nearly the largest value early.

For result 2 the change of each number is bounded by a recursion in which only one half of the weight is on the neighbour that has changed most, and the other half is on one fixed neighbour. For the exponential moment this gives the factor √Δ in place of Δ.

## Scope

- For a fixed finite p ≠ 2 the question is open.
- For p = ∞ the exact loss is open between the two orders in the table.
- Result 1 is asymptotic. With the constants in the proof it needs astronomically large degrees, and the effect is not visible in simulations of small graphs.
- Result 1 uses the upper bound for the consensus time of [2, Theorem 1.3(a)] on an event of small probability.
- The script checks the formula for ψ, the comparison behind result 2 and the inequality of the game on small graphs, and the choice of the parameters. Nothing on this page is formalized in Lean.

To our knowledge the results are new.

## Use of AI

Claude Opus 5.6 was used to find and write the proofs and scripts.

## Files

- [proofs/PROOFS.md](proofs/PROOFS.md): all statements with proofs
- [sim/check.py](sim/check.py): numerical checks (`python sim/check.py`)

## References

1. C. Gan. Consensus time for asynchronous ℓ^p relaxation: graph dependence. 2026. arXiv:2609.03856
2. G. Amir, F. Nazarov, Y. Peres. Convergence rate of ℓ^p-energy minimization on graphs: sharp polynomial bounds and a phase transition at p = 3. 2025. arXiv:2508.19411
