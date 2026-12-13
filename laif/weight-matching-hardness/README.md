# Weight matching of two hidden layers contains the balanced biclique problem

Written 14 Dec 2026.

## Result

Weight matching [1] aligns two networks of the same architecture by permuting the hidden units of the second one so that the squared distance of the weights is minimal. Permutations preserve norms, so this is the same as maximising the inner product of the two weight vectors over the permutations. For one hidden layer the objective is a linear assignment problem, solvable in polynomial time. For two hidden layers of width n, with weight matrices W₁, W₂, W₃ and W₁', W₂', W₃' and permutation matrices P₁, P₂ of the hidden layers, it is

F(P₁, P₂) = ⟨W₁, P₁W₁'⟩ + ⟨W₂, P₂W₂'P₁ᵀ⟩ + ⟨W₃, W₃'P₂ᵀ⟩.

**Claim.** Deciding whether F ≥ t is NP-complete for two hidden layers, already with 0/1 weights.

**Reduction** from Balanced Complete Bipartite Subgraph [2] (given a bipartite graph with n vertices on each side and k, is there a K_{k,k}). Let W₁ = W₁' and W₃ = W₃' be all-ones matrices, which makes their terms constant, let W₂ = A be the biadjacency matrix of the graph, and let W₂' = B be the n × n zero matrix with a k × k all-ones block in the corner. Then ⟨A, P₂BP₁ᵀ⟩ is the number of edges of the graph between the vertex sets S and T onto which the block rows and columns are mapped, and every pair of k-sets S, T occurs. It is at most k², with equality exactly when S × T consists of edges, that is, when the graph contains K_{k,k}. So F reaches its constant part plus k² if and only if the graph has a balanced biclique of size k.

**Alternating best responses.** The scheme of [1] fixes all permutations but one and solves a linear assignment problem for that one. Its value never decreases. On the family above with A having its only k × k block of ones away from the first k rows and columns, the identity start is a fixed point of value 0, while the optimum is k².

## Lean

`lean/WeightMatching/Biclique.lean`, library `WeightMatching`, only the standard axioms (`lean/axioms.txt`):

- `inner_permuted`: ⟨A, P_σ B P_τᵀ⟩ = Σᵢⱼ A(σᵢ, τⱼ) B(i, j), the reindexing used above.
- `overlap_le`: for a 0/1 matrix the overlap with the block is at most k².
- `overlap_eq_iff`: the overlap equals k² exactly when A is 1 on all permuted block cells.
- `exists_overlap_iff_biclique`: some pair of permutations reaches k² exactly when A has a k × k all-ones submatrix.
- Two examples show that the notion has content: the all-ones matrix reaches k², and the zero matrix does not for k ≥ 1.

Not formalized: the NP-completeness statement itself and its membership in NP (the classic NP-completeness of the balanced biclique problem [2] is taken as known), and the statement about alternating best responses, which is checked by script.

## Script

`sim/wm_hardness.py` (numpy and scipy, fixed seed, asserts): function preservation of the hidden-unit permutations and the distance identity for random two-hidden-layer networks; 50 brute-force instances with n = 5 and k ∈ {2, 3} in which the maximal overlap is k² exactly when the graph has a K_{k,k}; monotonicity of the alternating scheme on random instances and the fixed point of value 0 with optimum k².

## Scope and limits

- The statement is about worst-case weights. It does not concern trained networks, and the matching used in practice [1] is a heuristic for this objective.
- The weights W₁ and W₃ are chosen so that their terms do not depend on the permutations.
- Width n and the weights are part of the input; for a fixed width the problem has n!² candidates.

## References

1. S. K. Ainsworth, J. Hayase, S. Srinivasa. Git Re-Basin: Merging Models modulo Permutation Symmetries. ICLR 2023, arXiv:2209.04836.
2. M. R. Garey, D. S. Johnson. Computers and Intractability: A Guide to the Theory of NP-Completeness. W. H. Freeman, 1979 (problem GT24).
