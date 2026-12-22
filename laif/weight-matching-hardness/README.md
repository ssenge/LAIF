# Weight matching of two hidden layers is NP-complete, already with 0/1 weights

Written 14 Dec 2026, Lean proof of the NP-completeness 22 Dec 2026.

## Result

Weight matching [1] aligns two networks of the same architecture by permuting the hidden units of the second one so that the squared distance of the weights is minimal. Permutations preserve norms, so this is the same as maximising the inner product of the two weight vectors over the permutations. For one hidden layer the objective is a linear assignment problem, solvable in polynomial time. For two hidden layers of width n, with weight matrices W₁, W₂, W₃ and W₁', W₂', W₃' and permutation matrices P₁, P₂ of the hidden layers, it is

F(P₁, P₂) = ⟨W₁, P₁W₁'⟩ + ⟨W₂, P₂W₂'P₁ᵀ⟩ + ⟨W₃, W₃'P₂ᵀ⟩.

NP-hardness of the weight-matching objective, strong and without a polynomial-time approximation scheme, is shown in [1] (Lemma 1), by a reduction from the quadratic assignment problem.

**Theorem.** Deciding whether F ≥ t is NP-complete for two hidden layers, already with 0/1 weights. Hardness is by a reduction from a different classical problem, and membership in NP has the two permutation matrices as the witness. The theorem is proved in Lean over a Turing-machine model, assuming only the classical NP-hardness of the balanced complete bipartite subgraph problem [2].

**Reduction** from Balanced Complete Bipartite Subgraph [2, 3] (given a bipartite graph and k, is there a K_{k,k}). Isolated vertices pad the smaller side, so both sides have n vertices, and k > n is a trivial no-instance. Let W₁ = W₁' and W₃ = W₃' be all-ones matrices, which makes their terms constant, let W₂ = A be the biadjacency matrix of the graph, and let W₂' = B be the n × n zero matrix with a k × k all-ones block in the corner. Then ⟨A, P₂BP₁ᵀ⟩ is the number of edges of the graph between the vertex sets S and T onto which the block rows and columns are mapped, and every pair of k-sets S, T occurs. It is at most k², with equality exactly when S × T consists of edges, that is, when the graph contains K_{k,k}. So F reaches its constant part plus k² if and only if the graph has a balanced biclique of size k.

**Alternating best responses.** The scheme of [1] fixes all permutations but one and solves a linear assignment problem for that one, and its value never decreases. On the following family it has a fixed point of value k for every tie-breaking rule, while the optimum is k². Let A have a perfect matching on the first k rows and columns and a K_{k,k} on the rows and columns k+1 to 2k, and let B be the k × k block. From the identity, every row and column best response keeps the first k rows and columns, since all other rows and columns contribute 0 to the first k block columns and rows, so the value stays k.

## Lean

Only the standard axioms are used (`lean/axioms.txt`). The complexity classes and the library of polynomial-time machines come from [4], imported at a fixed revision; `NP`, `NPHard`, `NPComplete` and `PolyTimeReducible` are defined there over Mathlib's Turing machines `FinTM2`.

**NP-completeness**, library `WMNP`:

- `WMNP/Main.lean`: `weightMatching_npComplete` states that `WMLang` is NP-complete. Its one hypothesis is `NPHard BicliqueLang`, the classical hardness of balanced complete bipartite subgraph [2]. `wmLang_nontrivial` and `biclique_nontrivial` show that neither problem is trivial.
- `WMNP/Defs.lean`: the two problems as languages of bit strings. An instance of `WMLang` is a pair of networks with two hidden layers and 0/1 weights together with a threshold; the numbers are written in unary and the matrices row by row. A `BicliqueLang` instance is a bipartite graph with sides of any two sizes and a number k.
- `WMNP/Membership.lean`: `wmLang_mem_NP`, membership in NP. This part has no hypothesis.
- `WMNP/Hardness.lean`: `biclique_reducible`, the reduction of the Result section as a polynomial-time Turing machine with its correctness. This part has no hypothesis.
- `WMNP/Toolkit.lean`: the polynomial-time string functions are closed under tabulation below a unary bound (`pt_tab`), and with it under counting, division with remainder and bounded quantifiers. `not_all_pt` shows that some string function is not computable in polynomial time.
- `WMNP/Codes.lean`: the codes can be read back and determine the instance.

`lean/WeightMatching/Biclique.lean`:

- `inner_permuted`: ⟨A, P_σ B P_τᵀ⟩ = Σᵢⱼ A(σᵢ, τⱼ) B(i, j), the reindexing used above.
- `overlap_le`: for a 0/1 matrix the overlap with the block is at most k².
- `overlap_eq_iff`: the overlap equals k² exactly when A is 1 on all permuted block cells.
- `exists_overlap_iff_biclique`: some pair of permutations reaches k² exactly when A has a k × k all-ones submatrix.
- Two examples show that the notion has content: the all-ones matrix reaches k², and the zero matrix does not for k ≥ 1.

`lean/WeightMatching/Reduction.lean`:

- `WMInstance`, `F`, `sqDist`: two networks with two hidden layers and natural-number weights, the inner product after permuting the hidden units, and the squared distance. `sqDist_add_two_F` shows that sqDist + 2F is the sum of the squared weights, so minimising the distance is maximising F.
- `toWM`: the reduction from a balanced biclique instance. `toWM_iff` shows that the instance reaches its threshold 2n + k² exactly when the graph has a K_{k,k}, for every k (k > n gives a no-instance on both sides).
- `size_toWM`: the size of the image is at most 10 (size + 1)².
- Examples: a yes-instance and a no-instance of the biclique problem map to instances that reach and do not reach the threshold, and the threshold is attained with equality.

`lean/WeightMatching/Alternating.lean`:

- `Step`, `exists_step`, `Step.mono`: one exact best response for either hidden layer, its existence in every state, and the fact that the objective never decreases.
- `alternating_value`: on the family above (`gap n k`, k ≤ n) every state reached from the identity by exact best responses, in any order of the layers and with any choice among the maximisers, has F = 2n + k.
- `gap_optimum`: for 2k ≤ n the maximum of F on the same instance is 2n + k². `gap_strict` shows that the two values differ for k ≥ 2, and an example with n = 4, k = 2 gives a state whose value is not 2n + k.

Assuming: the classical NP-hardness of balanced complete bipartite subgraph ([2], problem GT24), a hypothesis of `weightMatching_npComplete`. All other statements above have no such hypothesis.

## Script

`sim/wm_hardness.py` (numpy and scipy, fixed seed, asserts): function preservation of the hidden-unit permutations and the distance identity for random two-hidden-layer networks; the full objective F with all-ones outer layers equals its constant part plus the overlap; 50 brute-force instances with n = 5 and k ∈ {2, 3} in which the maximal overlap is k² exactly when the graph has a K_{k,k}; monotonicity of the alternating scheme on random instances, and the fixed point of value k with optimum k² under 20 random tie-breakings (n = 8, k = 3).

## Scope and limits

- The statement is about worst-case weights. It does not concern trained networks, and the matching used in practice [1] is a heuristic for this objective.
- The weights W₁ and W₃ are chosen so that their terms do not depend on the permutations.
- The Lean files use Lean v4.36.0, [4] at revision 0d287d33b0d349aa4f05180b066760715a7776ba (`lean/lakefile.toml`) and the Mathlib revision fixed there, fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- Width n and the weights are part of the input; for a fixed width the problem has n!² candidates.

## References

1. S. K. Ainsworth, J. Hayase, S. Srinivasa. Git Re-Basin: Merging Models modulo Permutation Symmetries. ICLR 2023, arXiv:2209.04836.
2. M. R. Garey, D. S. Johnson. Computers and Intractability: A Guide to the Theory of NP-Completeness. W. H. Freeman, 1979 (problem GT24).
3. D. S. Johnson. The NP-completeness column: an ongoing guide. Journal of Algorithms 8(3), 1987.
4. pequalnp-proofs, Lean library, https://github.com/ssenge/pequalnp-proofs (Apache-2.0).
