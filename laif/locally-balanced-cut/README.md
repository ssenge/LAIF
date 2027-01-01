# Locally balanced cuts in polylogarithmic time, independently of the maximum degree

Posted 29 Dec 2026. Status: Proof.paper, with the proof below and numerical checks in [`sim/`](sim/).

## Result

The model is randomized LOCAL: an n-node graph G, synchronous rounds, unbounded messages, and nodes that know n and ε but not the maximum degree Δ. For 0 < α ≤ 1/2, a 2-colouring of the nodes is an *α-locally balanced cut* if every node v has at least α·deg(v) neighbours of the other colour [1]. For α = 1/2 this is a locally optimal cut.

**Theorem.** For every 0 < ε < 1/2 (ε may depend on n) there is a randomized LOCAL algorithm that computes a (1/2 − ε)-locally balanced cut with probability at least 1 − n^{−c}, for any constant c > 0, in

O(log⁵ n · log(n/ε) / ε²) rounds,

that is, O(log⁶ n / ε²) for ε ≥ 1/poly(n). The bound does not depend on Δ.

This answers a question stated in [1, Section 5]: a (1/2 − ε)-locally balanced cut can be computed in poly(log n) rounds independently of Δ, and there is no intermediate threshold below 1/2 beyond which a dependence on Δ is needed.

| Problem, randomized LOCAL | Previous best bound | Here |
|---|---|---|
| (1/4 − ε)-locally balanced cut, constant ε | O(log² n) [1] | |
| (1/2 − ε)-locally balanced cut | O(Δ² log⁶ n), from the exact problem [2] | O(log⁵ n · log(n/ε)/ε²) |
| locally optimal cut (α = 1/2) | O(Δ² log⁶ n) [2]; Ω(min{Δ, √n}) needed [2] | |

The theorem does not contradict the lower bound of [2]: for ε < 1/(2Δ) a (1/2 − ε)-locally balanced cut is a locally optimal cut, and the bound becomes O(Δ² log⁵ n · log(nΔ)).

## Proof

The algorithm is Algorithm 2 of [2] (local search in phases on clusters of a random low-diameter decomposition). The change is in how an improvement is measured: by the volume of the changed set, the sum of the degrees of its nodes in G, instead of by the number of its nodes.

**Potential and ratio.** For a colouring ℓ let Φ(ℓ) be the number of monochromatic edges. For A ⊆ V and a colouring ℓ′ that differs from ℓ only on A, let Imp(A, ℓ, ℓ′) = Φ(ℓ) − Φ(ℓ′), let vol(A) = Σ_{v∈A} deg(v), and let the *volume ratio* be IR(A, ℓ, ℓ′) = Imp(A, ℓ, ℓ′)/vol(A). Improving sets, minimal improving sets (no subset A′ ⊆ A, A itself included, has a recolouring of larger ratio) and sequences of β-improving sets (each set minimal) are defined as in [2, Definitions 3.1 to 3.3] with this ratio. Isolated nodes are removed first. N[A] is A with its neighbours; the weak diameter of A is the largest distance in G between two of its nodes.

Two facts hold for every set and every colouring:

- (P0) Imp(A, ℓ, ℓ′) is at most the number of edges at A, so IR ≤ 1. Every improving set contains a minimal one with at least its ratio.
- (P1) A node v has fewer than (1/2 − ε)·deg(v) neighbours of the other colour if and only if flipping v lowers Φ by more than 2ε·deg(v), that is, if and only if ({v}, flip v) is an improving set with volume ratio greater than 2ε. Such a singleton is minimal.

So a colouring without an improving singleton of volume ratio above 2ε is a (1/2 − ε)-locally balanced cut.

**Parameters.** P = ⌈c₁ log₂ n⌉ phases with c₁ = c + 2, δ = ε/(4P), thresholds R₁ = ε/4 and R_{j+1} = R_j + 3δ (so R_P < ε < 2ε), diameter cap D₁ = 10 ln n/δ, k₇ = 2 ln(2n²/ε)/δ + 1, r₇ = (k₇ + 1)(D₁ + 1) + D₁, t₁ = 2D₁ + 1, t₂ = r₇ + D₁ + 2, and a low-diameter decomposition with ρ = 1/(c₀(t₂ + 1)), c₀ the constant of [2, Lemma 3.6], [3]. All of these are O(log n · log(n/ε)/δ²).

**Algorithm.** In phase j each node joins a cluster of the decomposition, which has strong diameter d = O(log n/ρ) and takes O(log n/ρ) rounds with probability at least 1 − n^{−c}/(2P) [2, Lemma 3.6]; with probability at least 1/2, independently over the phases, the ball of radius t₂ + 1 around a fixed node lies in one cluster [2, Lemma 3.6]. The leader of each cluster C gathers the topology of the ball of radius ⌈D₁/2⌉ around C. A path of length at most D₁ between two nodes of C lies in that ball, so the leader knows the weak diameter in G of every subset of C. (As written in [2], a leader gathers only its cluster; with this addition a phase takes O(d + D₁) rounds instead of O(d), and the bound is unchanged.) The leader applies a maximal sequence of minimal R_j-improving sets A with N[A] ⊆ C and weak diameter at most D₁. Each set lowers Φ by at least R_j > 0, so the sequence is finite. Sets of different clusters touch disjoint sets of edges, so the sets of one phase form one sequence of R_j-improving sets in G.

Rounds: P phases of O(log n/ρ + D₁) rounds, in total O(log⁵ n · log(n/ε)/ε²).

**Lemma 1** ([2, Lemma A.4], with maximal edge improvement 1). For A ⊆ S and B = S \ A, Imp(S, ℓ⋆_S) ≤ Imp(A, ℓ⋆_A) + Imp(B, ℓ⋆_B) + 2|E(A, B)|, where ℓ⋆_X is a best recolouring of X.

**Lemma 2** (volume version of [2, Lemma A.6]). Let S be a minimal improving set with volume ratio x ≥ β, let 0 < δ < β with δ ≤ 1/2, and let v ∈ S. Then some A ⊆ S within distance 5 ln n/δ of v has volume ratio at least x − δ, and a minimal subset of A has volume ratio at least β − δ and weak diameter at most D₁.

*Proof.* By Lemma 1 and the minimality of S, Imp(A) ≥ x·vol(S) − x·vol(B) − 2|E(A, B)| = x·vol(A) − 2|E(A, B)|. Let C_i be the nodes of S within distance i of v, w_i = vol(C_i), and k the least i ≥ 1 with w_i ≤ (1 + δ/2)·w_{i−1}. Take A = C_{k−1}. Every edge between A and S \ A has its endpoint in S \ A in C_k \ C_{k−1}, so |E(A, B)| ≤ w_k − w_{k−1} ≤ (δ/2)·vol(A), and IR(A) ≥ x − δ. Since w₀ ≥ 1 and w < n², k − 1 < 2 ln n/ln(1 + δ/2) ≤ 5 ln n/δ. ∎

In [2] the same step bounds |E(A, B)| by Δ times the number of new nodes, which is where Δ enters the radius.

**Lemma 3** (volume version of [2, Lemma A.7]). Let (A_i, ℓ_i) be a sequence of β-improving sets of weak diameter at most D₁, with β ≥ ε/4 and δ < β. For every set A_j of it and every v ∈ A_j there are a set Â within distance r₇ of v and a recolouring of Â with volume ratio at least β − δ.

*Proof.* As in [2], with the weight of a set A_i equal to vol(A_i) instead of |A_i|. The total weight is at most Φ(ℓ)/β < 2n²/ε. Grow balls C_k around A_j in the graph of the sets, with k the least index at which the weight grows by less than a factor 1 + δ/K, where K = β − δ + 1. Applying the sets of C_{k+1} in order gains at least β·w(C_k) on the sets of C_k, and changing a set A_i loses at most the number of edges at A_i, which is at most vol(A_i). So Imp ≥ β·w(C_k) − (w(C_{k+1}) − w(C_k)) ≥ (β − δ)·w(C_{k+1}) ≥ (β − δ)·vol(Â). Since K + δ = β + 1 ≤ 2, the number of steps is at most k₇. ∎

In [2] the loss per set is Δ·|A_i|, which is where Δ enters the second time. A minimal subset of Â, followed by Lemma 2, gives a minimal improving set of volume ratio at least β − 2δ and weak diameter at most D₁ within distance r₇ of v ([2, Lemma A.8]).

**Conclusion.** With Lemmas 2 and 3 in place of [2, Lemmas A.6 and A.8], the proofs of [2, Lemma A.10 and Theorem A.11] go through unchanged: at the end of phase i, every minimal improving set of weak diameter at most D₁ and volume ratio at least R_i lies within distance t₁ of the border set of phase i (nodes with a neighbour in another cluster) and within t₂ of that of every earlier phase; t₁ < t₂. A node that violates the condition at the end gives, by (P1), a minimal singleton of volume ratio above 2ε > R_P. Then in every phase the ball of radius t₂ + 1 around it was cut by the decomposition, which has probability at most 2^{−P} ≤ n^{−c₁}. A union bound over the n nodes gives failure probability at most n^{1−c₁} = n^{−c−1} ≤ n^{−c}/2, and a union bound over the P decompositions adds at most n^{−c}/2. ∎

## Numerical checks

The scripts in [`sim/`](sim/) use brute force on small graphs with one to three high-degree nodes and many nodes of low degree:

- `inequalities.py`: sequences of single flips of violated nodes (each lowers Φ by at least 1 and by more than 2ε·deg), Lemma 1, the bound IR ≤ 1, Lemma 2 with brute-force minimal sets, and the core inequality of Lemma 3.
- `lemmas.py`: Lemmas 1, 2 and 3 on further random graphs, including δ close to the ratio.
- `end_to_end.py`: the phase algorithm with small parameters and the random-shift decomposition; every output is (1/2 − 0.15)-locally balanced. The parameters are smaller than in the theorem, so this run illustrates the algorithm and does not test the theorem.

Each script runs in a few seconds: `python3 sim/inequalities.py 1`.

## Scope

- Randomized, with high probability, in the LOCAL model. A deterministic version in poly(log n, 1/ε) rounds through network decomposition, as in [2, Section 3.3], is not proved here.
- Cited and not proved here: [2, Lemma A.4], the decomposition lemma [2, Lemma 3.6] from [3], and the proof schemes of [2, Lemma A.10 and Theorem A.11], which are used with Lemmas 2 and 3 in place of the lemmas they replace.
- Message size is not bounded (LOCAL); the leaders gather the radius-⌈D₁/2⌉ balls around their clusters.
- Not formalized in Lean.
- To our knowledge, the volume normalization of the improving ratio has not been used for this problem before.

## References

1. Y.-J. Chang, N. Dolatabadi. Introvert Clustering for Distributed Graph Algorithms. arXiv:2609.10044, 2026.
2. A. Balliu, T. Boudier, F. d'Amore, F. Kuhn, D. Olivetti, G. Schmid, J. Suomela. Distributed Algorithms for Potential Problems. PODC 2026, arXiv:2507.12038.
3. G. L. Miller, R. Peng, S. C. Xu. Parallel graph decompositions using random shifts. SPAA 2013.
