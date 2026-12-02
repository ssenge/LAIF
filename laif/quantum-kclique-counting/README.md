# Quantum approximate k-clique counting in the general graph model

Written 1 Dec 2026.

Let G be a graph with n vertices, m edges and C ≥ 1 cliques on k vertices. The task is to output Ĉ with |Ĉ − C| ≤ εC. Classically this takes Θ*(n/C^{1/k} + m^{k/2}/C) queries [1], and for graphs of arboricity at most α it takes Θ*(min{nα^{k−1}/C, n/C^{1/k} + mα^{k−2}/C}) queries [2]. For triangles (k = 3) the classical bound goes back to [3], and a quantum algorithm with O*(√n/C^{1/6} + m^{3/4}/√C) queries and a nearly matching lower bound are known [5]. Here the quantum bounds are extended to every fixed k, together with quantum lower bounds for graphs of bounded arboricity and bounded degree.

**Model.** Quantum general graph model: unitary oracles for degree queries v ↦ d_v, neighbour queries (v, i) ↦ the i-th neighbour of v (or a null symbol if i > d_v), and pair queries (u, v) ↦ [uv ∈ E]. The cost is the number of queries. The vertex set is [n] and n is known; m and C are not. An algorithm succeeds with probability at least 2/3 (Theorem 1: at least 1 − 1/log n). O*(·) hides factors polynomial in log n and 1/ε and a factor e^{O(k)}; k ≥ 3 is a constant.

## Results

| Problem | Previous best bound | Quantum bound |
|---|---|---|
| (1 ± ε)-approximate count of k-cliques, k ≥ 4, general graphs | O*(n/C^{1/k} + m^{k/2}/C) classical [1] | O*(√n/C^{1/(2k)} + m^{k/4}/√C) (Theorem 1) |
| The same, maximum degree at most Δ, k ≥ 3 | O*(√n/C^{1/6} + m^{3/4}/√C) quantum for k = 3 [5]; O*(min{nα^{k−1}/C, n/C^{1/k} + mα^{k−2}/C}) classical [2], with α ≤ Δ | O*(min{√(nΔ^{k−1}/C), √n/C^{1/(2k)} + √(mΔ^{k−2}/C)}) (Theorem 2) |
| Lower bound, general graphs, k ≥ 4 | quantum lower bound for k = 3 only [5] | Ω̃_k(√n/C^{1/(2k)} + min{m^{k/4}/√C, √m}) (Theorem 3(a)); tight for C ≥ (√m/k)^{k−2} |
| Lower bound, arboricity at most α, or maximum degree at most 3α, k ≥ 3 | Ω(min{nα^{k−1}/(k^k C), n/(kC^{1/k})} + min{m(α/k)^{k−2}/C, m}) classical [2] | Ω̃(min{√(nα^{k−1}/(k^k C)), √(n/(kC^{1/k}))} + min{√(m(α/k)^{k−2}/C), √m}) (Theorem 3(b), (c)) |

Ω̃ hides a factor 1/log n. For general graphs and C ≥ (√m/k)^{k−2}, Theorems 1 and 3(a) give Θ̃(√n/C^{1/(2k)} + m^{k/4}/√C) up to a factor k^{Θ(k)} and poly(1/ε): a quadratic speedup over [1]. For maximum degree Δ and C ≥ (Δ/(3k))^{k−2}, Theorems 2 and 3(c) match in the same sense.

## Notation

Order the vertices by degree: u ≺ w iff (d_u, u) < (d_w, w). Let N⁺(w) = {x ∈ N(w) : w ≺ x} and Φ = max_w |N⁺(w)|. Let c_v be the number of k-cliques that contain v, so Σ_v c_v = kC.

**Fact 1.** Φ ≤ √(2m) and Φ ≤ Δ. If d_w ≤ √(2m) then |N⁺(w)| ≤ d_w. Otherwise every x ∈ N⁺(w) has d_x ≥ d_w > √(2m), and fewer than √(2m) vertices have such a degree.

## The chain estimator

The estimator takes a vertex v and a threshold θ > 0. Theorem 1 uses θ = √m̄ for an estimate m̄ ∈ [m/4, m], and Theorem 2 uses θ = Δ when Δ ≤ √m̄.

**Chains.** For a k-clique K ∋ v, write K ∖ {v} = {w_1 ≺ ... ≺ w_{k−1}}. An ordered tuple T = (v, w_1, ..., w_{j−1}) with j ≥ 2 is a chain if it is a clique and w_1 ≺ ... ≺ w_{j−1}. Its last vertex is ℓ(T) = w_{j−1} and its pivot is p(T) = min_≺(v, w_1). Every later vertex is ≻ w_1, so p(T) is the ≺-least vertex of T and stays the same along the chain. A vertex x is a valid extension of T if it is adjacent to all of T and ℓ(T) ≺ x. Let f(T) be the number of k-cliques K ∋ v whose chain from v has T as a prefix. Then f(T) = 1 for |T| = k, f(T) = Σ_{x valid} f(Tx), and Σ_{w ∈ N(v)} f((v, w)) = c_v. Valid extensions lie in N(p(T)) ∩ N⁺(ℓ(T)), so their number n_val(T) is at most min(d_{p(T)}, Φ), and f(T) ≤ Φ^{k−|T|}.

**Procedure F(T).** If |T| = k, return 1. Otherwise let D = max(d_{p(T)}, θ) and r = ⌈D/θ⌉. Repeat r times independently: draw i uniformly from [0, D); if i < d_{p(T)}, let x be neighbour number ⌊i⌋ + 1 of p(T), and if x is a valid extension set Y = D · F(Tx) with a fresh recursive call; otherwise Y = 0. Return the mean of the r values of Y.

**Estimator X_v.** If d_v = 0, output 0. Otherwise draw w uniformly from N(v) and output X_v = d_v · F((v, w)).

One trial costs at most k + 1 queries. Let Q(T) be the number of trials of F(T) including recursive calls, Q_v = 1 + Q((v, w)), and let N(T) and N_v be the number of complete k-cliques reached. Two facts are used throughout: D and r are the same along a chain (the pivot is fixed), and D/r ≤ θ and r/D ≤ 2/θ. Put L = max(θ, Φ), ρ = 1 + Φ/θ and M = 2 max(1, Φ/θ). For θ = √m̄: L ≤ √(2m), ρ ≤ 1 + √8 and M ≤ 2√8. For θ = Δ ≤ √m̄: L = Δ, ρ ≤ 2 and M = 2.

**Lemma 1.** E[F(T)] = f(T) and E[X_v] = c_v.

*Proof.* By induction on k − |T|. Each valid x is hit with probability 1/D, so one trial has mean Σ_{x valid} (1/D) · D · f(Tx) = f(T). Averaging keeps the mean, and E[X_v] = (1/d_v) Σ_w d_v f((v, w)) = c_v. ∎

**Lemma 2.** E[F(T)²] ≤ f(T)² + θ Σ_{x valid} E[F(Tx)²], hence E[F(T)²] ≤ (k − |T| + 1) L^{k−|T|} f(T).

*Proof.* F(T) is the mean of r independent copies of Y, so E[F²] = E[Y²]/r + (1 − 1/r) E[Y]² ≤ E[Y²]/r + f(T)². Also E[Y²] = D Σ_x E[F(Tx)²] and D/r ≤ θ. Unrolling, with Ch_i(T) the chains that extend T by i vertices, E[F(T)²] ≤ Σ_{i=0}^{k−|T|} θ^i Σ_{S ∈ Ch_i(T)} f(TS)². Each completion of T has exactly one prefix in Ch_i(T), so Σ_{S ∈ Ch_i(T)} f(TS) = f(T), and f(TS) ≤ Φ^{k−|T|−i}. Each of the k − |T| + 1 terms is therefore at most θ^i Φ^{k−|T|−i} f(T) ≤ L^{k−|T|} f(T). ∎

**Lemma 3.** E[X_v²] ≤ (k − 1) L^{k−2} d_v c_v. For θ = √m̄ this is at most (k − 1)(2m)^{(k−2)/2} d_v c_v.

*Proof.* E[X_v²] = (1/d_v) Σ_w d_v² E[F((v, w))²] ≤ (k − 1) L^{k−2} d_v Σ_w f((v, w)) by Lemma 2. ∎

**Lemma 4.** Let a_0 = b_0 = 0, a_i = 1 + ρ a_{i−1} and b_i = 2 + 2ρ b_{i−1} + a_i². Then E[Q(T)] ≤ a_{k−|T|} r and E[Q(T)²] ≤ b_{k−|T|} r², and E[Q_v²] ≤ 2 + 2 b_{k−2} E_w[r((v, w))²]. Here E_w[r²] ≤ 18 for θ = √m̄ and r = 1 for θ = Δ, and b_i ≤ (ρ + 2)^{2i}. So E[Q_v²] = e^{O(k)} for every vertex v.

*Proof.* Q(T) = Σ_{t ≤ r} Z_t with independent Z = 1 + [x valid] Q(Tx), so E[Q²] ≤ r E[Z²] + (r E[Z])². A valid x occurs with probability n_val/D, and r · n_val/D ≤ (D/θ + 1) n_val/D ≤ Φ/θ + 1 = ρ. By induction, r E[Z] ≤ r(1 + ρ a) and r E[Z²] ≤ r(2 + 2 (n_val/D) b r²) ≤ (2 + 2ρ b) r², which gives the recursions. For θ = √m̄, r((v, w)) ≤ 1 + min(d_v, d_w)/θ, and since min(d_v, d_w)² ≤ d_v d_w and Σ_{w ∈ N(v)} d_w ≤ 2m, E_w[r²] ≤ 2 + 2 Σ_{w ∈ N(v)} d_w/θ² ≤ 2 + 4m/m̄ ≤ 18. ∎

**Lemma 5.** E[N_v] ≤ (2/θ)^{k−2} c_v/d_v and E[N_v²] ≤ k M^k E[N_v].

*Proof.* μ(T) = E[N(T)] satisfies μ(T) = (r/D) Σ_{x valid} μ(Tx), so μ(T) ≤ (2/θ)^{k−|T|} f(T) ≤ M^{k−|T|}. Also E[N(T)²] ≤ (r/D) Σ_x E[N(Tx)²] + μ(T)². Unrolling as in Lemma 2 and using Σ_{S ∈ Ch_i(T)} Π(r/D) μ(TS) = μ(T) for each i gives E[N(T)²] ≤ (k − |T| + 1) · max μ · μ(T). Averaging over w ∈ N(v) gives both bounds. ∎

The proofs use only per-vertex bounds: the pivot of a chain is fixed, a high-degree pivot is handled by r repetitions with variance factor D/r ≤ θ per level, the number of valid extensions per level is at most Φ, and the cost of the repetitions is controlled by Σ_{w ∈ N(v)} min(d_v, d_w)² ≤ 2m d_v. For k = 3 the estimator is the triangle-degree estimator of [5, Prop. 6.4.8].

**Weighted variant.** Replace the leaf value 1 by w̃(K) = 1/max(1, k − h̃), where h̃ is the number of vertices of K that the heaviness test below declares heavy, run on all k vertices of K. The mean lies in [c_v/k, c_v], Lemma 2 holds unchanged because leaf values are at most 1, and the stopping time is Q_v + k N_v T_H, where T_H is the cost of one test. By Lemmas 4 and 5, E[T²] ≤ e^{O(k)} (1 + (c_v/(d_v θ^{k−2})) T_H²).

## Theorem 1

**Theorem 1.** For every fixed k ≥ 3 there is a quantum algorithm that, given n, k, ε ∈ (0, 1/2) and query access to G, outputs Ĉ with |Ĉ − C| ≤ εC using O*(√n/C^{1/(2k)} + m^{k/4}/√C) queries, with probability at least 1 − 1/log n.

*Proof.* The algorithm is the triangle counting algorithm of [5, Section 6.4, Algorithm 6.9] with the triangle-degree estimator replaced by X_v, the weighted triangle-degree estimator by the weighted variant, and the parameters below. It uses the variable-time mean estimators of [5, Chapter 5]: for a variable with coefficient of variation at most f(μ) and ℓ2-average stopping time T₂, the relative, interval and exponential estimators [5, Thm 5.4.4, Props 5.4.5, 5.4.6] cost O*(f · T₂). The steps of [5, Props 6.4.9 to 6.4.17] that use the estimators only through these two quantities carry over unchanged. The steps that depend on k are the following.

| Step of [5] | k = 3 in [5] | k-cliques |
|---|---|---|
| edge estimate m̄ (Thm 6.3.2) | O*(√n/m^{1/4}) | unchanged; at most 2^{1/4} √n/C^{1/(2k)} because C ≤ (2m)^{k/2}/k! |
| search for the count estimate (Alg. 6.9) | t̄ = n³, n³/2, ...; stop when t̃ ≥ 3t̄ | C̄ = n^k, n^k/2, ...; stop when Ĉ ≥ 3k C̄; ends with C̄ ∈ [C/(12k), C] |
| heaviness threshold τ⁻ | in [16, 32] · t̄^{2/3}/ε^{1/3} | in [c_k, 2c_k] · C̄^{1−1/k}/ε^{1/k}, c_k = 96ek |
| degree-heavy cut | d_v > 2^{11} m̄/(ε^{4/3} t̄^{1/3}) | d_v > γ_k m̄/(ε^{1+1/k} C̄^{1/k}), γ_k = 2^{11} k c_k |
| total weight | Σ t_v = 3t | Σ c_v = kC |
| weight of a clique | 1/max(1, 3 − h) | 1/max(1, k − h) |
| significance thresholds | εt̄/(30Kν_{i+1}), weak εt̄/(60Kν_{i+1}) | εC̄/(30kKν_{i+1}), weak εC̄/(60kKν_{i+1}) |
| anti-concentration of random thresholds (Lemmas 6.4.1, 6.4.2) | ε/30 | ε/(30k) |
| upper sandwich (Prop. 6.4.7) | Σ τ̂_v ≤ 3\|T̂₂\| + \|T̂₃\| | Σ τ̂_v ≤ k\|T̂₂\| + \|T̂₃\| |
| estimator (Prop. 6.4.8) | Var ≤ 3√m d_v t_v, E[T²] = O(1) | Lemmas 1, 3, 4 |
| weighted estimator (Prop. 6.4.13) | E[T²] ≤ O*(1 + (t_v/(d_v√m)) T_H²) | weighted variant, Lemma 5 |

Here K = O(k log⁴ n/ε) is the number of buckets. The k-specific facts are these.

(i) *Search.* When the assumptions on C̄ do not hold, the output is still at most about Σ_i ν_{i+1}|B̂_i|, which is proportional to Σ_v c_v = kC [5, Prop. 6.4.17(2)]. With the stop rule Ĉ ≥ 3kC̄ the search ends with C̄ ∈ [(1 − ε)C/(6k), C] ⊇ [C/(12k), C], after O(k log n) rounds.

(ii) *Degree-heavy vertices.* Let H₁ be the vertices above the degree cut with c_v ≤ τ. Then |H₁| ≤ 2m/cut ≤ 8 ε^{1+1/k} C^{1/k}/γ_k, and Σ_{H₁} c_v ≤ |H₁| τ⁺ ≤ 8 · 2.02 c_k εC/γ_k ≤ εC/(100k).

(iii) *All-heavy cliques.* Let H₂ be the non-significant vertices with c_v > τ. Then |H₂| ≤ kC/τ⁻ ≤ k(12k)^{1−1/k} ε^{1/k} C^{1/k}/c_k = (12k)^{−1/k} (k/(8e)) ε^{1/k} C^{1/k}. The number of k-cliques inside H₂ is at most |H₂|^k/k! ≤ εC/(8^k · 12k · √(2πk)) ≤ εC/(100k), using k! ≥ (k/e)^k √(2πk). A clique with h ≤ k − 1 vertices in H₂ and k − h significant light vertices has total weight 1 on the significant vertices, and c_v/k ≤ τ_v ≤ c_v.

(iv) *Sandwich.* A clique that meets a bad set (non weakly significant, weakly degree-heavy, weakly heavy significant, or outside every bucket) is counted by at most k vertices of the weakly significant set, each with weight at most 1. With the ε/k thresholds of the table every bad set carries at most O(ε/k) C, so the k-fold count stays O(ε) C, and Σ_{v ∈ S} τ_v lies within (1 ± O(ε)) C as in [5, Props 6.4.6, 6.4.7].

(v) *Significant buckets are large.* A significant bucket has ν_i ≤ τ = O(c_k C^{1−1/k}/ε^{1/k}) and |B_i| ≥ εC̄/(30kKν_{i+1}), so |B_i| = Ω(ε^{1+1/k} C^{1/k}/(k³ K)) and √(n/|B_i|) = O*(√n/C^{1/(2k)}).

*Costs.* Bucket test for v [5, Prop. 6.4.9]: the interval estimator on X_v with f(y) = max(1, √((k − 1)(8m̄)^{(k−2)/2} d_v/y)) (Lemma 3, 2m ≤ 8m̄, X_v rescaled to [0, 1]) and T₂ = e^{O(k)} (Lemma 4) costs O*(1 + m^{(k−2)/4} √(d_v/ν_i)). The bucket-size estimator has ℓ2-average stopping time (1/n) Σ_v O*(1 + m^{(k−2)/2} d_v/ν_i) = O*(1 + m^{k/2}/(nν_i)). The significance test for ν_i ≤ τ costs O*(√(nKν_{i+1}/(εC)) (1 + m^{k/4}/√(nν_i))) = O*(√n/C^{1/(2k)} + m^{k/4}/√C). The heaviness test answers from the degree above the cut, and otherwise costs O*(√(m^{(k−2)/2} d_v/τ)) ≤ O*(√(m^{(k−2)/2} · m/C^{1/k} · 1/C^{1−1/k})) = O*(m^{k/4}/√C). The relative estimate of τ_v for v in bucket i costs O*(√(m^{(k−2)/2} d_v/ν_i) + m^{k/4}/√C) by the weighted variant. The bucket-weight estimator has ℓ2-average stopping time O*(1 + m^{k/2}/(nν_i) + (|B_i|/n) m^{k/2}/C) and coefficient of variation O(√(n/|B_i|)), so its cost is O*(√(n/|B_i|) + m^{k/4}/√(|B_i|ν_i) + m^{k/4}/√C) = O*(√n/C^{1/(2k)} + m^{k/4}/√C) for significant buckets, which have |B_i|ν_i = Ω(εC/(kK)). Summing over the K buckets and the O(k log n) rounds of the search proves the theorem. ∎

## Theorem 2

**Theorem 2.** If an upper bound Δ on the maximum degree is given, (1 ± ε)-approximate k-clique counting takes O*(min{√(nΔ^{k−1}/C), √n/C^{1/(2k)} + √(mΔ^{k−2}/C)}) queries.

*Proof.* For the second term, run the algorithm of Theorem 1 with θ = Δ (if Δ > √m̄, Theorem 1 is at least as good). Then L = Δ, every r is 1, and each factor m^{(k−2)/2} that came from Lemma 3 becomes Δ^{k−2}: the bucket-size estimator has ℓ2-average stopping time O*(1 + mΔ^{k−2}/(nν_i)), and the heaviness test costs O*(√(Δ^{k−2} d_v/τ)) ≤ O*(√(mΔ^{k−2}/C)) below the degree cut. For the first term, draw v uniformly and i_1, ..., i_{k−1} uniformly from [Δ], and output nΔ^{k−1} if the neighbours x_j = nbr(v, i_j) exist, v ≺ x_1 ≺ ... ≺ x_{k−1}, and v, x_1, ..., x_{k−1} form a clique. Each clique is hit by exactly one outcome, so this is a scaled Bernoulli variable with mean C and E[Y²]/C² = nΔ^{k−1}/C, and amplitude estimation [8] gives O*(√(nΔ^{k−1}/C)) queries. Inside the search over C̄ the algorithm runs the cheaper of the two for the current C̄. ∎

## Theorem 3

**Theorem 3.** Let k ≥ 3. Every quantum algorithm that outputs a (1 ± 1/2)-approximation of C with probability at least 2/3 on all graphs of the class makes at least the following number of queries, up to a factor 1/log n.

(a) General graphs: Ω(√(n/(kC^{1/k})) + min{√(m(√m/k)^{k−2}/C), √m}).

(b) Arboricity at most α: Ω(min{√(nα^{k−1}/(k^k C)), √(n/(kC^{1/k}))} + min{√(m(α/k)^{k−2}/C), √m}).

(c) Maximum degree at most 3α: the bound of (b).

*Proof.* An embedding E: {0, 1}^N × {0, 1}^N → graphs is efficient if each degree, neighbour or pair query on E(x, y) can be answered by a deterministic protocol exchanging O(1) bits. A quantum algorithm with q queries on E(x, y) then gives a quantum communication protocol with O(q log n) qubits [6], [5, Prop. 6.5.3]. The promise problem INT_r^N (decide |x ∧ y| = 0 or |x ∧ y| = r) has quantum communication complexity Ω(√(N/r)) [5, Prop. 6.5.5], from [7] and the reduction of [4, Cor. 2.7]. So if E(x, y) has no k-clique when x ∧ y = 0 and at least C k-cliques when |x ∧ y| = r, every algorithm that tells 0 from C makes Ω(√(N/r)/log n) queries. Both families below are those of [2, Thm 5] with small changes.

*Family B.* A fixed graph without k-cliques that has Θ(m) edges and arboricity at most α (for example an α-regular bipartite graph), and N blocks of w vertices each; block i is a clique iff x_i y_i = 1. Every query on block i depends on (x_i, y_i) only. With w the least integer such that binom(w, k) ≥ C (so k ≤ w ≤ kC^{1/k}), N = n/w and r = 1, this gives Ω(√(n/(kC^{1/k}))), provided w ≤ α. With w = α, N = n/α and r = ⌈C/binom(α, k)⌉ it gives Ω(√(nα^{k−1}/(k^k C))). All degrees are at most α, and since nα^{k−1}/C ≤ n/C^{1/k} exactly when C ≥ α^k, the minimum in (b) is the relevant one of the two.

*Family E.* Sets A, A′, B, B′ of size m/α, and parts S_1, ..., S_{k−2} of size α/k. A ∪ B is completely joined to S = S_1 ∪ ... ∪ S_{k−2}, and the parts are pairwise completely joined. For a bit index (i, j) with i < m/α and j < α, if x_ij y_ij = 0 the graph has the edges a_i a′_{i+j} and b_{i+j} b′_i, and otherwise a_i b_{i+j} and a′_{i+j} b′_i (indices mod m/α). Slot j of the neighbour lists of a_i, b_{i+j}, a′_{i+j} and b′_i belongs to bit (i, j), all other slots are fixed, and the degrees do not depend on (x, y). Each edge a_i b_{i+j} lies in exactly (α/k)^{k−2} k-cliques and there are no others. With N = m and r = C/(α/k)^{k−2} ≤ N/2 (the degeneracy stays at most α in that range) this gives Ω(√(m(α/k)^{k−2}/C)). For C < (α/k)^{k−2} the parts shrink to C^{1/(k−2)} vertices and r = 1, which gives Ω(√m).

For (a) take α = √m in Family E and a bipartite base graph in Family B. For (b) take both families as stated. For (c), Family B already has maximum degree at most α; Family E is replaced by m/α² disjoint copies with M = α² edges each and the input split across the copies, which keeps every degree at most 3α and every intersection worth (α/k)^{k−2} k-cliques. ∎

## Scope

- Theorems 1 and 3(a) match for C ≥ (√m/k)^{k−2}, up to a factor k^{Θ(k)}, polylogarithmic factors and poly(1/ε). For smaller C the bounds m^{k/4}/√C and √m differ; for triangles this range is open as well [5].
- The factor hidden in O* grows as e^{O(k)} in Theorems 1 and 2, and the lower bounds of Theorem 3 carry factors k^{−(k−2)/2} and k^{−1/2}.
- The dependence on ε is polynomial, with the exponent of the triangle algorithm [5] and extra factors ε^{−1/k} and ε^{−(1+1/k)} from the thresholds. No explicit exponent is stated.
- Theorem 3(b) is a lower bound. No upper bound in terms of the arboricity is stated here; Theorem 2 uses the maximum degree.
- Theorem 3 holds for ε = 1/2 and success probability 2/3, and loses a factor log n from the simulation of queries by communication.
- Theorem 1 relies on the variable-time mean estimators of [5, Chapter 5] and on the parts of the analysis of [5, Section 6.4] that use only the coefficient of variation and the ℓ2-average stopping time of the estimators.

## Checks

- [sim/estimator_moments.py](sim/estimator_moments.py) computes E[X_v], E[X_v²], E[Q_v²], E[N_v] and E[N_v²] exactly, by recursion over all chains, for every vertex of 8 graph families and k = 3, 4, 5, at θ = √m, θ = √(m/4) and θ = Δ where Δ ≤ √(m/4). It asserts Lemma 1 exactly and the bounds of Fact 1 and Lemmas 3, 4, 5. The families include a clique with many pendant leaves per vertex (pivots of high degree, r > 1), random graphs, preferential attachment, power-law cluster graphs, K_{k−2} joined with a cycle, a grid with both diagonals (with an apex for k = 5), a (k − 1)-clique whose vertices share 40 hubs, and a complete 4-partite graph with in-part edges; every row has C > 0. Largest ratios to the bounds: 0.56 (Lemma 3), 0.998 and 0.06 (Lemma 5); largest E[Q_v²] is 93. A Monte Carlo run of the sampler for k = 4 lands within 0.7 standard deviations of c_v.
- [sim/check_exhaustive.py](sim/check_exhaustive.py) is an independent implementation. On all 1023 graphs with 5 vertices it enumerates the full joint distribution of (F, Q, N) and compares it with a moment recursion; on all 32767 graphs with 6 vertices it checks Lemmas 1, 3, 4 and 5 for k = 3, 4, 5 and θ ∈ {0.5, 1, √(m/4), √m, 2√m}. Largest ratios: 0.50 (Lemma 3), 0.943 and 0.061 (Lemma 5).
- [sim/lower_bound_families.py](sim/lower_bound_families.py) builds Family E slot by slot for k = 3, 4, 5 and asserts: the k-clique count is r(α/k)^{k−2} for |x ∧ y| = r up to N/2 and 0 for disjoint inputs; neighbour lists are symmetric and duplicate-free; degrees do not depend on the input; every neighbour slot and every pair query depends on one bit index only; the degeneracy is at most α; the copy variant has maximum degree at most 3α. For Family B it asserts the clique count r binom(w, k) ≥ rC with the least admissible w, that all changes stay inside the blocks of x ∧ y, and degeneracy at most α.

## Lean

The library `KCliqueCount` in `lean/` (Lean v4.36.0-rc1, Mathlib d875a8de) checks the finite inequalities behind the estimator and the threshold arithmetic of Theorem 1.

- Repetitions: `D_div_r_le` and `r_div_D_le` give D/r ≤ θ and r/D ≤ 2/θ for D ≥ θ > 0 and r = ⌈D/θ⌉.
- Fact 1: `fact1_count` (with `card_gt_mul_le_sum`) shows that at most √(2m) vertices have degree above √(2m) when the degrees sum to 2m.
- Lemma 1: `trial_mean` gives the mean Σ_x (1/D)·D·f(Tx) = f(T) of one trial.
- Lemma 2: `mean_of_copies_le` and `second_moment_step` give E[F²] = E[Y²]/r + (1 − 1/r)E[Y]² ≤ f(T)² + θ Σ_x E[F(Tx)²]. `second_moment_unroll` and `second_moment_bound` (with `geomSum_succ` and `geomSum_le`) unroll this over any tree of chains in which f is additive over extensions and f(T) ≤ Φ^{k−|T|}, and give E[F(T)²] ≤ (k − |T| + 1) L^{k−|T|} f(T) with L = max(θ, Φ).
- Lemma 3: `lemma3_avg` gives (1/d_v) Σ_w d_v² E[F((v, w))²] ≤ B d_v c_v from the per-neighbour bound E[F((v, w))²] ≤ B f((v, w)). For θ = √m̄ with m ≤ 4m̄ and Φ ≤ √(2m), `phi_div_theta_le`, `rho_le` and `M_le` give Φ/θ ≤ √8, ρ ≤ 1 + √8 and M ≤ 2√8.
- Lemma 4: `aSeq_le` and `bSeq_le` give a_i ≤ (ρ + 1)^i and b_i ≤ (ρ + 2)^{2i}, and `Qv_const` gives 2 + 2 b_j · 18 ≤ 38 · 36^j for 0 ≤ ρ ≤ 1 + √8. `mean_r_sq_le` gives E_w[r((v, w))²] ≤ 18 from r_w ≤ 1 + min(d_v, d_w)/θ, Σ_{w ∈ N(v)} d_w ≤ 2m and m ≤ 4θ².
- Lemma 5: `mu_le_M_pow` gives (2/θ)^j f(T) ≤ M^j for f(T) ≤ Φ^j.
- Theorem 1, step (ii): `degHeavy_weight` gives |H₁| τ⁺ ≤ εC/(100k) from |H₁| ≤ 8 ε^{1+1/k} C^{1/k}/γ_k and τ⁺ ≤ 2.02 c_k C^{1−1/k}/ε^{1/k}, with γ_k = 2^{11} k c_k.
- Theorem 1, step (iii): `heavy_count` gives |H₂| ≤ kC/τ when Σ_v c_v = kC, `cliques_inside_le` bounds the k-cliques inside a vertex set H by |H|^k/k!, and `allHeavy_small` (with `pow_le_exp_mul_factorial`, k! ≥ (k/e)^k) gives |H₂|^k/k! ≤ εC/(100k) for k ≥ 2 from τ^k ε ≥ c_k^k C̄^{k−1}, c_k = 96ek, C̄ ≥ C/(12k) and |H₂| τ ≤ kC. The hypothesis on τ is the k-th power of τ⁻ ≥ c_k C̄^{1−1/k}/ε^{1/k}.
- Theorems 1 and 3(a): `lb_sq_mul` shows that the square of the lower-bound term, m(√m/k)^{k−2}/C, times k^{k−2} equals the square m^{k/2}/C of the upper-bound term, and `lb_le_sqrt_m` shows that the minimum in Theorem 3(a) is its first term for C ≥ (√m/k)^{k−2}.
- Non-vacuity:
  - `unroll_instance`: a path of chains with θ = Φ = 1, f = 1 and E[F²] = |path| + 1 satisfies every hypothesis of `second_moment_unroll`, and the bound holds with equality.
  - `mean_r_sq_instance`: a vertex with one neighbour of degree 1 satisfies the hypotheses of `mean_r_sq_le`.
  - `allHeavy_instance`: k = 3, ε = C = C̄ = 1, τ = 288e and |H₂| = 3/(288e) > 0 satisfy all hypotheses of `allHeavy_small`, which then gives |H₂|³/3! ≤ εC/300.
  - `degHeavy_instance`: k = 3, c_k = 96ek, ε = C = 1, |H₁| = 8/(2^{11} · 3 · c_k) > 0 and τ⁺ = 2.02 c_k satisfy all hypotheses of `degHeavy_weight`, which then gives |H₁| τ⁺ ≤ εC/300.
  - `cliques_inside_instance`: the triangle of K_3 is counted, so the set bounded by `cliques_inside_le` is not empty.

lean/axioms.txt lists only propext, Classical.choice and Quot.sound.

**Not formalized:** Theorems 1 to 3, Fact 1 and Lemmas 1 to 5 are Claims. Lean checks the inequalities listed above. On paper only: the sampler and the probabilistic content of Lemmas 1 to 5 (expectations, independence, the chain structure of the k-cliques), the bound Φ ≤ √(2m) of Fact 1, the moment bound E[N_v²] ≤ k M^k E[N_v] of Lemma 5, the weighted variant, the search, bucket and cost analysis of Theorem 1, the estimator of Theorem 2, and the families B and E of Theorem 3 with their clique counts. The variable-time mean estimators and the triangle analysis of [5], amplitude estimation [8], the simulation of [6] and the communication bounds of [7] and [4] are used as stated there.

## References

1. T. Eden, D. Ron, C. Seshadhri. On approximating the number of k-cliques in sublinear time. STOC 2018. arXiv:1707.04858.
2. T. Eden, D. Ron, C. Seshadhri. Faster sublinear approximations of k-cliques for low arboricity graphs. arXiv:1811.04425.
3. T. Eden, A. Levi, D. Ron, C. Seshadhri. Approximately counting triangles in sublinear time. FOCS 2015, pages 614 to 633.
4. T. Eden, W. Rosenbaum. Lower bounds for approximating graph parameters via communication complexity. APPROX/RANDOM 2018, 11:1 to 11:18.
5. Y. Hamoudi. Quantum algorithms for the Monte Carlo method. PhD thesis, Université de Paris, 2021.
6. H. Buhrman, R. Cleve, A. Wigderson. Quantum vs. classical communication and computation. STOC 1998, pages 63 to 68.
7. A. A. Razborov. Quantum communication complexity of symmetric predicates. Izvestiya: Mathematics 67(1), 2003, pages 145 to 159.
8. G. Brassard, P. Høyer, M. Mosca, A. Tapp. Quantum amplitude amplification and estimation. Contemporary Mathematics 305 (2002).
