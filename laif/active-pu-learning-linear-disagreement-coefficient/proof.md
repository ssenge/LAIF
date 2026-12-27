# Proof: linear dependence on the disagreement coefficient in active PU learning

Numbers refer to the reference list of the root README; [663] is the source of the model, of Algorithm 1 (known π), Theorems 4.3 and 5.5 and of the open question in its Section 6.

## 1. Model and conventions

Realizable: the target ℓ is in H, VC(H) = d, the distribution D is continuous (no atoms), with a free i.i.d. unlabeled pool. A query on x returns "positive" iff ℓ(x) = 1 and an independent ω-coin succeeds, otherwise "∗". The goal is err(h) = Pr[h ≠ ℓ] ≤ ε with probability at least 1 − δ. π = Pr[ℓ = 1]; DIS(V) is the disagreement region of V; B(h, r) is the ball of radius r around h in the metric ρ(h, h′) = Pr[h ≠ h′]. θ = sup over h in H, r > 0 of Pr[DIS(B(h, r))]/r; θ_ε is the same supremum over r ≥ ε, with the maximum taken with 1; th denotes θ_ε. Since the pool is free, masses of sets under D are treated as known (the analysis of [663] does the same for Pr[DIS(V_t)]); standard measurability is assumed. C is an absolute constant. H has two hypotheses at positive distance (otherwise the problem is trivial), hence θ ≥ 1, and ε ≤ 1/2.

(ε-net) [classical] For a range class of VC dimension at most d, M ≥ (C/a)(d ln(2/a) + ln(1/δ′)) i.i.d. points hit every range of mass more than a, with probability at least 1 − δ′. The ranges {x : ℓ(x) = 1, h(x) = 0}, h in H, have VC dimension at most d.

## 2. One round

**Lemma A.** Let ℓ ∈ V, Δ = Pr[DIS(V)] > 0 and w ≤ ω. Query n = 2M/w fresh points from D(· | DIS(V)), with M = C th (d ln(32 th) + ln(1/δ′)). Let V′ = {h ∈ V : h = 1 on all positive responses}, choose h* ∈ V′ with Pr[h*] ≤ inf over V′ of Pr[h] + Δ/(64 th), and V″ = {h ∈ V′ : ρ(h, h*) ≤ Δ/(8 th)}. With probability at least 1 − 2δ′: ℓ ∈ V″, and every h in V″ has err(h) ≤ Δ/(4 th). If also Δ/(4 th) ≥ ε, then Pr[DIS(V″)] ≤ Δ/4.

*Proof.* Toss the ω-coin of every queried point, whatever its label. The coins are independent of the points, so the points whose coin succeeded are i.i.d. from D(· | DIS(V)), and their number is at least M except with probability exp(−nω/8) ≤ δ′. At such a point with ℓ = 1 the label is revealed. By the ε-net statement with a = 1/(32 th), every h in V′ has FN(h) := Pr[ℓ = 1, h = 0] ≤ Δ/(32 th) (h and ℓ differ only inside DIS(V)). Clearly ℓ ∈ V′, so Pr[h*] ≤ π + Δ/(64 th), and FP(h*) = Pr[h*] − π + FN(h*) ≤ FN(h*) + Δ/(64 th). Hence err(h*) ≤ Δ/(16 th) + Δ/(64 th) < Δ/(8 th), so ℓ ∈ V″. By the triangle inequality V″ is inside B(ℓ, Δ/(4 th)), and the definition of th gives the last claim. ∎

**Theorem 1.** Start at V = H and repeat Lemma A with δ′ = δ/(2K), K = ⌈log₂(1/ε)/2⌉ + 1. If Δ = 0 or Δ/(4 th) ≤ ε, output any h of V″ (V if Δ = 0). Otherwise Δ drops by a factor 4, so at most K rounds occur. A union bound gives the claim, with O(ln(1/ε) θ (d ln 2θ + lnln(1/ε) + ln(1/δ))/w) queries and no dependence on π. ∎

**Theorem 2.** As in [663], ℓ ∈ V_0 and Pr[h] ≤ π + 2γ on V_0, with γ = ε/(8θ). Take a block of n = 2M/ω queries that starts at V_t with Δ ≥ ε (M as in Lemma A with θ in place of th). Queries are drawn from the disagreement region of a shrinking version space, so argue by capture: while some h in V_t survives with FN(h) > Δ/(16θ), its missed set lies in the current region. Couple with a stream drawn from D(· | DIS(V_t)): the skipped stream points lie outside the current region, where all survivors agree with ℓ, so they would eliminate nobody; the final version space therefore equals that of querying the whole stream, and at most n stream points are queried. By the argument of Lemma A, FN ≤ Δ/(16θ) for all survivors, so FP ≤ FN + 2γ and err ≤ Δ/(8θ) + ε/(4θ) ≤ 3Δ/(8θ). Hence the new Δ is at most 3Δ/8. Use log₂(1/ε) blocks and a union bound. The argument needs θ as defined above (all r > 0); replacing θ by θ_ε there is not covered. ∎

## 3. π and ω unknown (Theorem 3)

Let β = min(1, π/ε), J = ⌈log₂(1/ε)⌉, G_j = {h ∈ H : Pr[h] ≤ 2^(−j)} and U_j the union of the sets of G_j (skip empty G_j). The procedure below is new (it replaces the sample-size choice of the corresponding procedure of [663]), and it needs θ as input.

(a) Pr[U_j] ≤ 3 th 2^(−j): for f ∈ G_j, G_j lies in B(f, 2^(1−j)) and U_j lies in f united with DIS(G_j), and 2^(1−j) ≥ ε.
(b) At scale j query fresh points of D(· | U_j) until m = C(d + ln((J+1)/δ)) positive responses have arrived, after n_j queries. Put κ_j = ω Pr[ℓ = 1, U_j] and est_j = m Pr[U_j]/n_j. By Chernoff's bound est_j ∈ [κ_j/2, 2κ_j] for all finished scales.
(c) Scale j passes if some h ∈ G_j contains all m responses. The responses are i.i.d. from D(· | ℓ = 1, U_j), so by the ε-net statement (a = 1/2) this h covers at least half of the mass Pr[ℓ = 1, U_j], hence Pr[ℓ = 1, U_j] ≤ 2 · 2^(−j), and w_j := est_j 2^(j−2) ≤ ω.
(d) Let j* be the largest j ≤ J with π ≤ 2^(−j). Then ℓ ∈ G_(j*), j* passes, κ = ωπ, and w_(j*) ≥ ωπ 2^(j*)/8 ≥ ωβ/16 (if j* < J then π 2^(j*) > 1/2; if j* = J then π 2^J ≥ π/ε). Also n_(j*) ≤ 2m Pr[U_(j*)]/κ ≤ 6m th 2^(−j*)/(ωπ) ≤ 12 m th/(ωβ).
(e) Run the scales round robin. Let w_best be the largest w_j that has passed, and A/w the explicit query count of Theorem 1 with parameter w. Stop exploring when the exploration has used at least A/w_best queries, or when all scales have finished. This happens after at most max{(J + 1)(12 m th/(ωβ) + 1), 16A/(ωβ)} + 1 queries. The main phase (Theorem 1 with w = w_best, where ωβ/16 ≤ w_best ≤ ω) costs at most as much again. ∎

If π < ε the learner cannot certify π < ε when ω is unknown; whether the factor ε/π is necessary is not determined here.

## 4. Lower bound (Theorem 4)

Instance. A complete k-ary tree of depth L. Each non-root node v at depth j has its own cell of mass μ_j = (1/(4k))(2k)^(−(j−1)). For each leaf, h is the union of the cells on its path (optionally plus a fixed always-positive region of mass at most 1/2, so that π may be constant). The total cell mass is at most 1/2, the rest is always negative, and all h have equal mass.
- VC = 1: two incomparable cells are never both in h; for comparable ones the lower forces the upper.
- θ: if h, h′ split at depth j, then ρ = 2 Σ_(i≥j) μ_i ≥ 2μ_j. With j the smallest split depth in B(h, r), DIS lies below one node and has mass at most Σ_(i≥j) k^(i−j+1) μ_i ≤ 2kμ_j ≤ kr. At the last level r = 2μ_L gives DIS mass kμ_L, ratio k/2. So k/2 ≤ θ ≤ k.
- μ_L = (2k)^(−L)/2 ≥ 2ε and distinct h are at distance at least 2μ_L, so an output with error at most ε identifies the path.

Counting queries. Draw the leaf uniformly and fix the learner's internal randomness. Stage i: the path is known down to depth i − 1. A query on a cell at or below a child a of the current node ends the stage iff a is on the path and the coin succeeds; a genie then announces a. If the queried cell is deeper, the same query (coin successful) also counts at time 0 of the next stage. Other queries carry no information. If a stage does not end, its queries below the true child had failed coins, so the deeper path stays uniform. Hence, given the history, the next child is uniform among k at the start of a stage. While the stage is open the only answer is "∗", so the queried children form a fixed sequence, and P(stage length ≤ n | history) ≤ 1/k + nω/k. With n = ⌊k/(4ω)⌋ this is at most 1/8 + 1/4 = 3/8. So the number of stages longer than k/(4ω) dominates Bin(L, 5/8). If all stages end within Lk/(16ω) queries, at most L/4 stages are that long: probability at most 3/8 (directly for L ≤ 3, by Hoeffding's inequality, exp(−9L/32), for L ≥ 4). If the last stage has not ended, give the learner x_1, …, x_(L−1) for free; the learner's own answers in that stage are all "∗", so given its transcript the child x_L is still uniform among k and its final guess is right with probability at most 1/k ≤ 1/8. The total success probability is at most 1/2. ∎
