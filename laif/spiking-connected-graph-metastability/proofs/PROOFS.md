# Exponential lifetime and exponential law for the binary spiking model on connected graphs of bounded degree

## 0. Model and conventions

G = (V, E) finite, simple, connected, N = |V|, maximal degree ≤ Δ, Δ ≥ 2. Every vertex i has a Poisson clock of rate 1 (spike rings) and one of rate γ ∈ (0, 1] (leak rings), all independent. At a ring of an active i: leak: i becomes inactive; spike: i becomes inactive and all neighbours N(i) become active ("i spikes"). A ring at an inactive vertex does nothing. ξ^A is the process from A, all built from the same clocks; τ^A its extinction time; τ = τ^V; G(t) = P(τ > t). F_t = information of the clocks up to t.

**Facts used throughout.**
(F1) *Monotone and additive in the initial set*: each ring acts by S ↦ union over i ∈ S of images of {i}. So A ⊂ B gives ξ^A ⊂ ξ^B.
(F2) *Restriction.* For Q ⊂ V let η be the process on the induced subgraph G[Q] with the clocks of Q only. If η_s ⊂ ξ_s then η_t ⊂ ξ_t for t ≥ s. Check at a ring at i ∈ Q: if i ∈ η, then i ∈ ξ, both lose i and ξ gains N(i) ⊃ N_Q(i). If i ∉ η, η does not change, and ξ loses at most i. A ring outside Q can remove no vertex of Q from ξ. The same argument shows monotonicity in the edge set. We write η^{Q,B} for the process on G[Q] from B, η^Q for B = Q, and τ_Q, τ_Q^B for the extinction times.
(F3) *Coupling persists*: if ξ^A_s = ξ^V_s then ξ^A_t = ξ^V_t for t ≥ s. So P(ξ^A_t ≠ ∅, ξ^A_t ≠ ξ^V_t) is non-increasing in t.
(F4) *Dual.* Read clocks backwards from time t starting from {x}: at a leak ring of i remove i; at a spike ring of i, i is present afterwards iff N(i) meets the current set. For the resulting ζ_s, s ∈ [0, t]: ξ^A_t ∋ x iff ξ^A_{t−s} ∩ ζ_s ≠ ∅, for every s. (One ring at a time: the image of S under a spike of i meets B iff S meets (B∖i) ∪ {i : N(i)∩B ≠ ∅}.)

**Constants**, chosen in this order, all functions of Δ only:
D = 2Δ²; q = e^{−100Δ²}; κ = q²/4 (≤ 1/16); ε ∈ (0, 1/2] by (3D)² 4^{D+1} ε^{1/(2(D+1)²)} = κ; T ≥ 1 by Lemma 2; γ_0 ∈ (0, 1] by Lemma 2. M_0 = M_0(Δ) ≥ 2 is the least integer with M_0² ≥ 2D³ (Lemma 4).

## 1. Results

**Theorem 1.** For every Δ there is γ_0 = γ_0(Δ) > 0 such that for all γ ∈ (0, γ_0] and all connected graphs with degrees ≤ Δ and N > 2Δ vertices, E τ ≥ e^{24ΔN}, and P(τ ≤ e^{24ΔN}) ≤ e^{−50ΔN}.

**Theorem 2.** Let γ ∈ (0, γ_0(Δ)], G_N connected with degrees ≤ Δ, N → ∞. There is h = h_N with h/E τ → 0, h ≤ C N² e^{10N}, such that with π_A = P(τ^A > h), uniformly in A ≠ ∅ and t ≥ h/E τ,

 P(τ^A > t E τ) = π_A e^{−t} + o(1), E τ^A / E τ = π_A + o(1).

In particular τ/E τ → Exp(1). Moreover

 (γ/(1+γ))^{|A|} − o(1) ≤ 1 − π_A ≤ e^{−50Δ|A|} for all A ≠ ∅.

Hence **τ^{A_N}/E τ^{A_N} → Exp(1) if and only if |A_N| → ∞.** If |A_N| does not tend to infinity, the subsequential limits along bounded |A_N| are (1−π)δ_0 + π Exp(mean 1/π), with 0 < π < 1.

**Theorem 3 (polynomial mixing).** In the setting of Theorem 2, h can be taken polynomial in N: there is C = C(Δ, γ) with sup_A P(ξ^A_t ≠ ∅, ξ^A_t ≠ ξ^V_t) → 0 for t = N^C.

**Theorem 4 (growth rate on boxes).** Let d ≥ 1, γ ∈ (0, γ_0(2d)], Λ_n = {1..n}^d. Then lim_n n^{−d} log E τ_{Λ_n} exists, lies in [48d, log((1+γ)/γ)], and is at least n^{−d}(log E τ_{Λ_n} − C log n) for every large n.

**Scope.** Boxes and tori of Z^d for every d ≥ 1 (Δ = 2d), all finite trees of degree ≤ Δ, all connected subgraphs of such lattices.

**Remark (a degree bound is needed in Theorem 1).** On the star with n ≥ 2 leaves E τ ≤ C_γ n^{2(1+γ)} log n for every γ > 0. Let t = 2 log n. From any state, with probability e^{−(1+γ)t} = n^{−2(1+γ)} the centre has no ring in [0,t], and independently with probability ≥ 1 − n·n^{−2(1+γ)} ≥ 1/2 every leaf has a ring. A leaf is inactive after its first ring, as the centre never spikes. So at time t the state is contained in {centre}, and the next ring of the centre is a leak with probability γ/(1+γ). So there are no γ_0 > 0 and c > 0 such that E τ ≥ e^{cN} for all γ ∈ (0, γ_0] and all connected graphs.

## 2. Blocks and percolation

**Lemma 1 (blocks).** For N ≥ 2, V splits into M ≥ N/(2Δ) blocks, each connected with between 2 and 2Δ vertices. Each block contains an edge {x_B, y_B}, and every other vertex of B is adjacent to x_B or y_B. M ≤ N/2. The block graph Γ (B ~ B' if an edge of G joins them) is connected with degrees ≤ D.
*Proof.* Take a maximal matching. A vertex u outside it has a neighbour, and by maximality all its neighbours are matched; attach u to one of them. A matched vertex has at most Δ−1 neighbours other than its partner, so |B| ≤ 2 + 2(Δ−1). Degrees: at most 2Δ·Δ = D edges leave a block. Γ is connected as G is. ∎

Fix a spanning tree S of Γ; N_S[B] is the closed neighbourhood in S. Slot j is (jT, (j+1)T]. Let G_j(B) be the event, depending on the clocks of B in slot j only: *no leak ring in B, and for all z, x ∈ B, the process on G[B] started from {z} at time jT has a spike of x (a ring of x while active) in the slot.* The G_j(B) are independent over all (B, j).

**Lemma 2.** (a) T(Δ) and then γ_0(Δ) can be chosen with P(G_j(B)) ≥ 1 − ε for all γ ≤ γ_0.
(b) If ξ_{jT} ∩ B' ≠ ∅, B' = B or B' ~ B, and G_j(B'), G_j(B) hold, then ξ_{(j+1)T} ∩ B ≠ ∅.
*Proof.* (a) Consider spike rings only. As |B| ≥ 2 and B is connected, a nonempty state stays nonempty. From a nonempty state let y_0, ..., y_l = x be a shortest path in B from an active vertex to x, l+1 ≤ |B|. If the next l+1 rings in B are y_0, ..., y_l in this order, then x spikes. Within one time unit this has probability at least P(Poisson(|B|) ≥ |B|) |B|^{−|B|} ≥ e^{−|B|}/|B|! ≥ c_0 := e^{−2Δ}/(2Δ)!. So a given pair (z, x) fails with probability at most (1−c_0)^{⌊T⌋}. Choose T with (2Δ)²(1−c_0)^{⌊T⌋} ≤ ε/2. Leak rings are independent of this; choose γ_0 ≤ 1 with 2Δ T γ_0 ≤ ε/2.
(b) While B has no leak ring, once ξ ∩ B ≠ ∅ it stays so, since a spike of i ∈ B activates a neighbour in B. This settles B' = B. If B' ~ B, take an edge x ∈ B', y ∈ B. By (F2) and G_j(B') x spikes in ξ during the slot, so y is activated, and then ξ ∩ B stays nonempty. ∎

**Percolation.** For a set 𝒜 of blocks let Y_0^𝒜 = 𝒜, Y_{j+1}^𝒜 = {B : G_j(B), and G_j(B') for some B' ∈ N_S[B] ∩ Y_j^𝒜}. So B ∈ Y_m^𝒜 iff there is an *open path* B_0 ∈ 𝒜, B_1, ..., B_m = B with B_{j+1} ∈ N_S[B_j] and G_j(B_j), G_j(B_{j+1}) for all j < m. By Lemma 2(b),

 (2.1) if 𝒜 ⊂ {B : A ∩ B ≠ ∅}, then every B ∈ Y_m^𝒜 has ξ^A_{mT} ∩ B ≠ ∅.

Reversing the slots 0, ..., m−1 maps open paths to open paths, as the condition on (B_j, B_{j+1}) is symmetric. So

 (2.2) P(Y_m^𝒜 ∩ ℬ ≠ ∅) = P(Y_m^ℬ ∩ 𝒜 ≠ ∅); in particular P(Y_m^𝒜 = ∅) = P(Y_m^S ∩ 𝒜 = ∅), Y^S = start from all blocks.

**Lemma 3 (contours).** Let S be any finite tree with M ≥ 1 vertices and degrees ≤ D, with independent events G_j(B) of probability ≥ 1 − ε. For every nonempty 𝒜 ⊂ S and 0 ≤ m ≤ κ^{−(M−1)/2} = (2/q)^{M−1},

 P(Y_m^S ∩ 𝒜 = ∅) ≤ q^{|𝒜|}.

*Proof.* m = 0 is trivial. Let Π = S × {0..m} (product with a path). Call (B, j) alive if B ∈ Y_j^S, otherwise dead, and call (B, j+1) *bad* if G_j fails somewhere on N_S[B]. If (B, j+1) is not bad and N_S[B] ∩ Y_j ≠ ∅, then (B, j+1) is alive. Level 0 is alive.

*Contours.* Suppose 𝒜×{m} is dead. Let C_1, C_2, ... be the components of the dead set in Π that meet 𝒜×{m}. Let K_i be the component of Π∖C_i that contains level 0 (which is connected), and ∂_i the set of edges between C_i and K_i. All edges from K_i to its complement go to C_i. The endpoint of an edge of ∂_i in K_i is alive, otherwise it would belong to C_i. The dead endpoint determines i, so the ∂_i are disjoint. Let ℓ = Σ|∂_i|.

*Square-connectedness.* Call two edges adjacent if they lie in a common square {(B,j),(B',j),(B,j+1),(B',j+1)}, BB' ∈ S. Then ∂_i is connected. First, the squares generate the cycle space (mod 2) of Π: there are (M−1)m of them, which is |E(Π)| − |V(Π)| + 1 = (M−1)(m+1) + Mm − M(m+1) + 1, and they are independent, since in a vanishing sum the squares over a fixed edge of S must be used all or not at all (each horizontal edge at an inner level is in exactly two of them), and not at all because the edge at level 0 is in only one. Now suppose ∂_i = E_1 ⊔ E_2, both nonempty, with no square meeting both. Take e_1 ∈ E_1, e_2 ∈ E_2 and join their ends inside C_i and inside K_i (both connected). This gives a cycle that meets ∂_i exactly in e_1, e_2. It is a sum of squares. Each square meets the cut ∂_i in an even number of edges, all in E_1 or all in E_2, so the sum has an even number of edges in E_1. But the cycle has one, a contradiction.

*Many bad points.* Vertical edges of ∂_i: an *exit* has (B,j) ∈ K_i, (B,j+1) ∈ C_i, an *entry* the reverse. For an exit, (B,j) is alive and (B,j+1) dead, so (B,j+1) is bad. Exits of all contours have different upper ends. Every column starts in K_i, so in each column #exits − #entries is 1 if (B,m) ∉ K_i and 0 otherwise. Let b be the number of bad points that are upper ends of vertical edges of the contours, or of the form (B,j+1), (B',j+1) for a horizontal contour edge {(B,j),(B',j)}, j < m. So the number X of exits is at most b, and the number of entries at most X. Take a horizontal edge with (B,j) ∈ K_i alive, (B',j) ∈ C_i dead.
 – j < m, and (B,j+1) or (B',j+1) is bad: charge the edge to that bad point. A bad point (B'',j+1) gets only edges at level j with end (B'',j): at most D.
 – j < m, neither is bad: both are alive, since (B,j) is alive. So (B,j+1) ∈ K_i, then (B',j+1) ∈ K_i, and {(B',j),(B',j+1)} is an entry of ∂_i. Charge the edge to it: at most D per entry.
 – j = m: column B' ends in C_i, so it has one exit more than entries. Charge the edge to the last exit of ∂_i in the column: at most D per column.
In each column, entries plus (1 if it ends in C_i) is at most the number of exits, so the last two items have at most DX edges. In total ℓ ≤ 2X + Db + DX ≤ (2+2D) b.
Each bad (B,j+1) has a failing G_j(B''), B'' ∈ N_S[B], and one failure serves at most D+1 bad points. So at least ℓ/(2(D+1)²) of the events G_j(B''), over a set of at most 2(D+1)ℓ pairs (B'',j) that is determined by the contours, fail. For fixed contours this has probability at most 2^{2(D+1)ℓ} ε^{ℓ/(2(D+1)²)}.

*Counting.* Order 𝒜. The root of C_i is the smallest B ∈ 𝒜 with (B,m) ∈ C_i. Put ℓ_i = |∂_i|. Every B ∈ 𝒜 with (B,m) ∈ C_i has an exit in its column, so Σℓ_i ≥ |𝒜| =: k. Let a be the level of the last exit {(B,a),(B,a+1)} in the root column; then (B,j) ∉ K_i for a < j ≤ m. If for some such j the level S×{j} is disjoint from K_i, then every column has an exit and ℓ_i ≥ M. If not, each level j ∈ (a,m] contains a horizontal edge of ∂_i (go along the level from (B,j) to a point of K_i), so ℓ_i ≥ m − a. Hence, given the root and ℓ_i, there are at most ℓ_i + m 1{ℓ_i ≥ M} choices of a. A vertical edge is adjacent to at most 3D edges, a horizontal one to at most 6 ≤ 3D. A connected set of ℓ_i edges containing a given one is traced by a walk of 2(ℓ_i−1) steps, so there are at most (3D)^{2ℓ_i} of them. By the choice of κ,

 P(Y_m^S ∩ 𝒜 = ∅) ≤ Σ_{∅≠J⊂𝒜} Σ_{(ℓ_i)_{i∈J}, ℓ_i ≥ 1, Σℓ_i ≥ k} Π_{i∈J} (ℓ_i + m1{ℓ_i ≥ M}) κ^{ℓ_i}.

Let y = √κ = q/2 ≤ 1/4, and use κ^{Σℓ_i} ≤ y^k y^{Σℓ_i}. As Σ_ℓ ℓ y^ℓ = y/(1−y)² ≤ 2y and m Σ_{ℓ≥M} y^ℓ ≤ 2m y^M ≤ 2y, the right side is at most y^k (1+4y)^k ≤ (2y)^k = q^k. ∎

Let m* = ⌊(2/q)^{M−1}⌋. If N > 2Δ then M ≥ 2, M − 1 ≥ M/2 ≥ N/(4Δ), and

 (2.3) (2/q)^{M−1} ≥ 2 q^{−N/(4Δ)} = 2e^{25ΔN}, m* ≥ e^{25ΔN}.

By (2.1), (2.2) and Lemma 3, if N > 2Δ and A meets k ≥ |A|/(2Δ) blocks,

 (2.4) P(τ^A ≤ mT) ≤ q^k ≤ e^{−50Δ|A|} for all m ≤ m*.

**Proof of Theorem 1.** By (2.4) with A = V, P(τ ≤ m*T) ≤ q^M ≤ e^{−50ΔN} ≤ 1/2. So E τ ≥ m*T/2 ≥ e^{25ΔN}/2 ≥ e^{24ΔN}, and m*T ≥ e^{24ΔN}. ∎

## 3. Coupling with probability e^{−10N}

**Lemma 4 (return).** For M ≥ M_0(Δ), all B ∈ S and 0 ≤ k ≤ 2M: P(B ∈ Y_k^{{B}}) ≥ 1/2.
*Proof.* Let I be a longest path in S starting at B, with r vertices. As M ≤ Σ_{i<r} D^i ≤ D^r, r ≥ log M/log D. Use only open paths inside I; Lemma 3 applies to the tree I. Its condition is 2M ≤ (2/q)^{r−1}: as 2/q ≥ D³, the right side is at least M³/D³, which is ≥ 2M for M² ≥ 2D³. Number I as 0, ..., r−1 with B = 0. By Lemma 3, P(0 ∈ Y_k^I) ≥ 1−q, and by (2.2) P(Y_k^{{0}} ≠ ∅) = P(0 ∈ Y_k^I) ≥ 1−q. On both events there are open paths a from 0 to some z, and b from some z_0 to 0. We show that then 0 ∈ Y_k^{{0}}. Let f_j = a_j − b_j; f_0 ≤ 0 ≤ f_k and |f_{j+1} − f_j| ≤ 2. If f_j = 0 for some j, follow a up to j, then b. Otherwise f_j = −1, f_{j+1} = 1 for some j, which forces a_j = p, b_j = p+1, a_{j+1} = p+1, b_{j+1} = p. Follow a up to a_j = p, step to b_{j+1} = p, which is allowed since G_j(p) holds (a is open), and follow b. So the probability is at least 1−2q ≥ 1/2. ∎

**Lemma 5 (fill).** For M ≥ M_0 there is an integer L ≤ N such that for every A ≠ ∅, P(ξ^A_{LT} meets every block) ≥ e^{−2N}.
*Proof.* Let L = 2(M−1) ≤ N, B_0 a block that meets A, and w_0 = B_0, w_1, ..., w_L = B_0 a closed walk on S through all blocks, using every edge twice. Let t_B be the last j with w_j = B. Consider the events W = {G_j(w_j), G_j(w_{j+1}) for all j < L} and R_B = {there is an open path from (B, t_B) to (B, L)}. On all of them, B ∈ Y_L^{{B_0}} for every B, and (2.1) applies. All are increasing functions of the independent indicators 1_{G_j(B)}, so by Harris' inequality the probability of the intersection is at least P(W) Π P(R_B) ≥ (1−ε)^{2L} 2^{−M} ≥ 2^{−5M} ≥ 2^{−5N/2} ≥ e^{−2N}, by Lemma 4 (L − t_B ≤ 2M). ∎

**Lemma 6 (synchronization).** There is an event of probability e^{−4(1+γ)N} ≥ e^{−8N}, depending on the clocks in [0,4], on which ξ_4 is the same set for all initial states that meet every block.
*Proof.* Let X = {x_B}, Y = {y_B}, U the other vertices. The event: no leak rings; in the unit intervals 1, 2, 3, 4 exactly the vertices of U, X, Y, X respectively have rings, exactly one each. In each interval each vertex contributes the factor e^{−(1+γ)} (exactly one spike ring and no leak, or no ring).
*Interval 1.* X and Y have no rings, so active vertices there stay active. If x_B, y_B are both inactive at the start, some u ∈ U∩B is active, stays active until its ring, and then spikes, which activates x_B or y_B. So at time 1 every {x_B, y_B} meets ξ.
*Interval 2.* Only X rings. If y_B is active it stays so. If not, x_B is active until its ring, spikes and activates y_B. So Y ⊂ ξ_2.
*Interval 3.* Every y_B is active until its ring and spikes. Afterwards x_B is active and so is every u ∈ U with a neighbour in Y; they have no rings in the interval. So at time 3 all of these are active, for every initial state.
*Interval 4.* Every x_B is active until its ring and spikes. So at time 4 all of Y, and all u ∈ U with a neighbour in X, are active, and those u with a neighbour in Y still are. By Lemma 1 this is all of U ∪ Y. And x_B is active at time 4 iff a neighbour of x_B in X rings after x_B, which is decided by the clocks. ∎

**Proposition 7.** Let M ≥ M_0. Put l = LT + 4 ≤ NT + 4. For every A ≠ ∅, P(ξ^A_l = ξ^V_l) ≥ e^{−10N}. With h = (NT+4)⌈N e^{10N}⌉,

 δ_N := sup_A P(ξ^A_h ≠ ∅, ξ^A_h ≠ ξ^V_h) ≤ e^{−N}.

*Proof.* Combine Lemma 5 with Lemma 6 from time LT; ξ^V ⊃ ξ^A meets every block when ξ^A does. For the second claim, let ξ^A_s = B ≠ ∅ at time s = il. Restart from B and from V at time s: with conditional probability ≥ e^{−10N} the two agree at time s + l, and ξ^A = ξ^B ⊂ ξ^V ⊂ (restart from V) in between, so ξ^A_{s+l} = ξ^V_{s+l}. By (F3), after at least N e^{10N} periods the probability of being alive and not coupled is at most (1−e^{−10N})^{N e^{10N}} ≤ e^{−N}. ∎

## 4. Proof of Theorem 2

Let N be so large that M ≥ M_0 and 2h/T + 1 ≤ m*; this holds eventually, as h ≤ C N² e^{10N} while m* ≥ e^{25ΔN}. By (2.4) and Theorem 1: P(τ ≤ 2h) ≤ e^{−50ΔN}, and h/E τ → 0.

*Short windows.* ω := sup_r P(r < τ ≤ r+h) → 0. For r ≤ h it is at most P(τ ≤ 2h). For r > h let ξ' be the restart from V at time r − h. By Proposition 7 at time r − h, up to probability δ_N, ξ^V_r is ∅ or ξ'_r. So the probability is at most δ_N + P(ξ' dies within 2h) = δ_N + P(τ ≤ 2h).

*Product.* G(r+t) ≤ G(r)G(t) by monotonicity. Let t ≥ h. For any state B ≠ ∅, P(τ^B > t) ≥ P(τ > t, ξ^B_h = ξ^V_h) ≥ G(t) − δ_N − P(τ^B ≤ h). Put B = ξ^V_r on {τ > r}: G(r+t) ≥ G(r)G(t) − δ_N − P(r < τ ≤ r+h) ≥ G(r)G(t) − δ_N − ω. For t < h, G(r+t) ≥ G(r) − ω ≥ G(r)G(t) − ω. So G(r+t) − G(r)G(t) → 0 uniformly in r, t ≥ 0.

*Limit.* G is continuous and strictly decreasing from 1 to 0; let G(β) = 1/e. For fixed n, G(β/n)^n → 1/e, hence G(jβ/n) → e^{−j/n} for each j. By monotonicity G(tβ) → e^{−t} uniformly in t. From G(jβ) ≤ e^{−j}, τ/β is uniformly integrable, so E τ/β → 1, and G(tE τ) → e^{−t} uniformly in t ≥ 0.

*Other initial states.* Let t ≥ 2h, and let τ' be the extinction time of the restart ξ' from V at time h, measured from time h. It is independent of F_h. By Proposition 7 at time h, up to probability δ_N, ξ^A_{2h} is ∅ or ξ'_{2h}. So P(τ^A > t) = P(τ^A > 2h, τ' > t−h) + O(δ_N). By Proposition 7 at time 0, up to δ_N on {τ^A > h} we have ξ^A_h = ξ^V_h, so P(h < τ^A ≤ 2h) ≤ δ_N + P(τ ≤ 2h) → 0. Hence P(τ^A > t) = P(τ^A > h, τ' > t−h) + o(1) = π_A G(t−h) + o(1) = π_A G(t) + o(1), uniformly in A and t ≥ 2h. For h ≤ t < 2h, P(τ^A > t) = π_A + o(1) by the same bound, and G(t) = 1 − o(1). As τ^A ≤ τ, uniform integrability gives E τ^A/E τ = π_A + o(1) uniformly.

*Bounds on π_A.* The upper bound on 1 − π_A is (2.4) with m = ⌈h/T⌉. For the lower bound: with probability (γ/(1+γ))^{|A|} the first ring of every i ∈ A is a leak. Then no vertex ever spikes, and the process is empty at time h unless some i ∈ A has no ring in [0,h], which has probability at most N e^{−(1+γ)h} → 0.

*Equivalence.* If |A_N| → ∞ then π_{A_N} → 1 and τ^{A_N}/E τ^{A_N} → Exp(1). If |A_N| = k along a subsequence, then every limit π of π_{A_N} satisfies (γ/(1+γ))^k ≤ 1−π ≤ e^{−50Δk} < 1, and τ^{A_N}/E τ^{A_N} has the limit (1−π)δ_0 + π Exp(mean 1/π), which has an atom. ∎

## 5. Tiles; proof of Theorem 3

Fix γ ≤ γ_0. Lemma 8 applies to a connected graph Q with degrees ≤ Δ and n vertices, n ≥ n_0(Δ, γ); its blocks, m* and so on are those of Q.

**Lemma 8.** (a) There is c_2 = c_2(Δ, T) > 0 with P(y ∈ η^Q_t) ≥ c_2 for all y ∈ Q and T+1 ≤ t ≤ m*T.
(b) Suppose h ∈ [T+1, m*T] satisfies sup_A P(η^{Q,A}_h ∉ {∅, η^Q_h}) ≤ c_2/2, and let H ≥ n²(h+1). Then for all A ≠ ∅ and x ∈ Q:
 (T2) P(η^{Q,A}_H ≠ ∅, η^{Q,A}_H ≠ η^Q_H) ≤ (c_2/2)^{n²};
 (T4) P(x has no spike in η^{Q,A} up to time H, and η^{Q,A}_H ≠ ∅) ≤ (1 − 0.15c_2)^{n²}.
*Proof.* (a) Let B be the block of y, m = ⌊(t−1)/T⌋ and u = t − mT ∈ [1, T+1). By Lemma 3 and (2.1), η^Q_{mT} meets B with probability ≥ 1−q ≥ 1/2. From an active z ∈ B let z = y_0, ..., y_l = y be a path in B, l ≤ 2Δ−1. Suppose that in B the only rings in the next u time units are one spike of y_i in the (i+1)-th interval of length 1/(2Δ), 0 ≤ i < l. Then y is active at time t. This has conditional probability at least (2Δ)^{−2Δ} e^{−2(T+1)2Δ}.
(b) (T2): apply the hypothesis on n² successive intervals of length h, with (F3). (T4): take an interval of length h+1 that starts in a nonempty state. After time h the process is dead or equal to the restart from Q, except with probability c_2/2, and the latter contains x with probability ≥ c_2. So it is dead or contains x with probability ≥ c_2/2. In the next unit x spikes with probability at least (1−e^{−1})/(1+γ) ≥ 0.3. So in each interval death or a spike of x has conditional probability at least 0.15c_2. ∎

**Tile conditions.** Let Q be a tile (a set of vertices, connected in G), H > 0 and e ≤ 1/100. Condition T(H, e): (T1) P(τ_Q ≤ 2H) ≤ e; (T2) and (T4) hold with bound e for all A ≠ ∅, x ∈ Q; (T3) P(τ_Q^{{y}} > 2H) ≥ 3/4 for all y ∈ Q.

Let θ_i(Q), i ≥ 1, be the state at time iH of the process on G[Q] started from Q at time (i−1)H; put θ_0(Q) = Q. So θ_i(Q) depends on the clocks of Q in slot i−1, now of length H. Q is *healthy* at i (for ξ) if ∅ ≠ θ_i(Q) ⊂ ξ_{iH}. A state θ is *weak* if P(τ_Q^θ ≤ H) > 1/2 (∅ is weak).

**Lemma 9.** Assume T(H, e) for the tiles below.
(a) *Persistence.* Let P_i(Q) be the event that θ_i(Q) is not weak and the process on G[Q] from θ_i(Q) at time iH is nonempty and equal to θ_{i+1}(Q) at time (i+1)H. It depends on the clocks of Q in [(i−1)H, (i+1)H], P(P_i(Q)) ≥ 1 − 4e, and if Q is healthy at i and P_i(Q) holds, then Q is healthy at i+1.
(b) *Spread.* Let an edge of G join Q and Q'. If Q is healthy at i and θ_i(Q) is not weak, then P(Q' is healthy at i+2 | F_{iH}) ≥ 1/4. This also holds for the process on G[Q ∪ Q'] only.
*Proof.* (a) For i ≥ 1, P(θ_i weak)/2 ≤ P(τ_Q ≤ 2H) ≤ e; θ_0 is not weak by (T1). Death from θ_i within H has probability at most P(τ_Q ≤ 2H) ≤ e. By (T2) the process from θ_i is alive and different from θ_{i+1} at (i+1)H with probability ≤ e. The last claim is (F2).
(b) Let x ∈ Q, y ∈ Q' be adjacent. The process on G[Q] from θ_i(Q) is alive after H with probability ≥ 1/2, so by (T4) x spikes in it, hence in ξ, at some time σ ∈ [iH, (i+1)H] with probability ≥ 1/2 − e. Then y is active at σ. By the strong Markov property and (T3) the process on G[Q'] from {y} at σ is alive at (i+2)H with probability ≥ 3/4. Its state at (i+1)H is then nonempty, and by (T2) from that time on it equals θ_{i+2}(Q') at (i+2)H, except with probability e. Total: at least (3/4)(1/2 − e) − e ≥ 1/4. ∎

**Proof of Theorem 3.** Let K = ⌈4 log N⌉. *Tiles:* V splits into connected tiles with between K and (Δ+1)K vertices. Root a spanning tree of G. As long as the tree has ≥ K vertices, take a deepest vertex whose subtree has ≥ K vertices; the subtrees of its children have < K, so its subtree has at most 1 + Δ(K−1) ≤ ΔK vertices; cut it off as a tile. A remainder with < K vertices is joined to an adjacent tile. The tile graph is connected; there are M' ≤ N/K tiles; let 𝒯 be a spanning tree of it.

*Tile conditions.* Let n_1 = (Δ+1)K, h_1(n) = (nT+4)⌈n e^{10n}⌉, H = n_1²(h_1(n_1)+1). Then H ≤ e^{20ΔK} K^{C}, using 10(Δ+1) ≤ 20Δ, so H is polynomial in N. For a tile Q with n vertices, K ≤ n ≤ n_1, (2.3) gives m* ≥ e^{25ΔK} ≥ 2H/T + 1 for N large. So (2.4) gives (T1) with e^{−50Δn} and (T3) with 1−q. Proposition 7 for Q gives the hypothesis of Lemma 8(b) with h = h_1(n), as e^{−n} ≤ c_2/2, and H ≥ n²(h_1(n)+1). So T(H, e) holds for all tiles with e = e^{−K} ≤ N^{−4}, N large.

*All tiles become healthy.* Let A ≠ ∅, z ∈ A, z ∈ Q_0. By (T3) and (T2) the process on Q_0 from {z} equals θ_1(Q_0) ≠ ∅ at time H with probability ≥ 3/4 − e, so Q_0 is healthy at 1. Let I = 4K and J = 1 + 2I⌊N/K⌋ ≤ 1 + 8N. Let 𝒫 be the event that all P_i(Q), i ≤ J + J_0, hold. Let QQ' ∈ 𝒯 with Q closer to Q_0, and let i_0 be the first time i ≥ 1 at which Q is healthy (∞ if there is none). This is a stopping time for (F_{iH}), and "Q is healthy at i and θ_i(Q) is not weak" is F_{iH}-measurable; on 𝒫 it holds for all i with i_0 ≤ i ≤ J+J_0. Conditioning successively at i_0, i_0+2, ..., i_0+2(I−1), Lemma 9(b) shows that the probability that 𝒫 holds, i_0 ≤ J−2I, and Q' is healthy at none of the times i_0+2, ..., i_0+2I is at most (3/4)^I ≤ e^{−K}. Go along 𝒯 from Q_0. As 𝒯 has at most ⌊N/K⌋ tiles, outside these events and on 𝒫 a tile at distance r from Q_0 is healthy at some time ≤ 1+2Ir ≤ J, and i_0 ≤ J−2I holds for every tile Q that has a further neighbour Q'. By persistence, all tiles are healthy at all times i ∈ [J, J+J_0], except with probability at most 1/4 + e + N(J+J_0+1)4e + N e^{−K} = 1/4 + o(1), if J_0 = O(log N).

*Healthy everywhere implies coupled.* Let J_0 = ⌈2 log N/c_2⌉ and J' = J + J_0. Suppose all tiles are healthy (for ξ^A) at all i ∈ [J, J'] and x ∈ ξ^V_{J'H} ∖ ξ^A_{J'H}. Let ζ be the dual from {x} at time J'H. By (F4), at each time iH, J < i ≤ J', the dual set is nonempty and disjoint from ξ^A_{iH}. Let y_i be its smallest element (in a fixed order), and Q its tile. As Q is healthy, y_i ∉ θ_i(Q). Now y_i depends on the clocks after iH, θ_i(Q) on those in ((i−1)H, iH], and P(y ∉ θ_i(Q)) ≤ 1 − c_2 by Lemma 8(a) with t = H, as T+1 ≤ H ≤ m*T for N large. Conditioning successively for i = J', J'−1, ..., J+1, the probability is at most (1−c_2)^{J_0} ≤ N^{−2}; sum over x ∈ V. So for h_2 = J'H, polynomial in N, and N large, P(ξ^A_{h_2} = ξ^V_{h_2}) ≥ 1/2 for every A ≠ ∅. Iterating as in Proposition 7, sup_A P(ξ^A_{ih_2} ∉ {∅, ξ^V_{ih_2}}) ≤ 2^{−i}. Take i = N. ∎

## 6. Proof of Theorem 4

*Upper bound.* From any state, with probability at least (γ/(1+γ) · (1 − 1/N))^N ≥ (γ/(1+γ))^N/4 every vertex has a ring within time log N and its first ring is a leak. Then no spike occurs and the state is empty. So E τ ≤ 4 (log N) ((1+γ)/γ)^N on every graph with N ≥ 2. The lower bound 48d is Theorem 1 with Δ = 2d.

*Setting.* C denotes constants that depend on d, γ only. Let k be large, ν = k^d, E_k = E τ_{Λ_k}. By Theorem 3's proof for Λ_k there is h ≤ ν^C with sup_A P(η^A_h ∉ {∅, η_h}) ≤ c_2/2 (take h = ih_2(ν), i constant; for k large h ≥ T+1, since h_2(ν) is at least the H of Section 5, and h ≤ m*T, since h is polynomial in ν). Let H = ν²(h+1) ≤ ν^C. Condition T(H, e) holds for (copies of) Λ_k with e = 3H/E_k:
 (T1) From any state at any time the conditional probability to die within 2H is at least p = P(τ_{Λ_k} ≤ 2H), by monotonicity. So E_k ≤ 2H/p, that is p ≤ 2H/E_k.
 (T2), (T4) The bounds of Lemma 8 are at most e^{−cν²}, which is ≤ H/E_k for k large, since E_k ≤ e^{Cν}.
 (T3) is (2.4), as 2H/T + 1 ≤ m*.

Let n ≥ 2k, M = ⌊n/k⌋^d. By (F2) τ_{Λ_n} is at least the extinction time on the box Λ_{k⌊n/k⌋}, which splits into M copies of Λ_k (tiles). Their adjacency graph is a grid; let 𝒯 be a spanning tree, with degrees ≤ D' := 2d. Let ξ start from all active, I = ν², Lg = 2I. We look at times jLgH, j = 0, 1, ....

*Percolation of healthy tiles.* Let Pers_j(Q) = ∩_{jLg ≤ i < (j+1)Lg} P_i(Q). It depends on the clocks of Q in [(jLg−1)H, (j+1)LgH], and fails with probability at most 4eLg. For neighbours Q', Q in 𝒯 let Spr_j(Q',Q) be the event that, for the process on G[Q' ∪ Q] from θ_{jLg}(Q') at time jLgH, Q is healthy at (j+1)Lg. The probability that Pers_j(Q') ∩ Pers_j(Q) holds and Spr_j(Q',Q) fails is at most (3/4)^I, by Lemma 9(b) and successive conditioning at the times jLg, jLg+2, ..., as above. (Q' stays healthy for this process on Pers_j(Q'), and Q stays healthy, once it is, on Pers_j(Q).) Call (Q, j+1) *bad* if Pers_j(Q') fails for some Q' ∈ N_𝒯[Q], or Spr_j(Q',Q) fails for some neighbour Q'. Then P(bad) ≤ ε* := 2D'·4eLg + D'(3/4)^I + 4eLg ≤ ν^C/E_k. Call (Q, j) alive if Q is healthy at jLg. By (F2) and Lemma 9:
 – all (Q, 0) are alive, as θ_0(Q) = Q and ξ_0 is everything;
 – if (Q, j+1) is not bad and some tile of N_𝒯[Q] is alive at j, then (Q, j+1) is alive;
 – if (Q, j) is alive and (Q, j+1) dead, then Pers_j(Q) fails.

*Contour.* Suppose that all tiles are dead at level m. In the proof of Lemma 3 the topology and the count "ℓ ≤ (2+2D')b" used only the first two properties. (A tile may also become alive without an alive neighbour; the converse of the second property was not used there.) With one component C (level m is connected) we get one contour ∂ of size ℓ, square-connected, with an exit in each of the M columns, which contains a vertical edge of a fixed column. So there are at most m J^{2ℓ} contours of size ℓ, J = max(3D', 6). For a fixed ∂ there are two bounds.
 (α) All exits {(Q,j),(Q,j+1)} of ∂ have failing Pers_j(Q). There are at least M. These events are independent: for different tiles they use different clocks, and two exits in one column at levels j < j' have an entry between them (after the first exit the column is in C, and it must be in K again before the second exit; the step by which it re-enters K starts in C, since all edges between K and its complement go to C), so j' ≥ j+2, and the time windows are disjoint. So the probability is at most (ε*)^M.
 (β) At least ℓ/(2+2D') of at most 2ℓ given points are bad. Badness of (Q,j+1) and (Q',j'+1) depends on disjoint sets of clocks if dist_𝒯(Q,Q') ≥ 3 or |j−j'| ≥ 2. So among b bad points there are b/(3(D'+1)²) independent ones, chosen greedily. The probability is at most 4^ℓ (ε*)^{ℓ/C_2}, C_2 = 6(D'+1)³.
Use (α) for ℓ ≤ 2C_2M and (β) for ℓ > 2C_2M. If k is so large that 4J²(ε*)^{1/C_2} ≤ 1/2,

 P(all tiles dead at level m) ≤ m [2 J^{4C_2M} (ε*)^M + 2 (4J²)^{2C_2M} (ε*)^{2M}] ≤ m (C_3 ε*)^M, C_3 = C_3(d).

If ξ is extinct at time mLgH, then all tiles are dead at level m, since a healthy tile has ξ ≠ ∅. With m = ⌊(C_3ε*)^{−M}/2⌋ ≥ 1 we get E τ_{Λ_n} ≥ mLgH/2, hence

 log E τ_{Λ_n} ≥ M log(1/(C_3ε*)) − C ≥ M (log E_k − C log k) − C.

Divide by n^d and let n → ∞ with k fixed: liminf_n n^{−d} log E τ_{Λ_n} ≥ k^{−d}(log E_k − C log k). Now take the limsup over k. ∎

## 7. Premise

Harris' inequality for increasing functions of finitely many independent Bernoulli variables (Lemma 5). Everything else is proved above.
