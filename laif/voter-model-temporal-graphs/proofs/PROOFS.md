# Voter model on temporal graphs: consensus in O(n Δ / φ²) steps

## 0. Definitions and setting

The definitions are those of [1] = arXiv:2606.13374. Fixed degrees d(v) ≥ 1, m edges, Vol(S) = Σ_{v∈S} d(v), φ^t(S) = e_t(S, S^c)/Vol(S).
- φ^{[a,b]}(S) = max_{a≤t≤b} φ^t(S), and φ^{[a,b]}(G) = min of this over S with 0 < Vol(S) ≤ m (eq. 3).
- φ^Δ(G) = min_t φ^{[t,t+Δ-1]}(G) (eq. 4). **Φ(G) = max_{Δ≥1} φ^Δ(G)/Δ** (eq. 5), attained at some Δ*.
- Voter model (Def. 1.2): synchronous and lazy. Each v independently copies a uniform neighbour in G_t with probability 1/2, otherwise it keeps its opinion.

The results hold for exactly this lazy synchronous model, general fixed degrees, simple graphs, any number κ of opinions, any start.
The upper bounds hold for oblivious sequences (the setting of [1]) **and** for adaptive ones, where G_t may depend on the history up to time t.
In the adaptive case the window condition is required on every realized sequence: for each block [jΔ,(j+1)Δ-1] and each S with 0 < Vol(S) ≤ m, some t in the block has φ^t(S) ≥ φ.

## 1. Statements

**Theorem 1.** If every block of length Δ has window conductance at least φ > 0, then from every start, with any number of opinions,

  E[consensus time] ≤ 10^4 · n Δ / φ², and E[consensus time] ≤ 1152 · m Δ / (d_min φ).

For two opinions the constants are 5000 and 576. With Δ = Δ* and φ* = φ^{Δ*}(G) = Δ*Φ this reads

  E[T] ≤ 10^4 n/(Φ φ*) = 10^4 n/(Δ* Φ²) ≤ 10^4 n/Φ².

So O(n/Φ²) holds, without the logarithm, and even with an extra factor 1/Δ*. For Δ = 1 the bound is O(n/φ²).

**Theorem 2 (unequal windows).** Let blocks I_0, I_1, ... have any lengths, let block j have window conductance at least φ_j, and let n ≥ 2.
If Σ_{j≤J} φ_j² ≥ 25344 n log n, then consensus holds by the end of block J with probability at least 1/2.

**Theorem 3 (sharp for adaptive sequences).** Let H ≥ 400 be a multiple of 8, n = 2H, d a multiple of 4 with 4 ≤ d ≤ H/100, and φ = d/(40H). So φ runs from 1/(10H) to 1/4000 in steps of 1/(10H).
For every Δ ≥ 1 there are an adaptive strategy on simple graphs with fixed degrees, in which every time interval of length Δ has window conductance at least φ, and a start with two opinions, such that

  P(no consensus within 8·10^-8 · nΔ/φ² steps) ≥ 1/2.

For Δ = 1, with probability at least 7/8 the realized sequence has φ ≤ Φ(G) ≤ 320 φ. So for Δ = 1 and φ in this range, both Φ = Θ(φ) and a consensus time of order at least n/Φ² hold together with probability at least 3/8.

**Theorem 4 (oblivious, sharp for constant φ).** There are constants c, h > 0 such that for arbitrarily large n and every ℓ ≥ 1 there is an oblivious sequence of perfect matchings with φ^{3ℓ}(G) ≥ h/3 for which, from n distinct opinions, P(no consensus within cnℓ steps) ≥ 1/2. So nΔ/φ² cannot be improved when φ is of constant order and Δ ≥ 3.

## 2. Proof of Theorem 1

**Notation.** π(v) = d(v)/2m, π_min = min π. Let A be the set with opinion 0 and M = π(A). Given the history and G_t, vertex v changes opinion with probability q_v(t) = ½ · (fraction of its neighbours with the other opinion) ≤ 1/2, independently over v.
M is a martingale, because the edge mass leaving A equals the edge mass entering it.
Let π*(s), 0 < s ≤ 1, be the increasing rearrangement of the masses: sort the vertices by mass and let vertex v occupy an interval of length π(v) on which π* = π(v). Then ∫_0^1 ds/π*(s) = n. Put

  J(u,x) = ∫_0^u min(π*(s), x) ds.

It is increasing in u and in x, J(u,x) ≤ ux, and

(1) Σ_v π(v) min(π(v),x) a_v ≥ J(u,x) whenever 0 ≤ a_v ≤ 1 and Σ π(v) a_v ≥ u (fill the lightest vertices first).

**Potential.** Let K be any positive, non-increasing function on (0,1], bounded near 0. Let g be the function on [0,1] with g(0) = g(1) = 0 and -g''(s) = K̂(s) := K(min(s,1-s)). Then g is concave and symmetric, g(x) = ∫_0^{1/2} min(x,y) K(y) dy for x ≤ 1/2, and K̂(s) ≥ K(s) for all s.

**Lemma 1 (one block).** Let a block have window conductance at least φ and start with x = min(M_0, 1-M_0) > 0. Then

  g(M_0) - E[g(M at the end of the block)] ≥ (1/8) K(2x) J(φx/6, x).

*Proof.* By symmetry let M_0 = x ≤ 1/2, and let S be the set with opinion 0 at the start.

*Micro-steps.* Within step t reveal the vertices one at a time. Let M also denote the conditional expectation of the next volume given what has been revealed. It is a martingale in [0,1].
Its increment Y at the micro-step (t,v) has |Y| = π(v)(1-q_v) ≥ π(v)/2 with probability q_v(t) (v changes), and |Y| = π(v)q_v otherwise.
Let σ be the first micro-time with |M - x| ≥ x/2, or the end of the block if this never happens. Call a micro-step counted if it starts before such an exit. Let p be the probability of an exit.

*Loss.* For a centred increment Y at M, the expected loss of g is E[B(M,Y)], where B(M,Y) = ∫ |M+Y-s| K̂(s) ds over s between M and M+Y. At a counted micro-step x/2 < M < 3x/2.
- If Y < 0 or 0 ≤ Y ≤ x/2, all s are at most 2x, so K̂(s) ≥ K(2x) and B ≥ K(2x) Y²/2.
- If Y > x/2, integrate over s ∈ [M, M+x/2] only: B ≥ K(2x)(x/2)(Y - x/4) ≥ K(2x) xY/4.

Hence a counted micro-step loses at least K(2x) q_v(t) min(π(v)²/8, xπ(v)/8) = (1/8)K(2x) π(v) min(π(v),x) q_v(t). With w_v = E[Σ_t q_v(t) 1{(t,v) counted}] and a_v = min(1,w_v), summing gives

(2) loss up to σ ≥ (1/8) K(2x) Σ_v π(v) min(π(v),x) a_v.

The loss up to σ also equals E[B(x, M_σ - x)]. B grows with |Y|, and B ≥ K(2x)x²/8 at |Y| = x/2, so

(3) loss up to σ ≥ p K(2x) x²/8.

After σ the process g(M) is a supermartingale, so the loss over the block is at least the loss up to σ.

*Case p ≥ φ/2.* By (3) the loss is at least φx²K(2x)/16 ≥ (1/8)K(2x) J(φx/6,x), since J(φx/6,x) ≤ φx²/6.

*Case p < φ/2.* Let t' be the (possibly random) time in the block with φ^{t'}(S) ≥ φ. Take an edge (v,w) of G_{t'} with v ∈ S, w ∉ S. Either v and w differ at time t', or v changed before t', or w changed before t'. In units of 1/2m, and since the edges at v have total mass π(v),

  φx ≤ cut_{t'}(S) ≤ Σ_v π(v) ( 2q_v(t') + 1{v changed before t'} ).

Always cut_{t'}(S) ≤ x. Split by exit or no exit: φx ≤ px + Σ_v π(v) E[1{no exit}(2q_v(t') + 1{v changed before t'})].
Without an exit all micro-steps of the block are counted, so the last expectation is at most min(2, 2w_v + w_v) ≤ 3a_v. Hence Σ π(v)a_v ≥ (φx - px)/3 ≥ φx/6, and (2) with (1) gives the claim. ∎

t' needs no measurability property, which is why adaptive sequences are allowed.

**Choice of K.** Put α = φ/12 and

  K(y) = 1/J(αy, y/2) for y ≥ 2π_min, K(y) = K(2π_min) for y < 2π_min.

K is non-increasing. Before consensus x ≥ π_min, so K(2x) = 1/J(φx/6, x), and **each block that starts without consensus loses at least 1/8**. Therefore

(4) E[number of blocks until consensus] ≤ 8 g(M_0) ≤ 8 g(1/2).

**Size of g.** π* is non-decreasing, so J(u,x) ≥ (u/2) min(π*(u/2), x), and for y ≥ 2π_min

  yK(y) ≤ (2/α) ( 1/π*(αy/2) + 2/y ).

Integrate over [2π_min, 1/2] and substitute s = αy/2. The part y < 2π_min contributes at most 2π_min² K(2π_min) ≤ 4/α. With log_+ the positive part of the logarithm,

(5) g(1/2) = ∫_0^{1/2} yK(y) dy ≤ (4/α²) N + (4/α)(1 + log_+(1/(4π_min))), N = ∫_0^{α/4} ds/π*(s).

(If 2π_min > 1/2 the first range is empty and the bound still holds.) N is the fractional number of lightest vertices of total mass φ/48.
- *First bound.* N ≤ n. In a simple graph 1/π_min ≤ n², and 1 + log_+(n²/4) ≤ n. So 8g ≤ 4608 n/φ² + 384 n/φ ≤ 5000 n/φ².
- *Second bound.* N ≤ α/(4π_min), and 1 + log_+(z/4) ≤ z/2 for z = 1/π_min ≥ 2. So 8g ≤ (96 + 192)/(φπ_min) = 576 m/(d_min φ).

Multiply by Δ. This proves the theorem for two opinions.

**More opinions.** Before the start, give each opinion an independent fair bit and merge the opinions with equal bits. Given the bits, the merged process is a two-opinion voter model with the same window condition (the choice of G_t may use the finer state).
The bits are independent of the original process. If at time s at least two opinions are alive, both merged classes are alive with probability at least 1/2. Let T' be the consensus time of the merged process, with the random bits. Then P(T_κ > s) ≤ 2 P(T' > s) for every s, and summing over s gives E[T_κ] ≤ 2 E[T']. Given the bits, the two-opinion bound applies to T', so E[T'] is at most this bound. ∎

**Remark (sharper form).** (4) and (5) give, for two opinions, E[T] ≤ Δ(4608 N/φ² + (384/φ)(1 + log_+(m/(2d_min)))). Only the lightest vertices of total mass φ/48 count.

## 3. Proof of Theorem 2

Take K(y) = 4/max(y, 2π_min)². By Cauchy-Schwarz u² ≤ J(u,x) ∫_0^u ds/min(π*,x) ≤ J(u,x)(n + u/x), so J(φ_j x/6, x) ≥ (φ_j x/6)²/(2n). By Lemma 1 block j loses at least (1/8)x^{-2}φ_j²x²/(72n) = φ_j²/(576n).
Further g(1/2) ≤ 2 + 4 log_+(1/(4π_min)) ≤ 2 + 8 log n ≤ 11 log n. So the expected sum of φ_j² over the blocks that start before consensus is at most 6336 n log n.
Markov's inequality gives probability at most 1/4 for two opinions when the sum is at least 25344 n log n, and the merging step gives at most 1/2 in general. ∎

## 4. Proof of Theorem 3

Idea: 0 and 1 meet only at light vertices of total mass of order φ. Their opinions fluctuate without drift, and only once in about n steps do they become one-sided and have to be refilled from heavy vertices. The volume then does a walk with steps φ, one per n time steps.

**Vertices.** H heavy vertices of degree D = 2⌊H/5⌋ and H light vertices of degree d. So 0.395H ≤ D ≤ 0.4H. H_i, L_i are the heavy and light vertices with opinion i. Start: |H_0| = |L_0| = H/2. The strategy below is used while 0.45H ≤ |H_0| ≤ 0.55H. Let ρ be the first time this fails. Afterwards the last active graph is kept for ever.

**Graphs.** Edges from light vertices are spread evenly (round robin), so that degrees within a class differ by at most 1.
- *Normal*, if H/4 ≤ |L_0| ≤ 3H/4: e = dH/16 edges between L_0 and L_1, so at most d/4 per light vertex. All other edges of L_i go to H_i.
- *Reset*, if |L_0| < H/4: L_0 is joined only to H_0. Each vertex of L_1 has d/2 edges to H_0 and d/2 to H_1. If |L_0| > 3H/4, exchange the two opinions.
- *Idle*: L_i is joined only to H_i. No opinion can change.

Each H_i is completed inside by a graph with the missing degrees.
These exist: the missing degrees take at most two consecutive values, are below |H_i| - 1, and have even sum (D and e are even, 4 | d). A sequence with these properties is graphical.
H_i receives at most dH light edges, at most 2.23d + 1 per heavy vertex, so the inner degrees are at least 0.37H.

For general Δ, use an active graph (normal or reset) at multiples of Δ and the idle graph otherwise. Every interval of length Δ contains an active graph. It is enough to show that active graphs have conductance at least φ.

**Conductance.** A set of at most |H_i|/2 ≤ 0.275H vertices of H_i has at least 0.095H neighbours outside it at each of its vertices. So the inner graph of H_i has edge boundary at least (D/5) min(|S∩H_i|, |H_i∖S|).
Let 0 < Vol(S) ≤ m and δ = Σ_i min(|S∩H_i|, |H_i∖S|). Then cut(S) ≥ Dδ/5.
Let S' be S with each S∩H_i rounded to ∅ or H_i, whichever is nearer. Then cut(S') ≤ cut(S) + Dδ ≤ 6 cut(S).
- *S' without heavy vertices.* Every light vertex has at least d/2 edges to heavy ones, so Vol(S∩L) ≤ 2cut(S') ≤ 12cut(S) and Vol(S) ≤ 17 cut(S).
- *S' with all heavy vertices.* The same for S^c, and Vol(S) ≤ Vol(S^c).
- *S' containing exactly one H_i*, say H_0. Normal graph: call the light vertices in L_0∖S' and L_1∩S' wrong. Each has at least 3d/4 heavy edges in the cut and meets at most d/4 of the e edges, and the e edges without a wrong end are in the cut. So cut(S') ≥ e. Reset graph: each of the more than 3H/4 vertices of L_1 has d/2 edges in the cut, so cut(S') ≥ e again. Hence cut(S) ≥ e/6 = dH/96, while Vol(S) ≤ H(D+d)/2 ≤ 0.205H².

In all cases the conductance is at least min(1/17, d/(20H)) ≥ d/(40H) = φ.

**Number of resets.** Count active steps only. Let F = (|L_0|/H - 1/2)², so F = 0 at the start. In a normal step |L_0| has mean change 0 and variance at most H/4, so E F grows by at most 1/(4H).
In a reset with |L_0| = yH, y < 1/4, the mean of the new fraction is y + (1-y)/4. The mean change of F is at most (1/2-y)² - (1/4-3y/4)² = (1-y)(3-7y)/16 ≥ 15/256 downwards, up to 1/(4H). So F falls by at least 1/20 in expectation. As F ≥ 0, E[resets in T active steps] ≤ 20·T/(4H) = 5T/H.

**Variance of the volume.** π_heavy ≤ 1/H and π_light = d/(H(D+d)).
- Light vertices contribute at most Hπ_light²/4 ≤ 1.6 d²/H³ to the variance of M per active step.
- Heavy vertices are exposed only in resets, with Σ π(v)q_v ≤ ½(dH/2)/(H(D+d)) ≤ 0.64d/H. They contribute at most 0.64 d/H² per reset.

So E(M_{ρ∧T} - 1/2)² ≤ T(1.6d² + 3.2d)/H³ ≤ 2.4 T d²/H³. At time ρ, |M - 1/2| ≥ 0.05Hπ_heavy - Hπ_light/2 ≥ 0.036. Chebyshev gives P(ρ ≤ T) ≤ 1/2 for T ≤ 2.7·10^-4 H³/d².
With d = 40Hφ and n = 2H this covers T ≤ 8·10^-8 n/φ². Consensus is later than ρ. The first s steps contain at most s/Δ + 1 active steps. Since n/φ² ≥ 10^10, the extra step is covered by the slack between 2.7·10^-4/3200 > 8.4·10^-8 and 8·10^-8. This gives the claim for every Δ.

**Φ for Δ = 1.** Φ ≥ φ^1 ≥ φ. For the other side take S = H_0 ∪ L_0 at time 0.
Before the first reset no heavy vertex changes, and the edges of G_t leaving S have a light end, so φ^t(S) ≤ dH/(H(D+d)/2) ≤ 205φ.
By Doob's inequality a reset occurs within H/32 steps with probability at most 16/128 = 1/8. Otherwise φ^w(G)/w ≤ 205φ for w ≤ H/32, and for w > H/32, φ^w(G)/w ≤ 32/H ≤ 320φ as d ≥ 4. ∎

## 5. Proof of Theorem 4

Take a cubic bipartite simple expander on n vertices, with e(S,S^c) ≥ h|S| for |S| ≤ n/2 (these exist for arbitrarily large n). It is the union of three perfect matchings.
Use matching (i mod 3) in phase i, where each phase has ℓ steps. A window of length 3ℓ meets all three matchings, and one of them has at least h|S|/3 edges leaving S, so φ^{3ℓ} ≥ h/3.
By duality, trace the opinions at time jℓ back from two independent uniform vertices, with independent walks until they meet. Each walk is uniform at all times. Within a phase a walk stays in one pair of the matching, so the walks can meet in that phase only if they are in the same pair at its start, which has probability 2/n.
So they meet within j phases with probability at most 2j/n. If not, two different initial opinions are alive. Take j = ⌊n/4⌋. ∎

## 6. What check.py covers
- (a, b) Exact on all 2^n states for 264 random windows, 4 to 7 vertices, 259 irregular: the drop of g, E[blocks] ≤ 8g, bound (5), both bounds of Theorem 1. Oblivious windows only.
- (c) The graphs of Section 4 for H = 400, d = 4: degrees, simplicity, which vertices are exposed, and conductance on eigenvector sweeps, perturbed opinion cuts and random sets (not all sets).
- (d) A count model of the adaptive strategy (average exposures): exit time·(d/D)²/H stays between 0.042 and 0.060 over four (H,d), and there are about 0.95/H resets per step (bound 5/H).
- (e) The meeting bound 2j/n of Theorem 4, exact for n = 32.
