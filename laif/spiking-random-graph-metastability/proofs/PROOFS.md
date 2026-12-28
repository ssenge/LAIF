# Proofs: memoryless extinction of a spiking network on a random graph

## 0. Model and conventions

The model is the one of [1], Sections 3.3 and 4.1 (arXiv:2607.05652). There φ(u) = 1_{u>0}, total leakage at rate γ > 0, weights w_{i→j} = 1 along edges and 0 otherwise, w_{i→i} = 0. Extinction is the all-zero state: τ = inf{t : no neuron is active}; the metastable region of [1] is all other states. Only the active set matters. An active neuron spikes at rate 1 (it becomes inactive, all its neighbours become active) and leaks at rate γ (it becomes inactive).

**Graph.** [1] names Erdős-Rényi graphs in Section 5 and fixes neither orientation nor scaling of p. We take the undirected G(N, p), p = p_N, unit weights. Remark 9 treats the directed one.

**Notation.** d = Np ≤ N; s = 1/(1+γ), v = γ/(1+γ) = 1 − s, Λ = log(1/v) = log((1+γ)/γ). N(i) = neighbours of i, N(S) = union over S. Each neuron has an independent ring clock of rate 1+γ = 1/s; each ring is a *spike ring* with probability s, a *leak ring* with probability v. A ring at an inactive neuron does nothing. ξ^A is the process from the active set A, all built from the same clocks, and τ^A its extinction time; V is the full set. So A ⊂ B gives ξ^A ⊂ ξ^B, and ξ^{A∪B} = ξ^A ∪ ξ^B. γ is fixed. C, c > 0 are constants depending on γ only. "Whp" refers to the graph and means: with probability tending to 1 as N → ∞, for each fixed sequence p_N; P, E without comment are for the dynamics on a fixed graph.

## 1. Theorems

There is D = D(γ) such that the following holds for every sequence p_N with **D ≤ N p_N ≤ N**. Whp the graph has a set H ("core", Lemma 1) with |V∖H| ≤ N e^{−d/12}, and H = V if d ≥ 12 log N. Put h = s ⌈(log N)³⌉ ⌈e^{C1 |V∖H|}⌉, C1 = 1 + Λ, and π_A = P(τ^A > 2h).

**Theorem 1 (growth rate).** On every graph with N ≥ 2 vertices, max_A E τ^A = E τ^V ≤ 4 s (log N) ((1+γ)/γ)^N. Whp, for N large,

 | log E τ^V − N log((1+γ)/γ) | ≤ C N (log d)² / d,

and P(τ^V ≤ e^{−C N (log d)²/d} ((1+γ)/γ)^N) → 0. (The bound P(τ^V ≤ ...) uses C (log d)²/d < Λ, which holds for D large.) So (1/N) log E τ^V → log((1+γ)/γ) as soon as N p_N → ∞, at any speed; for bounded N p_N ≥ D it is within C (log d)²/d of it. For p fixed the error is C_p (log N)² in log E τ.

**Theorem 2 (exponential law, all initial states).** Whp, uniformly over nonempty A and t ≥ 2h/E τ^V:

 | P(τ^A > t E τ^V) − π_A e^{−t} | → 0, and E τ^A / E τ^V = π_A + o(1) uniformly in A.

Hence τ^A/E τ^A → Exp(1) whenever π_{A_N} → 1. If π_{A_N} → π in (0,1), then τ^A/E τ^A tends to (1−π) δ_0 + π Exp(mean 1/π), which is not exponential.

**Theorem 3 (which initial states).** Whp, for all A: 1 − π_A ≤ C e^{−c |A∩H|} + o(1). So |A_N ∩ H| → ∞ suffices, in particular |A_N| ≥ 2N e^{−d/12} with |A_N| → ∞. Also 1 − π_A ≥ v^{|A|} − o(1), so |A_N| → ∞ is necessary for an exponential limit of τ^A/E τ^A at every d ≥ D. If d ≥ 12 log N, then π_A = 1 − v^{|A|} + o(1) uniformly in A ≠ ∅, so

 **τ^{A_N}/E τ^{A_N} → Exp(1) if and only if |A_N| → ∞.**

**Theorem 4 (thermalization).** Whp: let μ_N be the law of ξ^V_{2h}, and h ≪ R_N ≪ E τ^V. For all functions f_N on states with |f_N| ≤ 1, all A_N with π_{A_N} → 1, and every ε' > 0,

 sup_{t≥0} P( |(1/R_N) ∫_t^{t+R_N} f_N(ξ^A_u) du − μ_N(f_N)| > ε', τ^A > t ) → 0.

For d ≥ 12 log N, h = s⌈(log N)³⌉ is polylogarithmic (then V∖H is empty). The theorem is about one time window at a time, not about all windows up to extinction at once. When d → ∞ the density of active neurons under μ_N tends to 1.

The range includes graphs with d < log N, which are disconnected with isolated vertices.

## 2. Proofs

Fix ε, θ0 and the other constants, all depending on γ only: θ0 = 1/(4(2+γ)), ε = θ0/2 ≤ 1/16, M = 24(1+γ), x = 4e(M+1), c1 = x^{−3/2}(2e)^{−1/2}, α = c1/(M+1) (so α < 1/100 and α < θ0), η = 16 (log d)/d. D is taken large enough for the finitely many conditions marked (D).

### Lemma 1 (graph). Whp all of the following hold.

(G1) There is H ⊂ V with |V∖H| ≤ N e^{−d/12} such that each i in H has at least d/4 neighbours in H. If d ≥ 12 log N, H = V.
(G2) If S ⊂ H, 1 ≤ |S| ≤ αN, then |N(S) ∩ H ∖ S| ≥ M|S|.
(G3) If S, W are disjoint with |S||W|p ≥ 2N, there is an edge between them. So for |S| ≥ aN, fewer than 2N/(ad) + 1 vertices outside S have no neighbour in S.
(G4) If |S| ≥ ηN, then at most 2ηN vertices j of V (in S or not) have N(j) ∩ S = ∅.

*Proof.* (G1) Remove vertices with fewer than d/4 neighbours among the remaining ones, as long as there are any; H is what remains. Put r = max(1, ⌈N e^{−d/12}⌉). If r vertices or more are removed, let R be the first r. Counting each edge at its first removed end, fewer than rd/4 edges touch R. The number of pairs that touch R is r(N−r) + r(r−1)/2 ≥ 0.7 rN for N large and r ≤ N/2 (D), so the mean number of edges is at least 0.7rd, and the Chernoff bound P(X ≤ yμ) ≤ e^{−μ(1−y+y log y)} with y = 1/2.8 gives at most e^{−0.19 rd} ≤ e^{−rd/6}. There are at most (eN/r)^r ≤ e^{r(1 + min(log N, d/12))} sets R. The union bound is at most e^{−r(d/12 − 1)}. This tends to 0: if d stays bounded, r → ∞; if d → ∞, d/12 − 1 → ∞ (subsequences cover the mixed case). So fewer than r vertices are removed, that is at most N e^{−d/12}, and none if r = 1, which is the case for d ≥ 12 log N.

(G2) Claim: whp every T with 1 ≤ |T| = t ≤ c1 N spans fewer than t a edges, a = d/(8(M+1)) ≥ 3 (D). With at most t²/2 pairs and P(X ≥ k) ≤ (e·mean/k)^k for k ≥ mean, the union bound is Σ_t (eN/t)^t (e t² p/(2ta))^{ta} = Σ_t [ (eN/t)(x t/N)^a ]^t. Here x t/N ≤ x c1 ≤ 1/e, so a may be replaced by 3, and the bracket is at most e x³ (t/N)² ≤ 1/2 by the choice of c1. The terms t ≤ √N sum to O(1/N), the others to at most 2^{1−√N}. If (G2) fails for S, put T = S ∪ (N(S)∩H). Then |T| < (M+1)|S| ≤ c1 N, and T contains all H-neighbours of S, so it spans at least |S|(d/4)/2 ≥ |T| a edges, a contradiction.

(G3) At most 3^N pairs, each without edge with probability at most e^{−2N}; 3/e² < 1.

(G4) The set J(S) = {j : N(j)∩S = ∅} decreases in S, so let |S| = s0 = ⌈ηN⌉. Let w = ⌈ηN/2⌉. Note ηN ≥ 16 log N, η ≤ 1/2 (D). *Outside S:* if |J∖S| ≥ w there are disjoint S, W with |W| = w and no edge between. Union bound exponent: s0 log(eN/s0) + w log(eN/w) ≤ 1.75 ηN log d, as 2e/η ≤ d. Against it p s0 w ≥ dη²N/2 = 8 ηN log d. *Inside S:* if |J∩S| ≥ w take I ⊂ J∩S with |I| = w; there is no edge between I and S∖I, and |S∖I| ≥ ηN/2 − 1 ≥ (3/8)ηN. Union exponent at most s0 log(8e/(3η)) ≤ 1.125 ηN log d, against p w |S∖I| ≥ (3/16) d η² N = 3 ηN log d. Since ηN → ∞, both fail whp, and |J| ≤ 2w ≤ ηN + 2 ≤ 2ηN. ∎

From here on the graph is fixed and satisfies Lemma 1.

### Lemma 2 (duality).

Let F_i(A) be the spike map: F_i(A) = (A∖i) ∪ N(i) if i in A, else A. Then F_i(A) ∩ B ≠ ∅ iff [(A∖i)∩B ≠ ∅, or i in A and N(i)∩B ≠ ∅] iff A ∩ F̂_i(B) ≠ ∅, where F̂_i(B) = (B∖i) ∪ {i : N(i)∩B ≠ ∅}. A leak removes i in both. So let ζ^B be the *dual process*: at a leak ring of i, i leaves; at a spike ring of i, i is present afterwards iff N(i) meets the current set. Reading the clocks on [0,t] backwards,

 (2.1) ξ^A_t ∩ B ≠ ∅ iff A ∩ ζ^{B,(t)}_t ≠ ∅, and P(τ^V > t) = P(ζ^V_t ≠ ∅).

More precisely ξ^A_t ∩ B ≠ ∅ iff ξ^A_{u} ∩ ζ^{B,(t)}_{t−u} ≠ ∅ for any u in [0,t]. Both processes are monotone and ∅ is absorbing for both. ∎

Time is cut into slots of length s; in a slot a neuron has no ring with probability e^{−1}, and exactly one ring, a spike ring, with probability s e^{−1}.

### Lemma 3 (growth from few). Let m = |ξ_0 ∩ H| with 1 ≤ m ≤ αN. With probability at least 1 − 2e^{−sm/1000}, |ξ_s ∩ H| ≥ 2m. The same holds for ζ. If m = 1 or more, then with probability at least s/100, ξ (or ζ) reaches size at least αN at a multiple of s within s(log2 N + 3); for general m this has probability at least 1 − C e^{−sm/1000}.

*Proof.* Let S = ξ_0 ∩ H. *Forward.* Let S' ⊂ S be the neurons with a ring in the slot whose first ring is a spike ring; probability s(1 − 1/e) ≥ 0.63 s each, independent. They are active until that ring, so they do spike. By Chernoff |S'| ≥ sm/2 except with probability e^{−0.013 sm}. Then W = N(S')∩H∖S has |W| ≥ M s m/2 − m = 11m (use a subset of S' of size ⌈sm/2⌉) by (G2). S' depends on the clocks in S only, so the neurons of W are independent of it; those with no ring in the slot are active at time s, since they are activated at some time and nothing deactivates them. Their number is at least |W|/3 ≥ 2m except with probability e^{−0.0016|W|}. *Dual.* Let S' be the neurons of S without a ring: |S'| ≥ m/3 except with probability e^{−0.0016 m}. They are present during the whole slot. Then |W| ≥ Mm/3 − m ≥ (7/s) m. A neuron of W with exactly one ring, a spike ring, is present at time s; at least s|W|/3 ≥ 2m such neurons except with probability e^{−0.0016 s|W|}. This proves the first claim. Iterating until the size is at least αN (at most log2 N + 1 slots), the failure probability is at most Σ_j 2e^{−s m 2^j/1000} ≤ C e^{−sm/1000}.

For the constant probability start from one i in H. *Forward:* its first ring is in the slot and is a spike ring with probability ≥ 0.63 s; W = N(i)∩H has at least d/4 members, of which at least d/12 have no ring with probability at least 1/2 (D). *Dual:* i has no ring (probability 1/e), and at least s d/12 of W have exactly one ring, a spike, with probability at least 1/2 (D). From then on the failure probability is at most C e^{−s² d/12000} ≤ 1/2 (D). The product is at least s/100. Put c3 = s²/1000 ≤ (s/100)(s e^{−2}), which leaves room for one extra step in Lemma 5. ∎

### Lemma 4 (large stays large). Let δ = s/k, k = ⌈4/ε⌉. There is c > 0 such that for N large

(i) if |ξ_0| ≥ αN, then |ξ_δ| ≥ (1−ε)N with probability at least 1 − e^{−cN};
(ii) if |ζ_0| ≥ αN, then |ζ_s| ≥ θ0 N with probability at least 1 − e^{−cN}.

*Proof.* (i) Let S ⊂ ξ_0, |S| = ⌈αN⌉, and S' the members whose first ring falls in [0,δ] and is a spike; each has probability s(1 − e^{−1/k}) ≥ sε/5. So |S'| ≥ αsεN/10 up to probability e^{−cN}. By (G3) at most 20N/(αsεd) + 1 ≤ εN/4 (D) neurons outside S' have no neighbour in S'. The number of neurons with a ring in [0,δ] is at most εN/2 up to e^{−cN}, since the mean is at most N/k ≤ εN/4. Any other neuron has a neighbour that spikes in [0,δ] and has no ring, so it is active at δ. Inactive at δ: at most 3εN/4.
(ii) Let S ⊂ ζ_0, |S| = ⌈αN⌉, S' the members without a ring in the slot, |S'| ≥ αN/3 up to e^{−cN}. By (G3) at least N − αN − 6N/(αd) − 2 ≥ 0.98N (D) neurons outside S have a neighbour in S'. (The set of these depends on the clocks in S only.) At least s/3 · 0.98N of them have exactly one ring, a spike, up to e^{−cN}, and these are present at time s. As 0.32/(1+γ) ≥ 0.25/(2+γ) = θ0, done. ∎

As (1−ε) and θ0 are at least α, Lemma 4 can be iterated: starting from size at least αN, for every T, with probability at least 1 − (T/δ + 1)e^{−cN}, |ξ| ≥ (1−ε)N at all positive multiples of δ up to T, and no extinction occurs up to T; the same for ζ with θ0 N and multiples of s. Note that h is a multiple of s and of δ.

### Lemma 5 (dichotomy). κ1 := sup_A P(ξ^A_h ≠ ∅, |ξ^A_h| < (1−ε)N) + sup_B P(ζ^B_h ≠ ∅, |ζ^B_h| < θ0N) satisfies N κ1 → 0.

*Proof.* Claim: from every nonempty state, with probability at least c3 e^{−C1|V∖H|} the process is empty or of size at least αN at some multiple of s within u = s(log2 N + 4). *Forward:* if ξ_0 meets H use Lemma 3. Otherwise ξ_0 ⊂ V∖H, and with probability at least ((1−1/e)v)^{|V∖H|} ≥ e^{−C1|V∖H|} each active neuron has a ring in the slot and its first ring is a leak: then no spike ever occurs and the state is empty. *Dual:* if ζ_0 meets H use Lemma 3. If not, but some i in ζ_0 has a neighbour j in H, then with probability s e^{−2} i has no ring and j exactly one, a spike; so j is present after one slot, and Lemma 3 applies. If ζ_0 ∪ N(ζ_0) ⊂ V∖H, then with probability (v/e)^{|V∖H|} = e^{−C1|V∖H|} every neuron of V∖H has exactly one ring in the slot, a leak. Then no neuron of V∖H joins; a neuron of H could only join next to a member of the current set, which is a subset of ζ_0, and it has no such neighbour. So the state is empty after the slot.

By the Markov property at multiples of u rounded up to slots, the probability of neither event before h − s is at most (1 − c3 e^{−C1|V∖H|})^{⌊(h−2s)/(u+s)⌋} ≤ exp(−c (log N)²). After reaching size αN, Lemma 4 gives the stated size at time h with error at most (h/δ + 1)e^{−cN}. Now h ≤ C(log N)³ exp(C1 N e^{−d/12}), and C1 e^{−d/12} ≤ c/2 (D). So κ1 ≤ e^{−c(log N)²} + e^{−cN/3}. ∎

### Lemma 6 (coupling). κ := sup_A P(ξ^A_{2h} ≠ ∅, ξ^A_{2h} ≠ ξ^V_{2h}) ≤ (N+1) κ1 → 0.

*Proof.* Suppose x is in ξ^V_{2h} but not in ξ^A_{2h}, and ξ^A_{2h} ≠ ∅. Let ζ be the dual from {x} started at time 2h. By (2.1), ζ_{2h} ≠ ∅, hence ζ_h ≠ ∅, and ξ^A_h ∩ ζ_h = ∅. As ξ^A_h ≠ ∅, apart from probability κ1 (once) and κ1 (for each x), |ξ^A_h| ≥ (1−ε)N and |ζ_h| ≥ θ0N. As θ0 > ε, the two sets meet, a contradiction. ∎

### Lemma 7 (supermartingale for ζ).

Let ρ' = (1+γ)ρ, ρ in (0,1), a = v(1−ρ), b = v + sρ, M_t = a^{|ζ_t|} b^{N−|ζ_t|}. Let e1 and e0 be the numbers of i in ζ and of i not in ζ with N(i)∩ζ = ∅. Then (∂_t + L) M = (e1 ρ/a + e0 ρ/b) M.

*Proof.* a' = −γρ and b' = ρ (as v(1+γ) = γ, s(1+γ) = 1), and b − a = ρ. With n = |ζ|, members leave at total rate γn + e1 and others join at total rate N − n − e0. So LM/M = (γn + e1)ρ/a − (N − n − e0)ρ/b, while ∂_t M/M = −nγρ/a + (N−n)ρ/b. Add. ∎

(M is the probability that independent two-state neurons are all absent at the time when ρ = 1.)

### Proof of Theorem 1

*Upper bound.* Let u = s log N. From any state, with probability at least (v(1 − 1/N))^N ≥ v^N/4 every active neuron has a ring within u and its first ring is a leak. Then no spike occurs and the state is empty at u. So τ ≤ u·Geometric(v^N/4). This needs no property of the graph.

*Lower bound.* Let ζ = ζ^V, σ the first time with |ζ| ≤ ηN. Cut time into intervals of length sη. Take one, I = [t1, t2], and let ρ solve ρ' = (1+γ)ρ with ρ(t2) = 1 − η. On I, 1 − η ≥ ρ ≥ (1−η)e^{−η} ≥ 1 − 2η. Start M at t0 = the time where ρ = η, if this is ≥ 0, otherwise at t0 = 0. In the first case M_{t0} ≤ b^N = (v + sη)^N ≤ v^N e^{ηN/γ}; in the second ζ = V and M_0 = a^N ≤ v^N. Before σ, |ζ| > ηN, so e0 + e1 ≤ 2ηN by (G4), and as a < b the drift is at most 2ηN ρ/(v(1−ρ)) M. Since ∫ ρ/(1−ρ) dt = s ∫ dρ/(1−ρ) ≤ s log(1/η), the process M_{t∧σ} exp(−∫_{t0}^{t∧σ} drift rate) is a supermartingale on {σ ≥ t0} and the exponential loses at most a factor e^{(2ηN/γ) log(1/η)}. If σ is in I, then at σ: |ζ| ≤ ηN, a ≥ vη, b = 1 − s(1−ρ) ≥ 1 − 2sη ≥ e^{−4η} (D), so M_σ ≥ (vη)^{ηN} e^{−4ηN}. Hence

 P(σ ∈ I) ≤ v^N exp( C ηN log(1/η) ),

where t0 ≤ t1 because ρ ≥ 1 − 2η > η on I (D). Summing, P(σ ≤ T) ≤ (T/(sη) + 1) v^N e^{CηN log(1/η)}. By (2.1), τ^V has the law of the extinction time of ζ^V, which is at least σ. Here η log(1/η) ≤ 16(log d)²/d, and log(1/η) ≤ ηN log(1/η). Choosing T = v^{−N} e^{−C' N (log d)²/d} with C' large gives P(τ^V ≤ T) → 0 (N(log d)²/d ≥ (log N)² for d ≥ e², which tends to ∞ and also absorbs the log log N of the upper bound), so E τ^V ≥ T/2. ∎

### Proof of Theorem 2

Write τ = τ^V, G(t) = P(τ > t). It is continuous, strictly decreasing, and G(s'+t) ≤ G(s')G(t) by monotonicity. Lemma 4 from the full state gives P(τ ≤ 4h) → 0.

*Short windows.* ω := sup_r (G(r) − G(r+2h)) → 0. For r ≤ h use P(τ ≤ 3h) → 0. For r > h, by Lemma 5 from time r−h, the state at r is empty or of size ≥ (1−ε)N up to κ1; in the second case extinction within 2h has probability at most (2h/δ + 1)e^{−cN} → 0.

*Product.* For t ≥ 2h and a state B, P(τ^B > t) ≥ G(t) − P(ξ^B_{2h} = ∅) − κ by Lemma 6. Taking B = ξ^V_r, G(r+t) ≥ G(r)G(t) − κ − P(r < τ ≤ r+2h) ≥ G(r)G(t) − κ − ω. For t < 2h, G(r+t) ≥ G(r+2h) ≥ G(r)G(t) − ω. So |G(r+t) − G(r)G(t)| ≤ κ + ω → 0 uniformly.

*Limit.* Let G(β) = 1/e. For fixed n, G(β/n)^n → 1/e, so G(jβ/n) → e^{−j/n}, and by monotonicity G(tβ) → e^{−t} uniformly in t. As G(jβ) ≤ e^{−j}, τ/β is uniformly integrable and E τ/β → 1. So G(tEτ) → e^{−t} uniformly.

*Other A.* For t ≥ 2h: P(τ^A > t) = P(τ^A > 2h, τ^V > t) + O(κ) by Lemma 6. By the Markov property at 2h this is E[1{τ^A > 2h} P(τ^{ξ^A_{2h}} > t − 2h)] too. By Lemma 5 at time h and Lemma 4, up to κ1 + (h/δ+1)e^{−cN} the state ξ^A_{2h}, if nonempty, is some B with |B| ≥ (1−ε)N; for such B, P(τ^B ≤ 2h) = o(1), so by Lemma 6 (and the short windows for times below 2h) P(τ^B > r) = G(r) + o(1) uniformly in r. Thus P(τ^A > t) = π_A G(t − 2h) + o(1) = π_A G(t) + o(1). As τ^A ≤ τ^V, uniform integrability gives E τ^A/E τ^V = π_A + o(1). (h/E τ^V → 0 since P(τ ≤ 4h) → 0 and G(tβ) → e^{−t}.) If π_A → 1 the law is Exp(1). If π_A → π in (0,1) it is the stated mixture. ∎

### Proof of Theorem 3

By Lemma 3, from m = |A∩H| the size αN is reached within time s(log2 N + 3) < h with probability at least 1 − Ce^{−sm/1000} (if m > αN this is immediate), and then the process lives until 2h by Lemma 4. This is the first claim.

In ξ^A until the first spike only leaks occur, and each active neuron leaks before it spikes with probability v, independently. So with probability exactly v^{|A|} no spike ever occurs, and then the process is empty at 2h except with probability at most N e^{−2h/s} → 0 (some neuron of A without a ring). This gives 1 − π_A ≥ v^{|A|} − o(1), on every graph. Now let H = V. Apart from the event just described there is a first spike, at i say. If it comes after time 2h the process is alive at 2h. If not, just after it all of N(i) is active, at least d/4 → ∞ neurons, and by the first part (strong Markov property) the process lives another 2h with probability 1 − o(1). So π_A = 1 − v^{|A|} + o(1). For |A_N| → ∞ this tends to 1. Otherwise |A_N| = k ≥ 1 along a subsequence, and π → 1 − v^k in (0,1), not exponential by Theorem 2. ∎

### Proof of Theorem 4

Let g = f − μ_N(f), |g| ≤ 2, and Y the time average of g(ξ^A) over [t, t+R]. Then E[Y²; τ^A > t] = (2/R²) ∫∫_{t<r<u<t+R} E[1{τ^A>t} g(ξ_r) g(ξ_u)]. Pairs with u − r < 2h contribute at most 16h/R → 0. If u − r ≥ 2h, let ξ' be the copy restarted from V at time u − 2h with the same clocks. ξ'_u has law μ_N and is independent of the past of u − 2h ≥ r, so E[1{τ^A>t} g(ξ_r) g(ξ'_u)] = 0. By Lemma 6 from time u − 2h, ξ_u = ξ'_u except on an event of probability at most κ or on {τ^A ≤ u}. So the term is at most 8(κ + P(t < τ^A ≤ t+R)). By Theorem 2, P(t < τ^A ≤ t+R) ≤ 1 − π_A + sup_r (G(r) − G(r+R)) + o(1) → 0, as R ≪ E τ^V. Hence E[Y²; τ^A > t] → 0 uniformly in t; use Chebyshev. ∎

**Remark 9 (directed graph).** For independent arcs i→j with probability p, N(i) is the out-neighbourhood in the maps F_i, F̂_i. Forward growth uses out-neighbours, the dual uses in-neighbours N^−(S) in Lemmas 3 to 5. Lemma 1 holds for each direction with its own core: H⁺ (at least d/4 out-neighbours inside H⁺) for ξ and H⁻ (in-neighbours) for ζ. In (G1) count only the arcs from R to V∖R and those from a removed vertex to vertices removed later. In (G2) there are at most t² ordered pairs and T has at least |S|d/4 arcs, so the ratio is unchanged. (G3) and (G4) are used per direction with the same union bounds. In h replace |V∖H| by max(|V∖H⁺|, |V∖H⁻|). The theorems then hold with H⁺ in Theorem 3.
