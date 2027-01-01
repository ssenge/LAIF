# Zero-temperature Glauber dynamics on one-dimensional quasi-transitive graphs: all densities

The model is that of [1] in the [README](../README.md).

## Statement

G = (Z, E) is connected, has finite maximum degree and is invariant under x -> x+L. K is the largest edge length. Initial spins are i.i.d. with P(+1) = p; flip rates are 0, 1/2, 1 as the energy rises, stays, falls.

**Theorem.** Let G have the shrink property and let p be in (0,1). Almost surely, for every finite W in Z, the set W is entirely -1 at arbitrarily late times and entirely +1 at arbitrarily late times. In particular every vertex flips infinitely often (Type I).

**Corollary.** For every p in (0,1): Type I holds if and only if G has the shrink property. (Without it there is a finite stable set; it starts all +1 with positive probability and then never changes.)

## 0. Construction and conventions

Each vertex carries an independent rate-1 Poisson clock with fair coins. At a ring, v takes the strict majority value of its neighbours; at a tie it takes the value of the coin. This gives the stated rates. The update is monotone in the configuration, so configurations driven by the same clocks and coins stay ordered (**attractivity**). Below, "minus set" means the set of -1 sites, and larger initial minus sets give larger minus sets. C denotes constants depending only on G (and on the fixed choices D, l below), never on M0, Q, x, y, m, H.

**Connectivity constant r.** For each u in [0,L) fix a path from u to u+1. By periodicity there is r such that for all u, the sites u, u+1 are joined by a path inside [u-r, u+1+r].

An **icut** is a partition (S,T) of Z into infinite sets with finitely many cut edges. By the constant r, S and T are constant near each end, so one of them contains a neighbourhood of -infinity and the other one of +infinity. Let c0 >= 1 be the least number of cut edges of an icut; **minimal** means c0 cut edges. S is the minus set. If S contains -infinity the icut is a **right interface** (it is the right end of a minus block), otherwise a **left interface**.

## 1. Minimal icuts have bounded width

**Lemma 1.** There is w0 such that for every minimal right interface (S,T), with a = min T and b = max S, we have b - a <= w0. The same holds for left interfaces.

*Proof.* Let q = 2r+2K+2, and let I be an interval of q + 1 integers inside (a,b). Suppose no cut edge has both ends in I. Let I' be I with r sites removed at each end. Two consecutive sites of I' are joined by a path inside I, so the spin is constant on I'. |I'| >= 2K+3 > K, so no edge jumps over I'.

If I' is minus, put S1 = S together with all sites left of I'. Edges with an end to the left of I' have their other end left of I' or in I', so they are not cut by S1; all other edges keep their status. Thus the cut edges of S1 are among those of S. A path from a to the first site of I', made of the paths for consecutive sites, stays left of or within I (beyond the first site of I' it goes at most r sites). Truncate it at its first visit to I' (it cannot jump over I'). It starts in T and ends in S, so it contains a cut edge with both ends left of or in I' and at least one end left of I'. This edge is not cut by S1, so S1 is an icut with fewer than c0 edges, a contradiction. If I' is plus, remove from S all sites right of I' and argue the same way with b.

So each such I contains a cut edge with both ends in I. Disjoint intervals I give distinct edges, so (a,b) contains at most c0 disjoint ones and b - a <= (c0+1)(q+1)+2. Left interfaces: reflect. QED

Hence, modulo translation by L, there are finitely many minimal icuts. For a right interface let
V = |S ∩ [1,∞)| - |T ∩ (-∞,0]|, and for a left interface let U = |T ∩ [1,∞)| - |S ∩ (-∞,0]|.
A sharp interface at n (last site of the left part is n) has value n. By Lemma 1 there is w1 such that a right interface is all minus on (-∞, V-w1) and all plus on (V+w1, ∞), and a left interface is all plus on (-∞, U-w1) and all minus on (U+w1, ∞). Translation by L adds L to U and V.

## 2. Interfaces can always move both ways

**Lemma 2.** Let G have the shrink property. Every minimal icut (S,T) has a vertex v in T with deg_S(v) = deg_T(v), and a vertex v in S with deg_S(v) = deg_T(v).

*Proof.* Moving v from T to S changes the number of cut edges by deg_T(v) - deg_S(v), which is >= 0 by minimality. By reflection and by exchanging the names S and T, it suffices to find v in T when S contains -infinity. Suppose ξ = (S,T) has no such v, so deg_S(v) < deg_T(v) for all v in T. Starting from ξ, move tie vertices from S to T one at a time as long as possible. Each icut met is minimal.

*Case 1: this never stops.* By finiteness modulo L there are two icuts in the sequence, ζ and later ζ - kL with k >= 1. Reversing the moves between them leads from ζ - kL to ζ by moving tie vertices from T to S. Repeating the translated moves gives an infinite sequence from ζ that only enlarges S and has V -> ∞. Translate its start far to the left, so that its minus set S_0 lies in S, and let S_0 ⊂ S_1 ⊂ ... be the sequence. Since V -> ∞ and the width is bounded, some S_i is not contained in S. Take the first such i, and let v be the vertex added. Then v is in T, S_{i-1} ⊂ S, and deg_S(v) >= deg_{S_{i-1}}(v) = deg(v)/2. This contradicts the assumption on ξ.

*Case 2: it stops* at a minimal icut ξ' = (S',T') with deg_{T'}(v) < deg_{S'}(v) for all v in S'. For k large let F = T ∩ (S'+kL). This is finite and nonempty, and the transition zones of ξ and ξ'+kL are farther than 2K apart. Each v in F then has all its T-neighbours in F, or all its (S'+kL)-neighbours in F. In both cases v has strictly more neighbours in F than outside. So F violates the shrink property. QED

Consequently from every minimal right interface there is an infinite sequence of tie moves, each raising V by 1, and one lowering V by 1 each time. The same holds for left interfaces and U.

## 3. One interface is a martingale up to a bounded correction

Run the dynamics from a minimal right interface. A flip that lowers the number of cut edges would give an icut with fewer than c0 edges. So all flips are ties at rate 1/2, they keep the icut minimal, and each changes V by +1 or -1. Flip sites have a neighbour across the cut, so their number is bounded and they lie in [V-w1-K, V+w1+K].

**Lemma 3.** There is a bounded function g on minimal right interfaces, invariant under translation by L, such that V_t + g(ξ_t) is a martingale. The same holds for left interfaces and U.

*Proof.* Consider the finite chain on classes modulo L (parallel transitions are kept separately). The reverse of a tie flip is a tie flip at the same vertex with the same rate 1/2 and opposite change of V, so the generator Q is a symmetric matrix. The drift b(ξ) = (1/2) Σ (change of V) is a function of the class. Sum b over a communicating class of the quotient: the transitions pair up with their reverses, and the contributions cancel. So b is orthogonal to the kernel of Q, which consists of the functions constant on communicating classes. Q is symmetric, hence -b is in its range: Q g = -b. Rates are bounded, so V+g is a martingale, square integrable at each time. QED

Let G0 bound |g| for both types.

## 4. Killed seeds

Let D0 = 2w1+2K+1. Take a left interface η and a right interface ξ, both minimal, with n := V(ξ) - U(η) > D0. Let S(η,ξ) be the intersection of their minus sets, a finite set. A site v <= U+w1+K has all its neighbours at most U+w1+2K < V-w1, where ξ is all minus, so it sees the spins of η. Symmetrically, a site v >= V-w1-K sees the spins of ξ. All other sites are minus with only minus neighbours. So, **as long as n > D0, the dynamics started from minus set S(η,ξ) in a sea of plus is exactly the pair of interface dynamics**, with flip sites in disjoint regions.

Fix D with D >= D0, D >= 2G0+1, and D >= 2w1+1+D1, where D1 is chosen such that every interval of D1 integers contains a set S(η',ξ') with n' > D0 (possible by translation). Fix a pair (η0,ξ0) with n = l >= D+4G0+1, and let F0 = S(η0,ξ0). For x in LZ, the **seed at x** is the pair started from the translate by x, driven by the clocks and killed at
ζ = first time that n = D (n changes by ±1).
Up to time ζ it lies inside the true minus set if x+F0 is initially all minus, by attractivity.

Put A = U+g(η), B = V+g(ξ), w = B-A. Up to ζ, A and B are martingales which never jump at the same time, |w - n| <= 2G0, and w >= D - 2G0 >= 1.

**Lemma 4 (growth).** For H > l, P(n reaches H before ζ) >= 1/(H+2G0).

*Proof.* Let τ be the first time n is H or D. While D < n < H there are finitely many states modulo L, and by Lemma 2 from each there is a sequence of at most H flips that takes n to H; so τ is a.s. finite. w is bounded up to τ, so E w_τ = w_0 >= l-2G0 >= D+2G0+1. Also w_τ <= D+2G0 on {n_τ = D} and w_τ <= H+2G0 otherwise. Hence (H+2G0) P(n_τ = H) >= 1. QED

**Lemma 5 (displacement).** Start the killed pair from any state with n_0 > D. Let Δ be the supremum over t <= ζ of max(|U_t-U_0|, |V_t-V_0|). Then P(Δ >= m) <= C n_0/m for all m >= 1.

*Proof.* Assume m >= n_0 and m >= 4G0+1 (otherwise enlarge C; note n_0 >= 1). Let σ be the first time that |U-U_0| >= m or |V-V_0| >= m, or ζ if that is earlier. Up to σ, 0 <= w <= n_0+2m+2G0 <= Cm. So E w²_{t∧σ} <= Cm E w_{t∧σ} = Cm w_0 <= C m n_0. Since A and B are martingales with no common jumps, E w²_{t∧σ} - w_0² = E[w]_{t∧σ} = E[A]_{t∧σ} + E[B]_{t∧σ} = E(A_{t∧σ}-A_0)² + E(B_{t∧σ}-B_0)², where [·] is the quadratic variation. If the displacement reaches m by time t, one of the last two differences is at least m-2G0 >= m/2 in absolute value. By Chebyshev, P(displacement reaches m by time t) <= C m n_0/m². Let t -> ∞. QED

## 5. Seeds that touch the origin

Say a pair **touches** z if U <= z < V at some time before ζ. Let a_x = P(seed at x touches 0), for x in LZ. Let c1 bound |U_0-x| and |V_0-x| for the seed at x.

**(a) Upper bound.** To touch 0 from x, one of U, V must move by at least |x|-c1. By Lemma 5 (with n_0 = l), a_x <= C/|x| for x ≠ 0.

**(b) Lower bound for sums.** For M0 < Q: Σ_{x in LZ, M0<|x|<=Q} a_x >= (1/L) log Q - C(M0), with C(M0) depending on M0 but not on Q.
By translation the sum is the expected number of z in LZ with M0<|z|<=Q touched by the seed at 0. The set of touched integers is an interval I containing U_0, because [U,V) has more than one element and its ends move by single steps. If n reaches H then |I| >= H, so I ∩ [-Q,Q] has at least min(H, Q-c1) elements. For H <= Q-c1 it contains at least H/L - 1 multiples of L, at most 2M0+1 of them in [-M0,M0]. So the number is at least j as soon as n reaches H_j = L(j+2M0+2) with l < H_j <= Q-c1. By Lemma 4 the expectation is at least Σ_j 1/(H_j+2G0) over these j, which gives the claim.

**(c) Pairs.** There are M* >= 4 and d1 >= 4 such that for x, y in LZ with M* <= |x| <= |y| and d = |x-y| >= d1,
P(seeds x and y both touch 0) <= C/(d |x|).
*Proof.* Let m_x = floor(min(d,|x|)/4) and m_y = floor(min(d,|y|)/4), both >= 1. Let σ_x be the first time before ζ at which the displacement of seed x reaches m_x (∞ if there is none), and σ_y likewise. Until σ_x ∧ ζ seed x uses only clocks within distance m_x+c2 of x, and similarly for y. The ends move by single steps, so the displacement at σ_x is exactly m_x. If d1 > 4c2 these regions are disjoint, since m_x+m_y+2c2 <= d/2+2c2 < d. So {σ_x<∞} and {σ_y<∞} are independent, and by Lemma 5
P(σ_x<∞, σ_y<∞) <= C/(m_x m_y).
For M* large, |x|-c1-m_x >= |x|/2 and |x|-c1 > m_x, so seed x can touch 0 only if σ_x<∞ and only after further displacement at least |x|/2 from its position at σ_x. At σ_x its n is at most l+2m_x. The same holds for y. On {σ_x <= σ_y < ∞}, an event known at time σ_y, apply the strong Markov property at σ_y (for the filtration of all clocks) and Lemma 5 to seed y: the conditional probability that y touches 0 is at most C(l+2m_y)/|y| <= C m_y/|y|. On {σ_y < σ_x < ∞} do the same with x. Hence
P(both touch) <= C/(m_x m_y) · (m_x/|x| + m_y/|y|) = C/(m_y|x|) + C/(m_x|y|).
Here m_y >= c d because d <= 2|y|, so the first term is at most C/(d|x|). For the second: if d <= |x| then m_x >= c d and it is at most C/(d|y|) <= C/(d|x|). If d > |x| then m_x >= c|x| and it is at most C/(|x||y|) <= C/(d|x|), again by d <= 2|y|. QED

## 6. Second moment

Let M0 >= M* and let N be the number of x in LZ with M0<|x|<=Q such that x+F0 is initially all minus and the seed at x touches 0. Let κ = (1-p)^{|F0|} > 0. Initial spins and clocks are independent, so E N = κ Σ a_x >= (κ/L) log Q - C(M0).

For E N² drop the condition on the initial spins. The diagonal and the pairs with |x-y| < d1 contribute at most C Σ 1/|x| <= C(1+log Q), by (a). The other pairs contribute, by (c), at most 2 Σ_{x} (C/|x|) Σ_{y≠x, |y|<=Q} 1/|x-y| <= C(1+log Q)². So E N² <= C(1+log Q)² with C independent of M0. By Cauchy-Schwarz P(N >= 1) >= (E N)²/E N². Letting Q -> ∞,
**P(some initially minus seed with |x|>M0 touches 0) >= c' := κ²/(C L²) > 0 for every M0 >= M*.**
These events decrease in M0, so with probability at least c' infinitely many initially minus seeds touch 0.

For a fixed t, a.s. only finitely many seeds touch 0 before time t: the number of flips of a seed by time t is dominated by a Poisson variable of mean λt with λ = λ(G), and touching needs at least |x|-c1 flips; the probabilities are summable in x. So with probability at least c' there are initially minus seeds touching 0 at arbitrarily late times.

## 7. Conclusion

When a seed touches 0, we have U <= 0 < V and n > D. It is all minus on the integers strictly between U+w1 and V-w1; there are at least n-2w1-1 >= D1 of them, and some of them is within w1+1 of 0. So it contains a minus interval J of D1 integers inside [-D-2, D+2]. By attractivity J is in the true minus set. Let Γ be the event that at arbitrarily late times the true minus set contains an interval of D1 integers inside [-D-2, D+2]. Then P(Γ) >= c'.

Fix a finite W. Each of the finitely many possible J contains some S(η',ξ') with n' > D0. By Lemma 2 there is a finite sequence of tie flips that first raises V and then lowers U, so that n only grows, until the minus set contains W. Let Λ be a finite interval containing all minus sets of this sequence and all sites within distance K of them. With a probability δ > 0 (the minimum over the finitely many J), during one unit of time the clocks in Λ ring exactly at these sites in this order, each time with coin "minus", and no other clock in Λ rings. Sites outside Λ are plus with only plus neighbours throughout, so their rings change nothing. Since n > D0 along the whole sequence, each listed flip is a tie flip of the whole configuration (Section 4). Then the process started from S(η',ξ') in a sea of plus covers W within this unit of time, and by attractivity so does the true minus set. On Γ there are infinitely many stopping times, at least one unit apart, at which such a J exists. (T_1 is the first time at which such a J exists, and T_{k+1} the first such time >= T_k + 1. The covering event after T_k depends on the clocks in (T_k, T_k+1], is known at time T_{k+1}, and has conditional probability at least δ given the past of T_k.) By the conditional Borel-Cantelli lemma (Lévy), a.s. on Γ the set W is all minus at arbitrarily late times.

Let B be the event that every finite W is all minus at arbitrarily late times. There are countably many W, so P(B) >= P(Γ) >= c' > 0. B is invariant under translation by L and is a function of the initial spins, clocks and coins, which form an i.i.d. field. By ergodicity P(B) = 1.

The dynamics is symmetric under exchange of signs, which replaces p by 1-p in (0,1). So a.s. every finite W is also all plus at arbitrarily late times. Hence every vertex flips infinitely often. QED

## Remarks

- p enters only through κ > 0. No estimate on the density of either sign at late times is needed.
- The proof does not use convergence of interfaces to Brownian motion and does not need the interface chain modulo L to be irreducible.
- Seeds are killed at width D, so collapsing or splitting of small minus sets never has to be analysed.
- The proof gives no rate. The time between two visits of an all-minus window is not estimated.
