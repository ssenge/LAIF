# Vertex-transitive networks: EC against the mean commute time

Setting as in the [README](README.md), with the uniform stationary law: a finite connected network on a set V of n ≥ 2 states with jump rates q(x,y) = q(y,x) ≥ 0 for x ≠ y. π is the uniform law and H_x the hitting time of the state x. Walks start from all states, move independently, and move together once they have met. S_t is the set of occupied states, so S_0 = V, and C is the coalescence time. R(x,y) is the commute time and T its maximum. The network is *vertex-transitive* if for any two states some permutation of V preserves all rates and maps one to the other.

Let l_1, ..., l_(n-1) > 0 be the nonzero eigenvalues of -Q, and

&emsp;K = Σ_i 1/l_i = (1/(2n²)) Σ_(x,y) R(x,y),

half the mean commute time of two independent uniform states. Since R(x,x) = 0, K ≤ ½(1 - 1/n)·T. So EC ≤ K is at least as strong as the sharp inequality asked for in [1].

## 1. Results

**Theorem V.**

1. *Two blocks.* Let V consist of two blocks of m states each, with one rate α ≥ 0 between states of the same block and one rate β > 0 between states of different blocks. Then EC ≤ K. This contains the complete bipartite graphs with equal parts.
2. *Blocks of two states.* Let V consist of any number b ≥ 2 of blocks of two states, with rates α ≥ 0 and β > 0 as in part 1. Then EC ≤ K. With α = 0 this is the complete graph with the edges of a perfect matching removed.
3. *Few states.* EC ≤ K for all vertex-transitive networks with n ≤ 7. For n ≤ 4, and for every cycle with equal rates, EC = K. For n = 5 with states 0, ..., 4, rate r between x and x ± 1 and rate s between x and x ± 2 (mod 5), where r, s ≥ 0 are not both 0,

&emsp;K - EC = r s (r-s)² / (15 (r+s)(r² + 3rs + s²)(5r² + 11rs + 5s²)).

4. *Near the complete graph.* For every n ≥ 5 there is ε_n > 0 such that EC < K for all rates q = 1 + εA, where 0 < |ε| < ε_n and A is symmetric with zero diagonal, zero row sums and Σ_(x,y) A_xy² = 1. These networks need not be vertex-transitive.

For any number of blocks of any equal size, EC ≤ K is proved in [`BLOCKS.md`](BLOCKS.md) if 0 ≤ α ≤ β and β > 0. This contains all complete multipartite graphs with equal parts.

In all four parts EC ≤ ½(1 - 1/n)·T follows. Parts 1 to 3 rest on polynomial positivity checked in exact arithmetic (`sim/transitive/`), and part 4 on exact fractions for n ≤ 120.

**Theorem W.** In a vertex-transitive network the coalescence time of walks started from any k ≤ 4 different states has mean at most ½(1 - 1/k)·T, for every n.

**Proposition U.** If EC ≤ T/2 holds for all networks with uniform stationary law, of all sizes, then it holds for every finite irreducible reversible chain.

The inequality EC ≤ K was considered in [1], where K is written τ_0, with an example with 3 states and a non-uniform law for which it fails. Without symmetry it can also fail for the uniform law: for the states 0, 1, 2, 3 with q(0,1) = 200, q(0,2) = q(1,3) = 1, q(2,3) = 3 and all other rates 0, EC/K = 2020770733392/2016100652377 = 1.0023 (exact rational computation).

For every reversible chain EC ≤ 50K was proved in [1, Theorem 1.3]. To our knowledge the order of EC on vertex-transitive graphs was known, that is EC, the largest mean meeting time and the largest mean hitting time agree up to constant factors [2], as well as limit theorems for large networks on which a walk mixes fast compared with the meeting time [3].

## 2. An exact formula for K - EC

For a nonempty set U ⊂ V let T_U be its hitting time. For x not in U put

- u_U(x) = E_x T_U,
- ω_U(x) = the probability that a walk with uniform start hits x before U,
- r_U(x) = m(U+x)/u_U(x), where m(S) is the mean total time with S_t = S.

Here U+x is U with x added, and S-x is S without x. On U put u_U = 0.

**Lemma 1.** Suppose that the mean hitting time E_πH_x from the uniform law is the same for all x, as in every vertex-transitive network. Then

&emsp;K - EC = Σ_U ½ Σ_(x,y ∉ U) q(x,y) u_U(x) u_U(y) (ω_U(x) - ω_U(y)) (r_U(x) - r_U(y)), (1)

with the outer sum over all nonempty U ⊂ V.

Proof. The common value of E_πH_x is its mean over x, which is K. Let h(S) = E_πT_S, so h(V) = 0 and h({x}) = K, and let L be the generator of S_t. Then K = E ∫_0^C (Lh)(S_t) dt. By the strong Markov property h(U) - h(U+y) = ω_U(y) u_U(y), and both sides are 0 for y in U if we read U+y = U. A walk that jumps from x to y changes S to U+y with U = S-x. So

&emsp;Lh(S) = Σ_(x∈S) Σ_y q(x,y) [ω_U(x)u_U(x) - ω_U(y)u_U(y)], U = S-x.

For |S| ≥ 2 exactly one state of S is hit first, so 1 = Σ_(x∈S) ω_(S-x)(x). Also Σ_y q(x,y)(u_U(x) - u_U(y)) = 1 for x not in U. Hence 1 = Σ_(x∈S) Σ_y q(x,y) ω_U(x)(u_U(x) - u_U(y)), and

&emsp;Lh(S) - 1 = Σ_(x∈S) Σ_(y∉U) q(x,y) u_U(y) (ω_U(x) - ω_U(y)), U = S-x.

Multiply by m(S) and sum over all S with at least 2 elements. The left side gives K - EC. On the right the pairs (S,x) are the pairs (U,x) with x not in U, and m(U+x) = u_U(x) r_U(x). Exchanging x and y for fixed U and taking the mean of both forms gives (1). ∎

Let g_U(x,x) be the mean time at x of a walk that starts at x and stops in U. The mean time at x of a walk with uniform start that stops in U is ω_U(x)g_U(x,x), and by symmetry of the rates it is u_U(x)/n. So

&emsp;ω_U(x) = u_U(x)/(n g_U(x,x)). (2)

**The case n ≤ 4 and cycles.** Let the network be vertex-transitive. If U = {o}, then u_U(x) = R(x,o)/2 and g_U(x,x) = R(x,o)/n, so ω_U = ½ is constant outside U. If n - 2 states are in U, let x and y be the other two. All states have the same total jump rate, so u_U(x) = u_U(y) and g_U(x,x) = g_U(y,y), and ω_U(x) = ω_U(y). If |U| = n - 1, only one state is left. So for n ≤ 4 all terms of (1) are 0 and EC = K.

On a cycle with rate q between neighbours let x be at distance i from one end of a gap of length g between two consecutive states of U. Then u_U(x) = i(g-i)/(2q) and g_U(x,x) = i(g-i)/(qg), so ω_U(x) = g/(2n) is constant on each gap, and there are no jumps between different gaps outside U. So EC = K. ∎

## 3. Block networks

Let V consist of b ≥ 2 blocks of m states, n = bm. After a scaling of time β = 1 and α = 1 + g with g ≥ -1. For g = 0 the network is complete with equal rates, and all terms of (1) are 0 by symmetry. Let g ≠ 0. Such a network is vertex-transitive.

The *occupancy* of a set is the vector of the numbers of its states in the blocks. By symmetry m(S) depends only on the occupancy k = (k_1, ..., k_b) of S; we write m(k). Let e_i be the i-th unit vector, D_s = n + gs, which is positive for 0 ≤ s ≤ m, and

&emsp;W(k) = Π_i Π_(0≤s<k_i) 1/D_s, H(k) = m(k)/W(k).

Here H is a function of occupancies, not a hitting time.

### 3.1 Reduction

Let U have occupancy v and let x be a state of block i outside U. By symmetry u_U(x) depends only on i. With F the sum of all u_U, the equation for u_U reads 1 + F = D_(v_i) u_U(x). Summing over x gives, with σ = Σ_i v_i/D_(v_i),

&emsp;1 + F = n/((n+gm)σ), h(U) = F/n = 1/((n+gm)σ) - 1/n.

Adding x to U raises σ by n/(D_(v_i)D_(v_i+1)). Dividing h(U) - h(U+x) by u_U(x) gives

&emsp;ω_U(x) = 1/( (D_(v_i)+g)σ + n/D_(v_i) ). (3)

Let a = v_i < c = v_l. The denominators for l and i differ by g(c-a)(σ - n/(D_aD_c)). Here σD_aD_c ≥ aD_c + cD_a = n(a+c) + 2gac. This is at least n for g > 0. For g ≥ -1 we have 2ac ≤ 2am ≤ na, so it is at least nc ≥ n. So g(ω_U(x) - ω_U(y)) ≥ 0 for x in block i and y in block l.

Moreover r_U(x) = H(v+e_i)W(v)/(1+F), because W(v+e_i) = W(v)/D_(v_i). So the terms of (1) between x and y are ≥ 0 if

&emsp;g·[H(v+e_i) - H(v+e_l)] ≥ 0 for all v and all i, l with v_i < v_l < m. (4)

For v_i = v_l the terms are 0, since then ω_U and r_U have the same values in both blocks by symmetry. So (4) implies EC ≤ K.

### 3.2 An equation for H

Let j = |k| be the number of walks, with 2 ≤ j < n. A set S with occupancy k is left when a walk jumps to a free state or two walks merge. It is entered from sets with j walks by one jump, and from sets S+z when the walk at z jumps into S. Balancing these rates and dividing by W(k) gives

&emsp;D(k)H(k) = Σ_(i≠l) d(k_i)p(k_l) H(k-e_i+e_l) + Σ_i φ(k_i) H(k+e_i), (5)

&emsp;d(s) = sD_(s-1), p(s) = (m-s)/D_s, φ(s) = (m-s)(j+gs)/D_s,

&emsp;D(k) = jλ - (1+g) Σ_i k_i(m-k_i), λ = (m-1)(1+g) + n - m.

Terms with a coefficient 0 are omitted. The function φ depends on j, and φ ≥ 0. D(k) is the total rate of jumps to free states of other blocks and of mergers.

We prove (4) by induction, downwards in the number of walks j = |v| + 1. For j = n there is nothing to prove, and for j = 1 there is no pair with v_i < v_l. Suppose (4) holds for j + 1 walks. Fix v with |v| = j - 1 and i, l with a = v_i < c = v_l < m, and put

&emsp;k = v+e_i, k' = v+e_l, h_1 = H(k), h_0 = H(k'), h_+ = H(v+e_i+e_l), δ(v) = |g|/g·(h_1 - h_0).

We write H(x,y) if the entries i and l are x and y and the others are understood. The equation (5) for k minus the equation for k' has the following parts. The letter o stands for the other blocks.

- Jumps between other blocks give differences of the form h_1 - h_0 for other v, with the same coefficients in both equations.
- Jumps between the blocks i and l give d(a+1)p(c)h_0 + d(c)p(a+1)H(a+2,c-1) - d(a)p(c+1)H(a-1,c+2) - d(c+1)p(a)h_1.
- Jumps from i or l to o give, with k_o - 1 states in block o, d(k_o){ p(a+1)[H(a+2,c) - H(a+1,c+1)] + p(c+1)[H(a+1,c+1) - H(a,c+2)] + B·H(a+1,c+1) } with B = p(a+1) + p(c) - p(a) - p(c+1).
- Jumps from o to i or l give, with k_o + 1 states in block o, p(k_o){ d(a)[H(a,c) - H(a-1,c+1)] + d(c)[H(a+1,c-1) - H(a,c)] - 2g(c-a)H(a,c) }, because d(s+1) - d(s) = n + 2gs.
- The terms with j + 1 walks give φ(a+1)[H(a+2,c) - h_+] + φ(c+1)[h_+ - H(a,c+2)] + (the same differences for the terms with a further walk in o) + Φh_+ with Φ = φ(a+1) + φ(c) - φ(a) - φ(c+1).

By the induction hypothesis the differences with j + 1 walks have the sign of g or are 0. Also φ(s) = m - s - (n-j)p(s), so Φ = -(n-j)B. Since p(s) = -1/g + (m+n/g)/D_s is convex for g > 0 and concave for g < 0, and a < c, we get gB ≤ 0 and gΦ ≥ 0.

### 3.3 Two blocks

Let b = 2. Then v = (a,c), j = a+c+1, and there are no other blocks. Put

&emsp;δ_+ = δ(a+1,c-1), δ_- = δ(a-1,c+1).

If c = a+1, then δ_+ = -δ(v) by symmetry, and if c = a+2, then δ_+ = 0. The coefficient of δ_- below is 0 for a = 0 and for c = m-1, so only occupancies that occur are used. Let

&emsp;X = d(a+1)p(c) + d(c)p(a+1) - d(a)p(c+1) - d(c+1)p(a) - D(k) + D(k').

*Let g > 0.* We have H(a+2,c-1) = h_1 + δ_+ and H(a-1,c+2) = h_0 - δ_-. So the difference of the equations reads

&emsp;0 = Xh_0 - [D(k) + d(c+1)p(a) - d(c)p(a+1)]δ + d(c)p(a+1)δ_+ + d(a)p(c+1)δ_- + Φh_+ + (terms ≥ 0),

with δ = δ(v). By induction H(a,c+2) ≤ h_+, so the equation (5) for k' gives

&emsp;(φ(a)+φ(c+1))h_+ ≥ Λh_0 - d(c+1)p(a)δ + d(a)p(c+1)δ_-, Λ = D(k') - d(a)p(c+1) - d(c+1)p(a).

*Let g < 0.* In the same way, with h_0 = h_1 + δ and the equation (5) for k,

&emsp;0 = -Xh_1 - [D(k') + d(a+1)p(c) - d(a)p(c+1)]δ + d(c)p(a+1)δ_+ + d(a)p(c+1)δ_- + |Φ|h_+ + (terms ≥ 0),

&emsp;(φ(a+1)+φ(c))h_+ ≥ Λh_1 - d(a+1)p(c)δ + d(c)p(a+1)δ_+, Λ = D(k) - d(a+1)p(c) - d(c)p(a+1).

Let κ be |Φ| divided by the sum of the two values of φ in the lower bound for h_+. Inserting this bound gives, for all v with |v| = j - 1, a linear system

&emsp;A(v)δ(v) = A_+(v)δ_+ + A_-(v)δ_- + ψ(v)

with A_+, A_- ≥ 0 and ψ(v) ≥ Y·h_0 for g > 0 and ψ(v) ≥ Y·h_1 for g < 0, where Y = (|g|/g)X + κΛ. Let z(v) = 1/W(v) > 0. We claim

- (i) Y > 0,
- (ii) A(v)z(v) > A_+(v)z(a+1,c-1) + A_-(v)z(a-1,c+1).

By (ii) the matrix of the system is a nonsingular M-matrix; for c = a+1 the term with δ_+ is moved to the diagonal, which only increases it. Its inverse has no negative entries, so (i) gives δ(v) ≥ 0 for all v, which is (4) for j walks.

(i) and (ii) are inequalities between rational functions of a, c, m and g. Put c = a+1+t and m = c+1+w with integers a, t, w ≥ 0, and g = -1/(1+η) with η ≥ 0 if g < 0. Then the numerators and denominators of |Φ|/(c-a), Λ, the sum of the two values of φ, Y/(c-a), and the difference of the two sides of (ii) after division by z(v) are polynomials in a, t, w and g or η with only positive coefficients, and at a = t = w = 0 they are positive for all g > 0 or all η ≥ 0. This is checked exactly in `sim/transitive/blocks.py`. It proves part 1 of Theorem V. ∎

### 3.4 Blocks of two states

Let m = 2. In (4) only v_i = 0 and v_l = 1 occur. Among the other blocks let s have two states of the set, q one and e none, so b = s+q+e+2 and j = 2s+q+2. By symmetry H depends, for a given number of walks, only on the number of blocks with two states of the set. This number is s for k and s+1 for k'. We write δ_s for δ(v).

The parts of 3.2 become the following. Jumps between i and l give 2d(1)p(1)h_0 - d(2)p(0)h_1. In the jumps from i or l to o only the term with B = 2p(1) - p(0) is left; it contains h_1 if block o had two states and h_0 if it had one. In the jumps from o to i or l only the term with -2g is left; it contains h_1 if block o was empty and h_0 if it had one state. Let

&emsp;X = 2d(1)p(1) - d(2)p(0) - D(k) + D(k') + B(s·d(2) + q·d(1)) - 2g(e·p(0) + q·p(1)).

We express everything by h_0 and δ_s for g > 0, and by h_1 and δ_s for g < 0. As gB ≤ 0, all terms with δ_s then have a coefficient ≤ 0, apart from those of the jumps between other blocks. This gives

&emsp;A_sδ_s = d(2)p(0)se·δ_(s-1) + d(1)p(1)q(q-1)·δ_(s+1) + (d(2)p(1)sq + d(1)p(0)qe)·δ_s + ψ_s,

with A_s ≥ D(k) for g > 0, A_s ≥ D(k') for g < 0, and ψ_s ≥ |g|/g·X times h_0 or h_1.

Let z_s = ((n+g)/n)^s. Since d(1) = n, d(2) = 2(n+g), p(0) = 2/n and p(1) = 1/(n+g), the coefficients on the right, weighted with z_(s±1)/z_s, add up to 4se + q(q-1) + 2sq + 2qe. This is the rate of jumps from other blocks to free states of further other blocks. It is smaller than D(k) and D(k'), which also count the jumps between the blocks i and l. So the matrix of the system is a nonsingular M-matrix. Finally gX > 0: with g = -1/(1+η) for g < 0, the numerator and the denominator of |g|/g·X are polynomials in s, q, e and g or η with only positive coefficients, checked in `sim/transitive/blocks.py`. So δ_s ≥ 0, which is (4) for j walks. This proves part 2 of Theorem V. ∎

## 4. Networks with at most 7 states

The case n ≤ 4 is in Section 2. A transitive permutation group on a prime number n of states contains a cycle of length n. So for n = 5 and n = 7 the rate q(x,y) depends only on x - y mod n, after a numbering of the states.

**Lemma 2.** Every vertex-transitive network with 6 states is a Cayley network of the symmetric group S_3, that is, V = S_3 and q(x,y) depends only on x⁻¹y.

Proof. Let G be the group of permutations of V that preserve the rates. Since 6 divides |G|, it has an element of order 3. Suppose first that G contains a product of two disjoint 3-cycles (x_1x_2x_3)(y_1y_2y_3). Then the rates are p inside {x_1,x_2,x_3}, p' inside {y_1,y_2,y_3}, and r_d between x_i and y_(i+d), with indices mod 3. All states have the same total rate, so 2p = 2p'. With a rotation ρ and a reflection τ in S_3, x_i = ρ^i and y_i = ρ^iτ this is a Cayley network: ρ and ρ⁻¹ have the rate p, and the three reflections have the rates r_d.

Otherwise all elements of order 3 are single 3-cycles. They generate a normal subgroup N of G, whose orbits all have the same size, 3 or 6, and on each orbit N acts as a transitive group generated by 3-cycles, which is the alternating group. If the size is 3, N contains 3-cycles on both orbits, and their product is a product of two disjoint 3-cycles. If the size is 6, N = A_6, which contains such a product as well. Both contradict the assumption. ∎

So it is enough to consider the groups Z_5, S_3 and Z_7, with 2, 4 and 3 free rates. `sim/transitive/small.py` solves the linear equations for EC and K over the field of rational functions of these rates. The denominator of K - EC has only coefficients of one sign. For each order of the rates, let x_0 ≥ 0 be the smallest rate and x_1, x_2, ... ≥ 0 the successive differences. In these variables the numerator has only coefficients of the same sign as those of the denominator, for all 2, 24 and 6 orders. So K - EC ≥ 0 for all positive rates, and by continuity for all rates ≥ 0 of a connected network. The program also confirms the formula for n = 5. This proves part 3 of Theorem V. ∎

## 5. Near the complete graph

Let q = 1 + εA as in part 4 of Theorem V, and for a set S let e(S) = Σ_(x,y∈S) A_xy. Both K and EC are analytic in ε near 0.

*K.* The nonzero eigenvalues of -Q are n - εμ_i, where the μ_i are the eigenvalues of A on the vectors with sum 0. As A has trace 0 and maps constant vectors to 0, Σμ_i = 0 and Σμ_i² = 1. So K = (n-1)/n + ε²/n³ + O(ε³).

*EC, order 0 and 1.* Let f(S) be the mean coalescence time from S, and f = f_0 + εf_1 + ε²f_2 + O(ε³). For ε = 0 two given walks meet at rate 2, so f_0(S) = 1 - 1/k for |S| = k. We claim f_1(S) = -b_k e(S) with b_1 = 0 and

&emsp;(2n + (k+1)(k-2)) b_k = (k-1)(k-2) b_(k-1) + 1/(k(k-1)), k ≥ 2. (6)

Let L_0 + εL_1 be the generator of S_t. The equation of order 1 is L_0f_1 + L_1f_0 = 0. A jump inside S merges two walks, so L_1f_0(S) = e(S)(f_0(k-1) - f_0(k)) = -e(S)/(k(k-1)), where f_0(k) is the value for k walks. Since the row sums of A are 0, Σ_(x∈S)Σ_(y∉S) A_xy = -e(S). This gives Σ_(x∈S)Σ_(y∉S) [e(S-x+y) - e(S)] = -(2n-2)e(S), and Σ_(x∈S) e(S-x) = (k-2)e(S). So

&emsp;L_0f_1(S) = [(2n-2)b_k + k(k-1)b_k - (k-1)(k-2)b_(k-1)] e(S),

and 2n - 2 + k(k-1) = 2n + (k+1)(k-2) gives (6). As e(V) = 0, f_1(V) = 0.

*EC, order 2.* From L_0f_2 + L_1f_1 = 0, f_2(V) is the mean of ∫L_1f_1(S_t)dt for ε = 0. There S_t is uniform among the sets with k elements while there are k walks, which takes the mean time 1/(k(k-1)). Let P_2, P_3 and P_4 be the probabilities that 2, 3 or 4 given states lie in a uniform set of k elements. The sum of A_xyA_zw over all ordered pairs (x,y) and (z,w) with {x,y} = {z,w} is 2, over the pairs with one common index it is -4, and over the pairs without a common index it is 2. With these values the mean of L_1f_1 over the sets with k elements is

&emsp;2[ b_(k-1)(P_3 - P_4) + b_k(P_2 - 2P_3 + P_4) ].

Inserting P_2 = k(k-1)/(n(n-1)), P_3 = P_2(k-2)/(n-2) and P_4 = P_3(k-3)/(n-3), and collecting each b_k, we get

&emsp;EC = (n-1)/n + α_nε² + O(ε³), α_n = 2/(n(n-2)(n-3)) · Σ_(k=2..n-2) (n-k-1)b_k.

*α_n < 1/n³ for n ≥ 5.* We need 2Σ(n-k-1)b_k < (n-2)(n-3)/n². For 5 ≤ n ≤ 120 this is checked in exact fractions (`sim/transitive/near_complete.py`). For n ≥ 86 let β = 1/(2(n-3)) and

&emsp;w_k = ½ + 3β/(n-1) + β - βk, which is ≥ 0 for k ≤ n - 2.

Multiply (6) by w_k and sum over k = 2, ..., n-2. The coefficient of b_k on the left minus the one on the right is (2n-2)w_k + k(k-1)β for k ≤ n - 3. By (k-2)(k-3) ≥ 0 this is at least (2n-2)w_k + (4k-6)β = n - 1 + (2n-2)β - (2n-6)βk = n - 1 - k + (2n-2)β. For k = n - 2 it is 3(n²-3n+4)/(2(n-1)(n-3)) ≥ 1. In both cases it is at least n-k-1. With H the harmonic number of n-3 this gives

&emsp;2Σ(n-k-1)b_k ≤ 2Σ_(k=2..n-2) w_k/(k(k-1)) = 1 + 3/((n-1)(n-2)) - H/(n-3).

The right side is less than 1 - 5/n + 6/n² = (n-2)(n-3)/n². Indeed H > 5 for n ≥ 86, and n times the claimed inequality follows from 3n/((n-1)(n-2)) < 6/n + H - 5, which holds since at n = 86 the left side is less than 0.0363 and the right side is greater than 0.07, the left side decreases in n, and 6/n + H - 5 increases.

So K - EC = (1/n³ - α_n)ε² + O(ε³) with 1/n³ - α_n > 0. The matrices A of the theorem form a compact set, so the constant in O(ε³) can be chosen for all of them together, and ε_n depends only on n. This proves part 4 of Theorem V. ∎

## 6. At most four walks

Let the network be vertex-transitive and let the walks start from a set S of k ≥ 2 different states. Let τ_j be the mean time with exactly j walks, S_j the set of occupied states at the start of this time, X_j the state at which the merger happens that ends it, and for j ≥ 3

- Θ(S) = the sum of R over all unordered pairs of states in S,
- D_j = Σ_(z∈S_(j-1), z≠X_j) R(X_j,z), Θ'_j = Θ(S_(j-1)) - D_j.

Put D_2 = Θ'_2 = 0.

By the proof of Proposition 8 in [`SPECIAL_CHAINS.md`](SPECIAL_CHAINS.md) R(X_t,Y_t) has the drift -4 for two walks until they meet. At the end of the time with j walks two walks are at X_j, so the sum of R over all pairs of walks is 2D_j + Θ'_j. Hence

&emsp;2j(j-1)τ_j = E Θ(S_j) - E(2D_j + Θ'_j), Θ(S_(j-1)) = D_j + Θ'_j.

Summing over j = 2, ..., k gives

&emsp;EC_S = Θ(S)/(2k(k-1)) + Σ_(j=3..k) E[2Θ'_j - (j-4)D_j]/(2j(j-1)(j-2)). (7)

For j ≤ 4 both coefficients in the bracket are ≥ 0, and D_j and Θ'_j are sums of j-2 and (j-2)(j-3)/2 values of R. So for k ≤ 4 the right side is largest if all these values are T. The bracket is then (j-2)(j-3)T - (j-4)(j-2)T = (j-2)T, and the right side is T/4 + Σ_(j=3..k) T/(2j(j-1)) = ½(1 - 1/k)T. This proves Theorem W. ∎

## 7. Proof of Proposition U

Let a reversible chain with states V, stationary law π and conductances c be given, first with π_x = n_x/N for integers n_x ≥ 1 with sum N. Replace each state x by a block of n_x states. Between a state of block x and a state of block y put the conductance c(x,y)/(n_xn_y), and inside the blocks a conductance Λ > 0. Give this network with N states the uniform law. A walk in block x jumps to block y at the rate N·n_y·c(x,y)/(n_xn_y) = c(x,y)/π_x, whatever Λ is. So the block of a walk moves as the given chain.

Let Λ → ∞. The largest commute time tends to that of the given chain. Two walks in the same block meet before one of them leaves it with a probability that tends to 1, and the time for this tends to 0. There are at most N - 1 mergers, so the coalescence time converges in law to that of the given chain. By Fatou's lemma the mean of the latter is at most the lower limit of the means. So the bound for uniform laws gives EC ≤ T/2 for the given chain. For general π it follows by continuity of EC in π, as T does not depend on π. ∎

## 8. Files and scope

- `sim/transitive/blocks.py`: the positivity conditions of Sections 3.3 and 3.4, for all sizes and all rates (sympy).
- `sim/transitive/small.py`: Section 4 (sympy).
- `sim/transitive/near_complete.py`: the inequality for α_n with 5 ≤ n ≤ 120 (exact fractions).

The proofs are not formalized. Parts 1 to 4 of Theorem V rest on these three programs, as stated. The inequality EC ≤ K is open for general vertex-transitive networks with n ≥ 8 states, and in particular for b ≥ 3 blocks of m ≥ 3 states with α > β.

## References

1. Z. Loevseth. The mean coalescence time of reversible random walks is less than the maximal commute time. Hexagon preprint 2612.06349, version 2, 2026.
2. V. Kanade, F. Mallmann-Trenn, T. Sauerwald. On coalescence time in graphs: When is coalescing as fast as meeting? arXiv:1611.02460.
3. R. I. Oliveira. Mean field conditions for coalescing random walks. The Annals of Probability 41(5), 3420-3461, 2013. arXiv:1109.5684.
