# Networks with EC ≤ T/2 for every stationary law

Setting as in the [README](README.md): c(x,y) = c(y,x) ≥ 0 are the conductances of a finite connected network on a set V with n ≥ 2 states, c(x,x) = 0, π is a probability law with all π_x > 0, and Q(x,y) = c(x,y)/π_x for x ≠ y are the jump rates of a reversible chain. R(x,y) is the commute time, which is the effective resistance of the network and does not depend on π. T = max R, and C is the coalescence time of independent walks started from all states. Conductances may be 0 as long as the network is connected.

This page gives classes of networks for which

&emsp;EC ≤ T/2 for every reversible chain with these conductances, whatever its stationary law.

The main case is that of all networks with 4 states (Theorem E). The other classes contain networks of every size.

Since C has the law of the consensus time of the voter model with n different initial opinions, and other initial opinions reach consensus no later, the same bound holds for the mean consensus time from arbitrary initial opinions.

## 1. Results

Put κ(x,y) = 1 - R(x,y)/T, so 0 ≤ κ ≤ 1 and κ(x,x) = 1.

**Theorem E.** Every reversible chain with 4 states has EC ≤ T/2, whatever its stationary law.

**Theorem A.** Suppose that

- (A1) the sum of κ(x,y) over all unordered pairs of different states is at most 1, and
- (A2) c(u,z) ≤ c(u,x) + c(u,y) for all distinct u, x, y, z with κ(x,y) > 0.

Then EC ≤ T/2 for every stationary law.

**Corollary A.1.** Every reversible chain with 3 states has EC ≤ T/2. (For 3 states the stronger bound ½(1 - Σ π_x²)·T is proved in [1].)

**Corollary A.2.** If all conductances between different states are positive and max c/min c ≤ 1 + 2/(n(n-1)), then EC ≤ T/2 for every stationary law.

**Theorem B.** Let the states be 0, 1, ..., N with N ≥ 2, c(0,i) = ζ > 0 and c(i,j) = η for different i, j ≥ 1, where 0 ≤ η ≤ ζ. Then EC ≤ T/2 for every stationary law. The case η = 0 is the star with equal legs, the case η = ζ the complete graph, for which the stronger bound ½(1 - Σ π_x²)·T is proved in [1]. (Theorem G in [`TREES.md`](TREES.md) gives the bound T/2 for all ζ > 0 and η ≥ 0, by a different method.)

**Theorem C.** Let n = 4 and suppose that some state u satisfies Σ_x c(u,x)R(u,x) ≥ 2. Then EC ≤ T/2 for every stationary law.

Theorem C is the first part of the proof of Theorem E. The networks in it include all those with 4 states that have a cut vertex.

**Theorem D.** Consider a star with a centre and N ≥ 4 leaves, with resistances r_1 ≥ r_2 ≥ r_3, ..., r_N > 0 between centre and leaves, so that T = r_1 + r_2. Put δ_i = 1 - 2r_i/T and Γ = δ_3 + ... + δ_N. Suppose that

- (a) Γ ≤ 2/(N-1), and
- (b) 1/r_z ≤ 1/r_i + 1/r_j for all distinct leaves i, j, z with r_i + r_j < T.

Then EC ≤ T/2 for every stationary law. (Theorem G in [`TREES.md`](TREES.md) gives this for all stars, without (a) and (b), by a different method.) For N ≥ 5 condition (b) follows from (a). Stars with 3 leaves have 4 states and are covered by Theorem E.

The class of Corollary A.2 contains the complete graphs of all sizes with uniform stationary law, for which EC = ½(1 - 1/n)·T, as noted in [1]. So the constant ½ cannot be lowered in this class.

## 2. Reduction to a random partition

Multiplying all conductances by T divides all times by T and does not change EC/T. So we take T = 1 from here on. Then κ = 1 - R. Conditions (A2) and (b), the sums Σ_x c(u,x)R(u,x) and the comparisons of conductances below are not affected.

**The potential.** For a partition P of V and a vector β ≥ 0 on V let β(b) be the sum of β over the block b, |β| = Σ β_x, and

&emsp;Ψ_P(β) = ∫\_0^∞ [ 1 - Π_b (1 - sβ(b))₊ - s|β|·1{s<1} ] ds/s², Ψ_P(0) = 0,

where the product is over the blocks of P and y₊ = max(y, 0). The integrand is bounded near s = 0 and at most 1/s² for s > 1, so the integral is finite. For β ≠ 0, with M = max_b β(b), and a block b put

&emsp;Δ_b = β(b) ∫\_0^(1/M) Π_(b'≠b) (1 - sβ(b')) ds.

**Lemma 1.**

1. Ψ_P is continuous, and concave in each coordinate β_x.
2. For β ≠ 0 it has continuous partial derivatives d_xΨ_P with respect to β_x (one-sided where β_x = 0). If x lies in block b and y in block b', then d_xΨ_P - d_yΨ_P = Δ_b - Δ_b'.
3. Δ_b ≥ 0, Δ_b = 0 if β(b) = 0, and Σ_b Δ_b = 1.
4. Σ_x β_x d_xΨ_P = Ψ_P - |β| for β ≠ 0.
5. Merge two blocks b_1, b_2 of P to one block B, with β unchanged. Then Δ_z does not increase for any other block z, and Δ_B ≥ Δ_(b_1) + Δ_(b_2).

Proof. As a function of one coordinate β_x the product is a factor ≥ 0 that does not depend on β_x, times the positive part of an affine function of β_x. So it is convex, which gives the concavity. The continuity follows by dominated convergence, also at β = 0.

For fixed s the product is differentiable in β(b) unless sβ(b) = 1, which is one value of s. Its difference quotients are at most s in absolute value. For all vectors near a given β ≠ 0 the product and its derivative vanish for all s above a common bound, and the integrand and its derivative are bounded near s = 0. So we may differentiate under the integral, and for x in b

&emsp;d_xΨ_P = ∫\_0^∞ [ 1{sβ(b)<1} Π_(b'≠b) (1 - sβ(b'))₊ - 1{s<1} ] ds/s,

which is continuous in β ≠ 0. This formula also holds if β(b) = 0, if several blocks have the mass M, and if only one block has positive mass. Let J(s) be the product over all blocks. The first term in the bracket minus J(s) is sβ(b) Π_(b'≠b) (1 - sβ(b')) for s < 1/M and 0 for s > 1/M. Hence d_xΨ_P = Δ_b + K, where K = ∫\_0^∞ (J(s) - 1{s<1}) ds/s does not depend on the block. This is part 2. On (0, 1/M) the sum of the integrands of the Δ_b is -J'(s), with J(0) = 1 and J(1/M) = 0. This is part 3.

Replacing s by s/l in the integral gives Ψ_P(lβ) = lΨ_P(β) - l|β| ln l for l > 0. The derivative at l = 1 is part 4.

For blocks b_1, b_2 we have (1 - s(β(b_1) + β(b_2)))₊ ≤ (1 - sβ(b_1))₊(1 - sβ(b_2))₊. For z ≠ b_1, b_2 the number Δ_z is β(z) times the integral over s > 0 of 1{sβ(z)<1} times the product of the factors (1 - sβ(b'))₊ of the other blocks. So it does not increase under the merger. As the sum of all Δ is 1, this gives the statement on Δ_B. ∎

For a function h on V write Lh(u) = Σ_x c(u,x)(h(u) - h(x)), and let c(u) = Σ_x c(u,x), which is positive because the network is connected. The block of x is b(x), and x ~ y means that x and y are in the same block. Probabilities and means with respect to a random partition are written Pr and E.

**Theorem 2.** Let T = 1. Suppose there are a law of a random partition of V and real numbers μ_u of any sign with Σ_u μ_u = 1 such that

&emsp;(∗) Σ_x c(u,x) E[Δ_(b(x)) - Δ_(b(u))] ≥ 2μ_u for every β ≥ 0, β ≠ 0, and every u with β_u = 0.

Then EC ≤ 1/2 for every stationary law π.

Proof. Let Ψ(β) = EΨ_P(β), a finite average. By Lemma 1 it is concave in each coordinate, and Σ β_x d_xΨ = Ψ - |β|.

*Drift.* In the voter model the state x takes the opinion of y at rate c(x,y)/π_x. Let A ≠ V be the set of holders of one opinion and let β be π on V \ A and 0 on A, so β ≠ 0. If u in A takes the opinion of a state outside A, the coordinate β_u grows from 0 to π_u, and by concavity Ψ changes by at most π_u d_uΨ(β). If v outside A takes the opinion of a state in A, then β_v falls from π_v to 0, and Ψ changes by at most -π_v d_vΨ(β). So the drift of Ψ(β) is at most

&emsp;Σ_(u∈A, v∉A) c(u,v)(d_uΨ - d_vΨ) = -Σ_(u∈A) Σ_(x∈V) c(u,x)(d_xΨ - d_uΨ) ≤ -2μ(A), where μ(A) = Σ_(u∈A) μ_u,

because the pairs inside A cancel, and by Lemma 1 and (∗). For A = ∅ the drift is 0 = -2μ(∅).

*Summation.* Start with n different opinions. Let A_i be the set of holders of opinion i, β_i the vector that is π on V \ A_i and 0 on A_i, and Φ = Σ_i Ψ(β_i). At time 0, by concavity,

&emsp;Φ ≤ nΨ(π) - Σ_x π_x d_xΨ(π) = (n-1)Ψ(π) + 1.

After consensus one of the A_i is V and the others are empty, so Φ = (n-1)Ψ(π). Before consensus no A_i is V, and the sets A_i, some of them possibly empty, partition V. So Σ_i μ(A_i) = 1, and the drift of Φ is at most -2. The consensus time has a finite mean and Φ is bounded. Hence 2EC ≤ 1 by Dynkin's formula. ∎

## 3. The numbers m_u and the excess

Let 2m_u = 2 - Σ_x c(u,x)R(u,x).

**Lemma 3.** Σ_u m_u = 1, and for y ≠ u

&emsp;LR(·,y)(u) = 2m_u, that is Σ_x c(u,x)κ(x,y) - c(u)κ(u,y) = 2m_u.  (1)

The sum in (1) contains the term x = y, which is c(u,y).

Proof. Let G be the symmetric matrix with row sums 0 and LG(·,y) = 1_y - 1/n, where 1_y is the indicator function of y, and let g(x) = G(x,x). Then R(x,y) = g(x) + g(y) - 2G(x,y). So LR(·,y)(u) = Lg(u) + 2/n for u ≠ y. Moreover Σ_x c(u,x)R(u,x) = Σ_x c(u,x)(g(x) - g(u)) + 2Σ_x c(u,x)(G(u,u) - G(u,x)) = -Lg(u) + 2(1 - 1/n), so 2m_u = Lg(u) + 2/n. The values of Lg add up to 0. ∎

Fix u and β with β_u = 0. For a partition ρ of V \ {u} let p_b(ρ) be the number Δ of its block b. As β_u = 0, adding u to a block or as a separate block does not change these numbers, and u alone has the value 0. Let p_y be the value of {y} when all states of V \ {u} are separate, and call e_b(ρ) = p_b(ρ) - Σ_(y∈b) p_y the *excess* of b. By Lemma 1 we have Σ_y p_y = 1 and Σ_b e_b(ρ) = 0; if ρ has only one block that is not a single state, this block has excess ≥ 0 and all others have excess ≤ 0.

**Lemma 4.** Suppose the law of the partition satisfies Pr(x ~ y) = κ(x,y) for all x ≠ y. Let Pr(ρ) be the probability that the partition induces ρ on V \ {u}, let Pr(ρ, u∈b) be the probability that in addition u is in block b, and let c(u,b) = Σ_(x∈b) c(u,x). Put w(ρ,b) = Pr(ρ)c(u,b) - c(u)Pr(ρ, u∈b). Then the left side of (∗) is 2m_u + Σ_ρ Σ_b e_b(ρ)w(ρ,b).

Proof. The left side is Σ_ρ Σ_b p_b(ρ)w(ρ,b). If p_b(ρ) is replaced by Σ_(y∈b) p_y, this becomes Σ_y p_y (Σ_x c(u,x)Pr(x ~ y) - c(u)Pr(u ~ y)), which is 2m_u Σ_y p_y = 2m_u by (1). ∎

So for such a law (∗) holds with μ = m if Σ_b e_b(ρ)w(ρ,b) ≥ 0 for every u and ρ.

## 4. Proof of Theorem A and its corollaries

With probability κ(x,y) let {x,y} be the only block with more than one state, for each pair, and with the remaining probability, which is ≥ 0 by (A1), let all states be separate. Then Pr(x ~ y) = κ(x,y). Fix u. If u is in the block of two states, then ρ consists of single states and all its excesses are 0. So only ρ with one block {x,y}, u ≠ x, y and κ(x,y) > 0 matters. There u is alone, so w(ρ,b) = κ(x,y)c(u,b). The block {x,y} has the excess Σ_z |e_({z})|, summed over z ≠ u, x, y, and e_({z}) = -|e_({z})|. So

&emsp;Σ_b e_b w(ρ,b) = κ(x,y) Σ_z |e_({z})| (c(u,x) + c(u,y) - c(u,z)) ≥ 0

by (A2). Lemma 4 and Theorem 2 give Theorem A. ∎

*Corollary A.1.* (A2) is empty. If R(1,2) = T, then κ(1,2) = 0 and (A1) says R(1,3) + R(2,3) ≥ T, the triangle inequality for R.

*Corollary A.2.* Let ε = 2/(n(n-1)) ≤ 1. The complete graph with all conductances equal to ζ has R = 2/(nζ) for all pairs. By Rayleigh monotonicity all R(x,y) lie between 2/(n max c) and 2/(n min c). So κ(x,y) ≤ 1 - min c/max c ≤ ε, and there are 1/ε pairs, which gives (A1). And max c ≤ (1+ε) min c ≤ 2 min c gives (A2). ∎

## 5. Proof of Theorem B

The matrix L has the eigenvalue (N+1)ζ on (N, -1, ..., -1) and Nη + ζ on the vectors that vanish at 0 and have sum 0. So, before scaling,

&emsp;R(i,j) = 2/(Nη+ζ), R(0,i) = 1/(Nζ) + (N-1)/(N(Nη+ζ)), R(0,i)/R(i,j) = (1 + η/ζ)/2 ≤ 1.

Hence T = R(i,j) and κ(0,i) = (1 - η/ζ)/2, and κ(i,j) = 0. Scale so that T = 1, that is Nη + ζ = 2.

*Case (N-2)ζ ≤ Nη.* The sum of κ is N(1 - η/ζ)/2, and it is at most 1 exactly in this case. (A2) has to be checked for the pairs {0,i} only, and there it reads η ≤ ζ + η. So Theorem A applies.

*Case (N-2)ζ ≥ Nη.* Let the state 0 join one of the states 1, ..., N, each with probability 1/N, and let there be no other mergers. Put μ_0 = 0 and μ_i = 1/N for i ≥ 1.

Let u = 0. The states 1, ..., N are separate, with values p_i of sum 1. The left side of (∗) is ζ Σ_i p_i - Nζ·(1/N) Σ_i p_i = 0.

Let u = i ≥ 1. Write p^(j) for the values when 0 is joined to j, where p^(j)\_k belongs to the block of k. If j = i, then the block of i has the value p_0 of the state 0 with all states of V \ {i} separate. The contribution is η(1-p_0) + ζp_0 - ((N-1)η + ζ)p_0 = η(1 - Np_0). If j ≠ i, then i is alone with value 0, and the contribution is η + ζp^(j)\_j. So N times the left side of (∗) is η(1 - Np_0) + (N-1)η + ζ Σ_(j≠i) p^(j)\_j, and it has to be at least 2 = Nη + ζ. This is

&emsp;ζ(Σ_(j≠i) p^(j)\_j - 1) ≥ Nηp_0.

By Lemma 1, part 5, p^(j)\_j ≥ p^(i)\_j + p_0, and Σ_(j≠i) p^(i)\_j = 1 - p_0. So the bracket is at least (N-1)p_0 - p_0 = (N-2)p_0, and (N-2)ζ ≥ Nη. Theorem 2 applies. ∎

## 6. Copying a state

For Theorems C and D let T = 1, fix a state u, and put a_x = c(u,x)/c(u) and V' = V \ {u}. Take a random partition of V' and let u join the block of x with probability a_x, independently of the partition.

For this law the left side of (∗) at u is Σ_x c(u,x)E p_(b(x)) - c(u) Σ_x a_x E p_(b(x)) = 0. So (∗) holds at u with μ_u = 0.

For v in V' put m'\_v = m_v + a_v m_u. Then Σ_(v∈V') m'\_v = 1. It remains to verify (∗) at each v in V' with μ_v = m'\_v. In Sections 7 and 9 F_v denotes the left side of (∗) at the state v, that is Σ_x c(v,x)E[Δ_(b(x)) - Δ_(b(v))], for an arbitrary β ≥ 0, β ≠ 0, with β_v = 0. We write D(x,y) = 1 - Pr(x ~ y), so D(x,x) = 0.

By (1), for every y in V',

&emsp;Σ_x a_x R(x,y) = R(u,y) - 2m_u/c(u).  (2)

## 7. Proof of Theorem C

The condition says m_u ≤ 0. It is invariant under scaling, so let T = 1. If u is a cut vertex, then in each of the at least two parts into which V \ {u} falls the sum of c(u,x)R(u,x) is the mean number of edges from u to this part in a random spanning tree with weights given by the conductances. So it is at least 1, and Σ_x c(u,x)R(u,x) ≥ 2.

**The largest commute time.** Its maximum T = 1 is attained within V'. Suppose R(u,y) = 1. By (1), Σ_x c(u,x)(R(u,y) - R(x,y)) = 2m_u ≤ 0. All terms are ≥ 0, so all vanish. The term x = y gives c(u,y) = 0, and any x with c(u,x) > 0 is then a state of V' with R(x,y) = 1.

**The law.** Let V' = {v,i,j}, where v is any of the three states. One of κ(v,i), κ(v,j), κ(i,j) is 0. So σ := 1 - (κ(v,i) + κ(v,j) + κ(i,j)) is the sum of the other two commute times minus 1, and σ ≥ 0 by the triangle inequality. On V' let each pair {x,y} be the only block with two states with probability κ(x,y), and let all three states be separate with probability σ. Then u copies as in Section 6.

**The value F_v.** Write γ = c(u,v) = c(u)a_v, c_i = c(v,i) and c_j = c(v,j). For the partitions of {i,j,u} let p_i, p_j, p_u be the values when all are separate, p*\_i the value of i when j and u are merged, p*\_j the value of j when i and u are merged, and p*\_u the value of u when i and j are merged. By Lemma 1, p*\_i ≤ p_i, p*\_j ≤ p_j and p*\_u ≤ p_u. The contributions to F_v are, with their probabilities:

| merged in V' | u joins | probability | contribution |
|---|---|---|---|
| none | i | σa_i | c_i(1-p*\_j) + c_jp*\_j + γ(1-p*\_j) |
| none | j | σa_j | c_ip*\_i + (c_j+γ)(1-p*\_i) |
| none | v | σa_v | c_i(p_i-p_u) + c_j(p_j-p_u) |
| {v,i} | v or i | κ(v,i)(a_v+a_i) | c_j(2p*\_j-1) |
| {v,i} | j | κ(v,i)a_j | (c_j+γ)(1-2p*\_i) |
| {v,j} | v or j | κ(v,j)(a_v+a_j) | c_i(2p*\_i-1) |
| {v,j} | i | κ(v,j)a_i | (c_i+γ)(1-2p*\_j) |
| {i,j} | v | κ(i,j)a_v | (c_i+c_j)(1-2p*\_u) |
| {i,j} | i or j | κ(i,j)(a_i+a_j) | c_i+c_j+γ |

**The additive point.** Let p*\_i = p_i, p*\_j = p_j and p*\_u = p_u. Then the value of each block is the sum of the p_y of its elements, and F_v = Σ_(y=i,j,u) p_y·LD(·,y)(v). On V' we have D = R, and D(u,y) = Σ_x a_xR(x,y) = R(u,y) - 2m_u/c(u) for y in V' by (2), while D(u,u) = 0. So (1) gives

&emsp;LD(·,y)(v) = 2m_v + 2m_ua_v = 2m'\_v for y = i, j, and LD(·,u)(v) = 2m_v - 2m_ua_v = 2m'\_v - 4m_ua_v ≥ 2m'\_v.

As p_i + p_j + p_u = 1, F_v ≥ 2m'\_v at the additive point.

**All other points.** F_v is affine in p*\_i, p*\_j, p*\_u for fixed p_i, p_j, p_u. We show that all three coefficients are ≤ 0. Since p*\_i ≤ p_i, p*\_j ≤ p_j and p*\_u ≤ p_u, this gives F_v ≥ 2m'\_v in general. The coefficient of p*\_u is -2κ(i,j)a_v(c_i+c_j) ≤ 0. By the symmetry between i and j it remains to treat p*\_i.

Let λ_v, λ_i, λ_j ≥ 0 be the numbers with R(x,y) = λ_x + λ_y for different x, y in V'; they exist by the triangle inequality. Then σ + 2κ(v,j) = 2λ_i and σ + 2κ(v,i) = 2λ_j, and the coefficient of p*\_i in the table is 2H_i with

&emsp;H_i = c_i(λ_ia_j + κ(v,j)a_v) - (c_j+γ)a_jλ_j.

Let Θ = λ_vλ_i + λ_vλ_j + λ_iλ_j. It is positive, since at most one of the λ is 0. Eliminating u gives a network on V' with the same commute times and the conductances c_i + c(u)a_va_i between v and i and c_j + c(u)a_va_j between v and j. It is equivalent to a star with resistances λ_v, λ_i, λ_j, so these conductances are λ_j/Θ and λ_i/Θ. Hence

&emsp;c_i = λ_j/Θ - c(u)a_va_i, c_j + γ = λ_i/Θ + c(u)a_v(1-a_j).

Insert this into H_i. The terms λ_iλ_ja_j/Θ cancel. So H_i = 0 for a_v = 0, and for a_v > 0 the inequality H_i ≤ 0 is equivalent to

&emsp;κ(v,j)λ_j/Θ ≤ c(u)(a_jW + κ(v,j)a_ia_v), W = a_iλ_i + (1-a_j)λ_j.  (3)

Next, (2) and the definition of m_u give 2m_u = 2 - c(u) Σ_y a_yR(u,y) = 2 - 2c(u)S - 2m_u, that is

&emsp;2m_u = 1 - c(u)S, S = Σ_({x,y}) a_xa_yR(x,y) = Σ_x a_x(1-a_x)λ_x,

where the first sum is over the three pairs in V' and the second over V'. So m_u ≤ 0 means c(u)S ≥ 1. In particular S > 0, and (3) follows from

&emsp;κ(v,j)(λ_jS - a_ia_vΘ) ≤ a_jWΘ.  (4)

Using a_v + a_i + a_j = 1 one finds

&emsp;λ_jS - a_ia_vΘ = a_j(λ_jW + a_vλ_vλ_j) - a_ia_vλ_iλ_v ≤ a_jW(λ_j + λ_v),

because a_vλ_j ≤ (1-a_j)λ_j ≤ W. Finally κ(v,j) is the largest of the three commute times in V' minus R(v,j), so it is 0, λ_i - λ_j or λ_i - λ_v, and 0 ≤ κ(v,j) ≤ λ_i. So the left side of (4) is at most a_jWλ_i(λ_j + λ_v) ≤ a_jWΘ. ∎

## 8. Proof of Theorem E

If m_u ≤ 0 for some state u, Theorem C applies. So let m_u ≥ 0 for all u (the two cases overlap). Let the states be 1, 2, 3, 4 with R(1,2) = T = 1. We construct a law with Pr(x ~ y) = κ(x,y) for all pairs and use Lemma 4 with μ = m.

**Notation.** For different i, j write κ_ij = κ(i,j), α_ij = c(i,j)/c(i) and ν_i = 2m_i/c(i) ≥ 0. So κ_12 = 0, all κ_ij are in [0,1], and Σ_j α_ij = 1. The triangle inequality for R reads

&emsp;κ_xy + κ_yz ≤ 1 + κ_xz for distinct x, y, z.  (5)

In particular κ_13 + κ_23 ≤ 1 and κ_14 + κ_24 ≤ 1. Equation (1), divided by c(u), is

&emsp;κ_uy = α_uy + Σ_(x≠u,y) α_ux κ_xy - ν_u for u ≠ y.  (6)

*Symmetry.* The assumptions do not change if the names 1 and 2 are exchanged, or the names 3 and 4. We call these exchanges (12) and (34). The image of a formula under (12) or (34) is the formula with the indices exchanged accordingly, and the image of a proved statement is proved as well.

**Identities.** The following hold, together with their images.

- (I1) 1 + κ_24 - κ_23 - κ_34 = 2α_31κ_24 + α_31(1 - κ_14 - κ_24) + 2ν_3.
- (I2) 1 + κ_24 - κ_23 - κ_34 = 2α_42κ_13 + (α_41 + 2α_42)(1 - κ_13 - κ_23).
- (I3) 1 - κ_34 = α_41(1 - κ_13) + α_42(1 - κ_23) + ν_4.
- (I4) 1 - κ_13 - κ_23 = 2α_21(1 - κ_13) + α_24(1 + κ_14 - κ_13 - κ_34).
- (I5) 1 + κ_34 - κ_23 - κ_24 = α_21(3 + κ_34 - κ_13 - κ_14) + 2α_23κ_13 + 2α_24κ_14.
- (I6) κ_13 - (2α_13 - 1)κ_24 = (α_13 - α_12)(1 - κ_23 - κ_24) + α_14κ_34.
- (I7) κ_13 - κ_14 = (α_13 - α_14)(1 - κ_34) + α_12(κ_23 - κ_24).

Each follows by inserting (6) for one state u and using Σ_j α_uj = 1. For (I1) take u = 3 and insert κ_23 and κ_34. For (I2) and (I3) take u = 4; insert κ_24 and κ_34 in (I2), and κ_34 in (I3). For (I4) and (I5) take u = 2, where (6) with y = 1 gives ν_2 = α_21 + α_23κ_13 + α_24κ_14; insert κ_23 in (I4), and κ_23 and κ_24 in (I5). For (I6) and (I7) take u = 1, where (6) with y = 2 gives ν_1 = α_12 + α_13κ_23 + α_14κ_24; insert κ_13 in (I6), and κ_13 and κ_14 in (I7).

**Lemma 5.** α_12 ≤ 1/2 and α_21 ≤ 1/2.

Proof. Take the difference of (6) for u = 1, y = 3 and for u = 1, y = 2. It gives α_13(1 - κ_23) + α_14(κ_34 - κ_24) = α_12(1 - κ_23) + κ_13. By the triangle inequality κ_34 - κ_24 = R(2,4) - R(3,4) ≤ R(2,3) = 1 - κ_23, and R(2,3) > 0. So α_13 + α_14 ≥ α_12. The second inequality is the image under (12). ∎

**The law.** Let t_1 be the probability of the partition {2,3,4},{1}, t_2 that of {1,3,4},{2}, f_3 that of {1,3},{2,4}, and f_4 that of {1,4},{2,3}. For each pair {i,j} other than {1,2} let q_ij be the probability that {i,j} is the only block with more than one state. The rest of the mass is on the partition into single states. The condition Pr(x ~ y) = κ(x,y) means

&emsp;q_34 = κ_34 - t_1 - t_2, q_13 = κ_13 - t_2 - f_3, q_24 = κ_24 - t_1 - f_3, q_14 = κ_14 - t_2 - f_4, q_23 = κ_23 - t_1 - f_4.

All these numbers have to be ≥ 0, and their total has to be at most 1, that is

&emsp;2t_1 + 2t_2 + f_3 + f_4 ≥ κ_13 + κ_14 + κ_23 + κ_24 + κ_34 - 1.  (7)

*Condition (∗).* Fix u. Only the partitions ρ of V \ {u} into a pair {x,y} and a single state z have excesses other than 0. There e_({x,y}) = -e_({z}) ≥ 0, so by Lemma 4 it suffices that w(ρ,{x,y}) ≥ w(ρ,{z}). Divided by 2c(u) this is

&emsp;(½ - α_uz)Pr({x,y},{z},{u}) + (1 - α_uz)Pr({x,y},{z,u}) ≥ α_uz Pr({x,y,u},{z}).  (8)

For {x,y} = {1,2} all terms are 0. The other ten cases are:

| u, z | (8) is equivalent to |
|---|---|
| 3, 1 | t_1 ≤ κ_24(1 - 2α_31) + f_3 |
| 4, 1 | t_1 ≤ κ_23(1 - 2α_41) + f_4 |
| 3, 2 | t_2 ≤ κ_14(1 - 2α_32) + f_4 |
| 4, 2 | t_2 ≤ κ_13(1 - 2α_42) + f_3 |
| 2, 1 | t_1 ≤ (1 - 2α_21)(κ_34 - t_2) |
| 1, 2 | t_2 ≤ (1 - 2α_12)(κ_34 - t_1) |
| 1, 3 | (2α_13 - 1)(κ_24 - t_1) ≤ f_3 |
| 1, 4 | (2α_14 - 1)(κ_23 - t_1) ≤ f_4 |
| 2, 3 | (2α_23 - 1)(κ_14 - t_2) ≤ f_4 |
| 2, 4 | (2α_24 - 1)(κ_13 - t_2) ≤ f_3 |

Under (12) the numbers t_1, t_2 are exchanged and f_3, f_4 are exchanged. Under (34) t_1 and t_2 stay and f_3, f_4 are exchanged. The whole system is invariant under both.

**Step 1: two unknowns.** Put

&emsp;f_3 = min(κ_24 - t_1, κ_13 - t_2), f_4 = min(κ_23 - t_1, κ_14 - t_2).

Then q_13, q_24, q_14, q_23 ≥ 0. Write t = t_1 + t_2. With this choice it is enough to find t_1, t_2 ≥ 0 with the following properties. The labels (U), (V), (L), (X), (M) and the numbers V_31, V_42, V_41, V_32 are not related to the set V and the operator L.

- (U) t_1 ≤ κ_24(1 - α_31), t_1 ≤ κ_23(1 - α_41), t_2 ≤ κ_14(1 - α_32), t_2 ≤ κ_13(1 - α_42).
- (V) t ≤ κ_34, and t is at most each of
  - V_31 = κ_13 + κ_24(1 - 2α_31),
  - V_42 = κ_24 + κ_13(1 - 2α_42),
  - V_41 = κ_14 + κ_23(1 - 2α_41),
  - V_32 = κ_23 + κ_14(1 - 2α_32).
- (L) t_1 ≤ (1 - 2α_21)(κ_34 - t_2) and t_2 ≤ (1 - 2α_12)(κ_34 - t_1).
- (X) The following four implications hold.
  - If α_13 > ½, then (2α_13 - 1)(κ_24 - t_1) ≤ κ_13 - t_2.
  - If α_23 > ½, then (2α_23 - 1)(κ_14 - t_2) ≤ κ_23 - t_1.
  - If α_14 > ½, then (2α_14 - 1)(κ_23 - t_1) ≤ κ_14 - t_2.
  - If α_24 > ½, then (2α_24 - 1)(κ_13 - t_2) ≤ κ_24 - t_1.
- (M) t_1 ≥ τ_1, t_2 ≥ τ_2, t ≥ ω_3 and t ≥ ω_4, where
  - τ_1 = (κ_23 + κ_24 + κ_34 - 1)/2,
  - τ_2 = (κ_13 + κ_14 + κ_34 - 1)/2,
  - ω_3 = κ_13 + κ_23 + κ_34 - 1,
  - ω_4 = κ_14 + κ_24 + κ_34 - 1.

Indeed (U) gives f_3, f_4 ≥ 0. The first four rows of the table are (U) or (V), according to which term of the minimum is the smaller one, and q_34 ≥ 0 is in (V). In the last four rows the differences on the left side are ≥ 0 by (U). These rows are trivial if the coefficient 2α - 1 is ≤ 0, or if f_3 or f_4 equals the difference on the left side, because 2α - 1 ≤ 1; otherwise they are (X). Finally (7) for the four choices of the two minima is (M).

Under (12) the pairs τ_1, τ_2 and V_31, V_32 and V_42, V_41 are exchanged, and ω_3, ω_4 stay. Under (34) the pairs ω_3, ω_4 and V_31, V_41 and V_42, V_32 are exchanged, and τ_1, τ_2 stay. Note that τ_1 + τ_2 = (ω_3 + ω_4)/2.

**Step 2: the choice of t.** Let ω = max(ω_3, ω_4) and y₊ = max(y, 0).

- *Case I:* ω ≥ (τ_1)₊ + (τ_2)₊. We look for a solution with t = ω, t_1 ≥ (τ_1)₊ and t_2 ≥ (τ_2)₊.
- *Case II:* ω < (τ_1)₊ + (τ_2)₊. Since τ_1 + τ_2 ≤ ω, at least one of τ_1, τ_2 is ≤ 0. We take t_1 = (τ_1)₊ and t_2 = (τ_2)₊, so at least one of them is 0.

In both cases (M) holds, and t is one of the numbers ω_3, ω_4, τ_1, τ_2, 0.

**Step 3: (V) holds.** We show that each of the five numbers ω_3, ω_4, τ_1, τ_2, 0 is at most each of κ_34, V_31, V_42, V_41, V_32. Since ω_4 is the image of ω_3 under (34) and τ_2 the image of τ_1 under (12), it is enough to treat ω_3, τ_1 and 0.

*Bound κ_34.* ω_3 ≤ κ_34 is κ_13 + κ_23 ≤ 1, and τ_1 ≤ κ_34 is κ_23 + κ_24 ≤ 1 + κ_34. Both are cases of (5).

*ω_3.* By (I1), V_31 - ω_3 = 1 + κ_24 - κ_23 - κ_34 - 2α_31κ_24 ≥ 0. By (I2), V_42 - ω_3 = 1 + κ_24 - κ_23 - κ_34 - 2α_42κ_13 ≥ 0. The bounds V_32 and V_41 are the images of these two under (12), which leaves ω_3 fixed.

*τ_1.* By (I1), and by (6) in the form κ_13 = α_31 + α_34κ_14 - ν_3,

&emsp;2(V_31 - τ_1) = (1 + κ_24 - κ_23 - κ_34 - 2α_31κ_24) + 2κ_13 - 2α_31κ_24 = α_31(1 - κ_14 - κ_24) + 2α_31(1 - κ_24) + 2α_34κ_14 ≥ 0.

By (I2), 2(V_42 - τ_1) = (1 + κ_24 - κ_23 - κ_34 - 2α_42κ_13) + 2κ_13(1 - α_42) ≥ 0. The bounds V_41 and V_32 are the images of these two under (34), which leaves τ_1 fixed.

*0.* V_31 ≥ 0 is clear if α_31 ≤ ½. Let α_31 > ½. The sum of (6) for u = 3, y = 2 and u = 3, y = 4 is ≥ 0, which gives 2ν_3 ≤ (1 - α_31)(1 + κ_24) + α_31κ_14. Insert κ_13 = α_31 + α_34κ_14 - ν_3 and drop 2α_34κ_14 ≥ 0:

&emsp;2V_31 ≥ 2α_31 - (1 - α_31)(1 + κ_24) - α_31κ_14 + 2κ_24(1 - 2α_31) = (3α_31 - 1)(1 - κ_24) - α_31κ_14 ≥ (2α_31 - 1)(1 - κ_24) ≥ 0,

because κ_14 ≤ 1 - κ_24. The other three are the images of V_31: V_32 under (12), V_41 under (34), and V_42 under both.

**Step 4: (τ_1)₊ and (τ_2)₊ satisfy (U).** By (I1), 2κ_24(1 - α_31) - 2τ_1 = 1 + κ_24 - κ_23 - κ_34 - 2α_31κ_24 ≥ 0. The image under (34) is τ_1 ≤ κ_23(1 - α_41). The images of these two under (12) are τ_2 ≤ κ_14(1 - α_32) and τ_2 ≤ κ_13(1 - α_42). The four bounds in (U) are ≥ 0, so they are also at least (τ_1)₊ and (τ_2)₊.

**Step 5: (X) holds.** The conditions for α_23, α_14 and α_24 are the images of the one for α_13 under (12), (34) and both. The set of the choices of (t_1, t_2) treated in (a), and the one in (b), is invariant under (12) and (34). So let α_13 > ½ and put φ = 2α_13 - 1, 0 < φ ≤ 1.

*(a) Case I, that is t is ω_3 or ω_4, t_1 ≥ τ_1 and t_2 ≥ τ_2.* With t_2 = t - t_1 the condition reads t_1 ≥ ξ := (t - κ_13 + φκ_24)/(1 + φ). We show ξ ≤ τ_1. Recall that τ_1 = κ_24 + (κ_23 + κ_34 - 1 - κ_24)/2.

- For t = ω_3 we have ξ = κ_24 + (κ_23 + κ_34 - 1 - κ_24)/(1 + φ). The numerator is ≤ 0 by (5), and 1 + φ ≤ 2. So ξ ≤ τ_1.
- For t = ω_4 we have ξ = κ_24 + (κ_14 + κ_34 - 1 - κ_13)/(2α_13). So ξ ≤ τ_1 is equivalent to κ_14 + κ_34 - 1 - κ_13 ≤ α_13(κ_23 + κ_34 - 1 - κ_24). By (I7) the right side minus the left side is (1 - α_14)(1 + κ_23 - κ_24 - κ_34), which is ≥ 0 by (5).

*(b) Case II.* Here (t_1, t_2) is (0, (τ_2)₊) or ((τ_1)₊, 0).

- Let t_1 = 0 and t_2 = τ_2 ≥ 0. We need κ_13 - τ_2 - φκ_24 ≥ 0. This is affine in φ, so it is enough to check φ = 0 and φ = 1. For φ = 0, 2(κ_13 - τ_2) = 1 + κ_13 - κ_14 - κ_34 ≥ 0 by (5). For φ = 1, use t = τ_2 ≥ ω_4: κ_13 - κ_24 - τ_2 = κ_13 - κ_24 + τ_2 - 2τ_2 ≥ κ_13 - κ_24 + ω_4 - 2τ_2 = 0.
- Let t_2 = 0 and t_1 = (τ_1)₊. We need κ_13 - φκ_24 + φt_1 ≥ 0. By (I6), κ_13 - φκ_24 = (α_13 - α_12)(1 - κ_23 - κ_24) + α_14κ_34, and α_13 > ½ > α_12 because the α_1j have the sum 1. If κ_23 + κ_24 ≤ 1, this is ≥ 0. Otherwise let θ = κ_23 + κ_24 - 1 > 0. By (5) θ ≤ κ_34, so t_1 ≥ τ_1 = (θ + κ_34)/2 ≥ θ. Since φ = α_13 - α_12 - α_14, we get φt_1 + α_14κ_34 ≥ (α_13 - α_12)θ, which is what is needed.

**Step 6: Case II is solved.** (M), (V), (U) and (X) hold by Steps 2 to 5. It remains to check (L).

- Let t_1 = τ_1 > 0 and t_2 = 0, so τ_2 ≤ 0. The second inequality in (L) holds since α_12 ≤ ½ and τ_1 ≤ κ_34. The first one is κ_34 - τ_1 ≥ 2α_21κ_34, that is 1 + κ_34 - κ_23 - κ_24 ≥ 4α_21κ_34. As τ_2 ≤ 0 means κ_13 + κ_14 ≤ 1 - κ_34, the left side is by (I5) at least α_21(2 + 2κ_34) ≥ 4α_21κ_34.
- The case t_1 = 0 and t_2 = τ_2 > 0 is the image under (12).
- For t_1 = t_2 = 0 (L) holds by Lemma 5.

**Step 7: Case I is solved.** By the symmetry (34), which leaves the condition of Case I unchanged, let ω = ω_3. So t = ω_3 and κ_34 - t = 1 - κ_13 - κ_23 ≥ 0. (M) and (V) hold by Steps 2 and 3, and (X) by Step 5(a), as soon as t_1 ≥ (τ_1)₊ and t_2 ≥ (τ_2)₊. On the line t_1 + t_2 = t the conditions (L) read

&emsp;2α_21(t_1 + κ_34 - t) ≤ κ_34 - t and 2α_12(t_2 + κ_34 - t) ≤ κ_34 - t.

For α_21 > 0 the first one is t_1 ≤ ξ_1 := (κ_34 - t)(1/(2α_21) - 1), and for α_21 = 0 it always holds. In the same way the second one is t_2 ≤ ξ_2 := (κ_34 - t)(1/(2α_12) - 1), or always holds. So we need t_1 + t_2 = t with

- t_1 ≥ (τ_1)₊, and t_1 at most each of κ_24(1 - α_31), κ_23(1 - α_41), ξ_1,
- t_2 ≥ (τ_2)₊, and t_2 at most each of κ_14(1 - α_32), κ_13(1 - α_42), ξ_2,

where ξ_1 or ξ_2 is left out if α_21 = 0 or α_12 = 0. In terms of t_1 these are lower bounds (τ_1)₊ and t minus an upper bound of t_2, and upper bounds t - (τ_2)₊ and those of t_1. So a solution exists if and only if

- (i) (τ_1)₊ + (τ_2)₊ ≤ t,
- (ii) (τ_1)₊ is at most each upper bound of t_1, and (τ_2)₊ at most each upper bound of t_2,
- (iii) each upper bound of t_1 plus each upper bound of t_2 is at least t.

(i) is the condition of Case I. The exchange (12) leaves t = ω_3 fixed, so it may be used in (ii) and (iii).

*(ii)* For the bounds from (U) this is Step 4. By Lemma 5 ξ_1 ≥ 0. Next, τ_1 ≤ ξ_1 is equivalent to α_21(2τ_1 + 2(κ_34 - t)) ≤ κ_34 - t, and 2τ_1 + 2(κ_34 - t) = 1 + κ_24 + κ_34 - κ_23 - 2κ_13. By (I4)

&emsp;1 - κ_13 - κ_23 - α_21(1 + κ_24 + κ_34 - κ_23 - 2κ_13) = α_21(1 + κ_23 - κ_24 - κ_34) + α_24(1 + κ_14 - κ_13 - κ_34) ≥ 0

by (5). The statement on (τ_2)₊ and ξ_2 is the image under (12).

*(iii)* There are nine pairs of bounds.

1. κ_24(1 - α_31) + κ_14(1 - α_32) = t + 3ν_3 ≥ t, by inserting (6) for u = 3 into t = κ_13 + κ_23 + κ_34 - 1.
2. κ_23(1 - α_41) + κ_13(1 - α_42) - t = 1 - κ_34 - α_41κ_23 - α_42κ_13. By (I3), 1 - κ_34 ≥ α_41(1 - κ_13) + α_42(1 - κ_23), and 1 - κ_13 ≥ κ_23, 1 - κ_23 ≥ κ_13. So this is ≥ 0.
3. κ_24(1 - α_31) + κ_13(1 - α_42) - t = 1 + κ_24 - κ_23 - κ_34 - α_31κ_24 - α_42κ_13 ≥ 0, by the mean of (I1) and (I2).
4. κ_23(1 - α_41) + κ_14(1 - α_32) ≥ t is the image of 3 under (12).
5. ξ_1 + κ_13(1 - α_42) ≥ t is equivalent to 1 - κ_13 - κ_23 ≥ 2α_21(κ_34 - κ_13 + α_42κ_13). By (I4) the left side minus the right side is at least 2α_21(1 - κ_34 - α_42κ_13), and 1 - κ_34 ≥ α_42(1 - κ_23) ≥ α_42κ_13 by (I3).
6. ξ_1 + κ_14(1 - α_32) ≥ t is equivalent to 1 - κ_13 - κ_23 ≥ 2α_21(κ_34 - κ_14 + α_32κ_14). By (I4) the left side minus the right side is at least 2α_21(1 + κ_14 - κ_13 - κ_34 - α_32κ_14), and 1 + κ_14 - κ_13 - κ_34 ≥ 2α_32κ_14 by the image of (I1) under (12).
7. κ_23(1 - α_41) + ξ_2 ≥ t is the image of 5 under (12).
8. κ_24(1 - α_31) + ξ_2 ≥ t is the image of 6 under (12).
9. ξ_1 + ξ_2 ≥ t is equivalent to (κ_34 - t)(1/(2α_21) + 1/(2α_12) - 1) ≥ κ_34. By (I4) and its image under (12), κ_34 - t = 1 - κ_13 - κ_23 is at least 2α_21(1 - κ_13) and at least 2α_12(1 - κ_23). So the left side is at least (1 - κ_13) + (1 - κ_23) - (1 - κ_13 - κ_23) = 1 ≥ κ_34.

So there is a solution in Case I as well. The law satisfies the assumption of Lemma 4 and all conditions (8), and Theorem 2 with μ = m gives EC ≤ T/2. ∎

## 9. Proof of Theorem D

Scale so that T = r_1 + r_2 = 1. Let u be the centre and c_i = 1/r_i, so c(u) = Σ_i c_i and a_i = c_i/c(u). We have δ_1 = -δ_2 ≤ 0 and δ_i ≥ δ_2 ≥ 0 for i ≥ 3. For different leaves κ(i,j) = 1 - r_i - r_j = (δ_i + δ_j)/2 ≥ 0, and the sum over all pairs of leaves is (N-1)(δ_1 + ... + δ_N)/2 = (N-1)Γ/2 ≤ 1 by (a).

**Condition (b) for N ≥ 5.** Here (a) gives Γ ≤ 1/2. Then all δ_z ≤ 1/2, so c_z = 2/(1-δ_z) ≤ 4, while r_i + r_j < 1 implies c_i + c_j > 4. So (b) holds.

**The law.** Each pair {i,j} of leaves is the only block with two leaves with probability κ(i,j), and all leaves are separate with the remaining probability σ. Then the centre copies as in Section 6. Since c(u,i)R(u,i) = 1, we have 2m_i = 1 and 2m_u = 2 - N, so 2m'\_v = 1 - (N-2)a_v.

**The value F_v.** Fix a leaf v. In the sums below i, j, k, z are leaves different from v and from each other, sums over {i,j} are over unordered pairs, and κ_v = Σ_j κ(v,j). The leaf v is joined to u only, so F_v = c_v E[Δ_(b(u)) - Δ_(b(v))], and this difference is 0 if u ~ v. Let p^(j)\_j and p^(j)\_i be the values of the blocks {j,u} and {i} when j and u are merged and all else is separate. Let p^(iju) be the value of {i,j,u} with all else separate, and p^(ij|ku) the value of {k,u} when {i,j} and {k,u} are merged. If all leaves are separate and u joins j, the difference is p^(j)\_j. If v and i are merged, it is p^(j)\_j - p^(j)\_i when u joins j ≠ i, and 0 when u joins v or i. So

&emsp;F_v/c_v = Σ_j a_j(σ + κ_v - κ(v,j))p^(j)\_j - Σ_j a_j Σ_(i≠j) κ(v,i)p^(j)\_i + Σ_({i,j}) κ(i,j) [ (a_i+a_j)p^(iju) + Σ_k a_k p^(ij|ku) ].

Let p_y and p_u be the values when all of V \ {v} is separate. By Lemma 1, p^(j)\_j ≥ p_j + p_u and p^(j)\_i ≤ p_i.

For the square bracket with κ(i,j) > 0 let y_z and y_u be the values of z and u when only i and j are merged. Then y_z ≤ p_z, p^(ij|ku) ≥ y_k + y_u ≥ y_k, and p^(iju) ≥ (1 - y_u - Σ_z y_z) + y_u = 1 - Σ_z y_z, with z over the leaves other than v, i, j. So the bracket is at least (a_i+a_j)(1 - Σ_z y_z) + Σ_z a_zy_z. By (b) a_z ≤ a_i + a_j, so this does not increase in any y_z, and the bracket is at least

&emsp;(a_i+a_j)(p_i + p_j + p_u) + Σ_k a_kp_k.

Hence F_v/c_v is at least the value that one gets when each block has the sum of the p_y of its elements, minus p_u·Σ_({i,j}) κ(i,j) Σ_k a_k.

This additive value is Σ_y p_y(D(v,y) - D(u,y)), with y over the leaves other than v and y = u. For different leaves D(x,y) = r_x + r_y, and D(u,y) = Σ_(x≠y) a_x(r_x + r_y) = r_y + (N-2)/c(u), because a_xr_x = 1/c(u). So

- for a leaf y ≠ v: D(v,y) - D(u,y) = r_v - (N-2)/c(u) = 2m'\_v/c_v,
- for y = u: D(v,u) = r_v + (N-2)/c(u) = 2m'\_v/c_v + 2(N-2)/c(u).

Since the p_y with p_u add up to 1, F_v ≥ 2m'\_v follows from

&emsp;Λ := Σ_({i,j}) κ(i,j) Σ_k c_k ≤ 2(N-2).  (9)

**Proof of (9).** Let S_k be the sum of κ(i,j) over the pairs of leaves that contain neither v nor k. Since c_k = 2/(1-δ_k) = 2 + 2δ_k/(1-δ_k),

&emsp;Λ = Σ_(k≠v) c_kS_k = 2Σ_(k≠v) S_k + Σ_(k≠v) 2δ_kS_k/(1-δ_k).

Each pair without v is counted for N-3 leaves k, so the first part is at most 2(N-3). In the second part the term k = 1 is ≤ 0. For k ≥ 2 the pairs that contain k have the sum ((N-1)δ_k + Σ_(j≠k) δ_j)/2 ≥ (N-1)δ_k/2, where j runs over all leaves other than k; here Σ_(j≠k) δ_j = Γ - δ_k ≥ 0, for k = 2 because Γ ≥ (N-2)δ_2. So S_k ≤ 1 - (N-1)δ_k/2 ≤ 1 - δ_k. Therefore the second part is at most 2Σ_(k≥2) δ_k = 2(Γ + δ_2) ≤ 2Γ(N-1)/(N-2) ≤ 4/(N-2) ≤ 2. Together Λ ≤ 2(N-2). ∎

## 10. Scope

The bound EC ≤ T/2 is proved here for all reversible chains with at most 4 states (for 2 states EC = π_1π_2T ≤ T/4, see also [1]) and for the classes of Theorems A, B and D and Corollary A.2. For general reversible chains the best constant on these pages is that of Theorem 9 in the [README](README.md). Theorem E does not say that ½ is the best constant for 4 states; the complete graph with 4 states and uniform stationary law has EC = 3T/8. Birth-death chains satisfy the stronger bound EC ≤ T/4 by Theorem 3 in [`SPECIAL_CHAINS.md`](SPECIAL_CHAINS.md).

## References

1. Z. Loevseth. The mean coalescence time of reversible random walks is less than the maximal commute time. Hexagon preprint 2612.06349, version 2, 2026.
