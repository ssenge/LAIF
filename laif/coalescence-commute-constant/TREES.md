# Trees and networks with a tree resistance metric: EC ≤ T/2 for every stationary law

Setting as in the [README](README.md) and in [`HALF.md`](HALF.md): c(x,y) = c(y,x) ≥ 0 are the conductances of a finite connected network on a set V with n ≥ 2 states, c(x,x) = 0, π is a probability law with all π_x > 0, and Q(x,y) = c(x,y)/π_x for x ≠ y are the jump rates of a reversible chain. R(x,y) is the commute time, which is the effective resistance of the network and does not depend on π. T = max R, and C is the coalescence time of independent walks started from all states, where walks that meet move together from then on.

C has the law of the consensus time of the voter model with n different initial opinions, and other initial opinions reach consensus no later. So every bound on EC below also holds for the mean consensus time from arbitrary initial opinions.

## 1. Results

A *metric tree* is a finite tree whose edges are segments of positive length, with d(p,q) the length of the path [p,q] between two of its points. R is called a *tree metric* if there is a metric tree Γ that contains V and satisfies d(x,y) = R(x,y) for all x, y in V. The tree may have branch points that are not states.

**Theorem G.** If R is a tree metric, then EC ≤ T/2 for every reversible chain with these conductances, whatever its stationary law.

By the four-point criterion R is a tree metric if and only if, for all x, y, z, w in V, the two largest of the sums R(x,y) + R(z,w), R(x,z) + R(y,w) and R(x,w) + R(y,z) are equal. In terms of networks, R is a tree metric if and only if the network arises from a weighted tree by eliminating some of its vertices (Section 4).

**Corollary G.1.** Every reversible chain whose conductances are positive exactly on the edges of a tree has EC ≤ T/2.

**Corollary G.2.** Let c(x,y) = a_x a_y for x ≠ y, with any a_x > 0. Then EC ≤ T/2 for every stationary law. The complete graph with equal conductances is a special case.

**Corollary G.3.** Suppose that each block (maximal connected subnetwork without a cut vertex) of the network has at most 3 states, or has product conductances as in Corollary G.2, with numbers a_x that may depend on the block. Then EC ≤ T/2 for every stationary law.

**Sharpness.** The constant ½ cannot be lowered, neither in Corollary G.2 nor for trees.

- For the complete graph with n states, all conductances 1 and uniform π, k walks lose one walk at the rate k(k-1)n. So EC = Σ_(k=2..n) 1/(k(k-1)n) = (1 - 1/n)/n. As R = 2/n for all pairs, EC = ½(1 - 1/n)·T, as noted in [1].
- For the star with N ≥ 2 leaves, all conductances 1, π = ε at the centre and (1-ε)/N at each leaf, T = 2 and EC → ½(1 - 1/N)·T as ε → 0. This is shown at the end of Section 4.

## 2. A lemma on polynomials

Let U be a finite set and F a symmetric function on U × U with values in [0,1]. For B ⊂ U and t in [0,∞)^U put

&emsp;Ξ_B(t) = Σ_(S⊂B) (-1)^|S| · Π_(x∈S) t_x · Π_({x,y}⊂S, x≠y) F(x,y), with Ξ_∅ = 1.

This is a polynomial of degree at most 1 in each t_x, and it depends only on the t_x with x in B. The values F(x,x) do not occur. Write B-y and B+y for B without y and B with y, F_y for the vector with entries F(x,y), and t∘τ for the coordinatewise product. Sorting the sets S by whether they contain y gives, for y in B,

&emsp;Ξ_B(t) = Ξ_(B-y)(t) - t_y Ξ_(B-y)(t∘F_y), so ∂Ξ_B/∂t_y = -Ξ_(B-y)(t∘F_y).  (1)

Let P_B be the set of all t ≥ 0 with Ξ_S(t) > 0 for every S ⊂ B. Fix weights w_x > 0 for x in U, and put Z_B(s) = Ξ_B(sw) for s ≥ 0. Let σ(B) be the smallest positive zero of Z_B, with σ(∅) = ∞.

**Lemma 1.**

1. If t is in P_B and 0 ≤ τ ≤ t in every coordinate, then τ is in P_B and Ξ_B(τ) ≥ Ξ_B(t).
2. For every vector γ in [0,1]^U the quotient Ξ_B(t∘γ)/Ξ_B(t) is nondecreasing in each coordinate of t on P_B.
3. For B ≠ ∅ the number σ(B) is finite. For every B and 0 ≤ s < σ(B) the vector sw is in P_B. For S ⊂ B one has σ(S) ≥ σ(B).
4. If u is in U but not in B, then σ(B+u) ≤ σ(B), and Z_(B+u)(s) ≤ 0 for σ(B+u) ≤ s < σ(B).

Parts 1 to 3 are standard facts on partition functions of lattice gases with hard or soft core repulsion at negative activity, see [2]. A short proof is included.

Proof. *Part 1* is proved by induction on the size of B. It is enough to lower one coordinate t_y. If y is not in S ⊂ B, then Ξ_S does not change. If y is in S, then t is in P_(S-y) and t∘F_y ≤ t, so Ξ_(S-y)(t∘F_y) ≥ Ξ_(S-y)(t) > 0 by the induction hypothesis. By (1), Ξ_S does not decrease when t_y is lowered.

*Part 2* is proved by induction on the size of B as well; for B = ∅ the quotient is 1. For y in B and t in P_B let

&emsp;r_y(t) = -∂ ln Ξ_B(t)/∂t_y = Ξ_(B-y)(t∘F_y)/Ξ_B(t) = 1/( Ξ_(B-y)(t)/Ξ_(B-y)(t∘F_y) - t_y ),

where the last step is (1). By part 1 both Ξ_B(t) and Ξ_(B-y)(t∘F_y) are positive, so r_y(t) > 0. The quotient in the last denominator does not depend on t_y, and by the induction hypothesis with γ = F_y it is nonincreasing in the other coordinates. So r_y is nondecreasing in every coordinate. Since t∘γ ≤ t, the derivative of ln(Ξ_B(t∘γ)/Ξ_B(t)) with respect to t_y is

&emsp;r_y(t) - γ_y r_y(t∘γ) ≥ (1 - γ_y) r_y(t) ≥ 0.

By part 1 the set P_B contains with two points τ ≤ t every point between them, so integration along the coordinates gives the claim.

*Part 3.* On P_B we have Ξ_S(t) ≥ Ξ_B(t) for all S ⊂ B, because by (1) and part 1 adding an element to a set does not increase Ξ. By part 1 the s ≥ 0 with sw in P_B form an interval that contains 0, and by continuity it is relatively open in [0,∞). Let s_0 be its supremum. For s < s_0 and y in B, 0 < Z_B(s) ≤ Z_({y})(s) = 1 - s w_y, so s_0 is finite. At s_0 all Z_S with S ⊂ B are ≥ 0 by continuity, and one of them is 0. Since Z_S(s_0) ≥ Z_B(s_0) ≥ 0, also Z_B(s_0) = 0. As Z_B > 0 on [0,s_0), this gives s_0 = σ(B), and no Z_S with S ⊂ B has a zero in (0,s_0).

*Part 4.* The first statement is contained in part 3. For 0 ≤ s < σ(B), (1) gives

&emsp;Z_(B+u)(s)/Z_B(s) = 1 - s w_u · Ξ_B(sw∘F_u)/Z_B(s).

The last quotient is positive, and by part 2 it is nondecreasing in s. So the left side is decreasing in s. If σ(B+u) < σ(B), it vanishes at σ(B+u) and is ≤ 0 from there on. ∎

## 3. Proof of Theorem G

Multiplying all conductances by T divides all times by T, so let T = 1. Let Γ be a metric tree for R. We may replace Γ by the union of all paths between states, so that every point of Γ lies on a path between two states.

**The centre and the function F.** Let o be the midpoint of a path of length 1 between two states x_0 and x_1. For p in Γ let q be the point where [p,o] meets [x_0,x_1] first. One of x_0, x_1, say x_1, is not on the same side of o as q, so [p,x_1] contains o and d(p,x_1) = d(p,o) + ½. For p in V this is at most 1, so d(o,p) ≤ ½. If p ≠ o is not a state, then p lies on a path between two states, and for at least one of them, x, the path [o,x] contains p. So d(o,p) ≤ ½ for all p in Γ.

For p in Γ and y in V put

&emsp;F(p,y) = 1 - 2·length([o,p] ∩ [o,y]).

Then 0 ≤ F ≤ 1, F(o,y) = 1, and F is symmetric on V × V. F(x,y) = 0 and F(x,x) = 1 may occur. From here on Ξ_B, Z_B and σ(B) are those of Section 2 with U = V, this F and w = π. We write F_p for the vector with entries F(p,y), y in V, and π(B) = Σ_(x∈B) π_x.

**The potential.** For B ⊂ V let Y_B(s) = Z_B(s) for 0 ≤ s < σ(B) and Y_B(s) = 0 for s ≥ σ(B). By Lemma 1, Y_B ≥ 0. Put

&emsp;H(B) = ∫\_0^∞ [ 1 - Y_B(s) - s π(B)·1{s<1} ] ds/s², so H(∅) = 0.

Since Z_B(s) = 1 - s π(B) + O(s²), the integrand is bounded near 0, and it is between 0 and 1/s² for s > 1. So the integral is finite.

**The voter model.** The state x takes the opinion of y at rate c(x,y)/π_x. Let A be the set of holders of one opinion, B = V \ A, and suppose that A and B are not empty. Let 𝓛 be the generator. The set B gains u in A at rate Σ_(v∈B) c(u,v)/π_u and loses v in B at rate Σ_(u∈A) c(u,v)/π_v. So with

&emsp;D_u = (H(B+u) - H(B))/π_u for u in A, D_v = (H(B) - H(B-v))/π_v for v in B,

&emsp;𝓛H(B) = Σ_(u∈A, v∈B) c(u,v)(D_u - D_v).  (2)

**A function on Γ.** Write σ = σ(B), which is finite, and for p in Γ let

&emsp;Φ_p(s) = Ξ_B(sπ∘F_p) for 0 ≤ s < σ, ψ(p) = ∫\_0^∞ [ Φ_p(s)·1{s<σ} - 1{s<1} ] ds/s = ln σ + ∫\_0^σ (Φ_p(s) - 1) ds/s.

By Lemma 1, Φ_p(s) > 0 for s < σ. The last integrand is a polynomial in s, since Φ_p(0) = 1.

**Lemma 2.** D_u ≤ ψ(u) for u in A, and D_v ≥ ψ(v) for v in B.

Proof. The definition gives π_uD_u = ∫\_0^∞ [ Y_B(s) - Y_(B+u)(s) - s π_u·1{s<1} ] ds/s². For s < σ(B+u) the difference Y_B - Y_(B+u) is Z_B - Z_(B+u) = s π_u Φ_u(s) by (1). For σ(B+u) ≤ s < σ it is Z_B(s), and by part 4 of Lemma 1 this is at most Z_B(s) - Z_(B+u)(s) = s π_u Φ_u(s). For s ≥ σ it is 0. This gives the first inequality.

In the same way π_vD_v = ∫\_0^∞ [ Y_(B-v)(s) - Y_B(s) - s π_v·1{s<1} ] ds/s². For s < σ, (1) gives Y_(B-v) - Y_B = s π_v Ξ_(B-v)(sπ∘F_v), and

&emsp;Φ_v(s) = Ξ_(B-v)(sπ∘F_v) - s π_v F(v,v) Ξ_(B-v)(sπ∘F_v∘F_v) ≤ Ξ_(B-v)(sπ∘F_v),

since the subtracted term is ≥ 0 by Lemma 1. For s ≥ σ we have Y_(B-v) - Y_B = Y_(B-v) ≥ 0. ∎

**The network on Γ.** Regard Γ as an electrical network in which a segment has its length as resistance. Its vertices are the states, the branch points and o, and its *edges* are the segments between neighbouring vertices. For a function f on V let f̄ be its harmonic extension to Γ: it is continuous, linear on each edge, and at each vertex that is not a state its outgoing slopes add up to 0. Eliminating the vertices that are not states leaves a network on V whose effective resistances are d = R. The effective resistances of a connected network determine its conductances, so this network is the given one. Hence, for all functions f, g on V and every continuous extension ḡ of g to Γ that is continuously differentiable on each closed edge,

&emsp;Σ_({x,y}⊂V) c(x,y)(f(x) - f(y))(g(x) - g(y)) = ∫\_Γ f̄' ḡ' .  (3)

Indeed, integration by parts on the edges turns the right side into minus the sum, over all vertices p, of ḡ(p) times the sum of the outgoing slopes of f̄ at p. This sum of slopes is 0 at vertices that are not states, and at a state x it is -Σ_y c(x,y)(f(x) - f(y)).

**Lemma 3.** Let h be the harmonic extension of the indicator function of A. Then 𝓛H(B) ≤ -2h(o).

Proof. For each s the function p ↦ F(p,y) is linear on each edge, so on each edge ψ is a polynomial in the position. It is continuous on Γ. By (2), Lemma 2 and (3) with f = 1_A and ḡ = ψ, and by integration by parts,

&emsp;𝓛H(B) ≤ Σ_(u∈A, v∈B) c(u,v)(ψ(u) - ψ(v)) = ∫\_Γ h'ψ' = -∫\_Γ hψ'' - Σ_p h(p)m(p),  (4)

where p runs over all vertices and m(p) is the sum of the outgoing slopes of ψ at p. Here 0 ≤ h ≤ 1 by the maximum principle, and h = 0 on B.

*Edges.* Let p move along an edge away from o. Then F(p,y) falls with slope 2 if p lies on [o,y], and is constant otherwise. As Ξ_B has degree at most 1 in each coordinate, applying (1) twice gives

&emsp;Φ_p''(s) = 4s² Σ π_y π_z F(y,z) Ξ_(B-y-z)(sπ∘F_p∘F_y∘F_z) ≥ 0,

where the derivative is with respect to p, and the sum is over the ordered pairs of different y, z in B whose paths from o pass through p. The terms are ≥ 0 by Lemma 1. So ψ'' ≥ 0 on the edges.

*Vertices p ≠ o.* For y in B put e_y = 2sπ_y Ξ_(B-y)(sπ∘F_p∘F_y) ≥ 0. By (1), in a direction that leads away from o the outgoing slope of Φ_p(s) is the sum of e_y over the y in B that lie in this direction. In the direction towards o it is minus the sum of e_y over all y in B with p on [o,y]. If p is not in B, these add up to 0 for every s < σ, so m(p) = 0. If p is in B, then h(p) = 0.

*The vertex o.* If o is in B, then h(o) = 0. Otherwise every y in B lies in one of the directions at o, and F(o,·) = 1. So the sum of the outgoing slopes of Φ_p(s) at p = o is

&emsp;Σ_(y∈B) 2sπ_y Ξ_(B-y)(sπ∘F_y) = -2s Z_B'(s)

by (1), where Z_B' is the derivative in s. Therefore m(o) = ∫\_0^σ (-2Z_B'(s)) ds = 2(Z_B(0) - Z_B(σ)) = 2.

So the right side of (4) is at most -2h(o). ∎

**Summation.** Start with n different opinions. Let A_i be the set of holders of opinion i, B_i = V \ A_i, h_i the harmonic extension of the indicator function of A_i, and M = Σ_i H(B_i). Before consensus no A_i is V. If A_i is empty, it stays empty, H(B_i) = H(V) does not change any more, and h_i = 0. The sets A_i partition V, so Σ_i h_i = 1 on Γ. By Lemma 3 the drift of M before consensus is at most -2Σ_i h_i(o) = -2. The voter model has finitely many configurations and EC < ∞, so Dynkin's formula gives 2EC ≤ M_0 - M_1, where M_0 is the value of M at time 0 and M_1 the value at consensus. At consensus one B_i is empty and the others are V, so M_1 = (n-1)H(V). As Σ_x π(V-x) = n-1, the terms with 1{s<1} cancel, and

&emsp;M_0 - M_1 = Σ_x H(V-x) - (n-1)H(V) = ∫\_0^∞ [ 1 - Y_V(s) - Σ_x (Y_(V-x)(s) - Y_V(s)) ] ds/s².

Now let σ = σ(V). For s < σ, (1) gives Σ_x (Y_(V-x)(s) - Y_V(s)) = Σ_x sπ_x Ξ_(V-x)(sπ∘F_x) = -s Z_V'(s). For s ≥ σ this sum is ≥ 0 and Y_V(s) = 0. So

&emsp;M_0 - M_1 ≤ ∫\_0^σ [ 1 - Z_V(s) + s Z_V'(s) ] ds/s² + ∫\_σ^∞ ds/s².

The first integrand is the derivative of -(1 - Z_V(s))/s. As Z_V(σ) = 0 and (1 - Z_V(s))/s → π(V) = 1 for s → 0, the first integral is 1 - 1/σ, and the second one is 1/σ. Hence 2EC ≤ 1, that is EC ≤ T/2. ∎

## 4. The networks covered

**Elimination.** Eliminating a vertex of an electrical network does not change the effective resistances between the others. So the network that remains on V after elimination of vertices of a weighted tree has a tree metric R. Conversely, if R is a tree metric, then the network on Γ in Section 3 is a weighted tree, and the given network arises from it by elimination.

*Corollary G.1.* In a tree R(x,y) is the sum of 1/c over the edges of the path between x and y. ∎

*Corollary G.2.* Let a = Σ_x a_x. Take a star with the states as leaves, a centre that is not a state, and the conductance a·a_x between x and the centre. Elimination of the centre gives the conductances (a·a_x)(a·a_y)/(a·a) = a_x a_y. So R(x,y) = 1/(a·a_x) + 1/(a·a_y), which is a tree metric. ∎

*Corollary G.3.* Every metric on at most 3 points is a tree metric: for three points x, y, z take a star in which the leg to x has the length (R(x,y) + R(x,z) - R(y,z))/2 ≥ 0, and similarly for y and z; a leg of length 0 means that the state is the centre. So R restricted to each block is a tree metric, by this remark or by Corollary G.2. The effective resistance between two states of one block is the same in the block and in the whole network, and effective resistances add up at cut vertices. So gluing the metric trees of the blocks at the cut vertices gives a metric tree for R. ∎

*The star in the statement on sharpness.* A walk leaves a leaf at the rate N/(1-ε) and the centre at the rate N/ε, and from the centre it goes to a uniformly chosen leaf. As ε → 0, the time spent at the centre tends to 0, and so does the probability that two walks meet there. The walk that starts at the centre moves to a leaf, which is occupied with probability tending to 1. So in the limit there are N walks on the leaves, and k walks lose one at the rate kN·(k-1)/N = k(k-1). The limit law of C has the mean Σ_(k=2..N) 1/(k(k-1)) = 1 - 1/N, so the lower limit of EC is at least 1 - 1/N = ½(1 - 1/N)·T. As N can be taken arbitrarily large, this already shows that ½ cannot be lowered for trees. The mean converges to 1 - 1/N, because the tails of C are bounded uniformly in ε. Indeed, walks started from any set of states merge no later than walks from all states, so by the theorem their coalescence time has mean at most T/2 = 1, and by Markov's inequality this time exceeds 2 with probability at most ½. By the Markov property at the times 2, 4, ..., the probability of C > 2k is at most 2^(-k) for all k ≥ 1. ∎

## 5. Scope

Theorem G covers trees of every size, all stars, all chains with at most 3 states, and all product conductances, for every stationary law. In particular it contains Theorem D of [`HALF.md`](HALF.md) without the conditions (a) and (b), and Theorem B there without the condition η ≤ ζ: for η = 0 the network is a star, and for η > 0 the conductances are the products a_x a_y with a_0 = ζ/√η and a_i = √η for i ≥ 1.

It does not cover all networks. For the cycle with 4 states and equal conductances, scaled to T = 1, neighbours have R = ¾ and opposite states have R = 1. The three sums in the four-point criterion are 3/2, 3/2 and 2, so R is not a tree metric. This network is covered by Theorem E of [`HALF.md`](HALF.md).

Stronger bounds are known for parts of the class: EC ≤ ½(1 - Σ π_x²)·T for 3 states and for the complete graph with equal conductances [1], and EC ≤ T/4 for birth-death chains (Theorem 3 in the [README](README.md)).

## References

1. Z. Loevseth. The mean coalescence time of reversible random walks is less than the maximal commute time. Hexagon preprint 2612.06349, version 2, 2026.
2. A. D. Scott, A. D. Sokal. The repulsive lattice gas, the independent-set polynomial, and the Lovász local lemma. Journal of Statistical Physics, 2005. doi:10.1007/s10955-004-2055-4.
