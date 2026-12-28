# Networks with a root and small parts: EC ≤ max R(o,x) for every stationary law

Setting as in the [README](README.md): a finite connected network on a set V of n ≥ 2 states with conductances c_V(x,y) = c_V(y,x) ≥ 0, a probability law π on V with all π_x > 0, and the reversible chain with the jump rates c_V(x,y)/π_x from x to y ≠ x. C is the coalescence time of independent walks started from all states, where walks that meet move together from then on. The commute time between two states is their effective resistance in the network; it does not depend on π, and T is its maximum.

C has the law of the consensus time of the voter model with n different initial opinions, and other initial opinions reach consensus no later. So every bound on EC below also holds for the mean consensus time from arbitrary initial opinions.

This page bounds EC by the largest resistance to one vertex o, the root. The root may be a state, or an auxiliary vertex that is not a state. As in [1], the proof follows the holders of one opinion in the voter model with a potential.

## 1. Results

Let X be a finite set that contains V and the root o, and let c(x,y) = c(y,x) ≥ 0 be the conductances of a connected network on X, with c(x,x) = 0. The vertices in X \ V are eliminated: c_V are the conductances of the network on V that has the same effective resistances between states. For V = X nothing is eliminated and c_V = c. R(x,y) is the effective resistance in the network on X. If o is removed, the network falls into connected components; their vertex sets are called the *parts*. So every vertex other than o lies in exactly one part, and there is no edge between different parts.

**Theorem R.** Suppose that every part

- has at most 3 vertices, with any conductances between them and to o, or
- forms a tree together with o.

Then for every stationary law π

&emsp;EC ≤ r, where r = max_(x∈X) R(o,x).

**Corollary R.1.** If, in addition, r is attained at states in two different parts, then T = 2r, so EC ≤ T/2 for every stationary law.

For example, let two or more copies of one network with 3 states, with any conductances, be joined to o in the same way. Then EC ≤ T/2 for every stationary law, whether o is a state or not.

**Corollary R.2.** Let V be divided into sets of at most 3 states, let a_x > 0 for x in V, and let a be the sum of all a_x. Suppose that c_V(x,y) = a_x a_y/a if x and y lie in different sets, and c_V(x,y) ≥ a_x a_y/a if x ≠ y lie in the same set. Then EC ≤ r for every stationary law, where r is computed in the network with one more vertex o, the conductances a_x between o and x, c_V(x,y) - a_x a_y/a inside the sets, and 0 between different sets.

The constant 1 in EC ≤ r cannot be lowered. For the complete graph with n states, equal conductances and uniform π, EC = ½(1 - 1/n)·T [1]. Corollary R.2 with sets of one state gives a star with r = T/2.

*Proof of the corollaries.* For x and y in different parts R(x,y) = R(o,x) + R(o,y), as o is a cut vertex, and always R(x,y) ≤ R(o,x) + R(o,y) ≤ 2r. This gives Corollary R.1. For Corollary R.2, eliminating o from the network described there adds a_x a_y/a to the conductance between x and y, which gives c_V. Each part lies in one of the given sets, so Theorem R applies. ∎

## 2. A lemma on polynomials

Let F be a symmetric function on X × X with values in [0,1]. For B ⊂ X and a vector ξ ≥ 0 on X put

&emsp;Ξ_B(ξ) = Σ_(S⊂B) (-1)^|S| · Π_(x∈S) ξ_x · Π_({x,y}⊂S, x≠y) F(x,y), with Ξ_∅ = 1.

This polynomial has degree at most 1 in each ξ_x. We write B-y and B+y for B without y and B with y, F_y for the vector with the entries F(x,y), and ξ∘η for the coordinatewise product. For y in B, sorting the sets S by whether they contain y gives

&emsp;Ξ_B(ξ) = Ξ_(B-y)(ξ) - ξ_y Ξ_(B-y)(ξ∘F_y), so ∂Ξ_B/∂ξ_y = -Ξ_(B-y)(ξ∘F_y).  (1)

Let P_B be the set of all ξ ≥ 0 with Ξ_S(ξ) > 0 for every S ⊂ B. Extend π by 0 to X \ V. For B ⊂ V put Z_B(s) = Ξ_B(sπ) for s ≥ 0, and let σ(B) be the smallest positive zero of Z_B, with σ(∅) = ∞.

**Lemma 1.**

1. If ξ is in P_B and 0 ≤ η ≤ ξ in every coordinate, then η is in P_B and Ξ_B(η) ≥ Ξ_B(ξ).
2. For every vector θ with entries in [0,1] the quotient Ξ_B(ξ∘θ)/Ξ_B(ξ) is nondecreasing in each coordinate of ξ on P_B.
3. For ∅ ≠ B ⊂ V the number σ(B) is finite. For 0 ≤ s < σ(B) the vector sπ is in P_B. For S ⊂ B one has σ(S) ≥ σ(B).
4. If u is in V but not in B, then Z_(B+u)(s) ≤ 0 for σ(B+u) ≤ s < σ(B).

Parts 1 to 3 are standard facts on partition functions of lattice gases with repulsion at negative activity, see [2]. The lemma is also used in [`TREES.md`](TREES.md). A short proof is included.

Proof. *Part 1.* We use induction on the size of B and lower one coordinate ξ_y at a time. If y is not in S ⊂ B, then Ξ_S does not change. If y is in S, then Ξ_(S-y)(ξ∘F_y) ≥ Ξ_(S-y)(ξ) > 0 by the induction hypothesis, and by (1) Ξ_S does not decrease.

*Part 2.* We use induction on the size of B. For y in B and ξ in P_B let

&emsp;l_y(ξ) = -∂ ln Ξ_B(ξ)/∂ξ_y = Ξ_(B-y)(ξ∘F_y)/Ξ_B(ξ) = 1/( Ξ_(B-y)(ξ)/Ξ_(B-y)(ξ∘F_y) - ξ_y ).

By part 1 l_y(ξ) > 0. The quotient in the last denominator does not depend on ξ_y, and by the induction hypothesis it is nonincreasing in the other coordinates. So l_y is nondecreasing in every coordinate, and the derivative of ln(Ξ_B(ξ∘θ)/Ξ_B(ξ)) with respect to ξ_y is l_y(ξ) - θ_y l_y(ξ∘θ) ≥ (1 - θ_y) l_y(ξ) ≥ 0. By part 1 P_B contains with two points η ≤ ξ all points between them, so integration along the coordinates gives the claim.

*Part 3.* On P_B we have Ξ_S(ξ) ≥ Ξ_B(ξ) for all S ⊂ B, by (1). By part 1 and continuity the s ≥ 0 with sπ in P_B form an interval [0,s_0). For y in B and s < s_0, 0 < Z_B(s) ≤ 1 - sπ_y, so s_0 is finite. At s_0 all Z_S with S ⊂ B are ≥ 0 and one of them is 0. As Z_S(s_0) ≥ Z_B(s_0) ≥ 0, also Z_B(s_0) = 0. So s_0 = σ(B), and no Z_S with S ⊂ B has a zero in (0,s_0).

*Part 4.* For 0 ≤ s < σ(B), (1) gives Z_(B+u)(s)/Z_B(s) = 1 - sπ_u Ξ_B(sπ∘F_u)/Z_B(s). By part 2 this is decreasing in s. If σ(B+u) < σ(B), it vanishes at σ(B+u), and it is ≤ 0 from there on. ∎

## 3. Reduction to an inequality at each vertex

Multiplying all conductances by a constant divides EC and all resistances by it. So let r = ½ from here on.

For a function f on X let Λf(u) = Σ_(x∈X) c(u,x)(f(u) - f(x)). Let F be a random symmetric function on X × X with finitely many values, all of them functions into [0,1]. Then Ξ_B, Z_B and σ(B) are random as well. For ∅ ≠ B ⊂ V and x in X put

&emsp;ψ_B(x) = E ∫\_0^∞ [ Ξ_B(sπ∘F_x)·1{s<σ(B)} - 1{s<1} ] ds/s.

The integrals are finite, since the bracket is O(s) near 0 and vanishes for large s.

**Proposition 2.** Suppose that for every B with ∅ ≠ B ⊂ V, B ≠ V,

- (P1) Λψ_B(u) ≤ 0 for every u in X \ B with u ≠ o, and
- (P2) Λψ_B(o) ≤ -2 if o is not in B.

Then EC ≤ ½.

Proof. *The potential.* For B ⊂ V let Y_B(s) = Z_B(s) for s < σ(B) and Y_B(s) = 0 for s ≥ σ(B). Then Y_B ≥ 0. With π(B) = Σ_(x∈B) π_x let

&emsp;H(B) = E ∫\_0^∞ [ 1 - Y_B(s) - sπ(B)·1{s<1} ] ds/s², so H(∅) = 0.

As Z_B(s) = 1 - sπ(B) + O(s²), this is finite.

*The voter model.* The state x takes the opinion of y at the rate c_V(x,y)/π_x. Let A be the set of holders of one opinion and B = V \ A, both not empty, and let 𝓛 be the generator. Then

&emsp;𝓛H(B) = Σ_(u∈A, v∈B) c_V(u,v)(D_u - D_v), with D_u = (H(B+u) - H(B))/π_u and D_v = (H(B) - H(B-v))/π_v.

*Comparison: D_u ≤ ψ_B(u) and D_v ≥ ψ_B(v).* It is enough to compare the integrands for each value of F. For u in A, π_u D_u is the mean of the integral of [Y_B - Y_(B+u) - sπ_u·1{s<1}]/s². For s < σ(B+u), (1) gives Y_B - Y_(B+u) = sπ_u Ξ_B(sπ∘F_u). For σ(B+u) ≤ s < σ(B), part 4 of Lemma 1 gives Y_B - Y_(B+u) = Z_B ≤ Z_B - Z_(B+u) = sπ_u Ξ_B(sπ∘F_u). For s ≥ σ(B) the difference is 0. For v in B and s < σ(B), Y_(B-v) - Y_B = sπ_v Ξ_(B-v)(sπ∘F_v), and this is at least sπ_v Ξ_B(sπ∘F_v) by (1) and Lemma 1. For s ≥ σ(B) the difference Y_(B-v) - Y_B is ≥ 0.

*Drift.* Let h be the function on X that is 1 on A, 0 on B, and satisfies Λh = 0 on X \ V. Then 0 ≤ h ≤ 1. Solving the equations Λh = 0 on X \ V for the values of h there is the elimination of these vertices (a Schur complement), which leaves the network with the conductances c_V. So Λh(x) = Σ_(y∈V) c_V(x,y)(h(x) - h(y)) for x in V. By the symmetry of c,

&emsp;𝓛H(B) ≤ Σ_(u∈A, v∈B) c_V(u,v)(ψ_B(u) - ψ_B(v)) = Σ_(x∈X) ψ_B(x)Λh(x) = Σ_(x∈X) h(x)Λψ_B(x) ≤ -2h(o).

The last step uses (P1) and (P2), and h = 0 on B.

*Summation.* Start with n different opinions. Let A_j be the set of holders of opinion j, h_j the function h for A = A_j, and Θ = Σ_j H(V \ A_j). Before consensus no A_j is V. An empty A_j stays empty and does not contribute to the drift, and its h_j is 0. As the sets A_j partition V, Σ_j h_j = 1 on X. So the drift of Θ before consensus is at most -2. At consensus Θ = (n-1)H(V). The voter model has finitely many configurations and EC < ∞, so by Dynkin's formula

&emsp;2EC ≤ Σ_(x∈V) H(V-x) - (n-1)H(V) = E ∫\_0^∞ [ 1 - Y_V(s) - Σ_(x∈V) (Y_(V-x)(s) - Y_V(s)) ] ds/s²,

where the terms with 1{s<1} cancel because Σ_x π(V-x) = n-1. Fix a value of F and let σ = σ(V). For s < σ the sum over x is -sZ_V'(s) by (1), and for s ≥ σ it is ≥ 0. So the integral is at most

&emsp;∫\_0^σ [ 1 - Z_V(s) + sZ_V'(s) ] ds/s² + ∫\_σ^∞ ds/s² = (1 - 1/σ) + 1/σ = 1,

since the first integrand is the derivative of -(1 - Z_V(s))/s, and (1 - Z_V(s))/s tends to π(V) = 1 for s → 0. Hence 2EC ≤ 1. ∎

## 4. The random function

Let g(x,y) be two times the Green function of the network killed at o. That is, g(o,y) = 0, and for y ≠ o, Λg(·,y) is 2 at y and 0 at all other vertices except o. Then g is symmetric, g(x,x) = 2R(o,x) ≤ 1, and 0 ≤ g(x,y) ≤ min(g(x,x), g(y,y)). For x and y in different parts g(x,y) = 0.

Write k_x = c(o,x) and c(x) = Σ_(y∈X) c(x,y), so c(x) contains the term k_x. In all other sums below x, y, z run over the vertices of one part, unless another range is given. Then

&emsp;Σ_x k_x g(x,y) = 2 for every y,  (2)

&emsp;c(x)g(x,y) = Σ_z c(x,z)g(z,y) for x ≠ y.  (3)

Formula (2) is the sum of Λg(·,y) over the part.

**Definition of F.** Put F(o,o) = 0, F(o,x) = 1 for x ≠ o, and F(x,y) = 1 for x and y in different parts. Inside the parts F is chosen independently, as follows.

- *Tree part*, that is a part with more than 3 vertices that forms a tree with o: F(x,y) = 1 - g(x,y), not random.
- *Small part*, that is a part with at most 3 vertices: take a random partition of the part, and let F(x,y) = 0 if x and y are in the same block, in particular for x = y, and F(x,y) = 1 otherwise.

The law of the partition is this. With one vertex there is nothing to choose. Two vertices x, y are joined with probability g(x,y). For three vertices x, y, z let

&emsp;γ_x = g(y,z), γ_y = g(x,z), γ_z = g(x,y), α_u = 1 - k_u/c(u) for u = x, y, z, and t = min(γ_xα_x, γ_yα_y, γ_zα_z).

All three are joined with probability t; only x and y are joined with probability q_z = γ_z - t, and similarly for the other pairs; all are separate with probability 1 - γ_x - γ_y - γ_z + 2t. So any two vertices of a small part are joined with probability g(x,y).

*This is a probability law.* As 0 ≤ α_u ≤ 1, 0 ≤ t ≤ γ_u. For the last probability let u be one of the vertices and x, y the others. By (3)

&emsp;g(u,x) + g(u,y) = [ c(u,x)(g(x,x) + γ_u) + c(u,y)(γ_u + g(y,y)) ]/c(u) ≤ α_u(1 + γ_u),

so γ_x + γ_y + γ_z - 1 - 2γ_uα_u ≤ α_u + γ_u - 1 - α_uγ_u = -(1 - α_u)(1 - γ_u) ≤ 0 for each u.

**Separation of the parts.** Fix B as in Proposition 2 and write B(K) for the set of the elements of B in a part K. As F = 1 between different parts and between o and the parts, Ξ_B(ξ) is the product of the Ξ_(B(K))(ξ) over all parts K, times 1 - ξ_o if o is in B. So Y_B is the product of the Y_(B(K)), times (1 - sπ_o)₊ if o is in B, where (·)₊ is the positive part of a number. For a part K let W_K(s) be the product of E Y_(B(K'))(s) over all other parts K', times (1 - sπ_o)₊ if o is in B. By Lemma 1, W_K is continuous and nonincreasing, and W_K(0) = 1.

Let ψ₀ be the number obtained if Ξ_B(sπ∘F_x) in the definition of ψ_B(x) is replaced by Z_B(s), and put Δ_x = ψ_B(x) - ψ₀. Differences of ψ_B are differences of Δ. By independence, for x in the part K,

&emsp;Δ_x = E ∫\_0^(σ(B(K))) W_K(s)δ_x(s) ds, where δ_x(s) = [ Ξ_(B(K))(sπ∘F_x) - Z_(B(K))(s) ]/s ≥ 0,  (4)

and δ_x = 0 if B(K) is empty. Moreover Δ_o = 0 if o is not in B, and Δ_o ≥ 0 if o is in B, since Ξ_B(sπ∘F_o) = Z_(B-o)(s) ≥ Z_B(s).

For a part K let J_K = ∫\_0^∞ W_K(s)·(-d/ds)E Y_(B(K))(s) ds. If o is not in B, the product of all E Y_(B(K)) falls from 1 to 0, so Σ_K J_K = 1. As Δ_o ≥ 0, (P1) and (P2) follow if for every part K

- (Q1) Σ_(x∈K) c(u,x)Δ_x ≥ c(u)Δ_u for every u in K that is not in B, and
- (Q2) Σ_(x∈K) k_xΔ_x ≥ 2J_K.

If B(K) is empty, all terms are 0. So let B(K) be not empty.

## 5. Tree parts

Let K be a tree part, U = B(K) and 0 < s < σ(U). We show (Q1) and (Q2) with Δ_x replaced by δ_x(s) and J_K by -Z_U'(s). Multiplication by W_K(s) ≥ 0 and integration then give (Q1) and (Q2).

Regard the tree formed by K and o as a metric tree in which the edge between x and y has the length 1/c(x,y). Then g(x,y) is two times the length of the common part of the paths from o to x and from o to y. Define F(ω,y) = 1 - g(ω,y) by the same rule for all points ω of the metric tree and y in K. It has values in [0,1], and F(o,y) = 1. Let Φ(ω) = Ξ_U(sπ∘F_ω), so δ_x(s) = (Φ(x) - Φ(o))/s, also for x = o with δ_o = 0.

*Edges.* If ω moves along an edge away from o, then F(ω,y) falls with slope 2 if the path from o to y passes through ω, and is constant otherwise. As Ξ_U has degree at most 1 in each coordinate, applying (1) twice gives

&emsp;Φ''(ω) = 4s² Σ π_yπ_z F(y,z)Ξ_(U-y-z)(sπ∘F_ω∘F_y∘F_z) ≥ 0,

where the sum is over the ordered pairs of different y, z in U whose paths from o pass through ω. So Φ is convex on each edge, and c(u,x)(Φ(x) - Φ(u)) is at least the slope of Φ at u in the direction of a neighbour x.

*A vertex u of K that is not in U.* For y in U put ε_y = 2sπ_yΞ_(U-y)(sπ∘F_u∘F_y) ≥ 0. By (1) the slope of Φ at u in a direction away from o is the sum of the ε_y over the y in U that lie in this direction. The slope in the direction of o is minus the sum of the ε_y over all y in U whose path from o passes through u. As u is not in U, the slopes add up to 0. So Σ_x c(u,x)(Φ(x) - Φ(u)) ≥ 0, where x runs over K and o. This is (Q1) for δ, since δ_o = 0.

*The root.* The slopes of Φ at o in the directions of K add up to Σ_(y∈U) 2sπ_yΞ_(U-y)(sπ∘F_y) = -2sZ_U'(s) by (1). So Σ_(x∈K) k_x(Φ(x) - Φ(o)) ≥ -2sZ_U'(s), which is (Q2) for δ. ∎

## 6. Small parts: values of blocks

Let K be a small part, let β_x = π_x for x in B(K) and β_x = 0 for the other x in K, and β(b) = Σ_(x∈b) β_x for a block b. For a partition ρ of K we have Y_(B(K))(s) = Π_(b∈ρ) (1 - sβ(b))₊, and by (4) Δ_x is the mean of the *value* of the block that contains x, where the block b of ρ has the value

&emsp;∫\_0^∞ W_K(s)β(b)·1{sβ(b)<1}·Π_(b'∈ρ, b'≠b) (1 - sβ(b'))₊ ds ≥ 0.

At all but finitely many s the sum of the integrands over the blocks is W_K times minus the derivative of Π_b (1 - sβ(b))₊. So the sum of the values of all blocks is

&emsp;V_ρ = ∫\_0^∞ W_K(s)·(-d/ds)Π_(b∈ρ) (1 - sβ(b))₊ ds, and J_K = E V_ρ.

**Lemma 3.** Merge two blocks of ρ and call the new partition ρ'. Then the value of every other block does not increase, V_ρ' ≥ V_ρ, and the value of the new block is at least the sum of the values of the two merged blocks.

Proof. For ζ, ζ' ≥ 0 we have (1 - ζ - ζ')₊ ≤ (1 - ζ)₊(1 - ζ')₊. This gives the first statement. It also shows that the product Π_b (1 - sβ(b))₊ for ρ, call it G_1(s), is at least the product G_2(s) for ρ'. Both are 1 at s = 0 and 0 for large s, so integration by parts gives V_ρ' - V_ρ = ∫\_0^∞ (G_1(s) - G_2(s)) d(-W_K(s)) ≥ 0. The last statement follows from the first two. ∎

Let p_x be the value of {x} if all vertices of K are separate. If β_x = 0, then p_x = 0.

*One vertex x.* (Q1) is trivial, since Δ_x = 0 if x is not in B. By (2) k_x g(x,x) = 2, so k_x ≥ 2, and (Q2) reads k_xp_x ≥ 2p_x.

*Two vertices x, y.* Let p_x + p_y + e be the value of {x,y}, so e ≥ 0 by Lemma 3. For (Q1) let u = y, so p_y = 0 and e = 0, since β({x,y}) = β_x. Then Δ_x = p_x, Δ_y = g(x,y)p_x, and by (3) c(y,x)Δ_x - c(y)Δ_y = c(y,x)(1 - g(x,x))p_x ≥ 0. For (Q2) we have Δ_x = p_x + g(x,y)(p_y + e), similarly for y, and J_K = p_x + p_y + g(x,y)e. By (2)

&emsp;k_xΔ_x + k_yΔ_y - 2J_K = k_x(1 - g(x,x))p_x + k_y(1 - g(y,y))p_y + g(x,y)(k_x + k_y - 2)e ≥ 0,

since k_x + k_y ≥ 2 by (2) and g ≤ 1.

## 7. Small parts with three vertices

**(Q1).** Let u be a vertex of K that is not in B, and x, y the others. Then β_u = 0 and p_u = 0. Joining u to a block does not change any value. Let p_x + p_y + e be the value of the block of x and y if they are joined, so e ≥ 0. Any two vertices are joined with probability g, so

&emsp;Δ_x = p_x + γ_u(p_y + e), Δ_y = p_y + γ_u(p_x + e), Δ_u = g(u,x)p_x + g(u,y)p_y + te.

By (3), c(u,x)Δ_x + c(u,y)Δ_y - c(u)Δ_u is equal to

&emsp;c(u,x)(1 - g(x,x))p_x + c(u,y)(1 - g(y,y))p_y + c(u)(γ_uα_u - t)e ≥ 0,

because c(u,x) + c(u,y) = c(u)α_u and t ≤ γ_uα_u.

**Lower bounds for t.** Let k = k_x + k_y + k_z. By (2) and g ≤ 1, k ≥ 2. Put ν_z = 2 - k_x - k_y = 2 - k + k_z, and similarly ν_x, ν_y. We use two facts, which hold for all orders of x, y, z:

&emsp;ν_z ≤ k_zγ_x - k_x(1 - γ_z) and ν_z ≤ k_zγ_y - k_y(1 - γ_z),  (5)

&emsp;α_u ≥ γ_w for w ≠ u.  (6)

For (5) insert 2 = k_xγ_z + k_yg(y,y) + k_zγ_x, which is (2) for y, or the same formula for x, into ν_z, and use g ≤ 1. For (6) let v be the third vertex. By (3) γ_w = g(u,v) is Σ_x c(u,x)g(x,v)/c(u), which is at most α_u.

**Lemma 4.** Let I be the set of the vertices w of K with ν_w > 0. Then

- (a) Σ_(w∈I) γ_wν_w ≤ t·(k - 2 + Σ_(w∈I) ν_w), and
- (b) γ_wν_w ≤ tk_w for every w in K.

Proof. It is enough to prove both with t replaced by γ_uα_u, for each vertex u. If ν_w ≤ 0, (b) is trivial. As k - 2 + ν_w = k_w, (a) for a set I with one element is (b), and for empty I it is k ≥ 2.

*(b) for ν_z > 0.* For u = z use ν_z ≤ k_zγ_x and γ_x ≤ α_z. For u = x use γ_zν_z ≤ γ_zk_zγ_x and γ_z ≤ α_x. The case u = y is the same as u = x.

*(a) for I = {x,z}.* Here k - 2 + ν_x + ν_z = ν_x + k_z = ν_z + k_x.

Let u = x. By (5) γ_zν_z ≤ γ_xγ_zk_z - γ_zk_x(1 - γ_z). Also γ_xν_x(1 - γ_z) ≤ γ_zk_x(1 - γ_z), since γ_x ≤ 1 and ν_x ≤ k_xγ_z. The sum of the two gives γ_zν_z + γ_xν_x ≤ γ_xγ_z(ν_x + k_z) ≤ γ_xα_x(ν_x + k_z) by (6). The case u = z follows by exchanging x and z.

Let u = y, and put λ = c(y,x)/c(y) and μ = c(y,z)/c(y), so α_y = λ + μ. By (3)

&emsp;γ_z = λg(x,x) + μγ_y and γ_x = λγ_y + μg(z,z).  (7)

So γ_zν_z + γ_xν_x = λ(g(x,x)ν_z + γ_yν_x) + μ(γ_yν_z + g(z,z)ν_x). By ν_z ≤ k_zγ_y and ν_x ≤ k_xγ_y this is at most λγ_y(k_z + ν_x) + μγ_y(ν_z + k_x) = γ_yα_y(ν_x + k_z).

*(a) for I = K.* Here k - 2 + ν_x + ν_y + ν_z = 4 - k = ν_x + ν_z + k_y. By symmetry let u = y, and use λ, μ and (7) again. We have to show

&emsp;λν_z(g(x,x) - γ_y) + μν_x(g(z,z) - γ_y) + γ_yν_y ≤ (λ + μ)γ_yk_y.  (8)

Formula (2) for x and for z gives

&emsp;ν_y = k_yγ_z - k_x(1 - g(x,x)) - k_z(1 - γ_y) = k_yγ_x - k_x(1 - γ_y) - k_z(1 - g(z,z)).

By (7) γ_z and γ_x are at most λ + μ. So γ_yν_y - (λ + μ)γ_yk_y is at most -γ_y(1 - γ_y)k_z, and also at most -γ_y(1 - γ_y)k_x. By (5), and as γ_y ≤ g(x,x) ≤ 1 and γ_y ≤ g(z,z) ≤ 1, the first two terms in (8) are at most λγ_y(1 - γ_y)k_z and μγ_y(1 - γ_y)k_x. Since λ + μ ≤ 1, there is a convex combination of the two bounds in which the first one has a weight of at least λ and the second one a weight of at least μ. It gives (8). ∎

**(Q2).** If only x and y are joined, let p_z - N_z be the value of {z}, and p_x + p_y + p_z + M_z the sum of the two values. Then the block {x,y} has the value p_x + p_y + M_z + N_z. Define N_x, M_x, N_y, M_y similarly, and let p_x + p_y + p_z + m be the value of the block of all three. By Lemma 3

&emsp;0 ≤ N_z ≤ p_z and 0 ≤ M_z ≤ m.

Any two vertices are joined with probability g, so the terms with p_x, p_y, p_z contribute to Σ_x k_xΔ_x - 2J_K the sum over y of p_y(Σ_(x≠y) k_xg(x,y) + k_y - 2). By (2) the term for y is k_y(1 - g(y,y))p_y. Hence

&emsp;Σ_x k_xΔ_x - 2J_K = Σ_z k_z(1 - g(z,z))p_z + Σ_z q_z[ -ν_zM_z + (k - 2k_z)N_z ] + t(k - 2)m,  (9)

because k - k_z - 2 = -ν_z.

*The terms with M and m.* As 0 ≤ M_z ≤ m, their sum is at least m·[ t(k - 2) - Σ_(z∈I) (γ_z - t)ν_z ], which is ≥ 0 by Lemma 4 (a).

*The terms with N and p.* We show q_z(2k_z - k)N_z ≤ k_z(1 - g(z,z))p_z for each z. Let κ = k - k_z = k_x + k_y. Only the case k_z > κ matters. Then k_z > 0, and since k_z - ν_z = k - 2, Lemma 4 (b) gives q_z = γ_z - t ≤ γ_z(1 - ν_z/k_z) = γ_z(k - 2)/k_z ≤ (k - 2)/k_z. As N_z ≤ p_z, it is enough to show

&emsp;(k - 2)(k_z - κ) ≤ k_z²(1 - g(z,z)).

The left side is k_z(k_z - 2) + κ(2 - κ). With χ = k_xγ_y + k_yγ_x, (2) for z gives k_zg(z,z) = 2 - χ, so the right side is k_z(k_z - 2) + k_zχ. So we need κ(2 - κ) ≤ k_zχ. This is clear for κ ≥ 2. For κ < 2, (5) gives 2 - κ = ν_z ≤ k_z·min(γ_x,γ_y), and κ·min(γ_x,γ_y) ≤ χ.

So the right side of (9) is ≥ 0, and (Q2) holds. With Sections 4 to 6 this gives (P1) and (P2), and Proposition 2 gives EC ≤ ½ = r. ∎

## 8. Scope

Theorem R holds for every stationary law, any number of parts, and any mixture of tree parts and small parts. The bound r is at least T/2, and it is equal to T/2 in the case of Corollary R.1. If r is attained only in one part, the theorem gives EC ≤ r and not EC ≤ T/2.

Networks with a tree resistance metric have EC ≤ T/2 by Theorem G in [`TREES.md`](TREES.md), and all networks with 4 states by Theorem E in [`HALF.md`](HALF.md). Theorem R also covers networks that are in general in neither class, for example a state o and two or more triangles that do not contain o, with any conductances inside the triangles and between their states and o. If every part has at most 2 vertices or forms a tree together with o, then R is a tree metric, and Theorem G gives the bound EC ≤ T/2 ≤ r. So the parts with 3 vertices are the case that Theorem R adds. Parts with more than 3 vertices that do not form a tree with o are not covered.

## References

1. Z. Loevseth. The mean coalescence time of reversible random walks is less than the maximal commute time. Hexagon preprint 2612.06349, version 2, 2026.
2. A. D. Scott, A. D. Sokal. The repulsive lattice gas, the independent-set polynomial, and the Lovász local lemma. Journal of Statistical Physics, 2005. doi:10.1007/s10955-004-2055-4.
