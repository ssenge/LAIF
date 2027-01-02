# Meeting before a frozen trap: 1/3 for birth and death chains, 23/80 for chains with constant diagonal

## Setting
Finite set Ω, n = |Ω|, generator L irreducible and reversible with respect to the probability π. X, Y are independent walks
with generator L, Z is frozen, and X_0, Y_0, Z are independent with law π. M = inf{t >= 0: X_t = Y_t},
B = inf{t >= 0: X_t = Z or Y_t = Z}, N = min(M,B). Time 0 counts, and ties M = B at a positive time have probability 0
(PROOFS.md), so P(M = B) = P(X_0 = Y_0 = Z) = Σπ³. For a fixed z, B_z is B with Z = z.

**Theorem 1.** For every birth and death chain, P(M <= B) >= 1/3 + (2/3) Σ_z π(z)³ > 1/3.
More generally P(M <= B) >= 1/3 if (X_0,Y_0,Z) has any exchangeable law and X, Y have speeds λ_X, λ_Y >= 0, not both 0.
The constant 1/3 is optimal in this class: the path with uniform π and edge rates ε^k gives 1/3 + 2/(3n²) as ε -> 0 (Section "The path example").

**Theorem 2.** If for every c > 0 the Green function G_c(m,m) (below) does not depend on m, then P(M <= B) >= 23/80 = 0.2875.
This holds for all transitive chains, and for the walk on every walk-regular graph.

**Theorem 3.** Let ρ = sup over c > 0 and m, m' of G_c(m,m)/G_c(m',m'). Then ρ is finite, since the ratio is continuous in c and tends to 1 as c -> 0 and to π(m')/π(m) as c -> ∞, and P(M <= B) >= 1/(1+√ρ)².
This is 1/4 for ρ = 1 and it is above 1/8 for ρ < (2√2-1)² = 3.34...

## Proof of Theorem 1
States 0 < 1 < ... < n-1, conductances c(x,x+1) = π(x)L(x,x+1) > 0, and the scale s with s(x+1)-s(x) = 1/c(x,x+1).
Then s is increasing and Ls = 0 at every interior state.

**Lemma 1.** Let u <= v <= w, not all equal. Start walks U, V (speeds not both 0) at u, v and freeze w. Then

  P(V hits w before U meets V) <= H(u,v) := (s(v)-s(u)) / (s(w)-s(u)).

*Proof.* The walks make steps ±1 and never jump together, so U <= V <= w up to N = (first time U = V or V = w). Before N we have
U < V < w. Hence V is at an interior state and L_v H = 0, since H is affine in s(v). As a function of a = s(u) < s(w) =: γ and with
b = s(v), H = 1 - (γ-b)/(γ-a) is concave and decreasing in a. U is not at the top state. If U is interior, s(U) has drift 0
and Jensen gives L_u H <= 0. If U = 0, U can only go up, H can only go down, and again L_u H <= 0. So H(U,V) is a bounded
supermartingale up to N. N is finite a.s. (if only one walk moves, it hits the frozen point next to it in its path, by irreducibility).
H = 1 if V = w with U < V, and H = 0 if U = V < w. Optional stopping gives the claim. ∎

Let F(x,y;z) = P(M <= B) for starts x, y and trap z. For u < v < w Lemma 1 gives

  F(u,v;w), F(v,u;w) >= 1 - H = (s(w)-s(v)) / (s(w)-s(u)),

and the mirror image gives F(v,w;u), F(w,v;u) >= (s(v)-s(u)) / (s(w)-s(u)). Therefore for all x, y, z

  F(x,y;z) + F(y,z;x) + F(z,x;y) >= 1.   (*)

For distinct points this is the sum of the two bounds. If exactly two points coincide, the term in which they are the two walkers is 1.
If all three coincide the sum is 3. Average (*) over the exchangeable law of (X_0,Y_0,Z): 3 P(M <= B) >= 1 + 2 P(X_0=Y_0=Z). ∎

## A second proof for stationary starts
Here X_0, Y_0, Z are independent with law π. Fix a path b of Y on [0,T] with minimum m, attained at time s. Then P(X_t < b_t for all t <= T) <= P(X_s < m) = π({x : x < m}), which is the same
probability for a frozen X. Call it a failure if the trap comes first, and let q = P(X_0 < Y_0 < Z), the same for all six orders.
- If Z lies between X_0 and Y_0 (probability 2q), count a failure.
- If X_0 < Y_0 < Z, failure means that Y visits Z before it meets X. Given Y and Z, take T as the hitting time of Z. So P(X_0 < Y_0 < Z, failure) <= A := P(X_0 < Y_0 < Z, Y visits Z before the point X_0).
- If Z < Y_0 < X_0, in the same way the probability is at most P(Z < Y_0 < X_0, Y visits Z before the point X_0) = P(X_0 < Y_0 < Z, Y visits X_0 before Z), by renaming, which is q - A.
- The same two cases with X and Y exchanged give at most q again.
So starts from three distinct points fail with probability at most 4q. Ties X_0 = Z ≠ Y_0 and Y_0 = Z ≠ X_0 fail, and X_0 = Y_0 does not. With r = P(X_0 = Z ≠ Y_0) we have 6q + 3r + Σπ³ = 1, and the failure
probability is at most 4q + 2r = (2/3)(1 - Σπ³). This is the bound of Theorem 1. ∎

## The path example
Let Ω = {1,...,n}, π uniform, and let the edge between k and k+1 have rate ε^k. As ε -> 0, P(M <= B) -> 1/3 + 2/(3n²), so 1/3 is optimal in Theorem 1.
*Proof.* A walk crosses the edge (k,k+1) or a later one only after a time of order at least ε^(-k), while two walks in {1,...,k}, or a walk and a frozen point there, meet within a
time of order ε^(-(k-1)) on that set. So with probability tending to 1, out of three distinct starting points u < v < w, the ones at u and v meet before w is reached and before the one
at w moves below its starting point to them. Hence X and Y meet first exactly if Z = w, up to an event of vanishing probability. By exchangeability this has probability 1/3 given that the
three points are distinct. If X_0 = Y_0 the walks have met, and if exactly one of them starts at Z the trap comes first. In total the limit is
(1/3)(n-1)(n-2)/n² + (n-1)/n² + 1/n² = (n²+2)/(3n²). ∎

## An exact identity for all reversible chains
For c > 0 let G(x,y) = G_c(x,y) = (1/π(y)) ∫_0^∞ e^(-ct) P_x(X_t = y) dt. It is symmetric, L_x G = cG - 1(x=y)/π(x), and
Σ_y π(y)G(x,y) = 1/c. Put p_m(z) = E_m e^(-cτ_z) = G(m,z)/G(z,z), a_m = E_π e^(-cτ_m) = 1/(c G(m,m)), ā = Σπ(m)a_m, and write
m = X_M for the place of the first meeting.

**Lemma 2.**
(1) E[e^(-2cM)/a_{X_M}] = 1.
(2) For every z: E[e^(-2cM) (1 - p_m(z) p_z(m))/a_m ; M < B_z] = 1 - a_z, with m = X_M.

*Proof.* Let K(x,y) = G(x,y) - G(x,z)G(z,y)/G(z,z), the Green function of the walk killed at z. It is symmetric, K = 0 if x = z or y = z,
and for x ≠ z, x ≠ y we have L_x K = cK. So (L_x+L_y)K = 2cK at all (x,y) with x, y, z distinct, and e^(-2c(t∧N))K(X_{t∧N},Y_{t∧N}) is a
bounded martingale. N is finite a.s. At N = B_z <= M it is 0. At N = M < B_z it is e^(-2cM)K(m,m), and
cK(m,m) = cG(m,m)(1 - G(m,z)²/(G(m,m)G(z,z))) = (1 - p_m(z)p_z(m))/a_m. The start gives
cΣ_xΣ_y π(x)π(y)K(x,y) = Σ_x π(x)(1 - E_x e^(-cτ_z)) = 1 - a_z. This is (2). With G in place of K and no trap the same argument gives (1). ∎

(M, X_M) is a function of the walks only, so it is independent of Z. This is used below each time the restriction M < B is dropped.

## Proof of Theorem 3
Fix c and w > 0. Let e = e^(-2cM), κ = p_m(Z)p_Z(m) in [0,1], a = a_m, all at m = X_M. Since e(1-κ) <= 1,

  P(M<B) >= E[e(1-κ);M<B] >= w E[e(1-κ)/a; M<B] - E[e(w/a-1)^+]
        = w(1-ā) - E[e(w/a-1)^+] = E[e min(1,w/a)] - wā,   (4)

by (2) averaged over z, then (1). By Lemma 1 of PROOFS.md (λ = 1, 1/t = 2c, after the change of time scale L = q(P-I)), E e >= ā. Let μ(m) = E[e;X_M=m]/a_m, a probability measure by (1).
Then E e = E_μ a and (4) gives

  P(M<B) >= E_μ[h(a)], h(a) = min(w,a) - wa.   (5)

Let x = 1/(√ρ(1+√ρ)) and w = 1/(1+√ρ) = √ρ x, so that x <= w <= ρx = √ρ/(1+√ρ) < 1.
- If min π <= x: min_m a_m(c) is continuous in c, tends to min π as c -> ∞ and to 1 as c -> 0. Choose c with min a_m = x (if min π = x, use
  c -> ∞ as a limit of the bound below). Then all a_m lie in [x,ρx]. h is concave, h(x) = x(1-w) = 1/(1+√ρ)² and h(ρx) = w(1-ρx) = 1/(1+√ρ)². So h >= 1/(1+√ρ)² on
  [x,ρx], and (5) gives the theorem.
- If min π > x, then 1/n >= min π > x and P(M <= B) >= P(X_0=Y_0) = Σπ² >= 1/n > x >= 1/(1+√ρ)². ∎

## Proof of Theorem 2
Now a_m = a(c) for all m. As c -> ∞, a_m -> π(m), so π is uniform. a is continuous and decreasing in c, from 1 (c -> 0) to 1/n (c -> ∞).
Also p_m(z) = p_z(m) =: p_c(m,z), and for every m

- Σ_z π(z) p_c(m,z) = a(c);
- s(c) := Σ_z π(z) p_c(m,z)² does not depend on m, since Σ_z π(z)G_c(m,z)² = -dG_c(m,m)/dc; and a² <= s <= a;
- E e^(-2cM) = a(c), by (1), and E[e^(-2cM)(1-p_c(m,Z)²); M<B] = a(c)(1-a(c)), by (2).

A single c gives 1/4 (take a = 1/2). Two values of c do better. Let n >= 2, b = 3/5, and let c_2 be the value with a(c_2) = b (n >= 2
gives 1/n <= 1/2 < b). Let c_1 >= c_2 and a_1 = a(c_1) <= b. Write e_i = e^(-2c_i M), p_i = p_{c_i}(X_M,Z), so e_1 <= e_2 <= 1. Let
w = 4/3 and r = w(1-p_2²). Then

  e_1(1-p_1²) + w e_2(1-p_2²) - 1 <= e_1 min(1,r) + e_2 (r-1)^+.   (6)

Indeed the left side is at most e_1 + e_2 r - 1. If r >= 1, this is at most e_1 + e_2(r-1) because e_2 <= 1. If r < 1, then
1 - e_2 r >= 1 - r >= e_1(1-r), so it is at most e_1 r.

The right side of (6) is >= 0. So (6) says that 1 >= e_1(1-p_1²) + w e_2(1-p_2²) - right side. Use this on M < B, then drop M < B in the right side:

  P(M<B) >= a_1(1-a_1) + w b(1-b) - E[e_1 min(1,r)] - E[e_2 (r-1)^+].

Z is independent of (M,X_M), but the law of p_2 given X_M = m may depend on m. Let σ(m) = Σ_z π(z)(1-r)^+ at X_M = m. Then
E[min(1,r)|M,m] = 1-σ(m) and E[(r-1)^+|M,m] = w(1-s)-1+σ(m), where s = s(c_2). Here e_1 and e_2 may weight σ(m) differently, and
this is repaired by a bound that is the same for all m:

**Lemma 3.** For p in [0,1]: (1-w+wp²)^+ <= ψ(p) := ((p-1/4)/(3/4))². So σ(m) <= S := Σ_zπ(z)ψ(p_2) = (s - b/2 + 1/16)/(9/16).
*Proof.* ψ >= 0, and ψ(p) - (1-w+wp²) = (16/9)(p-1/4)² + 1/3 - (4/3)p² = (4/9)(p-1)² >= 0. ∎

(1-r)^+ may be replaced by the larger ψ in (6). Put C = 1-ψ and Y = r-1+ψ. Then C <= min(1,r), Y >= (r-1)^+, and
C + Y = r = min(1,r) + (r-1)^+. Since e_1 <= e_2, e_1 C + e_2 Y >= e_1 min(1,r) + e_2 (r-1)^+, so (6) holds with C and Y. Given (M,m), the means of C and Y
over Z are now 1-S and w(1-s)-1+S for every m. With E e_1 = a_1 and E e_2 = b,

  P(M<B) >= a_1(1-a_1) + wb(1-b) - a_1(1-S) - b(w(1-s)-1+S) = b(1-S) - wb(b-s) + a_1(S-a_1).   (7)

*Choice of a_1.* From b² <= s <= b we get 0 < S <= 29/45 < 1, so S/2 < b.
- If S/2 > 1/n, choose c_1 with a(c_1) = S/2. The last term of (7) is S²/4. If S/2 = 1/n, let c_1 -> ∞.
- If S/2 < 1/n, let c_1 -> ∞: e_1 -> 1(M=0), p_1 -> 1(X_M=Z), a_1 -> 1/n, and (7) holds in the limit. Adding P(M=B) = 1/n² gives
  P(M<=B) >= b(1-S) - wb(b-s) + S/n, and S/n > S²/2.

In all cases P(M <= B) >= b(1-S) - wb(b-s) + S²/4. Insert b = 3/5, w = 4/3 and s = (9/16)S + 19/80:

  (3/5)(1-S) - (4/5)(29/80 - (9/16)S) + S²/4 = 31/100 - (3/20)S + S²/4 = 23/80 + (S-3/10)²/4 >= 23/80. ∎

(n = 1 is trivial.) For a transitive chain G_c(m,m) is constant. In a walk-regular graph all return probabilities are equal at all vertices, so
G_c(m,m) is constant for the walk with equal rates.

## Numerical check
`check_proof.py`: exact rationals for the last identity; (1), (2), (4) and Theorem 3 on random chains with 3 to 6 states; Lemma 1 of this file pointwise
with unequal speeds on birth and death chains with up to 8 states; Theorem 2 on circulants and weighted cubes. All asserts pass.

## Scope
- **1/3 for all reversible chains**, and any constant clearly above 1/8 that is uniform over all reversible chains, stay open. Theorem 3 depends on ρ.
- 1/3 for transitive chains stays open.
- Theorems 2 and 3 are for equal speeds of X and Y.
