# Arc-transitive graphs: when does the ratio stay above 1?

G is a finite connected arc-transitive graph with n vertices and degree D. tau* is the maximal mean commute time of the simple random walk, tau_0 the mean of E_v T_w over independent uniform v, w, tau_2 the relaxation time.
Two vertices are twins if they have the same neighbours. The notation R = Rmax, Rbar, L, m_min, Var F is that of [LIMIT.md](LIMIT.md), lambda_1 <= lambda_2 <= ... are the nonzero eigenvalues of L, and D Phi is the difference along an edge.
There tau* = nD Rmax and 2 tau_0 = nD Rbar, so tau*/(2 tau_0) = Rmax/Rbar.

## 1. Twin-free graphs with ratio tending to 3/2

Let r > s >= 1. The Praeger-Xu graph C(2;r,s) has the vertices (i,x), i in Z_r and x = (x_i, x_{i+1}, ..., x_{i+s-1}) in {0,1}^s, the bits standing at the positions i,...,i+s-1 of Z_r.
(i,x) is joined to (i+1,y) if x and y agree at the common positions i+1,...,i+s-1. For r >= 3 it is simple and connected, has n = r 2^s vertices and degree 4.

**Theorem 1.** Let s >= 2 be fixed and r -> infinity. Then C(2;r,s) is arc-transitive and twin-free, it is not a cycle, and
  E_v T_w = j(r-j) + O(r) for v, w with first coordinates at distance j,
so tau* = r^2/2 + O(r) ~ n^2/(2*4^s), tau_2 >= 1/(1-cos(2pi/r)) ~ n^2/(2 pi^2 4^s), and tau*/(2 tau_0) -> 3/2.
So over twin-free arc-transitive graphs other than cycles none of the three statements tau* = O(n log n), tau_2 = O(n), tau*/(2 tau_0) = 1+o(1) holds.

*Proof.* Arc-transitive (the classical argument): for each position j the flip of the bit at j is an automorphism, and the flips with the rotation of Z_r are transitive on vertices. As s < r, position i+s is not among i,...,i+s-1, and the flip at i+s fixes (i,x)
and exchanges its two neighbours in layer i+1. The flip at i-1 does the same in layer i-1. The reflection of Z_r that maps the window {i,...,i+s-1} to itself, followed by flips, fixes (i,x) and exchanges the two layers. So the stabilizer of (i,x) is transitive on its four neighbours.
Twin-free, for r >= 5: if (i,x) and (k,y) have the same neighbours, then the layers {i-1,i+1} = {k-1,k+1}, so i = k. The neighbours in layer i+1 determine x_{i+1},...,x_{i+s-1}, and those in layer i-1 determine x_i,...,x_{i+s-2}. As s >= 2, together they determine x.
Hitting times: the layer of the walk is a simple random walk on the r-cycle, so the layer of w is hit after the mean time j(r-j). By the strong Markov property j(r-j) <= E_v T_w <= j(r-j) + max E_u T_w, u in the layer of w.
Going s steps forward and s steps back along suitable edges leads from u to w, as each of the s steps back writes a free bit at a position outside the current window (s < r), and these are the s positions of the window of w. So R(u,w) <= 2s and E_u T_w <= 2|E| R(u,w) = 4n R(u,w) <= 8sn = 8s 2^s r.
The mean of j(r-j) is (r^2-1)/6 and its maximum is floor(r^2/4). On a vertex-transitive graph E_v T_w = E_w T_v, so tau* = 2 max E_v T_w. This gives the statements on tau* and the ratio. cos(2 pi i/r) is an eigenfunction of the walk with eigenvalue cos(2 pi/r). QED

## 2. Only rings

**Theorem 2.** For every eps > 0 there is n(eps) such that every connected arc-transitive graph with n >= n(eps) and tau*/(2 tau_0) >= 1 + eps has the following form. There are N >= 3 and a partition of the vertices into N classes of equal size, in cyclic order, such that every vertex has D/2 neighbours in the next class, D/2 in the
previous one and no others. Moreover N^2/2 - 1/2 <= tau* <= (1+eps)/(5 eps) N^2.

So for arc-transitive graphs tau*/(2 tau_0) -> 1 unless the walk contains the walk on a cycle whose own commute time is of the order of tau*. For 1+eps near 3/2 the factor (1+eps)/(6 eps), which the proof gives up to o(1), is 1/2, the value of the cycle.

*Proof.* Otherwise there are eps and a sequence of arc-transitive graphs with n -> infinity, ratio at least 1+eps, which do not have this form. Arc-transitive graphs are edge-transitive, so m_min = nD/2 and R m_min >= nD/(D+1) -> infinity (LIMIT.md, Lemma 2). By LIMIT.md, Lemma 1, the ratio is at most 2, so pass to a
subsequence with ratio -> a >= 1+eps, and use [LIMIT.md](LIMIT.md), Sections 2 to 6, for a further subsequence. In Case A there Var F -> 1/4, and 1/a >= 1/2 + 2 lim Var F (LIMIT.md, Lemma 1) gives a <= 1, a contradiction. So Case B holds: with Lam_i = n R lambda_i we have Lam_1, Lam_2 -> c, Lam_3 -> 4c (LIMIT.md, Lemma B), and
Var F -> 1/4 - w/6 with w <= pi^2/c (LIMIT.md, Sections 5 and 6). Hence 1/a >= 1 - w/3, w >= 3 eps/(1+eps) and c <= pi^2 (1+eps)/(3 eps).     (1)

For large n the span of phi_1, phi_2 is a sum of full eigenspaces, so Phi = (phi_1,phi_2) satisfies Phi(hx) = rho(h)Phi(x) with rho(h) in O(2), |Phi|^2 = 2, and |D Phi| is constant on the edges, equal to some eta -> 0 by LIMIT.md, (2). Write Phi = sqrt2 (cos th, sin th). Then th changes by +-dl along every edge, with the same dl in (0,pi) for
all edges and dl -> 0 (dl > 0 since G is connected and Phi is not constant).
*Both signs occur at every vertex.* By transitivity and since rho(h) is a rotation or a reflection, otherwise every vertex sees only one sign. Then all neighbours of x have the same value th(x)+dl or th(x)-dl, all neighbours of these have the value th(x) again, and th takes two values only, at distance dl. Since dl -> 0 this contradicts that Phi has mean 0 and |Phi|^2 = 2.
So the set th(V) in R/2piZ is finite and invariant under the shift by dl. Hence dl = 2 pi k/N in lowest terms, and th(V) = th(o) + dl Z_N. Let l(x) in Z_N be defined by th(x) = th(o) + l(x) dl. Along edges l changes by +-1, and N >= 2pi/dl >= 3. The classes of l are permuted transitively by Aut(G), so they have the same size.
If y, y' are neighbours of x with th(y) = th(x)+dl and th(y') = th(x)-dl, an automorphism h fixes x and maps y to y'. rho(h) fixes Phi(x) and is not the identity, so it is the reflection in Phi(x), and h exchanges the neighbours of x in the two classes. So there are D/2 in each.

*The bounds for tau*.* The class l(X_t) is a simple random walk on the N-cycle, so tau* >= 2 floor(N^2/4) >= N^2/2 - 1/2. The function cos(2 pi l(x)/N) is an eigenfunction of L with eigenvalue D(1-cos(2 pi/N)) >= lambda_1, and cos th is one with eigenvalue D(1-cos dl), which lies in the span of phi_1, phi_2, so it is lambda_1 or lambda_2.
As l -> cos(2 pi l/N), sin(2 pi l/N) span a two-dimensional space of eigenvalue at most D(1 - cos dl), and lambda_3 is larger than lambda_2, this space is the span of phi_1, phi_2. So D(1-cos(2 pi/N)) = lambda_1 = lambda_2, dl = 2 pi/N, and N -> infinity.
With tau* = nDR we get tau* (1-cos(2 pi/N)) = Lam_1 -> c, so tau* = (1+o(1)) c N^2/(2 pi^2) <= (1+o(1)) (1+eps)/(6 eps) N^2 by (1). For large n this is at most (1+eps)/(5 eps) N^2. So the graphs have the stated form, a contradiction. QED

**Theorem 3.** (a) Let G be a connected vertex-transitive graph whose vertices split into N >= 3 classes as in Theorem 2 (equal sizes, D/2 neighbours in the next and D/2 in the previous class). Then
  2 tau_0/tau* <= 1 - (N^2-1)/(6 tau*).
(b) Along every sequence of arc-transitive graphs with n -> infinity and tau*/(2 tau_0) >= 1+eps, 2 tau_0/tau* = 1 - N^2/(6 tau*) + o(1), with N from Theorem 2.
So for arc-transitive graphs with n -> infinity the ratio stays above 1+eps for some eps > 0 if and only if the graphs are such rings with N^2 >= const * tau*.

*Proof.* (a) The class of the walk is a simple random walk on the N-cycle. With the orthonormal eigenfunctions phi_i of L for <f,g> = (1/n) sum f g, E_v T_w = D sum_i phi_i(w)(phi_i(w)-phi_i(v))/lambda_i, and the sum of the terms phi_i(w)^2 is tau_0 by transitivity. Averaging phi_i over a class is the projection to class functions,
and L maps class functions to class functions. So the mean of E_v T_w over w in the class at distance j from v is tau_0 - g(j), where g is the corresponding sum for the N-cycle with D replaced by 2. There tau_0 = g(0) = (N^2-1)/6 and E_v T_w = g(0) - g(j) = j(N-j). So this mean is tau_0 + j(N-j) - (N^2-1)/6.
For j = floor(N/2) it is at least tau_0 + (N^2-1)/12, and tau*/2 is at least as large.
(b) Pass to a subsequence as in the proof of Theorem 2. There tau* = (1+o(1)) c N^2/(2 pi^2), so pi^2/(3c) = lim N^2/(6 tau*), and 1/a >= 1 - w/3 >= 1 - pi^2/(3c). With (a) equality follows. QED

## Scope
- n(eps) is not explicit. The condition in Theorem 3 compares N^2 with tau*, not with n: a connected component of the direct product of two cycles of even length 2a is arc-transitive and a ring with N = 2a, n = 2a^2, but tau* is of order n log n and the ratio tends to 1.
- Arc-transitivity is used. Vertex-transitive graphs such as the circular ladder have edges inside the classes.
