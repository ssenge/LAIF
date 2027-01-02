# Commute times on transitive graphs, and two walks before a frozen trap

By Theorem 1 of [COMMUTE.md](COMMUTE.md), P(M <= B) >= Rbar/(2 Rmax) + 1/n^2 for every transitive chain on n states, with Rmax the largest and Rbar the mean commute time, for all speeds of X and Y that are not both 0.
Commute times are proportional to effective resistances, so the ratio can be taken for resistances.

## Results

**Theorem 1 (simple random walk, small resistances).** Let G be a finite connected simple vertex-transitive graph with n >= 3 vertices, degree D and unit conductances. Then Rbar >= Rmax/2 + (1-2/n)^2/(D+1). So
Rmax <= (3/2) Rbar n^2/(n^2-1) whenever Rmax <= 6(n-2)/((D+1)(n+2)), and then P(M <= B) >= 1/3 + 2/(3n^2).

**Theorem 2 (simple random walk, large graphs).** For graphs as in Theorem 1 with Rmax * m_min -> infinity, limsup Rmax/Rbar <= a* = 1.68789..., the root of a - tanh(a/2) = 1, and so liminf P(M <= B) >= 1/(2a*) > 0.2962.
Here m_min is the size of the smallest edge orbit of Aut(G). This covers all sequences with n -> infinity and D/n -> 0, and all edge-transitive graphs with n -> infinity.

**Theorem 3 (abelian groups of odd order).** For Cayley graphs of abelian groups of odd order n >= 3 with any symmetric nonnegative weights (connected), Rmax <= 1.588 Rbar, and so P(M <= B) >= 0.3148.

G is as in Theorem 1 in Sections 1 to 4, L is the Laplacian, E(f) = sum over edges of (f(x)-f(y))^2, R(x,y) the effective resistance, Rbar = (1/n) sum_x R(o,x) (x = o included), Rmax = max R.

## 1. Lemmas

Fix o, v with R(o,v) = Rmax =: R. Let p be the potential with p(o) = 1, p(v) = 0, harmonic elsewhere. The current is 1/R, and
p(x) = (R + R(x,v) - R(x,o))/(2R). By transitivity sum_x R(x,v) = sum_x R(x,o), so the mean of p over V is 1/2.
Put F(t) = #{x : p(x) <= t}/n for 0 <= t < 1. Then int_0^1 F = 1 - mean(p) = 1/2. Write Var F = int_0^1 (F-1/2)^2 dt.
*Level flow:* for every t in [0,1), the sum of |p(x)-p(y)| over edges with one end in {p > t} and the other in {p <= t} is 1/R.
Consequently, for g with derivative g' on [0,1], E(g(p)) <= sum_e |Dp_e| int_e g'^2 = (1/R) int_0^1 g'^2.   (1)

**Lemma 1.** Rbar >= R (1/2 + 2 Var F).
Proof. Let r(x) = (R(o,x)+R(x,v)-R)/2, with mean rb = Rbar - R/2. Then r(o) = r(v) = 0. With G_z = L^+ 1_z we have
R(z,x) = const - 2 G_z(x), so L r = -(1_o + 1_v) + 2/n. Hence E(r) = <r,Lr> = 2 rb, and <f,Lr> = 2 fb for every f with f(o) = f(v) = 0 and mean fb.
Cauchy-Schwarz gives 4 fb^2 <= E(f) * 2 rb. Take f = g(p), g(s) = int_0^s (1/2 - F). Then g(0) = g(1) = 0,
If Var F = 0 there is nothing to prove. Otherwise fb = int g'(t) P(p > t) dt = int (1/2-F)(1-F) dt = Var F, and E(f) <= Var F / R by (1). So rb >= 2 R Var F. QED

**Lemma 2.** Let the edge orbits of Aut(G) be C_1, C_2, ..., |C_j| = m_j. For every phi: V -> R,
Var(phi) <= (Rbar/2) * sum_j A_j^2/m_j, where A_j = sum_{e in C_j} |D phi_e| and Var is over uniform vertices.
Proof. Let Var(phi) > 0. Let h be uniform in Aut(G), psi(h) = phi(h o) - mean(phi), and f(x) = E_h psi(h) phi(h x). Since h x is uniform, f(o) = Var(phi),
and the mean of f is mean(phi) E psi = 0. As f(o) - mean f = <grad f, grad L^+ 1_o>, and E(L^+ 1_o) = L^+(o,o) = Rbar/2,
Var(phi)^2 <= (Rbar/2) E(f). For e in C_j, h e is uniform in C_j, so
(D f_e)^2 <= (E|D phi_{he}|)(E psi^2 |D phi_{he}|) = (A_j/m_j) E_h psi(h)^2 |D phi_{he}|. Summing over e in C_j gives (A_j^2/m_j) Var(phi). QED

Each vertex meets the same number d_j >= 1 of edges of C_j, so m_j = n d_j/2 >= n/2.

**Lemma 3.** R(x,y) >= 2/(D+1) for x != y. Proof. f = 1 at x, 0 at y, 1/2 elsewhere has E(f) <= 1 + 2(D-1)/4 = (D+1)/2, and R >= 1/E(f). QED

**Lemma 4.** Put y = 2/((D+1)R), so 0 < y <= 1. Then y/2 <= p(x) <= 1 - y/2 for x != o, v.
Proof. 1 - p(x) = (R - R(x,v) + R(o,x))/(2R) >= R(o,x)/(2R) >= y/2, since R is the maximum. The other side is the same. QED

## 2. Proof of Theorem 1
By Lemma 4, F = 1/n on [0,y/2) and F = 1-1/n on [1-y/2,1), so Var F >= y (1/2-1/n)^2. Lemma 1 gives
Rbar >= R/2 + 2 R y (1/2-1/n)^2 = R/2 + (1-2/n)^2/(D+1). The bound Rmax <= (3/2) Rbar n^2/(n^2-1) is Rbar >= (2/3)(1-1/n^2) R, which follows if
(1-2/n)^2/(D+1) >= R (1/6)(1-4/n^2), that is R <= 6(n-2)/((D+1)(n+2)). QED

## 3. Window inequality
Let 0 <= A < B <= 1, h = B-A, phi = clamp(p,A,B) rescaled to [0,1], alpha = P(p <= A), beta = P(p >= B), a = R/Rbar.
- Var(phi) >= min_c [alpha c^2 + beta (1-c)^2] = alpha beta/(alpha+beta), and Var(phi) >= alpha beta.
- E(phi) <= 1/(R h) by (1).
- If in each class at most a fraction s of the edges has D phi != 0, then A_j^2/m_j <= s E_j(phi), so Lemma 2 gives s >= 2 a h Var(phi).   (2)

Bounds for s, with M(I) = P(p in I):
- (i) An edge with D phi != 0 has an end in (A,B) or joins {p <= A} to {p >= B}. The first kind is at most a fraction 2 M((A,B)).
  By the level flow there are at most 1/(Rh) of the second kind. So s <= 2 M((A,B)) + 1/(R h m_min).
- (ii) For l > 0: an edge with |Dp| <= l and D phi != 0 has both ends in (A-l, B+l); these are at most a fraction M((A-l,B+l)) of C_j,
  since at most d_j/2 edges per vertex of a set lie inside it. The sum of |Dp_e|^2 is E(p) = 1/R, so at most 1/(R l^2) edges have |Dp| > l. So s <= M((A-l,B+l)) + 1/(R l^2 m_min).

Since m_min >= n/2 and n >= D+1, 1/(R m_min) <= 2/(nR) <= y.

## 4. Proof of Theorem 2
Pass to a subsequence with R/Rbar -> a = limsup (a <= 2 by the triangle inequality) and F_n -> F at continuity points (Helly); int F = 1/2 and Var F_n -> Var F persist.
In (ii) the long-edge term tends to 0 for fixed l. Letting l -> 0 after n, for continuity points 0 < A < B < 1 of F:
F(B) - F(A) >= 2 a (B-A) F(A)(1-F(B)).   (3)
*Claim:* T_g = {t : |F-1/2| < g} has length at most H(g) = (1/a) ln((1/2+g)/(1/2-g)) for 0 < g < 1/2.
T_g is an interval. Given eps, put short intervals of total length < eps around the finitely many jumps larger than eps, and cut the rest of T_g at
continuity points so that the increments of F are at most 2 eps. On a cell [A,B] of the rest, x = (F(B)-F(A))/(F(A)(1-F(B))) is O(eps) (g is fixed), and
logit F(B) - logit F(A) = ln(1+x) >= (1-O(eps)) x >= (1-O(eps)) 2a (B-A). Summing, 2a(|T_g|-eps)(1-O(eps)) <= 2 ln((1/2+g)/(1/2-g)). Let eps -> 0.

Let b = (1/2) tanh(a/2), so H(b) = 1. Then Var F = int_0^{1/2} 2g (1-|T_g|) dg >= int_0^b 2g (1-H(g)) dg = int_0^b g^2 H'(g) dg
= int_0^b g^2/(a(1/4-g^2)) dg = 1/4 - tanh(a/2)/(2a). Lemma 1 in the limit: 1/a >= 1/2 + 2 Var F >= 1 - tanh(a/2)/a, that is a - tanh(a/2) <= 1.
The left side increases in a, so a <= a* = 1.68789...
*The two cases:* R >= 2/(D+1). If D/n -> 0, then R m_min >= n/(D+1) -> infinity. If G is edge-transitive, m_min = nD/2 and R m_min >= nD/(D+1) >= n/2. QED

## 5. Proof of Theorem 3
Let the group have odd order n, weights c(s) = c(-s) >= 0. For a character chi put lambda(chi) = sum_s c(s)(1 - Re chi(s)), positive for chi != 1. Then
R(0,x) = (2/n) sum_{chi != 1} (1 - Re chi(x))/lambda(chi), and Rbar = (2/n) sum_{chi != 1} 1/lambda(chi).
From 1 - cos 2t = 2 sin^2 t <= 4(1 - cos t), lambda(chi^2) <= 4 lambda(chi). As n is odd, chi -> chi^2 is a bijection of the nontrivial characters, so
nu(chi) = 1/lambda(chi) - (1/4)/lambda(chi^{1/2}) >= 0, and iterating, 1/lambda(chi) = sum_{j>=0} 4^-j nu(chi^{1/2^j}). For chi(x) = e^{i t_chi}:
sum 1/lambda = (4/3) sum nu, and sum Re chi(x)/lambda(chi) = sum_chi nu(chi) W(t_chi), with W(t) = sum_{j>=0} 4^-j cos(2^j t).
So R(0,x)/Rbar <= 1 - (3/4) min W. Since |W'| <= 2, the values of the first 14 terms on a grid of 2*10^6 points of [0,pi] with a bound for the tail give min W >= -0.78379
(`sim/check_resistance.py`, floating point), hence 1.5879 < 1.588 and 1/(2*1.588) > 0.3148. QED


## Scope
- The constant 3/2 in place of 1.68789 and 1.588 stays open. Even cycles give Rmax = (3/2) Rbar n^2/(n^2-1).
- With unequal weights on a general transitive graph Rmax/Rbar can be close to 2: the cube with very different weights in its directions.
- For transitive chains that are not covered here the bound 23/80 of [CLASSES.md](CLASSES.md) applies.
