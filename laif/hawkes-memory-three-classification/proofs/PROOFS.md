# The memory-3 discrete Hawkes chain: classification for c > 0 with a, b of opposite sign

"PP" is the proof file of the page on c < 0, [`../../hawkes-inhibition-memory-three/proofs/PROOFS.md`](../../hawkes-inhibition-memory-three/proofs/PROOFS.md):
Theorem 1 there (fluid criterion), Theorem 2 (c < 0), (E1), (E4), (T1), (T2), (T5), (T6), Lemmas A and C.
The chain is X_n ~ Poisson((a X_{n-1} + b X_{n-2} + c X_{n-3} + lam)_+), lam > 0. "Transient" and "geometrically ergodic" are used as in PP.

## 0. Notation
State (x1,x2,x3), newest first, cone C = R_+^3, l(x) = a x1 + b x2 + c x3, A x = (l(x),x1,x2), F(x) = (l(x)_+,x1,x2), P(X) = X^3-aX^2-bX-c.
T = projective triangle of C, vertices e1,e2,e3; E1 = {x1=0}, E2 = {x2=0}. On E1 write x = (0,1,t). A0 = A with first row 0.
Case I: a < 0 < b, c > 0. Case II: a > 0 > b, c > 0. In both, F(x) != 0 for x != 0. r = largest real root of P (r > 0). p = (r^2,r,1), Ap = rp.
Gamma = lim ||F^n||^{1/n}, ||F^n|| = max{|F^n x| : x in C, |x|=1}; the limit exists by submultiplicativity.
Gamma < 1 iff all fluid orbits tend to 0 uniformly, and then the chain is geometrically ergodic (PP Theorem 1).
Variational form: log Gamma = max over F-invariant probability measures nu on T of int log(|Fx|/|x|) dnu (continuous additive cocycle on a compact space).
"Growth" of nu is this integral. Growth of a periodic direction F^q x = rho x is (log rho)/q.
Scaling: x_n -> s^n x_n conjugates (a,b,c) to (sa, s^2 b, s^3 c). Itineraries stay the same, directions are mapped by the fixed projective map diag(1,1/s,1/s^2), every growth increases by log s, Gamma is multiplied by s.

## 1. Results
**Theorem A (root above 1).** Let c > 0, ab < 0. If P has a real root > 1 (in particular if a+b+c > 1), the chain is transient.

**Theorem B (dominated part).** Let c > 0, ab < 0, r < 1. Suppose c <= r^3. (If a > 0 > b and P has three real roots, this always holds.
Otherwise it is equivalent to b + a c^{1/3} >= 0, and for a non-real pair z to |z| <= r.) In case I assume also ab+c > 0. Then Gamma = r and the chain is geometrically ergodic. With Theorem A: on this part the threshold is r = 1.
(Case I with ab+c <= 0: ergodic for b < 1 by (E1); transient for b > 1, ab+c < 0 by (T2). For ab+c = 0 and b > 1, sqrt(b) > 1 is a root of P, and Theorem A applies.)

**Theorem C (cycles through a plateau).** Start the fluid map at e = (1,0,0) in case II, e = (0,1,0) in case I. Suppose F^q e = rho e and the plateau is hit in its interior, i.e.
case II: some E = F^{q-2}e ~ (0,1,t_E) with b + c t_E < 0; case I: some E = F^{q-1}e ~ (u,0,1) with au + c < 0.
Then rho > 1 implies transient, rho < 1 implies geometrically ergodic, for every lam > 0.

Explicit pieces (all conditions strict):
| word of one period | region | threshold |
|---|---|---|
| 1 1 0 0 | a>0, a^2+b<0, ab+c<0 | ac = 1 |
| 1 1 1 0 0 | a>0, a^2+b>0, a^3+2ab+c<0, b(a^2+b)+ac<0 | c(a^2+b) = 1 |
| 1^k 0 0 | (T4) of PP: g_1..g_{k-1}>0>g_k, b g_{k-1}+c g_{k-2}<0 | c g_{k-1} = 1 |
| 0 1 0 1 1 (cyclically) | a<0<b, D=ab+c>0, aD+b^2<0, ab(D+c)+cD<0 | b(ab+2c) = 1 |
The first row is (E2), (T3) of PP.

**Theorem D (all other parameters, c > r^3).** Let c > 0, ab < 0, c > r^3, and in case I ab+c > 0. (In case II P then has a non-real pair.) The sets Q_n = F^n(T) decrease to a
compact convex set K with p in its interior, F maps the closed curve dK onto itself, and f = F|dK is a monotone circle map of degree 1. Every invariant measure of f has growth > log r.
So for r >= 1 the chain is transient. Let omega be the rotation number of f.
 1. omega irrational: f has one invariant measure, with growth chi. Transient if chi > 0, geometrically ergodic if chi < 0.
 2. omega rational and f has a flat piece (Phi in Section 5 has positive length): there is one number chi (growth of the only attracting cycle, or of the only cycle, or the common growth of all cycles).
    Transient if chi > 0, geometrically ergodic if chi < 0. Theorem C is the main sub-case.
 3. omega rational and f without a flat piece: transient if a cycle that attracts from both sides has growth > 0, or all cycles have growth > 0; geometrically ergodic if all cycles have
    growth < 0, or if all cycles are hyperbolic (attracting or repelling, off the two break points) and all attracting ones have growth < 0.

**Undecided set for c > 0, ab < 0.** S1 = {chi = 0 in D1, D2} together with {r = 1 in Theorem B} and {b = 1, ab+c <= 0, case I}. S2 = the parameters of D3 for which neither condition of D3 holds.

**Proposition F.** S1 and S2 are Lebesgue null, and their union has empty interior.

**Corollary E (shape of the boundary).** Every scaling curve s -> (sa, s^2 b, s^3 c), s > 0, through a point of cases I, II keeps its case, the relation between c and r^3, the sign of ab+c and the itineraries, and chi changes by log s. In B, C, D1, D2 there is exactly one critical s*: ergodic for s < s*, transient for s > s*. The same holds in D3 if all cycles are hyperbolic and off the break points, with chi the largest growth of an attracting cycle; the parameters of D3 where this fails form a null set (Section 8). Here s* = 1/r in B, rho^{-1/q} in C, e^{-chi} in D1, D2 and D3, and s* < 1/r in C and D. In case I with ab+c < 0, s* = b^{-1/2}.

**Full picture.** c < 0: PP Theorem 2. c = 0: memory two (known). a, b >= 0 < c: threshold a+b+c = 1 ((E4), (T6)). a, b <= 0 < c, not both 0: threshold c = 1 ((E4), (T6), Section 7).
With A to D and F, the chain is classified for all (a,b,c) outside a Lebesgue null set with empty interior, namely
 1. c < 0: b <= 1 and largest real root of P equal to 1;   2. c = 0: the boundary curve of the memory-two result;   3. a, b >= 0 < c: a+b+c = 1;
 4. a, b <= 0, not both 0: c = 1;   5. S1 and S2.
(1, 3, 4 lie in the planes a+b+c = 1 and c = 1, 2 in the plane c = 0.) For a, b < 0, c = 1, and for a < 0 < b = 1, ab+c < 0, PP shows: transient if lam > 1/2, not positive recurrent if lam <= 1/2.

## 2. Theorem A
Let r > 1 be the largest real root. w = (1, r-a, c/r) satisfies wA = rw. Since F(x) = Ax + l(x)_- e1, W(x) = w.x satisfies
    W(F x) = r W(x) + l(x)_- >= r W(x).                                                       (2)
Case I: w > 0 in all coordinates, so W is a norm on C and the fluid map expands by r in every direction. Case II, three real roots: all are positive (sign pattern), r has maximal modulus, and Lemma C of PP applies as in (T1). If r has multiplicity mu in {2,3}, reach the direction as follows: draw N, then u_{-1}N/u_{-2}, then u_0 N/u_{-2} with u_n = (n+3)^{mu-1} r^n.
The arguments are positive: aN > 0, and a u_{-1} + b u_{-2} is a positive multiple of 2ra+b = 3r^2 (mu = 2) or 4ra+b = 9r^2 (mu = 3).
Case II, non-real pair z. W(e1) = 1. Let x in C, x != 0, W(x) = 0. If l(F^n x) >= 0 for all n, the orbit is a non-negative solution of the linear recursion with no r-component, against Pringsheim (PP Lemma A: the growth rate would be a positive real root other than r). So a truncation with l < 0 occurs and W > 0 after it. By compactness there are J and kappa > 0 with W(F^J x) >= kappa |F^J x| for all x in C with W(x) >= 0. By (2), for J large F^J maps D = {W >= kappa'|x|} into {W >= 2 kappa'|x|} and |F^J x| >= 2|x| on D, with kappa' < min(kappa/2, 1).
Now both cases follow from:

**Lemma 1 (robust growth => transient).** Let D be a closed cone in C and J >= 1 such that F^J(D\0) lies in the interior of D relative to C, |F^J x| >= 2|x| on D, and D contains, in its interior relative to C, directions reachable from 0 at arbitrarily large size without returning to 0. Then the chain is transient.
Proof. E_x|X_J - F^J x|^2 <= C(|x|+1) (the induction of PP Section 2, with second moments). So from x in D, with probability >= 1 - C/|x|, X_J is in D and |X_J| >= (3/2)|x|. The failure probabilities C/((3/2)^k|x|) sum to less than 1/2 for |x| large. Between the times kJ the chain does not visit 0: from 0 the size after at most J steps is O(1) except with probability O(1/|x|), which is again summable. []
Reachability: (N,0,0) in one step; (0,N,0) by drawing N and then 0; for other cycles PP (T5).

## 3. Lemma 2 (convexity)
**Lemma 2.** In case II, and in case I with D = ab+c > 0, every Q_n = F^n(T) is convex and Q_{n+1} = A Q_n cap T. So K = cap Q_n satisfies K = F(K) = AK cap T, K is in AK, and A^{-1}K is in K.
Proof. Let Q = Q_n be convex. F(Q) = pi(AQ), where pi fixes C and projects points with x1 < 0 along e1 to {x1=0}. We need pi(y) in AQ for y in AQ with y1 < 0. pi keeps the ratio s = x2/x1 of the source point. AQ is convex, so it suffices that the largest and the smallest value of s on Q are attained at points with l >= 0: then AQ cap {y1 >= 0}, which is convex, contains a point with every ratio s, and with y it contains pi(y). If Q does not meet E1 for some n >= 1, no point of Q_{n-1} is truncated strictly, nor of Q_n (F(Q_n) is in Q_n), and there is nothing to prove. Otherwise:
 - If e3 is in Q, then e1 is in the cone AQ, so pi(y) = y + |y1| e1 is in AQ for every y in AQ, and nothing else is needed. Otherwise s is defined on Q.
 - Largest s (= infinity, on E1). Case I: l = bx+cy > 0. Case II: if e3 is not in Q_m, and l(x) <= 0 at x in Q_m cap E1, then F(x) = e3 is in Q_{m+1}, contained in Q_m, a contradiction. So l > 0.
 - Smallest s (= 0, on E2). n = 0: l(e3) > 0. For n >= 1, Q_{n-1} meets E1. Case II: the point x = (0,p,q) of Q_{n-1} cap E1 has image (u,0,p) with l = au+cp > 0 if p > 0, and image e1 with l = a > 0 if p = 0. Case I: if e2 is in Q_{n-1}, (b,0,1) is in Q_n with l = D > 0. If not, take (0,p,q) in Q_{n-1} with image (u,0,p) in Q_n. If its l were <= 0, then e2 = F(u,0,p) would be in Q_{n+1}, a contradiction. []

## 4. Theorem B
*Three real roots, case II.* They are positive, so g_n > 0 for all n (complete symmetric functions). After a zero, (0,x,y): if bx+cy <= 0 the state becomes (0,0,x), then (cx,0,0), and then the values c x g_n > 0. If t = y/x > |b|/c, the untruncated values are x(u_n + c t g_{n-1}) >= x(g_{n+1} - a g_n - b g_{n-1}) = c x g_{n-2} >= 0, using u_n = g_{n+1} - a g_n. So after the first zero no strict truncation occurs except this one, and |F^n x| <= C (n+1)^4 r^n |x|. Gamma = r.
*Otherwise*, c <= r^3 iff P(c^{1/3}) <= 0 iff b + a c^{1/3} >= 0. (Three real roots in case II are treated above.) The other roots z1, z2 have z1 z2 = c/r. Non-real: |z| <= r. Real (case I, both negative, D > 0): by PP (1) both moduli are on the same side of r, and neither equals r.
*K lies in {W > 0}, w as in (2).* Case I: w > 0. Case II: on E1 a state goes to e3, W(e3) = c/r > 0, or it has t > |b|/c and W = (r-a) + ct/r > (r - a) + |b|/r = c/r^2 > 0 (from r^2 - ar - b = c/r). Every direction x with W(x) <= 0 meets E1 or gets W > 0 (Section 2; for W(x) < 0 an untruncated orbit has a negative coefficient at r^n; for |z| <= r it becomes negative, and for |z| > r Pringsheim forces the z part to vanish, so x would be a negative multiple of p). W > 0 persists by (2). By compactness Q_n is in {W > 0} for some n.
In the affine chart W = 1, with p as origin, A acts as a linear map B of the plane with eigenvalues z1/r, z2/r. K is compact in this chart and K is in BK (Lemma 2).
 - c < r^3: B^{-1} expands in an adapted norm and maps K into itself, so K = {p}. All directions converge to p uniformly, |Fx|/|x| -> r there, Gamma = r.
 - c = r^3 (then z is non-real): |det B| = 1, so K in BK gives K = BK (a K without interior is the point p, since B is conjugate to a rotation by an angle not in {0, pi}) and AK in T. So l >= 0 on K, W(Fx) = rW(x) on K, all invariant measures live on K, Gamma = r. []

## 5. The circle map (c > r^3)
Now |z1|,|z2| > r and B expands. p is interior to T; a small ellipse N about p has cl N in the interior of AN, so N is in K, and F(T\N) misses cl N (a point of cl N is interior to T, so its preimage is A^{-1}y in N). An orbit from T\{p} cannot stay untruncated for ever: by Lemma A of PP it would grow at rate r, the only positive root, and |z1|,|z2| > r then forces its z part to vanish, so it would start at p. As F(x) = p only for x = p, it meets E1 again and again.
f: x in dK gives Ax in d(AK). If Ax is in T, it is in AK cap T = K and on dK. If not, F(x) is in E1 cap K, a subset of dK. So F(dK) is in dK, with equality since f has degree 1 (below). A is a homeomorphism of dK onto d(AK) that keeps the orientation (c > 0). For y in d(AK) with y1 < 0 the ray from y towards e1 re-enters AK at once or stays on the boundary (pi(y) is in AK), so y is on the far side seen from e1, and s is monotone along that arc. So f is monotone of degree 1.
*Invariant measures.* An ergodic F-invariant probability on T other than delta_p has recurrent points that hit E1 infinitely often. These are in K, and E1 cap K is in dK, so the measure lives on dK. Hence log Gamma = max(log r, max over f-invariant measures of the growth).
*Two breaks.* l = 0 cuts dK in two points c2 (l: + to -) and c3 (- to +), in the positive direction e2 -> e3 -> e1. Off c2, c3 f is projective with one matrix, A or A0. f is constant on an arc only where s is constant and l <= 0:
 case II: Phi = E1 cap K cap {l <= 0} = [d, c3] with d = F(c2), and F(Phi) = e3; case I: Phi = E2 cap K cap {l <= 0} = [c2, g] with g = F^2(c3), and F(Phi) = e2.
*Flat pieces are exactly the arcs of Phi.* f is constant on an arc I only if l <= 0 and s = x2/x1 is constant on I, since off {l <= 0} f is projective and injective. So I lies on a line L through e3.
Suppose L is not the line of E1 or E2, so L = {s = s0} with 0 < s0 < infinity.
K has a point with s = infinity and one with s = 0. If e3 is not in K, then E1 cap K (not empty) consists of points with x2 > 0, so s = infinity; all of them have l > 0
(in case II l <= 0 would give e3 in K), and their images (u,0,p), u > 0, have s = 0. If e3 is in K, then e1 = F(e3) is in K with s = 0,
and E1 cap K is a segment of positive length (below), so it has a point with x2 > 0.
So K has points strictly on both sides of L, L meets the interior of K, and L cap dK is two points: no arc. Hence I is in E1 or E2.
On E1 in case I and on E2 in case II, l > 0 except possibly at one point. So the arcs on which f is constant are exactly the arcs of Phi.
Positive length: x in dK off E1 has x = Ay with y in dK: if y were interior to K, x would be interior to AK and so on E2 or {x3 = 0}, hence y on {y1 = 0} or {y2 = 0}, in dT. K is in {W > 0} by Section 4 (that argument includes |z| > r). Backward orbits converge to p under A^{-1}, uniformly, so E1 is met after at most J steps.
Put S_0 = E1 cap K and S_{j+1} = A S_j cap T. Each S_j is a segment, a point or empty and lies in dK, and dK is the union of S_0,...,S_J. So K is a polygon, and E1 cap K is not a point.
*Growth above log r.* On E1, l >= 0 implies W > 0 (Section 4; that computation does not use c <= r^3), and l < 0 leads to e3 with W = c/r > 0. By (2) W stays positive, so W > 0 on the
support of every invariant measure of f (in case I W > 0 everywhere). By (2) the growth is the integral of log(W(Fx)/W(x)) >= log r, and it is strict because l < 0 on a set of positive measure
(otherwise the orbits are never truncated, which forces p by Lemma A of PP).

## 6. Theorems C and D
**Lemma 3 (uniform growth).** If all f-invariant measures have growth > 0, the chain is transient; if all have growth < 0, geometrically ergodic. Proof. First part: on T\N all invariant measures are those on dK, so for some J |F^J x| >= 2|x| on the cone over T\N. F(T\N) misses cl N. Lemma 1 with D = T\N. This part uses neither r < 1 nor a bound on lam. Second part: the growth is > log r, so r < 1, and log Gamma = max(log r, largest growth) < 0. []
For r >= 1 all growths are > 0, so the chain is transient.

**6.1 (omega irrational).** A monotone degree-1 circle map with irrational rotation number is uniquely ergodic. Lemma 3 applies. This is D1.

**6.2 (omega rational, flat piece).** Every cycle in dK has a state with l < 0 (otherwise A^q x = rho x with all l >= 0, and Pringsheim gives x = p). Mirror images: case II as written; case I has left and right exchanged and F^2(c3) = g in place of F(c2) = d.
All cycles have the same period q in the circle order. Each break orbit passes a fundamental arc (from one cycle point to the next point of the same cycle, under f^q) once.
*Pieces are maps of a line.* If f^q is given by one matrix M on an arc J of dK that contains a fixed point of f^q, then M contains a factor A0, because the cycle of that point has a state with l < 0. So M has rank at most 2 and f^q(J) lies on a line or is a point. If J is not a point and f^q(J) contains J, then M has rank 2, J lies on this line and f^q|J is an injective projective map of a line, which has at most two fixed points unless it is the identity. This applies in (a), (b), (c) and D3 (there to the part of a piece between two fixed points).
In (a) the fixed point exists by the intermediate value theorem.
(a) *A cycle meets the interior of Phi, at E.* Let e+ be the right neighbour of E in this cycle. On [E,e+], f^q equals E on [E,c3]. The arc [E-,E] contains d, so its preimage arc contains c2; so there is one b in (c3,e+) and one j with f^j(b) = c2, and on [b,e+] f^{j+1} takes values in [d,E], inside Phi, so f^q = e+ there. On [c3,b] no break occurs, f^q is one projective map m with m(c3) = E < c3 and m(b) = e+ > b. A projective map other than the identity has at most two fixed points, and the sign change shows an odd number counted with multiplicity: exactly one, x*, with multiplier > 1.
In case I the index j with f^j(b) = c3 needs j + 2 <= q. If j = q-1, then f maps [E-,E] to [E,E+], so E+ = f(E) = e2. Since l > 0 at e2, c3 lies between g and e2, so in [E,E+]. f^2 maps the arc that contains c3 to the arc that contains g = F^2(c3), again [E,E+]. So q = 2. But q = 2 needs F(e2) ~ E, that is ab+c < 0, which is excluded.
 So f has the cycle of E (super-attracting) and one more cycle, hyperbolically repelling.
(b) *A cycle meets Phi only at an end point.* The same description gives, next to E, one projective piece with at most two fixed points, one of them the end point. Either there is an interior one, which is hyperbolically repelling and the cycle of E attracts from both sides, or there is none, and the cycle is the only one (unique invariant measure).
(Theorem C is (a), or (b) if the cycle passes a break point.)
(c) *No cycle meets Phi.* Let x-, x+ be the fixed points of f^q next to Phi on its left and right. All break orbits pass (x-,x+), so the rest of the fundamental domain is one projective piece m. If x-, x+ belong to one cycle, it is the only one. Otherwise m is a linear map M with both as eigenvectors. If M is a multiple of the identity there, all growths are equal. If not, no break orbit hits x- or x+, so f^q is one projective map near each of them, with the same derivative on both sides and different from 1. So one cycle is attracting, the other repelling, both from both sides. The attracting one has the larger eigenvalue, so all invariant measures have growth <= that of the attracting cycle.
*Attraction in T.* By the first remark of 6.2 the cycle has a state with l < 0. Let E in E1 be the state after it. Directions near E in T pass near that state one step before the end of the period, so they are on E1 again after one period, also those outside K. If E is an end point of E1 cap K, the side of E1 outside K is attracted too: F^q is
monotone on E1 near E, and if it did not move the points of that side towards E, they would be fixed or have complete backward orbits in T, and so lie in K. Hence, if f^q attracts to E on dK from both sides, (F^q)^k maps a small
closed interval I of E1 about E into any given neighbourhood of E, for k large. A small closed neighbourhood D of E in T has F^q(D) in I, so F^{(k+1)q}(D) lies in the interior of D, and for growth > 0 the size grows by a factor >= 2 for k large.
Conclusion. chi := growth of the attracting (or only) cycle, or the common growth if M is a multiple of the identity in (c). If chi > 0: Lemma 1 applies to the neighbourhood D just described; it is reached as in (T5) of PP; if the cycle is the only one or all growths are equal, Lemma 3. If chi < 0: Lemma 3 if all growths are < 0, otherwise Lemma 4.

**Lemma 4 (repelling directions do not matter).** Let r < 1. Suppose all cycles of f are attracting with growth < 0 or hyperbolically repelling and off the breaks, finitely many. Then the chain is geometrically ergodic, whatever the growth of the repelling cycles.
Proof. *Reduction.* V(x) = 1+|x|^eps. For |x| > R let S = min(first n with |X_n| <= |x|^{1/2}, C0 log|x|). Claim: P_x(|X_S| > |x|^{1/2}) <= |x|^{-kappa} with kappa, C0 fixed. Then, since E sum_{n <= C0 log|x|}|X_n| <= |x|^{C1}, Hölder's inequality gives E_x[e^{sS} V(X_S)] <= |x|^{sC0}(1 + |x|^{eps/2} + |x|^{eps C2 - kappa/2}) <= V(x) for eps, then s, small and R large. Iterating the stopping times, E_x e^{s tau} <= V(x) for the hitting time tau of {|x| <= R}, a finite, small set from which E V(X_3) is bounded. It reaches the atom 0 in three steps with probability bounded below, so the return time to 0 has an exponential moment, and by Kendall's theorem for an aperiodic atom the chain is geometrically ergodic.
*Claim.* While |X_n| > |x|^{1/2} =: m, the relative one-step error exceeds a fixed delta with probability <= C e^{-c m}. So up to total probability |x|^{-1} the chain is a delta-perturbed fluid orbit for C0 log|x| steps. Directions: neighbourhoods N of p, U of the repelling cycles, G of the attracting cycles, G mapped inside itself by F^k with factor < 1.
 N: size shrinks by a factor < 1 per bounded number of steps (r < 1), so either the size falls below m in O(log|x|) steps or the chain leaves N, and it never comes back (F(T\N) misses cl N).
 From outside N and U, G or U is reached in a bounded number of steps (compactness; every limit measure lives on the cycles).
 It remains to treat U. A chain close to a repelling cycle in T is on E1 near its base point x* after at most one period, since the cycle has a strict truncation just before x*. From then on U is the interval of E1 defined in Step 4 and the chain is observed once per period; if it lands on E1 outside U, Step 7 applies directly, the neighbourhood in T being chosen so small that |phi| <= C8 theta |x| at the landing point.
Every cycle on dK has a strict truncation (otherwise it is an untruncated orbit, so its direction is p). Choose the base point x* = (0,u,v) of a repelling cycle at a zero.
*Step 0, signs.* x* avoids Phi and the breaks. u > 0: for u = 0 the previous state (0,v,.) would have l <= 0, impossible in case I and in Phi in case II. The next values are w1 = bu+cv > 0 and w2 = a w1 + cu > 0 (in case I the first is automatic and the second is "not in Phi", in case II the reverse). States: s0 = (0,u,v), s1 = (w1,0,u), s2 = (w2,w1,0).
*Step 1, linear form.* Near x* on E1, F^q is one linear map M = M_{q-1}...M_0, M_i in {A, A0}, with eigenvalues mu > sigma > 0 on E1, Mx* = sigma x*. Let phi M = mu phi, phi != 0. Then phi(x*) = 0, and phi is not 0 on E1 since M maps into E1. So |phi(x)|/|x| is comparable to the distance of the directions of x in E1 and x*. Put psi_j = phi M_{q-1}...M_j, so psi_0 = mu phi, psi_j = psi_{j+1}M_j, psi_j(s_j) = 0, and b_j = psi_j(e1). On the event that all relative one-step errors are <= delta,
    phi(X_q) = mu phi(X_0) + xi,  xi = sum over untruncated steps j-1 -> j of b_j (eps_j + lam),
with eps_j a Poisson variable minus its mean, the mean lying in [c1|X_0|, C1|X_0|]. Truncated counts are exactly 0.
*Step 2, non-degeneracy: b_1, b_2, b_3 are not all 0 (b_3 is counted only if the step s2 -> s3 is untruncated).* Suppose b_1 = b_2 = 0. psi_1 = (0,beta,gamma) and psi_1(s1) = gamma u = 0 give psi_1 = (0,beta,0), beta != 0 (else phi = 0). psi_2 = (0,beta',gamma') and psi_1 = psi_2 A = (beta',gamma',0) give psi_2 = (0,0,beta). The third coordinate of psi_3 A0 is 0 and that of psi_3 A is c b_3. So the step s2 -> s3 is not truncated, and b_3 = beta/c != 0. (q >= 3, since a zero is followed by two positive values. For q = 3 the step s2 -> s3 is truncated.)
*Step 3, noise.* For every H there are p(H) > 0 and R(H) with P(xi >= H|X_0|^{1/2}) >= p(H) and P(xi <= -H|X_0|^{1/2}) >= p(H) for all |X_0| >= R(H) in U. Proof: let i be an index with b_i != 0. Given the past, b_i eps_i >= (H+1)|X_0|^{1/2} has probability >= p'(H), by the central limit theorem for Poisson variables, uniformly for means in [c1|X_0|, C1|X_0|]. For every other j, b_j eps_j >= 0 has conditional probability >= 1/4. Multiply over the at most q steps. The lam terms are O(1). The other sign is the same.
*Step 4, choice of theta.* U = {x in E1 near x*: |phi(x)| < theta|x|}. On U, |X_q| lies between sigma_-|X_0| and sigma_+|X_0| with sigma_+-/sigma -> 1 as theta, delta -> 0.
 (i) sigma < 1: take sigma_+ < 1. While the chain is in U its size falls by sigma_+ per period, so after O(log|x|) steps it is below m or has left U.
 (ii) sigma >= 1: mu > sigma >= 1 gives mu > sigma^{1/2}. Take theta, delta, c3 > 0 small with
    beta0 = (mu - c3)/sigma_+^{1/2} > 1 and gamma0 = (mu - c3)/sigma_+ > 1.
*Step 5, climb in case (ii).* Let Y_k = |phi(X_{kq})|/|X_{kq}|^{1/2}. If |xi_{k+1}| <= c3|phi(X_{kq})|, then Y_{k+1} >= beta0 Y_k and |phi|/|X| grows by a factor >= gamma0. This fails with probability <= C exp(-c4 Y_k^2) (Poisson tail, valid because Y_k <= theta|X_{kq}|^{1/2} in U). So from Y >= H the i-th period of the climb is the first failure with probability <= C exp(-c4 H^2 beta0^{2i}). Fix H so large that these sum to at most 1/2. A climb without failure leaves U after at most log(theta|X|^{1/2}/H)/log gamma0 + 1 periods, X its starting state. Here the growth of the size is already included, because gamma0 compares phi with |X| itself.
*Step 6, restarts.* A trial is one period to reach Y >= H, with probability >= p(H'), H' = H max(1, sigma_+^{1/2}), whatever phi(X_{kq}) is (take the sign of xi equal to that of phi), then the climb. It succeeds with probability >= p1 = p(H')/2. The length L of a failed trial has P(fail, L > i) <= C exp(-c4 H^2 beta0^{2i}), so E[e^{eta L}; fail] is finite and tends to P(fail) <= 1 - p1 as eta -> 0. Fix eta > 0 with E[e^{eta L}; fail] <= 1 - p1/2, uniformly over the states of U of size >= m. The total length T_f of the failed trials then has E e^{eta T_f} <= 2/p1, so P(T_f > K log|x|) <= (2/p1)|x|^{-eta K}. Before the successful trial the size is at most |x|^{C5} with C5 = C5(K), so this trial takes at most C6(K) log|x| periods. Hence, up to probability C|x|^{-eta K}, U is left within C7(K) log|x| steps, unless the size falls below m earlier.
*Step 7, after U.* In one period |phi|/|X| grows at most by a constant factor, so the exit state is on E1 with theta <= |phi|/|x| <= C8 theta, and for theta small no other fixed direction of F^q lies between it and x*. Points of E1 near x* have complete backward orbits under F^q in E1 (x* repels), so they lie in K. So we are on dK. The next fixed point y of f^q on that side attracts from the side of x*, so its cycle is not repelling, and by hypothesis it is attracting. f^q is monotone, so all points between the exit region and y move to y without passing another repeller, and reach G in a bounded number of steps, uniformly by compactness. A delta-perturbation with delta small against theta does the same. The chain enters G and does not return to U.
*Step 8, total time.* The order is N, U, G, each at most once, with bounded transits. The sizes at entry are at most |x|^{C9}, so the stay in N (factor < 1 per bounded number of steps, r < 1) and in G (factor < 1 per k periods) is O(log|x|) until the size is below m. The one-step errors exceed delta with total probability C0 log|x| C e^{-cm}. With K = 1 and C0 the sum of the constants, the Claim holds with kappa = min(eta,1)/2. []

*Proof of C.* If ab+c <= 0 in case I, then F^2 e2 = b e2, and (E1), (T2) and Theorem A give the claim. Otherwise c > r^3, since for c <= r^3 no strict truncation recurs (Section 4). So D applies: case (a) or (b) of 6.2.
Every growth is > log r, so rho < 1 implies r < 1.
*Proof of D2 and D3.* D2 is 6.2. In D3 f^q has on a fundamental domain, after gluing its ends, at most two projective pieces, so there are finitely many cycles or arcs of fixed points with equal growth on each arc. Transience near an
attracting cycle is Lemma 1, the rest are Lemmas 3 and 4.
*Proof of E.* The scaling acts on directions by a fixed projective map; r, rho^{1/q}, e^chi are multiplied by s. In the hyperbolic part of D3 at least one cycle attracts, so D3 gives transience for chi + log s > 0 and ergodicity for chi + log s < 0. For chi > log r the critical s* = e^{-chi} is below 1/r, and for s >= 1/r the chain is transient by A and D. []

## 7. One coefficient zero, c > 0
For c < 1 the chain is geometrically ergodic by (E4).
**Proposition G.** Let c > 1 and a = 0 > b or b = 0 > a. Then the chain is transient for every lam > 0.
Proof. kappa = the non-zero one of |a|, |b|. Call s = (0,P,N) (a = 0) or s = (P,0,N) (b = 0) a pair (N,P). In the next two informative steps N' ~ Poi((cN - kappa P + lam)_+), P' ~ Poi(cP + lam).
*Normal round, N' >= lam/kappa.* The third value has argument -kappa N' + lam <= 0, so it is 0 and the state is the pair (N',P').
*Swap, N' < lam/kappa.* Let P' be large (> (c+1)(lam/kappa + lam)/kappa + lam/kappa).
 a = 0: the state (P',N',0) gives Z ~ Poi(-kappa N' + lam), the state (Z,P',N') gives 0, and (0,Z,P') is the pair (P',Z).
 b = 0: the state (N',P,0) gives Z ~ Poi(-kappa N' + lam), then P' ~ Poi((-kappa Z + cP + lam)_+), then 0 (argument -kappa P' + cN' + lam < 0), then Z' ~ Poi(cZ + lam). The state is the pair (P',Z').
Put k = 2 kappa/(c-1), c1 = (1+c)/2, S = N + kP. In a round the mean of N'+kP' is at least cN + (kc - kappa)P = cN + k c1 P >= c1 S (in a swap with b = 0 minus k kappa Z, and Z <= S^{1/4} up to probability C/S). The variance is <= C(S+1). With c2 = (1+c1)/2, Chebyshev gives S' >= c2 S up to probability C/S.
After a swap N' < lam/kappa, so P' >= S/(2k) for S large, and the new pair has S_new >= S/(2k), companion <= S^{1/4} up to probability C/S. Fix m with c2^m >= 4k. For the next m rounds the companion is <= S^{1/2} and N grows by a factor >= c2 per round, up to probability C/S, so there is no swap in them and S has at least doubled after swap plus m rounds.
So S grows at least geometrically over blocks of bounded length, block i failing with probability <= C/(q0^i S), q0 > 1. A visit to 0 inside a block, followed by a size >= S at its end, has probability <= C/S (from 0 the size after boundedly many steps has bounded mean). The sum is < 1/2 for S large. The start is reached from 0: draw (N,0,0). Then a = 0 leads through (P,N,0) to (0,P,N), b = 0 leads through (0,N,0) to (P,0,N), with P ~ Poi(lam). []

## 8. Proof of Proposition F
*S2.* In D3 with Phi empty, e3 (case II), e2 (case I) are not in K. So on a cycle zeros are isolated and blocks of ones have length >= 2: a state (0,v,0) is excluded in case I, and in case II it would give e3.
Let w be the word (letter 0 where l <= 0), M its matrix product, k_1,...,k_m the lengths of its blocks of ones. On Lambda^2 one finds e2(M) = prod_i c^2 y_{k_i-2}, with y_0 = 1, y_{-1} = y_{-2} = 0,
y_n = -b y_{n-1} - ac y_{n-2} + c^2 y_{n-3}. The non-zero eigenvalues mu, sigma of M satisfy mu + sigma = tr M, mu sigma = e2(M).
(i) A non-hyperbolic cycle off the breaks has mu = sigma, so tr^2 - 4 e2 = 0. At a = b = 1, c = 0 this polynomial is tr^2 > 0, so it is not identically 0.
(ii) A cycle through a break: start w there, first letter 0. Then x is an eigenvector of M with l(x) = 0, so det[l; lM; lM^2] = 0. Suppose this vanished identically. Then ker l contains an M-invariant subspace, hence an eigenvector of M. Take a = b = 1, c > 0 small.
The kernel of M is spanned by e3 and l(e3) = c. The eigenvector of mu tends to a non-negative v, not a multiple of e3, with l(v) > 0. So l(x) = 0 for the eigenvector x of sigma = O(c^{2m}).
Let M' be the product with the first letter changed to 1: M' - M = (B e1) l with B the product of the other letters, so M'x = sigma x.
If m = 1, M' = A^q. For c small the roots of P have distinct moduli, so its only eigenvectors are (z^2,z,1), P(z) = 0, and there l = z^3 is not 0. If m >= 2, M and M' both have an eigenvalue 0 and share sigma,
so e2(M') - e2(M) = sigma (tr M' - tr M) = O(c^{2m}). But e2(M') has exact order c^{2m-2} (y_n = (-1)^n at c = 0). Contradiction.
(iii) Phi one point x. Then l(x) = 0. Case II: x = c3 = d = F(c2), so x = A^{-1}e3 and c2 = A^{-2}e3. Case I: x = c2 = g = F^2(c3), so x = A^{-1}e2 and c3 = A^{-3}e2.
The backward orbit of c2 (case II) or c3 (case I) stays in dK until it meets E1, which it does after boundedly many steps (Section 5). In case II the first coordinate of c2 is 1, in case I that of c3 is -a/c > 0.
So A^{-n} e3 (case II) or A^{-n} e2 (case I) has first coordinate 0 for some n >= 3. This is a polynomial condition after multiplication by a power of c. It is not trivial: at a = b = -1, c = 1
we have A^{-1}(y1,y2,y3) = (y2,y3,y1+y2+y3), and the first coordinate of A^{-n}e3 and of A^{-n}e2 is positive for every n >= 3.
(iv) All cycles hyperbolic and off the breaks, none of (i) to (iii). Attracting and repelling cycles alternate, so there is an attracting one. If D3 does not decide, some attracting cycle has growth 0, so det(I - M_w) = 0 for its word w. At a = b = c = 0 this polynomial is 1.
These are all cases: a parameter of S2 has Phi one point (iii), or Phi empty and a cycle through a break (ii), a non-hyperbolic cycle off the breaks (i), or only hyperbolic cycles off the breaks (iv).
There are countably many words, so S2 lies in a countable union of proper algebraic surfaces.
*S1.* For a cycle with growth 0, det(I - M_w) = 0. This polynomial is 1 at a = b = c = 0, so again countably many proper surfaces. For D1 put chi* = limsup (1/n) log|F^n e1| on all of cases I and II. It is a Borel function of (a,b,c), changes by log s
along scaling curves and equals chi in D1. So its zero set meets each curve once and is null by Fubini in the coordinates (a c^{-1/3}, b c^{-2/3}, c^{1/3}). The remaining sets lie in a+b+c = 1 and b = 1.
*Empty interior* follows, since a non-empty open set has positive measure. []
