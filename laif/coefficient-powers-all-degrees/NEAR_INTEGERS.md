# Exponents near integers, and the reduction to a compact family

C_n: f = sum a_j X^j of exact degree n, all a_j > 0, only real zeros. T_p f = sum a_j^p X^j. E = {p > 0 : T_p f real-rooted for all f, all n}.
For f = C prod(1+t_i X), t_i > 0: K(s) = log f(e^s), Y = K', v(lam) = K''(lam) (local variance at radius e^lam),
S(lam) = T_p f(-e^{p lam}) = sum (-1)^k a_k^p e^{p lam k}, th = pi/p.
w0 = 2.33112... is the root in (0,pi) of tan(w/2) = w, th1 = pi-w0 = 0.81047..., **p1 = pi/th1 = 3.87625...**

| | statement |
|---|---|
| Theorem A | explicit formula for S with uniform error C/v, for p1 < p- ≤ p ≤ P and v ≥ V |
| Corollary A1 | for p ≥ p1+eps: signs (-1)^j at increasing points x_j where the local variance is large |
| Theorem B | for p ≥ p1+eps: zeros of T_p f at radii with v ≥ V are simple; only a compact family remains (Cor. B1) |
| **Theorem C** | **every integer q ≥ 4 is an interior point of E; the same for real q > p1 with q-1 in E** |

C, c > 0 denote constants depending only on p- and P (p- ≤ p ≤ P).

## 1. One zero at a time

k(s) = log(1+te^s), w = t/(1+t)^2 = k''(0), x+iy = k'(i tau), D(u) = |1+te^{iu}|^2 = 1+t^2+2t cos u. For f: v(0) = sum w_i.

**(1.1)** k''(xi+iu) = te^s/(1+te^s)^2 =: g. For |u| ≤ th2 < pi/2: |arg g| ≤ |u|, Re g(xi+iu) ≥ cos(th2) k''(xi), e^{-|xi|}w ≤ k''(xi) ≤ e^{|xi|}w; for |u| ≤ pi-d all derivatives of g are ≤ C_d k''(xi).

Proof. With a = xi+log t, g = 1/(2(1+cosh(a+iu))), |1+cosh(a+iu)| = cosh a + cos u, Re g = (1+cosh a cos u)/(2(cosh a+cos u)^2) ≥ cos(th2)(1+cosh a)/(2(1+cosh a)^2). arg: g = (z+1/z)^{-2}, z = e^{(a+iu)/2}, and
|arg(z+1/z)| ≤ |u|/2. (log k'')' = -tanh(a/2). Derivatives: Cauchy. ∎
Hence on |Im s| ≤ th2 < pi/2: Re K'' ≥ c v(Re s), |K^{(j)}| ≤ C v(Re s) (j ≥ 2), Im Y(xi+iu) has the sign of u, Y is injective (convex strip), and |Im K''| ≤ tan(th2) Re K''.

Let h(s') = Re[k(s') - k(i tau) - k'(i tau)(s'-i tau)], 0 ≤ tau < pi/2.

**(2.1)** For tau ≤ u1 ≤ u ≤ pi: h(iu) ≤ max(h(iu1), h(i pi)). Also h(iu) decreases on [tau, pi/2], with h(iu) ≤ -(1/2)cos(b)(u-tau)^2 w for tau ≤ u ≤ b < pi/2, and h(-iu) ≤ h(iu) for u ≥ 0.

Proof. dh(iu)/du = y - phi(u), phi(u) = t sin u/D(u). phi' has the sign of (1+t^2)cos u + 2t, so phi increases and then decreases on [0,pi]; y = phi(tau). So dh/du is ≤ 0 up to some point and ≥ 0 after it. phi increases on [0,pi/2]. The second claim is (1.1), the third y ≥ 0. ∎

**(2.2)** h(i pi) ≤ -(q/2)(1+cos tau-(pi-tau)sin tau)/(1+q cos tau), q = 2t/(1+t^2). The bracket is positive exactly for tau < th1, and decreases in tau there. So for tau ≤ th2 < th1: h(i pi) ≤ -c w.

Proof. (1-t)^2/(1+t^2) = 1-q, D/(1+t^2) = 1+q cos tau, y = (q/2)sin tau/(1+q cos tau): 2h(i pi) = log((1-q)/(1+q cos tau)) + (pi-tau) q sin tau/(1+q cos tau), and log(1-z) ≤ -z with z = q(1+cos tau)/(1+q cos tau).
With om = pi-tau the bracket is 1-cos om - om sin om = 2 sin(om/2)cos(om/2)(tan(om/2)-om); its derivative in om is -om cos om > 0 for om > pi/2. Finally q ≥ 2w. ∎

**(2.3)** There is d0 > 0 (depending on th2 < th1) with h(eta+i pi) ≤ -c w for |eta| ≤ d0, tau ≤ th2.

Proof. Put T = te^eta, and let x_T, y_T, h_T, w_T belong to T. By Taylor and (1.1): Re k(eta+i tau) ≤ Re k(i tau) + x eta + C eta^2 w, |y_T - y| ≤ C|eta|w. So h(eta+i pi) = log|1-T| - Re k(i tau) - x eta + (pi-tau)y ≤ h_T(i pi) + C|eta|w, and w_T ≥ e^{-|eta|}w. ∎
All of (2.1)-(2.3) hold with base point sigma+i tau in place of i tau (replace t by te^sigma). Summing over the zeros gives them for K with w replaced by v.

**(2.4) Window.** Let 0 < th ≤ th* < pi/2. If Dl ≥ 3 and (1+Dl)e^{-Dl} ≤ cos(th*)/5, then for all t > 0 and both signs: k(±Dl) -+ Dl k'(±Dl) ≤ Re k(i th) - c w.

Proof. By t -> 1/t it is enough to take +Dl (k_t(s) = s+log t+k_{1/t}(-s), and s+log t contributes log t to both sides). I := k(0)-k(Dl)+Dl k'(Dl) = int_0^Dl sg k''(sg)dsg.
t ≥ 1, a = 1/t: k''(sg) ≤ a e^{-sg} and int_0^oo sg k'' = log(1+a), so I ≥ log(1+a) - a(1+Dl)e^{-Dl}, and Re k(i th)-k(0) = (1/2)log(1+a^2+2a cos th) - log(1+a). For z = a^2+2a cos th in [0,3], log(1+z) ≥ 0.46 z. The difference of the two sides is
≤ a cos(th*)/5 - 0.46 a cos th ≤ -c w.  t ≤ 1: k''(sg)/w = e^sg(1+t)^2/(1+te^sg)^2 decreases in t, so it is ≥ 4e^sg/(1+e^sg)^2 and I ≥ 4w(log 2-(1+Dl)e^{-Dl}) ≥ 1.9 w;
Re k(i th)-k(0) = (1/2)log(1-2w(1-cos th)) ≥ -1.39 w. ∎

## 2. The interpolation on a vertical line of the z plane

Fix p- > p1, th* = pi/p-, th2 = (th*+th1)/2 (< th1 < pi/2). For real eta: a_eta(z) = (1/2 pi i) int_{eta-i pi}^{eta+i pi} e^{K(s)-zs}ds. It is entire in z, real for real z, and a_eta(k) = a_k (0 for integers k outside 0..n).

**(2.5)** a_{eta'}(z) - a_eta(z) = -(sin(pi z)/pi) int_eta^{eta'} f(-e^u)e^{-zu}du (Cauchy).

*The curve G_x.* For real x in (0,n) and |tau| ≤ th2 there is exactly one sg = sg(tau;x) with Re Y(sg+i tau) = x (Re Y increases strictly in sg from 0 to n). On this curve let y = Im Y(s). Then  
&emsp;ds/dy = i/K''(s), dtau/dy = Re(1/K'') > 0, |dsg/dtau| = |Im K''/Re K''| ≤ tan th2.   (2.6)  
So the curve s(y), |y| ≤ y2, is the preimage of a segment of Re z = x, s(-y) = conj s(y), its points have real parts within th2 tan(th2) of each other. Let y_u(x) be the value of y with tau = u. **Block region**: |y| ≤ y_th(x), i.e. |tau| ≤ th.
N(y) := Re[K(s(y)) - (x+iy)s(y)] satisfies **N'(y) = tau(y)**.   (2.7)

**Lemma 1.** Let |sg(0;x)| ≤ Dl+1, v = v(0) ≥ V, |eta - sg(th2;x)| ≤ d0. For z = x+iy with |tau(y)| ≤ th*, s = s(y): a_eta(z) = e^{K(s)-zs}(2 pi K''(s))^{-1/2}(1+e), |e| ≤ C/v ≤ 1/2.

Proof. Let y ≥ 0. Path of integration: G_x completed by the vertical segments from s(±y2) = sg2 ± i th2 to sg2 ± i pi, and horizontal segments on Im = ±pi to eta ± i pi. Let q(s') = Re[K(s')-zs'] - N(y).
On G_x: dq/dy' = Re[i(y'-y)ds/dy'] = -(y'-y)Re(1/K''(s(y'))), so q ≤ -c(y'-y)^2/v.
On the rest, for a point s' with Im s' = u: let q2 be the same quantity for z2 = x+iy2 (saddle s(y2)). Then q(s') = q2(s') - int_y^{y2}(|u|' - tau)dy'' with |u|' = u for the upper part, u ≥ th2 ≥ tau. By (2.1), (2.2), (2.3) with tau = th2, q2 ≤ 0 on the upper vertical piece
and q2 ≤ -cv on the horizontal one. As tau(y) ≤ th* < th2, int_y^{y2}(th2-tau)dy'' ≥ cv. So q ≤ -cv on the upper pieces; on the lower ones q is not larger, as Re(-zs') = -x Re s' + y Im s' and y ≥ 0.
Main part: with zeta = (y'-y)/v the exponent K(s')-zs' - (K(s)-zs) = v G(zeta), G' = -zeta v/K''(s'), all derivatives of G and of ds/dzeta = iv/K'' are bounded, Re G ≤ -c zeta^2, and the ends have |zeta| ≥ c. Laplace's method (L1) gives
(iv/K''(s))(2 pi K''(s)/v^2)^{1/2}(1+O(1/v)) = i(2 pi/K''(s))^{1/2}(1+O(1/v)). ∎

(L1) If G, A have 4 bounded derivatives on [-a',a], a,a' ≥ c, G(0)=G'(0)=0, Re G ≤ -c zeta^2, then int e^{vG}A = A(0)(2 pi/(-vG''(0)))^{1/2} + O(v^{-3/2}): expand; |e^W-1-W| ≤ (|W|^2/2)max(1,e^{Re W}); the terms that are odd in zeta cancel.
So for v ≥ V, a_eta has no zeros in this region, and log a_eta (real on the real axis) is analytic; a_eta^p := e^{p log a_eta}.

## 3. Theorem A

**Theorem A.** Let p1 < p- < P. There are V, C such that for p- ≤ p ≤ P, every n, f in C_n and every real lam with v = v(lam) ≥ V, with s0 = lam+i th:  
&emsp;S(lam) = 2A [cos(pi Psi(lam)) + e],  |e| ≤ C/v,  A = p^{-1/2}(2 pi|K''(s0)|)^{(1-p)/2} e^{p Re K(s0)},  **pi Psi(lam) = p Im K(lam+i th) - ((p-1)/2) arg K''(lam+i th)**.  
With H0 = Im Y(s0) ≥ cv: S'(lam) = p Re Y(s0) S(lam) - 2A p H0 [sin(pi Psi(lam)) + e'], |e'| ≤ C/v.

Proof. Let lam = 0 (replace t_i by t_i e^lam). More generally let om be complex, |om| ≤ 1/v, mu0 = Re Y(i th), and St(om) = sum (-1)^k a_k^p e^{p om(k-mu0)}. Let Dl be as in (2.4) for th*, Dl ≥ th2 tan(th2)+2.

*Blocks.* Let X-, X+ be half-integers within 1 of Y(-Dl), Y(Dl). The function sg2(x) = sg(th2;x) has derivative ≤ C/v on [X-,X+] (which has length ≤ Cv), so half-integers X- = x_0 < ... < x_M = X+, M ≤ C, exist with sg2 varying by less than d0 on each block [x_{m-1},x_m].
Let eta_m = sg2 at the middle, B_m = {x_{m-1} ≤ Re z ≤ x_m, |Im z| ≤ y_th(Re z)}. By Lemma 1 F_m(z) = a_{eta_m}(z)^p e^{p om(z-mu0)} is analytic on B_m, F_m(k) = a_k^p e^{p om(k-mu0)}. Residues:  
&emsp;sum_{x_{m-1}<k<x_m}(-1)^kF_m(k) = int_{dB_m} F_m(z)/(2i sin pi z) dz.  
Note |e^{p om(z-mu0)}| ≤ C on all B_m, as |z-mu0| ≤ Cv.

*Top.* 1/(2i sin pi z) = -e^{i pi z}/(1-e^{2 pi i z}), and Im z ≥ cv there. The upper sides give I = int e^{i pi z}F(z)(1+O(e^{-cv}))dz from left to right along z = Y(sg+i th). By Lemma 1 and p th = pi the exponent is  
&emsp;p(K(s)-zs)+i pi z = pK(sg+i th) - p sg Y(sg+i th) =: M(sg),  **M'(sg) = -p sg K''(sg+i th)**, so Re M(sg) ≤ p Re K(i th) - cv sg^2 on the window.   (3.1)  
The remaining factor (2 pi K'')^{-p/2}K'' e^{p om(z-mu0)}, divided by its value at sg = 0, has bounded derivatives (p om K'' = O(1)). sg = 0 is inside, at distance ≥ 1 from the ends: by (2.6) the ends have real part within th2 tan(th2)+O(1/v) of ±Dl. By (L1)  
&emsp;I = e^{pK(i th)} p^{-1/2}(2 pi K''(i th))^{(1-p)/2} e^{i p om H0}(1+O(1/v)).  

*Bottom.* The same with -i th; for real om it is the conjugate. The value is conj(e^{pK(i th)}(..)^{(1-p)/2})p^{-1/2}e^{-ip om H0}(1+O(1/v)).

*Cuts.* On Re z = x = x_m, 0 < m < M, |sin pi z| = cosh(pi y). Two adjacent interpolations a, a' have, by Lemma 1 and v ≥ V, |a|,|a'| ≤ e^{N(y)} and |a^p-a'^p| ≤ C max(|a|,|a'|)^{p-1}|a-a'|, so by (2.5) the difference of the integrands is at most  
&emsp;C e^{(p-1)N(y)} max_eta |f(-e^eta)|e^{-x eta} over eta between eta_m and eta_{m+1}, all within d0 of sg2(x).  
By (2.3) at tau = th2 the last maximum is ≤ exp(N(y2)-pi y2-cv). By (2.7) N increases and N-pi y decreases. With yt = y_th(x): (p-1)N(y)+N(y2)-pi y2 ≤ pN(yt)-pi yt = Re M(sg(th;x)) ≤ p Re K(i th).
So the cuts contribute at most Cv e^{-cv}e^{p Re K(i th)}.

*Ends.* On Re z = X±: integrand ≤ C exp(pN(y)-pi|y|), and pN-pi y has derivative p tau-pi ≤ 0 for 0 ≤ y ≤ yt. At y = 0: p(K(sg')-sg'Y(sg')) with sg' = ±Dl+O(1/v), which is ≤ p Re K(i th)-cv by (2.4).

*Tails.* For k > X+: a_k ≤ e^{K(Dl)-Dl k} (coefficients are positive), so sum a_k^p|e^{p om(k-mu0)}| ≤ C e^{p(K(Dl)-Dl Y(Dl))} ≤ Ce^{p Re K(i th)-cv}. Same for k < X-.

Total, with g0 = pi Psi(0) = p Im K(i th)-((p-1)/2)arg K''(i th): St(om) = A[e^{i(g0+p om H0)} + e^{-i(g0+p om H0)} + O(1/v)] for all complex |om| ≤ 1/v. For om = 0 this is the formula for S. Cauchy's estimate on |om| ≤ 1/v gives St'(0) = -2A p H0 sin g0 + A O(1), and H0 ≥ cv by (1.1).
St(om) = S(om)e^{-p om mu0}, so St'(0) = S'(0)-p mu0 S(0). ∎

## 4. Sign points for p ≥ p1+eps

**Cor. A1.** For each eps > 0 there is V(eps) such that for all p ≥ p1+eps, n, f in C_n: to each j (1 ≤ j ≤ n-1) with s2_j ≥ V(eps) (local variance at rho_j = (a_{j-1}/a_{j+1})^{1/2}) one can choose x_j > 0 with (-1)^j T_p f(-x_j^p) > 0, and x_i < x_j whenever i < j are two such indices.

Proof. For p ≥ p0 (Theorem 1 in [`LARGE_EXPONENTS.md`](LARGE_EXPONENTS.md)) the points constructed there do it. Let p1+eps ≤ p ≤ p0 = P. Where v ≥ V: pi Psi' = p Im Y(lam+i th) - ((p-1)/2)Im(K'''/K'')(lam+i th) ≥ cv - C > 0.   (4.1)
Let l = log rho_j, mu = Y(l); |j-mu| ≤ C (LARGE_EXPONENTS.md, Section 3). Since d/dtau Im K(lam+i tau) = Re Y(lam+i tau), (p/pi)Im K(lam+i th) is the mean of Re Y(lam+i tau) over [0,th]. By (2.6) Re Y(lam+i tau) ≥ mu for lam = l+th tan th and ≤ mu for lam = l-th tan th.
With (4.1) and |arg K''| ≤ th there is lam_j, |lam_j-l| ≤ th tan th + C/s2_j ≤ C, with Psi(lam_j) = j; v(lam_j) ≥ e^{-C}s2_j, so by Theorem A the sign is (-1)^j. Put x_j = e^{lam_j}.
Order: let i < j, J_i, J_j the intervals of radius C about log rho_i < log rho_j. If they are disjoint, lam_i < lam_j. Otherwise v is large on their union, Psi increases there, and Psi(lam_i) = i < j = Psi(lam_j). ∎

## 5. Small and large variance in the same f

**Lemma 2 (localization).** Let p > 0. If no f in C_n and real lam satisfy S(lam) = S'(lam) = 0, then T_p f has n simple real zeros for every f in C_n.

Proof. For t_i = L^i, L large, the zeros are real and simple. (0,oo)^n is connected and the set with n simple real zeros is open. At a boundary point of this set in (0,oo)^n all zeros are real and negative (limits), and one is multiple. ∎
So the sign points need not be ordered globally: **only one radius at a time matters**, and indices of small and of large variance do not interact.

**Theorem B.** For each eps > 0 there is V = V(eps) such that for all p ≥ p1+eps, all n, f in C_n: every real zero -e^{p lam} of T_p f with v(lam) ≥ V is simple. Consequently, for such p, the following are equivalent:  
&emsp;(a) T_p f has only simple real zeros for all f in all degrees;  (b) there are no f and lam with v(lam) ≤ V and S(lam) = S'(lam) = 0.  

Proof. p ≥ p0: Theorem 1. Else by Theorem A S = S' = 0 forces |cos pi Psi| ≤ C/v and |sin pi Psi| ≤ C/v, impossible for v ≥ V. (b) implies (a) is Lemma 2. ∎

*The compact family.* Scale lam = 0. Let G_V be the set of g(X) = e^{alpha X}prod(1+t_iX) with alpha ≥ 0, 0 < t_i ≤ 1 (finitely or countably many), alpha+sum t_i ≤ 4V, and Q_V = {Phi(X) = g(X)h(1/X) = sum_{k in Z} b_kX^k : g, h in G_V}.
|g(X)| ≤ e^{4V|X|}, so Q_V is compact for locally uniform convergence on C\{0}, and b_k ≤ C_R R^{-|k|} for every R. If v(0) ≤ V, then f = const X^m Phi with Phi in Q_V: put the factors with t_i ≤ 1 into g, write the others as t_iX(1+X^{-1}/t_i), and use w ≥ t/4 for t ≤ 1.
Let D_p(Phi) = |sum (-1)^k b_k^p| + |sum (-1)^k k b_k^p|; it is continuous in (p,Phi) on (0,oo) x Q_V.

**Cor. B1 (what remains for a given p).** Let p ≥ p1+eps, V = V(eps). If D_p > 0 on Q_V, then T_p f has only simple real zeros for every f in every degree, and the same holds for all p' ≥ p1+eps near p.

Proof. (S,S') = (0,0) at lam = 0 iff D_p(Phi) = 0 (the factor X^m only changes a sign and adds a multiple of the first sum to the second). Theorem B. For p': compactness and continuity give D_{p'} > 0 on Q_V, and V is the same for all p' ≥ p1+eps. ∎
In words: only polynomials and entire functions with alpha+sum t_i ≤ 4V on each side of radius 1 have to be checked, at the single point X = -1.

**Remark B2 (degrees).** The polynomial members of degree ≤ N are eta_N-dense in Q_V with eta_N -> 0 ((1+alpha X/N)^N -> e^{alpha X}, small t_i merged). So D_p ≥ delta on the members of degree ≤ N(p,V,delta) implies the claim for p in every degree.
Real-rootedness in degrees ≤ N without a margin delta does not give this: the margin could tend to 0 along the sequence of degrees.

## 6. Integers q ≥ 4 are interior points of E

**Lemma 3.** Let q ≥ 3 be real with q-1 in E, and Phi in Q_V. Then sum b_k^qX^k has no multiple zero on the negative axis. So D_q > 0 on Q_V.

Proof. By scaling X (which stays in the closure class with another V) let -1 be a zero of multiplicity ≥ 2 of A = sum b_k^qX^k. Let c_k = b_k^{q-1}, and B_j = sum_k (-1)^k c_k b_{k-j}, so B_0 = A(-1) = 0. Phi is a locally uniform limit of const X^{-m}f_l, f_l polynomials with positive coefficients and real zeros,
and c_k is the limit of the coefficients of const X^{-m}T_{q-1}f_l, which is real-rooted as q-1 is in E.

*Fact (Szego, Malo-Schur).* If g has nonnegative coefficients and only zeros ≤ 0, and all zeros of the polynomial u lie in a closed half-plane K with 0 on its boundary, then so do those of the Hadamard product of u and g.  
&emsp;(Let N = deg u; replacing g by g(1+eps X)^N, eps -> 0, we may take deg g ≥ N. G = sum_{k≤N} binom(N,k)g_kX^k has degree N and only zeros ≤ 0 by Malo-Schur, and by Szego's composition theorem the zeros of the product have the form -kappa beta, kappa in K, beta a zero of G.) K = both half-planes gives the version for real zeros.  

(i) B_1 = B_{-1} = 0. For real eps of either sign (1+eps X)f_l is real-rooted, so A+eps A_1, A_1 = sum c_kb_{k-1}X^k, has only real zeros. If B_1 = A_1(-1) != 0, then near -1 the equation A = -eps A_1 has nonreal solutions for one sign of eps (multiplicity ≥ 2). Same with 1+eps/X.

(ii) For integers m, M ≥ 0 the polynomial R(z) = sum_{j=0}^m binom(m,j)B_{j-M}z^j is 0 or real-rooted: for Im z > 0 the zeros of (1+zX)^m f_l lie in the closed upper half-plane, so its Hadamard product with X^M T_{q-1}f_l does not vanish for Im X < 0.  
&emsp;Let X -> -1 from there: by Hurwitz in z, the value at X = -1 is identically 0 or without zeros in Im z > 0; pass to the limit in l (Hurwitz again); R has real coefficients.  

(iii) A real-rooted polynomial has no two consecutive zero coefficients between nonzero ones. By (i), and (ii) with m, M large: B_j = 0 for all j ≥ -1, or B_j = 0 for all j ≤ 1.

(iv) Let I be the support of (b_k), an interval, also that of (c_k); A(-1) = 0 excludes a one-point I. On C\{0} we have Psi(-1/z)Phi(z) = sum_j B_j z^{-j}, Psi(X) = sum c_kX^k.  
&emsp;It is not 0, as Phi and Psi are not 0. By (iii) it has only exponents ≤ -2, or only exponents ≥ 2. If I = [i0,i1] is finite, its extreme exponents are ±(i1-i0), with nonzero coefficients: contradiction. Let i1 = oo (i0 = -oo is symmetric, X -> 1/X).  
&emsp;Psi(X) = const X^{m'}g1(X)h1(1/X) with g1, h1 of the form e^{beta X}prod(1+tau_iX), beta, tau_i ≥ 0, beta+sum tau_i < oo (Psi is a nonzero limit of the functions X^{-m}T_{q-1}f_l up to constants; their variances at radius 1 converge, so they are bounded).  
&emsp;All coefficients are ≥ 0, so c_{m'+k} ≥ const g1_k and c_{m'-k} ≥ const h1_k with const > 0. For large abs(k), c_k = b_k^{q-1} ≤ (C^{abs(k)}/abs(k)!)^2 as q-1 ≥ 2, so g1 and h1 have order ≤ 1/2.  
&emsp;*Exponents bounded above.* Near z = oo, Psi(-1/z)Phi(z) = const z^{-m'}g(z)h1(-z)(1+O(1/z)), so the entire function g(z)h1(-z) is a polynomial. g is not a polynomial (i1 = oo). Its zeros are negative, those of h1(-z) positive, so none cancel:  
&emsp;both have finitely many zeros, g = e^{alpha z} · polynomial with alpha > 0, and h1(-z) = e^{-alpha z} · polynomial, against order ≤ 1/2.  
&emsp;*Exponents bounded below.* With Z = 1/z -> oo, Psi(-Z)Phi(1/Z) = const Z^{m'}g1(-Z)h(Z)(1+O(1/Z)), so g1(-Z)h(Z) is a polynomial. (c_k) has infinite support to the right, so g1 is not a polynomial; as before g1 = e^{alpha Z} · polynomial with alpha > 0, against order ≤ 1/2. ∎  
(b_k ≤ C^{|k|}/|k|!: the coefficients of g, h in G_V are ≤ (4V)^k/k!, and convolution gives b_k ≤ sum_i (4V)^{|k|+2i}/((|k|+i)! i!) ≤ e^{16V^2}(4V)^{|k|}/|k|!.)

**Theorem C.** Let q > p1 be real with q-1 in E (then q is in E by Proposition 2, as 1 is in E). Then there is delta > 0 with [q-delta, q+delta] in E; for these exponents all zeros are simple, in every degree. In particular this holds for **every integer q ≥ 4**.

Proof. q > p1 > 3. Take eps with q ≥ p1+2 eps. By Lemma 3 D_q > 0 on Q_V, V = V(eps), and Cor. B1 applies. Integers are in E (Malo-Schur). ∎
Since E is closed under addition (Proposition 2), E contains [mq-m delta_q, mq+m delta_q] for all m ≥ 1.

**Cor. C1.** Let s = inf{r : [r,oo) in E} (finite by Theorem 1). If s > p1, then s-1 is not in E. (E is closed, so s is in E; s-1 in E would make s an interior point.)

Neither V nor delta is computed; both come from a proof with unspecified constants and a compactness argument.
