# Exponents above 2: asymptotics, a compact family, and intervals around integers

C_n: f = sum a_j X^j of exact degree n, all a_j > 0, only real zeros. T_p f = sum a_j^p X^j. E = {p > 0 : T_p f real-rooted for all f, all n}.
For f = C prod(1+t_iX), t_i > 0: K(s) = log f(e^s), Y = K', v(lam) = K''(lam) (local variance at radius e^lam), S(lam) = T_p f(-e^{p lam}) = sum (-1)^k a_k^p e^{p lam k}, th = pi/p.

The numbers a_k^2 are the coefficients of T_2 f, which satisfies |T_2 f(e^{2s})| ≤ |f(e^s)|^2 for |Im s| ≤ pi/2. They are interpolated by an analytic function, and a_k^p is its power p/2.

| | statement |
|---|---|
| Theorem A | formula for S and S' with uniform error C/v, for 2 < p- ≤ p ≤ P |
| Corollary A1 | increasing points x_j with sign (-1)^j where the local variance is at least V(eps), p ≥ 2+eps |
| Theorem B | for p ≥ 2+eps all real zeros at local variance ≥ V(eps) are simple; a compact family remains (Cor. B1) |
| **Theorem C** | **every integer q ≥ 3 is an interior point of E; also every real q ≥ 3 with q-1 in E** |
| Proposition D | for each V there is no multiple zero at local variance ≤ V if p is close enough to 2 |

C, c > 0 depend only on p- and P; c tends to 0 as p- -> 2. No constant is computed.

## 1. T_2 f on circles

k(s) = log(1+te^s); T = te^sg, sg = Re s; w = k''(sg) = T/(1+T)^2; D(u) = |1+Te^{iu}|^2; q = 2T/(1+T^2) ≥ 2w. By (1.0), summed over the zeros: for |Im s| ≤ b < pi/2: |arg K''(s)| ≤ |Im s|, Re K''(s) ≥ cos(b) v(Re s);
for |Im s| ≤ pi-d: |K^{(j)}(s)| ≤ C_{d,j} v(Re s), j ≥ 2; e^{-|h|}v(sg) ≤ v(sg+h) ≤ e^{|h|}v(sg).

**(1.0)** Here s = xi+iu and w = k''(0). k''(s) = te^s/(1+te^s)^2 =: g. For |u| ≤ th2 < pi/2: |arg g| ≤ |u|, Re g(xi+iu) ≥ cos(th2) k''(xi), e^{-|xi|}w ≤ k''(xi) ≤ e^{|xi|}w; for |u| ≤ pi-d all derivatives of g are ≤ C_d k''(xi).

Proof. With a = xi+log t, g = 1/(2(1+cosh(a+iu))), |1+cosh(a+iu)| = cosh a + cos u, Re g = (1+cosh a cos u)/(2(cosh a+cos u)^2) ≥ cos(th2)(1+cosh a)/(2(1+cosh a)^2). arg: g = (z+1/z)^{-2}, z = e^{(a+iu)/2}, and
|arg(z+1/z)| ≤ |u|/2. (log k'')' = -tanh(a/2). Derivatives: Cauchy. ∎

Put g = T_2 f and **F(s) = g(e^{2s}) = sum a_k^2 e^{2ks} = (1/2pi) int_{-pi}^{pi} f(e^{s+i al}) f(e^{s-i al}) d al**   (all complex s).

**(1.1)** If |u| ≤ pi/2, al real, s = sg+iu, then |f(e^{s+i al})f(e^{s-i al})| ≤ |f(e^s)|^2 exp(-(1/2) v(sg) cos u (1-cos al)). In particular **|F(s)| ≤ |f(e^s)|^2 for |Im s| ≤ pi/2**.

Proof. For one zero, D(u+al)D(u-al)/(1+T^2)^2 = 1+2q cos u cos al + q^2(cos^2 u+cos^2 al-1), and D(u)^2/(1+T^2)^2 = (1+q cos u)^2. The second minus the first is
q(1-cos al)(2cos u+q(1+cos al)) ≥ 2q cos u(1-cos al). As (1+q cos u)^2 ≤ 4 and log(1-z) ≤ -z: log(D(u+al)D(u-al)/D(u)^2) ≤ -(q/2)cos u(1-cos al) ≤ -w cos u(1-cos al). (D(u) > 0 for |u| ≤ pi/2, as 1+q cos u ≥ 1.)
Take half of it (moduli instead of squares) and sum over the zeros. ∎

**(1.2)** Let b < pi/2. There are V, C (depending on b) such that for |Im s| ≤ b and v(Re s) ≥ V: F(s) = e^{2K(s)}(4 pi K''(s))^{-1/2}(1+r(s)), |r(s)| ≤ C/v(Re s).

Proof. W(al) = K(s+i al)+K(s-i al)-2K(s) is even, analytic for |al| ≤ al0 := (pi-b)/2, W = -K''(s)al^2+O(v al^4), and the quotient in (1.1), which equals e^{W} for |al| ≤ al0, has modulus at most e^{-c v al^2} for real |al| ≤ pi. The part |al| ≥ al0 is O(e^{-cv}).
Laplace's method on |al| ≤ al0 ((L1) of Section 2) gives (1/2pi)(pi/K'')^{1/2}(1+O(1/v)). ∎

## 2. Interpolation of a_k^2

Fix p- > 2, th* = pi/p- < pi/2, th2 = (th*+pi/2)/2, th3 = (th2+pi/2)/2, so th* < th2 < th3 < pi/2.

**(2.1)** There is d0 > 0 such that for all t > 0, all real sg, 0 ≤ tau ≤ th2, s = sg+i tau, h(s') = Re[k(s')-k(s)-k'(s)(s'-s)]:  
&emsp;h(sg+iu) ≤ 0 for tau ≤ u ≤ pi/2, and h(eta+i pi/2) ≤ -c w for |eta-sg| ≤ d0 if tau = th2.  

Proof. dh(sg+iu)/du = phi(tau)-phi(u) with phi(u) = T sin u/D(u), which increases on [0,pi/2] (phi' has the sign of (1+T^2)cos u+2T). So h(sg+iu) decreases on [tau,pi/2]. Let tau = th2: the second u-derivative of h is -Re k''(sg+iu) ≤ -cos(th3)w for u ≤ th3. Hence h(sg+i pi/2) ≤ h(sg+i th3) ≤ -(1/2)cos(th3)(th3-th2)^2 w.
For eta near sg the derivative of h(eta+i pi/2) in eta is Re[k'(eta+i pi/2)-k'(s)] = O(w), as k'' = O(w) there. ∎

*The interpolation.* For real eta let **A_eta(z) = (1/(pi i)) int_{eta-i pi/2}^{eta+i pi/2} F(s)e^{-2zs}ds**. It is entire, real for real z, A_eta(k) = a_k^2 for integers k (0 for k outside 0..n), and by Cauchy's theorem (F has period i pi)

**(2.2)** A_{eta'}(z)-A_eta(z) = -(2 sin(pi z)/pi) int_eta^{eta'} g(-e^{2u})e^{-2zu}du.

*The curve G_x.* For 0 < x < n and |tau| ≤ th2 there is exactly one real sg = sg(tau;x) with Re Y(sg+i tau) = x. On this curve let y = Im Y(s); then ds/dy = i/K''(s), dtau/dy = Re(1/K'') > 0, |dsg/dtau| ≤ tan th2; so s = s(y), |y| ≤ y2, s(-y) = conj s(y),
and the real parts on the curve lie within th2 tan th2 of each other. y_u(x) denotes the y with tau = u; y2 = y_{th2}(x). N(y) := Re[K(s(y))-(x+iy)s(y)] satisfies **N'(y) = tau(y)**.   (2.3)

(L1) If G, U have 4 bounded derivatives on [-a',a], a, a' ≥ c, G(0) = G'(0) = 0, Re G ≤ -c zeta^2, then int e^{vG}U = U(0)(2 pi/(-vG''(0)))^{1/2}+O(v^{-3/2}).

**Lemma 1.** For each D there are V, C such that: if |sg(0;x)| ≤ D, v = v(0) ≥ V, |eta-sg(th2;x)| ≤ d0, z = x+iy with |tau(y)| ≤ th*, s = s(y), then  
&emsp;A_eta(z) = e^{2(K(s)-zs)}(2 pi K''(s))^{-1}(1+e), |e| ≤ C/v ≤ 1/2.  

Proof. Let y ≥ 0 (y < 0 by conjugation). Path: G_x for |tau| ≤ th2, then vertically from s(±y2) to Re s(y2) ± i pi/2, then horizontally to eta ± i pi/2. On the whole path |F(s')e^{-2zs'}| ≤ exp(2Re[K(s')-zs']) by (1.1); let q(s') = Re[K(s')-zs']-N(y).
On G_x: dq/dy' = Re[i(y'-y)ds/dy'] = -(y'-y)Re(1/K''(s(y'))), so q ≤ -c(y'-y)^2/v.
On the upper rest let Im s' = u ≥ th2 and q2(s') = Re[K(s')-(x+iy2)s']-N(y2). By (2.3) q(s') = q2(s')-int_y^{y2}(u-tau(y''))dy''. By (2.1), summed over the zeros with base point s(y2), q2 ≤ 0 on the vertical piece and q2 ≤ -cv at the end. The horizontal piece is covered by (2.1) for the points between.
The integral is ≥ int_y^{y2}(th2-tau)dy'' ≥ cv, as tau(y) ≤ th* < th2 and dtau/dy ≤ C/v. So q ≤ -cv. On the lower rest q is not larger (Re(-zs') = -x Re s'+y Im s', y ≥ 0).
On G_x insert (1.2) with b = th3. With zeta = (y'-y)/v the exponent is 2vG(zeta), G' = -zeta v/K''(s'), and L1 gives (1/(pi i)) e^{2(K-zs)} (iv/K'')(4 pi K'')^{-1/2}(pi K''/v^2)^{1/2}(1+O(1/v)) = e^{2(K-zs)}/(2 pi K'')(1+O(1/v)). ∎
So for v ≥ V A_eta has no zero there; log A_eta is taken real on the real axis, and

**(2.4)** A_eta(z)^{p/2} = e^{p(K(s)-zs)}(2 pi K''(s))^{-p/2}(1+O(1/v)), and A_eta(k)^{p/2} = a_k^p.

**(2.5) Window.** Let 0 < th ≤ th* < pi/2. If Dl ≥ 3 and (1+Dl)e^{-Dl} ≤ cos(th*)/5, then for all t > 0 and both signs: k(±Dl) -+ Dl k'(±Dl) ≤ Re k(i th) - c w.

Proof. By t -> 1/t it is enough to take +Dl (k_t(s) = s+log t+k_{1/t}(-s), and s+log t contributes log t to both sides). I := k(0)-k(Dl)+Dl k'(Dl) = int_0^Dl sg k''(sg)dsg.
t ≥ 1, a = 1/t: k''(sg) ≤ a e^{-sg} and int_0^oo sg k'' = log(1+a), so I ≥ log(1+a) - a(1+Dl)e^{-Dl}, and Re k(i th)-k(0) = (1/2)log(1+a^2+2a cos th) - log(1+a). For z = a^2+2a cos th in [0,3], log(1+z) ≥ 0.46 z. The difference of the two sides is
≤ a cos(th*)/5 - 0.46 a cos th ≤ -c w.  t ≤ 1: k''(sg)/w = e^sg(1+t)^2/(1+te^sg)^2 decreases in t, so it is ≥ 4e^sg/(1+e^sg)^2 and I ≥ 4w(log 2-(1+Dl)e^{-Dl}) ≥ 1.9 w;
Re k(i th)-k(0) = (1/2)log(1-2w(1-cos th)) ≥ -1.39 w. ∎

## 3. Theorem A

**Theorem A.** Let 2 < p- < P. There are V, C such that for p- ≤ p ≤ P, every n, f in C_n and every real lam with v = v(lam) ≥ V, with th = pi/p, s0 = lam+i th:  
&emsp;S(lam) = 2A[cos(pi Psi(lam))+e], |e| ≤ C/v, A = p^{-1/2}(2 pi|K''(s0)|)^{(1-p)/2}e^{p Re K(s0)}, pi Psi(lam) = p Im K(s0)-((p-1)/2)arg K''(s0),  
&emsp;S'(lam) = p Re Y(s0)S(lam)-2A p H0[sin(pi Psi(lam))+e'], |e'| ≤ C/v, H0 = Im Y(s0) ≥ cv.  

Proof. Let lam = 0. For complex om, |om| ≤ 1/v, put mu0 = Re Y(i th), St(om) = sum(-1)^k a_k^p e^{p om(k-mu0)}. Take Dl as in (2.5), Dl ≥ th2 tan(th2)+2.

*Blocks.* X-, X+ half-integers within 1 of Y(-Dl), Y(Dl). sg2(x) = sg(th2;x) has derivative 1/Re K'' ≤ C/v on [X-,X+], whose length is ≤ Cv. So there are half-integers X- = x_0 < ... < x_M = X+, M ≤ C, such that sg2 varies by less than d0/2 on each block. Let eta_m = sg2 at the middle of block m,
B_m = {x_{m-1} ≤ Re z ≤ x_m, |Im z| ≤ y_th(Re z)}, F_m(z) = A_{eta_m}(z)^{p/2}e^{p om(z-mu0)}: analytic on B_m by Lemma 1, F_m(k) = a_k^p e^{p om(k-mu0)}, and |e^{p om(z-mu0)}| ≤ C. Residues: sum_{x_{m-1}<k<x_m}(-1)^kF_m(k) = int_{dB_m}F_m(z)/(2i sin pi z)dz.

*Top.* Im z = y_th ≥ cv, 1/(2i sin pi z) = -e^{i pi z}(1+O(e^{-cv})). The top sides together are the curve z = Y(sg+i th), traversed from right to left, and by (2.4), p th = pi, the integrand is e^{M(sg)}(2 pi K'')^{-p/2}e^{p om(z-mu0)}(1+O(1/v)) with  
&emsp;M(sg) = pK(sg+i th)-p sg Y(sg+i th), M'(sg) = -p sg K''(sg+i th), so **Re M(sg) ≤ p Re K(i th)-cv sg^2** on the window.   (3.1)  
sg = 0 is inside at distance ≥ 1 from the ends. With dz = K''dsg, L1 gives I = e^{pK(i th)}p^{-1/2}(2 pi K''(i th))^{(1-p)/2}e^{i p om H0}(1+O(1/v)). (An error factor 1+O(1/v) in the integrand costs O(1/v) times int e^{Re M}.)

*Bottom.* The same with -i th: conj(e^{pK(i th)}(2 pi K''(i th))^{(1-p)/2})p^{-1/2}e^{-i p om H0}(1+O(1/v)).

*Cuts.* Let Re z = x = x_m, 0 < m < M, |y| ≤ yt := y_th(x), A, A' the two adjacent interpolations. By Lemma 1 |A|, |A'| ≤ e^{2N(y)}, A'/A = 1+O(1/v), so |A^{p/2}-A'^{p/2}| ≤ C e^{(p-2)N(y)}|A-A'|. By (2.2) the difference of the two integrands is at most  
&emsp;C e^{(p-2)N(y)} max_eta |g(-e^{2 eta})|e^{-2x eta}, eta between eta_m and eta_{m+1}, all within d0 of sg2(x).  
g(-e^{2 eta}) = F(eta+i pi/2), so |g(-e^{2 eta})| ≤ e^{2Re K(eta+i pi/2)} by (1.1), and (2.1) at base point s(y2) gives Re K(eta+i pi/2)-x eta+(pi/2)y2 ≤ N(y2)-cv. So the difference is at most C exp((p-2)N(y)+2N(y2)-pi y2-2cv).
Let y ≥ 0. N increases and p > 2, so N(y) ≤ N(yt). 2N-pi y has derivative 2tau-pi < 0 on [yt,y2], so 2N(y2)-pi y2 ≤ 2N(yt)-pi yt. Total: pN(yt)-pi yt = Re M(sg(th;x)) ≤ p Re K(i th). So the cuts contribute at most Cv e^{-cv}e^{p Re K(i th)}. (y < 0: symmetric.)

*Ends.* On Re z = X±: integrand ≤ C exp(pN(y)-pi|y|), whose exponent has derivative p tau-pi ≤ 0 for 0 ≤ y ≤ yt; at y = 0 it is p(K(sg')-sg'Y(sg')), sg' = ±Dl+O(1/v), which is ≤ p Re K(i th)-cv by (2.5).

*Tails.* For k > X+: a_k ≤ e^{K(Dl)-Dl k}, so sum a_k^p|e^{p om(k-mu0)}| ≤ Ce^{p(K(Dl)-Dl Y(Dl))} ≤ Ce^{p Re K(i th)-cv}; same for k < X-.

Together, with g0 = pi Psi(0): St(om) = A[e^{i(g0+p om H0)}+e^{-i(g0+p om H0)}+O(1/v)] for |om| ≤ 1/v. om = 0 is the first formula. Cauchy's estimate on |om| ≤ 1/v gives St'(0) = -2A p H0 sin g0+A O(1); H0 ≥ cv; and St'(0) = S'(0)-p mu0 S(0). ∎

## 4. Consequences for p ≥ 2+eps

**Cor. A1.** For each eps > 0 there is V(eps) such that for all p ≥ 2+eps, n, f in C_n: to each j (1 ≤ j ≤ n-1) with local variance s2_j ≥ V(eps) at rho_j = (a_{j-1}/a_{j+1})^{1/2} one can choose x_j > 0 with (-1)^jT_pf(-x_j^p) > 0, and x_i < x_j whenever i < j are two such indices.

Proof. For p ≥ p0 (Theorem 1 in [`LARGE_EXPONENTS.md`](LARGE_EXPONENTS.md)) the points constructed there do it. Let 2+eps ≤ p ≤ p0 = P, p- = 2+eps. Where v ≥ V: pi Psi' = p Im Y(lam+i th) - ((p-1)/2)Im(K'''/K'')(lam+i th) ≥ cv - C > 0.   (4.1)
Let l = log rho_j, mu = Y(l); |j-mu| ≤ C (LARGE_EXPONENTS.md, Section 3). Since d/dtau Im K(lam+i tau) = Re Y(lam+i tau), (p/pi)Im K(lam+i th) is the mean of Re Y(lam+i tau) over [0,th]. As |dsg/dtau| ≤ tan th for |tau| ≤ th on the curves of Section 2, Re Y(lam+i tau) ≥ mu for lam = l+th tan th and ≤ mu for lam = l-th tan th.
With (4.1) and |arg K''| ≤ th there is lam_j, |lam_j-l| ≤ th tan th + C/s2_j ≤ C, with Psi(lam_j) = j; v(lam_j) ≥ e^{-C}s2_j, so by Theorem A the sign is (-1)^j. Put x_j = e^{lam_j}.
Order: let i < j, J_i, J_j the intervals of radius C about log rho_i < log rho_j. If they are disjoint, lam_i < lam_j. Otherwise v is large on their union, Psi increases there, and Psi(lam_i) = i < j = Psi(lam_j). ∎

**Lemma 2 (localization).** Let p > 0. If no f in C_n and real lam satisfy S(lam) = S'(lam) = 0, then T_p f has n simple real zeros for every f in C_n.

Proof. For t_i = L^i, L large, the zeros are real and simple. (0,oo)^n is connected and the set with n simple real zeros is open. At a boundary point of this set in (0,oo)^n all zeros are real and negative (limits), and one is multiple. ∎
So the sign points need not be ordered globally: **only one radius at a time matters**, and indices of small and of large variance do not interact.

**Theorem B.** For each eps > 0 there is V = V(eps) such that for all p ≥ 2+eps, all n and f in C_n, every real zero -e^{p lam} of T_pf with local variance v(lam) ≥ V is simple.
Consequently, for such p, these are equivalent: (a) T_pf has only simple real zeros for all f in all degrees; (b) no f, lam satisfy v(lam) ≤ V, S(lam) = S'(lam) = 0.

Proof. p ≥ p0: Theorem 1. Otherwise S = S' = 0 gives |cos pi Psi| ≤ C/v and |sin pi Psi| ≤ C/v by Theorem A, impossible for v ≥ V. (b) implies (a) is Lemma 2. ∎

*The compact family.* Scale lam = 0. Let G_V be the set of g(X) = e^{alpha X}prod(1+t_iX) with alpha ≥ 0, 0 < t_i ≤ 1 (finitely or countably many), alpha+sum t_i ≤ 4V, and Q_V = {Phi(X) = g(X)h(1/X) = sum_{k in Z} b_kX^k : g, h in G_V}.
|g(X)| ≤ e^{4V|X|}, so Q_V is compact for locally uniform convergence on C\{0}, and b_k ≤ C_R R^{-|k|} for every R. If v(0) ≤ V, then f = const X^m Phi with Phi in Q_V: put the factors with t_i ≤ 1 into g, write the others as t_iX(1+X^{-1}/t_i), and use w ≥ t/4 for t ≤ 1.
Let D_p(Phi) = |sum (-1)^k b_k^p| + |sum (-1)^k k b_k^p|; it is continuous in (p,Phi) on (0,oo) x Q_V.

**Cor. B1.** Let p ≥ 2+eps, V = V(eps). If D_p > 0 on Q_V, then T_pf has only simple real zeros for every f in every degree, and the same holds for all p' ≥ 2+eps near p. So the statement that all p ≥ 2+eps are in E follows from the single statement "D_p > 0 on Q_{V(eps)} for 2+eps ≤ p ≤ 3+eps".

Proof. (S,S') = (0,0) at lam = 0 iff D_p(Phi) = 0 (the factor X^m only changes a sign and adds a multiple of the first sum to the second). Theorem B. For p': compactness and continuity give D_{p'} > 0 on Q_V, and V is the same for all p' ≥ 2+eps. For the last sentence: then E contains [2+eps,3+eps]; 1 is in E and E is closed under addition (Proposition 2), so E contains [2+eps,oo). ∎

**Remark B2 (degrees).** The polynomial members of degree ≤ N are eta_N-dense in Q_V with eta_N -> 0 ((1+alpha X/N)^N -> e^{alpha X}, small t_i merged). So D_p ≥ delta on the members of degree ≤ N(p,V,delta) implies the claim for p in every degree.
Real-rootedness in degrees ≤ N without a margin delta does not give this: the margin could tend to 0 along the sequence of degrees.

## 5. Integers q ≥ 3 are interior points of E

**Lemma 3.** Let q ≥ 3 be real with q-1 in E, and Phi in Q_V. Then sum b_k^qX^k has no multiple zero on the negative axis. So D_q > 0 on Q_V.

Proof. By scaling X (which stays in the closure class with another V) let -1 be a zero of multiplicity ≥ 2 of A = sum b_k^qX^k. Let c_k = b_k^{q-1}, and B_j = sum_k (-1)^k c_k b_{k-j}, so B_0 = A(-1) = 0. Phi is a locally uniform limit of const X^{-m}f_l, f_l polynomials with positive coefficients and real zeros,
and c_k is the limit of the coefficients of const X^{-m}T_{q-1}f_l, which is real-rooted as q-1 is in E.

*Fact (Szego, Malo-Schur).* If g has nonnegative coefficients and only zeros ≤ 0, and all zeros of the polynomial u lie in a closed half-plane K with 0 on its boundary, then the Hadamard product of u and g is identically 0 or has all its zeros in K.  
&emsp;(Let N = deg u; replacing g by g(1+eps X)^N, eps -> 0, we may take deg g ≥ N. G = sum_{k≤N} binom(N,k)g_kX^k has degree N and only zeros ≤ 0 by Malo-Schur, and by Szego's composition theorem the zeros of the product have the form -kappa beta, kappa in K, beta a zero of G.) K = both half-planes gives the version for real zeros.  

(i) B_1 = B_{-1} = 0. For real eps of either sign (1+eps X)f_l is real-rooted, so A+eps A_1, A_1 = sum c_kb_{k-1}X^k, has only real zeros. If B_1 = A_1(-1) != 0, then near -1 the equation A = -eps A_1 has nonreal solutions for one sign of eps (multiplicity ≥ 2). Same with 1+eps/X.

(ii) For integers m, M ≥ 0 the polynomial R(z) = sum_{j=0}^m binom(m,j)B_{j-M}z^j is 0 or real-rooted: for Im z > 0 the zeros of u = (1+zX)^m f_l lie in the closed upper half-plane. Let n_l = deg f_l ≥ 1. If M > m+n_l, the Hadamard product of u and X^M T_{q-1}f_l is 0 for every z, and there is nothing to show for this l. If M ≤ m+n_l, it is not identically 0 in X for any z with Im z > 0, so it does not vanish for Im X < 0.  
&emsp;Proof of the last claim: for M = 0 use u_0 > 0, and for M ≥ m the top coefficient of u. For 1 ≤ M < m the product could only vanish if u_M = ... = u_{M+n_l} = 0. Then there is k with 1 ≤ k ≤ M, u_{k-1} != 0 and u_k = u_{k+1} = 0. By the Gauss-Lucas theorem the zeros x_i of the nonconstant derivative u^{(k-1)} lie in the closed upper half-plane. So the numbers s_i = 1/x_i satisfy Im s_i ≤ 0, sum s_i = 0 and sum s_i^2 = 0. Hence all s_i are real and then 0, which is impossible.  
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

**Theorem C.** Let q ≥ 3 be real with q-1 in E. Then there is delta > 0 with [q-delta,q+delta] in E, and for these exponents all zeros are simple in every degree. In particular this holds for **every integer q ≥ 3**.

Proof. Lemma 3 and Cor. B1 with eps = 1/2. Integers are in E (Malo-Schur). ∎

**Cor. C1.** Let s = inf{r : [r,oo) in E}. If s ≥ 3, then s-1 is not in E. E contains [2,oo) if and only if it contains all p with 2 < p < 3-delta_3, where delta_3 > 0 is the delta for q = 3.

Proof. s is in E (E is closed). If s ≥ 3 and s-1 in E, Theorem C makes s an interior point, against the definition of s. Second claim: then E contains [2,3], hence [2,oo) (Proposition 2). ∎

## 6. Exponents near 2

**Prop. D.** (i) For every V there is delta(V) > 0 such that for |p-2| < delta(V) no T_pf (any n, f in C_n) has a multiple real zero -e^{p lam} with v(lam) ≤ V.
(ii) The constants V, C of Theorem A cannot be chosen independently of p- as p- -> 2.

Proof. (i) By compactness of Q_V and continuity of D_p it is enough that D_2 > 0 on Q_V. Suppose D_2(Phi) = 0. Steps (i)-(iii) of the proof of Lemma 3 use only q-1 in E; with q = 2, c_k = b_k they give, for B_j = sum_k(-1)^kb_kb_{k-j}, that B_j = 0 for all j ≥ -1 or for all j ≤ 1.
Replacing k by k+j shows B_{-j} = (-1)^jB_j, so all B_j = 0, that is Phi(-1/z)Phi(z) = 0 on C\{0}: impossible, as Phi is not 0.
(ii) Let Phi_W = e^{W(X+1/X)} = sum I_k(2W)X^k, up to factors X^N the limit of (1+WX/N)^N(X+W/N)^N. All quantities of Theorem A at lam = 0 pass to the limit: v = 2W, K(i th) = K''(i th) = 2W cos th > 0, so cos(pi Psi) = ±1 (sign from X^N) and
2A = 2p^{-1/2}(4 pi W cos th)^{(1-p)/2}e^{2pW cos th}. For fixed W and p -> 2+: S tends to sum(-1)^kI_k(2W)^2 = 1 (constant term of Phi_W(X)Phi_W(-1/X) = 1), while A -> oo as cos th -> 0. So |e| -> 1 for every W, against |e| ≤ C/(2W) with a common C, V. ∎
