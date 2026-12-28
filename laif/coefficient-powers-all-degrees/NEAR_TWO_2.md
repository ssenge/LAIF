# Exponents near 2, part 2: the asymptotic formula in the balanced case

This file proves Theorem N2, which is used in the proof of Theorem N in [`NEAR_TWO_1.md`](NEAR_TWO_1.md), Section 12. The general notation (f, T_i, K, Y, v, kap, th, e_kap, S, A, Psi, H0, V, Q, G, Delta) is listed there. The order of the constants is in NEAR_TWO_1.md, Section 13, Part 2.

**Theorem N2.** Let kap_n -> 0, kap_n > 0, and let f_n have v_n -> oo, abs(Delta_n) -> oo and abs(Im Delta_n) ≤ C0(Re Delta_n+v_n^{2/3}) at lam = 0. Then at lam = 0

&emsp;S(lam) = 2A[cos(pi Psi)+o(1)], S'(lam) = p Re Y(i th)S-2ApH0[sin(pi Psi)+o(1)].

So S = S' = 0 is impossible for large n. (An example is Re Delta ≥ cv. The statement is about sequences: no rate is given, and the proof, by subsequences, gives none.)

## Notation of this file

Always lam = 0 (scaling), and T = T_i, q = 2T/(1+T^2) for one zero.

| symbol | meaning |
|---|---|
| F, S_2, A_eta | F(s) = sum a_k^2e^{2ks}, S_2(t) = F(t+i pi/2), A_eta(z) = (1/(pi i))int_{eta-i pi/2}^{eta+i pi/2}F(s)e^{-2zs}ds (ABOVE_TWO.md, Sections 1 and 2) |
| L(z) | L(z) = K(s)-zs for z = x+iy = Y(s); Y is injective on abs(Im s) ≤ pi/2 |
| V(sg), Q(sg), G(sg), Delta(sg) | the quantities V, Q, G, Delta for the radius e^sg, that is, with T replaced by Te^sg: Delta(sg) = K''(sg+i pi/2). Without argument they are taken at 0. V_s = V(Re s), Q_s = Q(Re s) |
| R, J2 | R(s) = Re K''(s), J2(s) = 2 sum abs(k_i''(s))^2, k_i = log(1+T_ie^s) |
| chi, Xs, Ga | chi = arg K''(s), Xs = abs(K''(s))e'^2, Ga = (Q_s+V_se')e'^2 |
| Ex_t(z), Ex^-_t(z), t_+-, mu(t) | exponents on the lines Im s = ±pi/2, end points and amplitude in Lemma N2.2 |
| Lam_p | exponent of A_eta^{p/2}/sin(pi z), see (23.3); Ups is the corresponding analytic function on the upper half |
| rq | rq^2 = Q+V^{2/3} |
| M, et | et = M/rq, the height of the contour below Im s = pi/2 |
| D, D_+-, D1 | bounds for abs(sg) (Section 24) |
| dl, sg_j, x_j, eta_j, m_j | step width, blocks and interpolations (Section 25) |
| z_t, sg_t, e_t | top point over x = Re z, its abscissa and height (Section 25); e_t depends on x, while et is fixed |
| wt, zeta, x_th | weight wt(z) = e^{zeta(z-x_th)/V}, x_th = Re Y(i th) (Section 24) |
| Lv, Be, Dt | Lv = e^{2 Re K(i pi/2)}, Be = Lam_2(s)-Lam_2(i pi/2), Dt = abs(K''(i th)) (Section 27) |
| Cp, ca, cb, g_j, I_j | comparison function and its coefficients, g_j = (m_j-Cp)wt, and the integral over a cut (Section 29) |
| l | log V |

For y = Im z < 0 everything follows by conjugation.

## 21. One zero

k = log(1+Te^s), s = sg+i(pi/2-e'), 0 ≤ e' ≤ pi/2, a = Te^sg, q = q(sg) = 2a/(1+a^2).

**(21.1)** Re k'' = q(q+sin e')/(2(1+q sin e')^2) ≥ q(q+sin e')/8, abs(k'') = q/(2(1+q sin e')), 2 abs(k'')^2 ≤ Re k'', abs(k''') = abs(k'')abs(tanh((s+log T)/2)) ≤ abs(k''). Hence with R := Re K''

&emsp;R(s) ≥ (1/8)(2Q(sg)+V(sg)sin e') ≥ c(Q(sg)+V(sg)e'), abs(K''), abs(K''') ≤ V(sg)/2, abs(K'''') ≤ CV(sg), R ≤ Q(sg)+CV(sg)e',  
&emsp;abs(Im K''-G(sg)) ≤ CV(sg)e', e^{-abs(h)}V(sg) ≤ V(sg+h) ≤ e^{abs(h)}V(sg).

**(21.2)** J2 ≤ R and R-J2 = sum q sin e'/(2(1+q sin e')^2) ≥ (1/8)V(sg)sin e'.

**(21.3)** G'(sg) = V(sg)/2-sum q^3 ≥ V(sg)/2-2Q(sg), and abs(G'(sg)) ≤ V(sg).

**(21.4)** Im Y(s) increases with Im s on abs(Im s) ≤ pi/2. For fixed x let sg(tau;x) be the solution of Re Y(sg+i tau) = x (unique if it exists, as R > 0). Along this curve d sg/d tau = Im K''/R, abs(d sg/d tau) ≤ tan abs(tau), dy/d tau = abs(K'')^2/R with y = Im Y, and d Re L/dy = tau. "The saddle over x at height e'" is the point with abscissa sg(pi/2-e';x) and height e'.

(The bound by tan abs(tau) is abs(arg K''(s)) ≤ abs(Im s), ABOVE_TWO.md, (1.0). The last formula is dL/dz = -s.)

## 22. The size of F

**Lemma N2.1.** Let 0 ≤ Im s ≤ pi/2, abs(K''(s)) ≥ 1. Then abs(F(s)) ≤ C abs(e^{2K(s)})abs(K''(s))^{-1/2}, and with e' = pi/2-Im s

&emsp;F(s)e^{-2K(s)} = (4 pi K''(s))^{-1/2}(1+O(1/abs(K''))+O(e^{-cV_se'})).

Always abs(F(s)) ≤ abs(e^{2K(s)}).

Proof. With z = Te^s, (1+z^2+2z cos al)/(1+z)^2 = 1-2k''(1-cos al), so with y = 1-cos al

**(22.1)** F(s)e^{-2K(s)} = (1/pi)int_0^2 prod(1-2k_i''y) dy/(y(2-y))^{1/2}.

For complex y, abs(1-2k''y)^2 = 1-4 Re(k''y)+4 abs(k'')^2abs(y)^2, so abs(prod) ≤ exp(-2 Re(K''y)+J2 abs(y)^2). On [0,2] the exponent is convex, 0 at y = 0 and -4(R-J2) ≤ 0 at y = 2; this gives the last claim. Let Ki = Im K''.

*abs(Ki) ≤ 4R.* On [0,1] the exponent is ≤ -Ry. On [1,2] it is ≤ max(-R,-4(R-J2)). If J2 < 3R/4 this is ≤ -R. If J2 ≥ 3R/4, the slope -2R+2J2 y is ≥ 3R/4 for y ≥ 11/6. So the part y ≥ 11/6 is ≤ CR^{-1/2}e^{-4(R-J2)}. The value at 11/6 is ≤ -R/8 (the value at 2 is ≤ 0), and by convexity the exponent is ≤ -R/8 on [1,11/6]. So the integral is O(R^{-1/2}), and the part away from y = 0 is O(R^{-1/2}(e^{-cR}+e^{-4(R-J2)})).

*abs(Ki) ≥ 4R.* With y = 1+zt the exponent is -(2R-J2)-2(R-J2)Re zt+J2 abs(zt)^2+2Ki Im zt. Integrate along zt: -1 -> -1-i sgn Ki -> 1-i sgn Ki -> 1. At -1-ib sgn Ki it is J2b^2-2 abs(Ki)b ≤ -abs(Ki)b; at 1-ib sgn Ki it is that minus 4(R-J2); on the segment between -1-i sgn Ki and 1-i sgn Ki it is convex, so ≤ -abs(Ki). The function (y(2-y))^{-1/2} is analytic there. We get the same bounds with abs(Ki) in place of R.

*Asymptotics.* Near y = 0 the integrand is exp(-2K''y+O(J2 abs(y)^2))(2y)^{-1/2}(1+O(abs(y))) and J2 ≤ abs(K''). Rescaling y by abs(K'') gives (4 pi K'')^{-1/2}(1+O(1/abs(K''))). For the other end point y = 2 use (21.2). ∎

## 23. The saddle formula for A_eta

**Lemma N2.2.** Let z = Y(s) = x+iy, s = sg+i tau, 0 ≤ tau < pi/2, e' = pi/2-tau, chi = arg K''(s), Xs = abs(K''(s))e'^2, Ga = (Q(sg)+V(sg)e')e'^2, c6 > 0 a small absolute constant, t_+- = sg ± c6e' sin(chi/2). For real t put

&emsp;**Ex_t(z) = 2{Re[K(t+i pi/2)-z(t+i pi/2)]-Re L(z)}, Ex^-_t(z) = Ex_t(z)-2 pi y ≤ Ex_t(z).**

These are the exponents, relative to e^{2L(z)}, at t+i pi/2 and at t-i pi/2. Both are convex in t (second derivative 2Q(t)) with the derivative 2(Re Y(t+i pi/2)-x). There is C such that for Xs ≥ C and every real eta

&emsp;A_eta(z) = e^{2L(z)}(2 pi K''(s))^{-1}(1+eps),  
&emsp;abs(eps) ≤ C/Xs+CXs e^{-cXs}Ga^{-1/2}+C abs(K''(s)){ abs(int_{t_+}^{eta} mu(t)e^{Ex_t(z)}dt)+abs(int_{t_-}^{eta} mu(t)e^{Ex^-_t(z)}dt) }, mu(t) = min(1,abs(Delta(t))^{-1/2}).

Moreover, at t = t_+ and t = t_- respectively, **Ex_t(z) ≤ -cXs for t = t_+ and Ex^-_t(z) ≤ -cXs for t = t_-**, and Ex_sg(z) ≤ -cGa.

(For t = t_- the bound Ex_t(z) ≤ -cXs, without the term -2 pi y, does not hold in general, for instance for e^{WX} and small e'.)

Proof. Path: the ray s+b e^{i vt}, abs(b) ≤ c6e', vt = pi/2-chi/2; from its upper end vertically up to t_++i pi/2, from its lower end vertically down to t_--i pi/2; then horizontally to eta ± i pi/2. Let ex(s') = Re[K(s')-zs']-Re L(z).

*Ray.* abs(K''') ≤ CV_s near s and abs(K''(s)) ≥ R ≥ cV_se', so K'' changes by at most abs(K''(s))/4 for small c6. K''(s)e^{2i vt} = -abs(K''(s)), hence ex ≤ -c abs(K'')b^2. By Lemma N2.1 the integrand is e^{2L}(4 pi K''(s'))^{-1/2}(1+O(1/abs(K''))+O(e^{-cV_se'}))e^{2(K(s')-zs'-L)}, and Laplace's method (the odd terms cancel) gives the main term with the relative error  
&emsp;O(V_s^2/abs(K'')^3+V_s/abs(K'')^2+1/abs(K'')+e^{-cXs}) = O(1/Xs), because V_s ≤ C abs(K'')/e' and V_s ≥ abs(K'').

*Vertical parts.* Along the ray d Im Y/db = Im(K''(s')e^{i vt}) ≥ (cos(chi/2)-1/4)abs(K'') ≥ c abs(K''). As Im Y increases with Im s, abs(d ex/d Im s') ≥ c abs(K'')e' on both vertical parts, where ex decreases away from the ray, and ex ≤ -cXs at the start. So 2ex ≤ -cXs at t_++i pi/2 and at t_--i pi/2; there 2ex equals Ex_t(z) with t = t_+ and Ex^-_t(z) with t = t_-. The amplitude is ≤ CR^{-1/2} ≤ C(Q_s+V_se'')^{-1/2}, e'' the distance to Im = ±pi/2. The part e'' ≥ e'/4 gives, relative to abs(K'')^{-1},  
&emsp;≤ Ce^{-cXs}abs(K'')(abs(K'')e')^{-1}(Q_s+V_se')^{-1/2} = Ce^{-cXs}Ga^{-1/2};  
the part e'' ≤ e'/4 has the further factor e^{-c abs(K'')e'^2}, and int_0^{e'}(Q_s+V_se'')^{-1/2}de'' ≤ 2e'(Q_s+V_se')^{-1/2}, which gives CXs e^{-cXs}Ga^{-1/2}.

*Horizontal parts.* abs(F) ≤ C abs(e^{2K})mu by Lemma N2.1, on both lines.

*Ex_sg.* On the vertical line d ex/du = y-Im Y(sg+iu), so Ex_sg = -2int_0^{e'}u R(sg+i(pi/2-u))du ≤ -c(Q_se'^2+V_se'^3). ∎

**(23.1)** By (21.4), for x fixed and y ≥ 0, dEx_t(x+iy)/dy = 2e' for every t, e' the height of the saddle of x+iy. So the bound for Ex_eta improves when z moves down a vertical line, and gets worse when z moves up. (Ex^-_t behaves the other way, but it is only used through Ex^-_eta ≤ Ex_eta and through the bound at t = t_-, which holds at each z with its own t_-.)

**(23.2)** A_{eta'}(z)-A_eta(z) = -(2 sin(pi z)/pi)int_eta^{eta'}S_2(t)e^{-2zt}dt, and abs(S_2(t)e^{-2zt}) = abs(S_2(t))e^{-2tx} does not depend on y. (This is ABOVE_TWO.md, (2.2).)

**(23.3)** The exponent of the integrand A_eta^{p/2}/(2i sin pi z) is Lam_p = p Re L(z)-pi y (y ≥ 0). As a function of (sg,tau): dLam_p/d sg = -p sg R-p(e'-e_kap)Im K'', dLam_p/d tau = p sg Im K''-p(e'-e_kap)R; for fixed x: dLam_p/dy = p(tau-th). So on x = const Lam_p has its minimum on tau = th. On tau = th: dLam_p/d sg = -p sg R. The corresponding analytic function is Ups(s) = pK(s)-pzs+i pi z, z = Y(s), with Re Ups = Lam_p and dUps/ds = -p(s-i th)K''(s).

## 24. Set-up in the balanced case; arcs and drift

**rq^2 := Q+V^{2/3}**, so Q ≤ rq^2, V ≤ rq^3, rq^2 ≤ CV, abs(G) ≤ C rq^2 (constants depending on C0, as v ≤ V/2), and Q+e'V ≥ c rq^2 for e' ≥ 1/rq. Also V -> oo and rq -> oo. After passing to subsequences one of the following holds:

- **Case N2a:** kap rq -> oo;
- **Case N2b:** kap rq ≤ C1 and kap V -> oo;
- **Case N2c:** kap rq ≤ C1 and kap V ≤ C.

**Top height et := M/rq.** In Cases N2b and N2c M is a large constant with et ≥ 2e_kap; in Case N2a M := rq e_kap -> oo, so et = e_kap -> 0. In all cases M ≥ M0. In all cases et -> 0. The order in which the constants are chosen is given in NEAR_TWO_1.md, Section 13, Part 2; constants that depend on M or omega are written C(M), C(omega).

Instead of S(0) we treat the weights wt(z) = e^{zeta(z-x_th)/V}, x_th = Re Y(i th), zeta complex in a compact set: S_zeta := sum (-1)^ka_k^pwt(k), so S_zeta = S(0) for zeta = 0, and dS_zeta/dzeta at 0 is (S'(0)-p x_th S(0))/(pV). We have abs(wt) ≤ C on the window below. We show that S_zeta/A is asymptotically 2cos(pi Psi+zeta H0/V), locally uniformly in zeta; this gives S and S'.

**(24.1) Arcs.** *There are D = D(C0), c with sum_i{Re(k_i-sg k_i')(sg+i tau)-(1/2)log(1+T_i^2)} ≤ -c(Q+e'V) for sg = ±D, 0 ≤ tau ≤ pi/2.*

Proof. Let sg = D (T -> 1/T for -D). Let b1 = Re(k-Dk')-(1/2)log(1+T^2) for one zero, a = Te^D, and let den = abs(1+Te^s)^2 = 1+a^2+2a sin e'. Then db1/de' = Im k'-D Im k'', Im k' = a cos e'/den, Im k'' = a(1-a^2)cos e'/den^2; at e' = 0: b1 = b10 := (1/2)log((e^{-2D}+T^2)/(1+T^2))+D/(1+a^2).

- a ≤ 1/2: b10 ≤ -ca^2, db1/de' ≤ -cDa cos e', so b1 ≤ -c(T^2+e'T).
- 1/2 ≤ a ≤ CD: b10 ≤ -D+D/(1+a^2)+log(CD), and the increase in e' is ≤ 1+D max(a^3-a,0)/(1+a^2)^2 (as int cos ≤ 1). Since -a^2/(1+a^2)+max(a^3-a,0)/(1+a^2)^2 ≤ -1/5, b1 ≤ -D/5+C log D ≤ -1.
- a ≥ CD, T ≤ 1: b1 ≤ -1/5.
- T ≥ 1: b1 ≤ -cT^{-2}+Ce^{-D/2}e'/T.

With P = sum_{T≤1}T, N = sum_{T>1}1/T (P+N ≥ V/2, sum min(T,1/T)^2 ≥ Q/2) we get sum b1 ≤ -c(Q+e'P)+Ce^{-D/2}e'N. Let q1 > 0 be a small constant. If Q ≥ q1V, take D large depending on q1. If Q < q1V: abs(G-(P-N)) ≤ 6Q, so abs(P-N) ≤ C(q1V+V^{2/3}) ≤ V/8 for small q1 and large V, and P ≥ cN. In both cases the last term is absorbed for D large. ∎

*Choice of the ends.* As v(±sg) ≥ cV near sg = D, there are D_+, D_- in [D,D+C/V] such that Y(D_+) and Y(-D_-) have distance ≥ 1/4 from the integers. (24.1) stays true at sg = D_+ and sg = -D_- with a smaller c: the derivative of Re(K-sg Y) in sg is -sg R, and R ≤ Q(sg)+CV(sg)e' by (21.1), so over a length ≤ C/V the left side changes by at most C(Q+e'V)/V, which is small against c(Q+e'V). **From here on D stands for D_+ where sg > 0 and for D_- where sg < 0**; nothing uses that the two are equal.

**(24.2) Drift.** *There is D1 = D1(C0) such that, if a saddle over x at some height e_t has abs(sg) ≤ D, all saddles over x at heights ≥ e_t have abs(sg) ≤ D1.*

Proof. By abs(d sg/d tau) ≤ tan tau the part above a constant height e0 adds at most log(1/sin e0). Below height e0 let abs(sg) ≤ D+1; there V(sg), Q(sg) are comparable to V, Q with constants depending on D. By (21.3) and (21.1), for sg > 0, Im K'' ≥ c1V sg-C(Q+V^{2/3}+Ve').  
If Q < q0V with q0 small, this is positive for 1 ≤ sg ≤ D+1, e' ≤ e0 (e0 small, V large), so sg decreases there as e' grows, and sg ≤ max(D,1). For sg < 0 the mirrored statement holds. If Q ≥ q0V then abs(d sg/d tau) ≤ V(sg)/(2R) ≤ C(q0), and the drift up to height e0 is ≤ 1 for small e0. ∎

On abs(sg) ≤ D1+2 all V(sg), Q(sg) are comparable to V, Q. There, for sg > 0 (mirrored for sg < 0),

**(24.3)** Im K''(s) ≥ c1V sg-C(rq^2+Ve'), abs(K''(s)) ≤ C(rq^2+V(abs(sg)+e')), and Im K'' ≥ -C rq^2-CQ sg-CVe'.

**(24.4)** For intervals in abs(t) ≤ D1+2 and 0 < len ≤ D1+2: int_{abs(t)≤len}abs(Delta(t))^{-1/2}dt ≤ C len(abs(Delta)+len V)^{-1/2}.

**(24.5)** For an interval Iv in abs(t) ≤ D1+2, of length abs(Iv): int_{Iv}abs(Delta(t))^{-1/2}dt ≤ C rq^{-2}(1+rq abs(Iv)).

Proof. abs(Delta(t)) ≥ c(Q+abs(G(t))). *First bound.* If Q ≥ c1V it is clear, as then V is comparable to rq^2 and abs(Delta(t)) ≥ cV. Otherwise V/C ≤ G' ≤ CV by (21.3): if len V ≤ c abs(G) then abs(G(t)) ≥ abs(G)/2; else the integral is ≤ C min(len Q^{-1/2},(len/V)^{1/2}).  
*Second bound.* If Q ≥ c1rq^2 it is clear. Otherwise V ≥ c rq^3 and Q ≤ c1rq^2 ≤ Cc1V, and the integral is ≤ C(abs(Iv)/V)^{1/2} ≤ C rq^{-2}(rq abs(Iv))^{1/2}. ∎

## 25. The interpolations

Region Om: the image under Y of abs(sg) ≤ D, abs(Im s) ≤ pi/2-et. Its boundary consists of the tops (height et, where Re Y increases in sg; and the conjugate curve) and the arcs sg = ±D. Let dl := c5et.

*Blocks for sg ≥ 0:* 0 = sg_0 < sg_1 < ... < sg_J = D, steps between dl/2 and dl; vertical cuts Re z = x_j := Re Y(sg_j+i(pi/2-et)), j < J. Block j is the part of Om over x_{j-1} ≤ x ≤ x_j (j < J), and over x ≥ x_{J-1} for j = J. There use A_{eta_j}, **eta_j = sg_j+dl (also for j = J: eta_J = D+dl)**. For sg ≤ 0 mirrored. So the central cut x_0 separates values eta ≤ -(3/2)dl from values eta ≥ (3/2)dl.

(If some x_j is an integer, principal values are meant; the half residues on both sides agree, since both interpolations give a_k^p. The differences on the cuts used below are regular there.)

**Lemma N2.3.** *Let c5 be small against C0, C2, C3 (that is, c5 ≤ c5(C0)), and M ≥ M0. In each closed block Lemma N2.2 holds for A_{eta_j} with abs(eps) ≤ C/Xs+C(1+rq e')^2exp(-c rq^2e'^2), e' the height of the point. So abs(eps) ≤ C/M^2+CM^2e^{-cM^2} ≤ 1/2. Further, on a cut with top point z_t, Ex_t(z_t) ≤ -cM^2 for all t between the two adjacent values eta.*

Proof. Let sg ≥ 0. For z in block j let z_t (abscissa sg_t in [0,D], height e_t ≥ et, on the same vertical line, not below z) be the top point over x if x ≤ Re Y(D+i(pi/2-et)). Otherwise the saddle over x at height et has sg > D, so by continuity there is a point with sg = D, height e_t ≥ et, above z: take it as z_t. In all cases eta := eta_j satisfies sg_t+dl ≤ eta ≤ sg_t+2dl. By (24.2) all saddles over x at heights ≥ e_t have abs(sg) ≤ D1. (The vertical line may leave Om and return; this does not matter here.) At all these points Xs, Ga ≥ c rq^2e'^2, and at t = sg_t we have Ex_t(z_t) ≤ -c(rq^2e_t^2+Ve_t^3).

*(a) sg_t ≤ C2e_t or V sg_t ≤ C3rq^2.* Then V sg_t ≤ C(rq^2+Ve_t), and for abs(t-sg_t) ≤ 2dl the exponent Ex_t(z_t) differs from its value at t = sg_t by at most  
&emsp;C dl(rq^2dl+e_t(rq^2+Ve_t)) ≤ Cc5(rq^2e_t^2+Ve_t^3),  
which is at most half the modulus of that value (c5 small, C2, C3 fixed). So Ex_t(z_t) ≤ -c rq^2e_t^2 for these t.  
Going down, the height e'' growing from e_t to e', the saddle stays in the set {abs(sg) ≤ max(C2e'',C3rq^2/V)}: at its boundary Im K'' has the sign of sg by (24.3) (C2, C3 large), so abs(sg) decreases there as e'' grows. In this set abs(K'') ≤ CR, so sg moves by ≤ C(e'-e_t), and abs(K''(s)) ≤ C rq^2(1+rq e').  
By (23.1), with dy = (abs(K'')^2/R)de'' ≥ abs(K'')de'', Ex_eta(z) ≤ Ex_eta(z_t)-2int_{e_t}^{e'}e''abs(K'')de'' ≤ -c rq^2e'^2. The intervals between t_+- and eta have length ≤ C(e'+dl). By (24.5) and convexity the two integrals in Lemma N2.2, times abs(K''), are ≤ C abs(K'')rq^{-2}(1+rq e')(e^{-cXs}+exp(-c rq^2e'^2)), as claimed.

*(b) Otherwise.* Then Im K'' ≥ cV sg_t on sg_t+i[pi/2-e_t,pi/2], so x-Re Y(sg_t+i pi/2) = int_0^{e_t}Im K'' ≥ ce_tV sg_t, while int_{sg_t}^{eta}Q(t)dt ≤ C rq^2dl ≤ half of that (V sg_t ≥ C3rq^2, e_t ≥ et). As Re Y(t+i pi/2) increases in t:

&emsp;**(25.1)** for all t ≤ eta: dEx_t/dt = dEx^-_t/dt = 2(Re Y(t+i pi/2)-x) ≤ -a, a := ce_tV sg_t ≥ cM rq.

This involves only x, so it holds for every z over x. Hence Ex_t(z_t) ≤ -c(rq^2e_t^2+Ve_t^3)-a(t-sg_t) for t in [sg_t,eta], and Ex_eta(z_t) ≤ -c rq^2e_t^2-a dl, a dl ≥ c'M^2V sg_t/rq^2.  
Lower saddles over x: outside the set in (a) abs(sg) decreases; after it is reached, (a) applies. So V abs(sg) ≤ V sg_t+C(rq^2+Ve'), abs(K''(s)) ≤ C rq^2(1+rq e')(1+V sg_t/rq^2), and as in (a) Ex_eta(z) ≤ -c rq^2e'^2-c'M^2V sg_t/rq^2.  
Let t0 be t_+ or t_-, with Ex or Ex^-.
- If t0 ≤ eta, the integral over [t0,eta] times abs(K'') is ≤ C abs(K'')e^{-cXs}int_0^oo e^{-ay}abs(Delta(t0+y))^{-1/2}dy ≤ C abs(K'')rq^{-2}e^{-cXs}(1+rq/a) ≤ CXs e^{-cXs}, by (24.5) on intervals of length 1/a and since abs(K'')rq^{-2} ≤ Xs. (The integral is over y ≤ eta-t0.)
- If t0 > eta: t0 ≤ sg+c6e' and eta ≥ sg_t+dl. The interval has length ≤ Ce' (either sg ≤ sg_t, or sg is in the set of (a) and sg-sg_t ≤ C(e'-e_t)), and the integral times abs(K'') is  
&emsp;≤ C abs(K'')rq^{-2}(1+rq e')(e^{-cXs}+e^{Ex_eta(z)}) ≤ C(1+rq e')^2exp(-c rq^2e'^2)+CXs^2e^{-cXs}:  
the factor V sg_t/rq^2 is absorbed by exp(-c'M^2V sg_t/rq^2).

On a cut x_j the top saddle has abscissa sg_j, and the two values eta are sg_j+dl and a number ≤ sg_j+2dl. So the last statement follows from (a) and (b). At the central cut, on its left side, it follows by reflection. ∎

*The powers.* In block j define

&emsp;**(25.2)** m_j(z) := e^{kap L(z)}(2 pi K''(s))^{-kap/2}(1+eps(z))^{kap/2}, z = Y(s), and A_{eta_j}^{p/2} := A_{eta_j}m_j,

with principal powers (abs(arg K''(s)) ≤ pi/2, abs(eps) ≤ 1/2). As L and K'' are analytic functions of z on all of Om, m_j is one analytic function on the whole block, also if the block is not connected; it is a branch of A_{eta_j}^{kap/2}, real and positive on the real axis, and on a cut the powers of the two adjacent interpolations belong to the same branch. We have m_j = e^{kap L(z)}(2 pi K''(s))^{-kap/2}(1+O(kap)). So A_{eta_j}(k)^{p/2} = a_k^p for the integers k in the block, and S_zeta is the sum of the contour integrals of A_{eta_j}^{p/2}wt/(2i sin pi z) over the block boundaries plus tails (the terms k outside Om).

## 26. Derivatives of eps

**Lemma N2.4.** *In the situation of Lemma N2.3, for z on a cut or on a top, eps' = O(1/(abs(K'')e')), eps'' = O(1/abs(K'')) (derivatives in z).*

Proof. Fix z0 = Y(s^0) and let t_+-^0 be the numbers t_+- for s^0, P_+- = t_+-^0 ± i pi/2. A_0(z) := (1/(pi i))int_{P_-}^{P_+}F(s)e^{-2zs}ds is entire.

*The formula for A_0 on a disc.* For s in the disc abs(s-s^0) ≤ c6'e' (c6' small against c6), the path of Lemma N2.2, with horizontal parts from t_+-(s) to t_+-^0, gives A_0(z) = e^{2L}(2 pi K'')^{-1}(1+eps_0), abs(eps_0) ≤ 1/4:  
dEx_t(z) = 2 Re[(s-t-i pi/2)dz], abs(dz) ≤ C abs(K'')c6'e', so at t = t_+^0 Ex_t(z) ≤ -cXs+Cc6'Xs ≤ -cXs. For the lower end: if e' ≥ const the same holds, as Xs and abs(K'') are comparable. If e' is small, Ex_sg ≤ 0, abs(Ex_t-Ex_sg) ≤ CVe'^2 for abs(t-sg) ≤ Ce', and y ≥ cV, so Ex^-_t ≤ -cV for these t.  
If Im s^0 < c6'e', the disc contains points with Im s < 0, for which Lemma N2.2 is not stated. There e' ≥ const, both ends have an exponent ≤ -cXs at s^0 (Ex^-_t ≤ Ex_t only helps), both exponents change by ≤ Cc6'Xs on the disc (abs(s-t-+i pi/2) ≤ C, abs(dz) ≤ C abs(K'')c6'e'), and the ray and the vertical parts are estimated as in Lemma N2.2. So the formula for A_0 holds on the whole disc.  
The horizontal parts have length ≤ Ce' and contribute ≤ C abs(K'')rq^{-2}(1+rq e')e^{-cXs} ≤ CXs^2e^{-cXs} (abs(K'')rq^{-2} ≤ Xs, rq e' ≤ CXs^{1/2}).

The disc is mapped onto a neighbourhood of the disc of radius c abs(K'')e' about z0, so by Cauchy's estimate eps_0' = O(1/(abs(K'')e')), eps_0'' = O(1/(abs(K'')e')^2) at z0.

*The difference.* A_{eta_j}-A_0 is the sum of the two integrals over [t_+-^0,eta_j] with the integrands F(t ± i pi/2)e^{-2z(t ± i pi/2)} (up to the factor ±1/(pi i)). After multiplication by 2 pi K''e^{-2L(z)} a z-derivative multiplies the integrand by 2(s-t-+i pi/2)+K'''/K''^2, and the second derivative also gives the term 2/K''+O(1/(abs(K'')e')^2). Let eps_1 be the contribution of the upper, eps_2 that of the lower integral.

*Upper integral:* abs(s-t-i pi/2) ≤ e'+abs(sg-t). So abs(K'')e' eps_1' and (abs(K'')e')^2eps_1'' are bounded by the integrals estimated in Lemma N2.3 with the additional factor (Xs(1+abs(sg-t)/e'))^k, k = 1, 2 (and Xs for the term 2/K''). In (a), and in (b) for t_+^0 > eta_j, abs(sg-t) ≤ Ce', and abs(K'')e'^2 ≤ C(rq e')^2(1+rq e')(1+V sg_t/rq^2) is absorbed by the exponentials. In (b) for t_+^0 ≤ eta_j the factor is absorbed by Xs^ke^{-cXs} and by e^{-a(t-t_+^0)}, as ae' ≥ a et ≥ cM^2.

*Lower integral:* for e' ≥ const the same argument applies. For small e', by convexity, Ex^-_t is at most the larger one of its value at t_-^0 and Ex_{eta_j}-2 pi y, so ≤ -cV on the interval, and all factors are ≤ V^C.

Finally 1/(abs(K'')e')^2 = 1/(abs(K'')Xs) ≤ C/abs(K''). ∎

## 27. Sizes on tops, cuts and arcs

Let Lv = e^{2 Re K(i pi/2)} and

&emsp;Be(z) = 2 Re L(z)-pi y-2 Re K(i pi/2) = Lam_2(s)-Lam_2(i pi/2),

the exponent of A_eta/sin pi z relative to Lv. On x = const dBe/dy = 2 tau-pi ≤ 0: **Be increases downwards.** At abscissa 0 and height e' it is 2int_0^{e'}uR du ≤ C(Qe'^2+Ve'^3), and dBe/d sg = -2sg R-2e' Im K''.

Let Dt := abs(K''(i th)). By (21.1) Dt -> oo: if kap V -> oo, R ≥ c kap V; otherwise K''(i th) = Delta+O(1). Let z_b be the top point of the central cut, that is, height et, abscissa 0, and s_z = i(pi/2-et) its saddle.

**(27.1) Tops.** With sg = xi/rq: by (24.3) abs(Be) ≤ C(M)(1+xi^2) and Be ≤ C(M)-cxi^2 with c independent of M. Indeed the part -2sg R gives -c rq^2sg^2, and the integrated part 2et abs(Im K'') on the bad side is ≤ C(M rq+M^2rq)abs(sg)+Cet Q sg^2, and et -> 0. In Cases N2b and N2c kap Re[L(z)-L(z_b)] changes by ≤ kap C int(rq^2+V(abs(sg)+et))d abs(sg), and kap V abs(sg) ≤ C1V abs(sg)/rq is absorbed by c(Q+et V)abs(sg) for M ≥ M(C1). So the total exponent of abs(A_eta m/sin) relative to Lv abs(m(z_b)) is still ≤ C(M)-cxi^2.  
The integral of abs(A_eta m/sin)abs(dz) over the part abs(xi) ≥ omega of the tops is thus ≤ C(M)e^{-c omega^2}Lv abs(m(z_b))/rq, as abs(dz) = abs(K'')d sg cancels abs(K'')^{-1}. (abs(K'')^{-kap/2} costs a bounded factor, abs(K'') ≥ c rq^2.)

**(27.2) Cuts.** On cut j with top point z_t = z_t(j) = x_j+iy_t, and t between the two values eta: abs(S_2(t)e^{-2zt}) ≤ C Lv mu(t)exp(Be(z_t)+Ex_t(z_t)), with mu(t) ≤ abs(Delta(t))^{-1/2} from Lemma N2.2, and Be(z_t)+Ex_t(z_t) ≤ Be(z_t). Further abs(m_j(z)) ≤ C abs(m_j(z_t))e^{-c kap(y_t-abs(y))}. For the factor e^{kap L} this holds as Re L(z_t)-Re L(z) = int tau dy, and the part tau ≤ tau0 (a small constant) of the line has length ≤ CV tau0 ≤ y_t/2. For the factor abs(K'')^{-kap/2}: let s_t be the saddle of z_t and e' ≥ et the height of the saddle s of z. Then abs(K''(s_t)) ≤ C(rq^2+V) by (24.3) and abs(K''(s)) ≥ c(Q+Ve') ≥ c'(rq^2+Ve'), so abs(K''(s_t)/K''(s)) ≤ C/e' ≤ C/et, and (C/et)^{kap/2} is bounded: in Case N2a et = e_kap = kap th/2, and in Cases N2b and N2c 1/et ≤ rq ≤ CV^{1/2} and kap l -> 0.

**(27.3) Arcs and tails.** On an arc Re L = Re(K-sg Y)+tau y, so Lam_p = p Re(K-sg Y)-p(e'-e_kap)y ≤ p Re(K-sg Y), and by (24.1) Lam_p ≤ p Re K(i pi/2)-c(Q+e'V), while the main exponent, p Re K(i th), is ≥ p Re K(i pi/2) (Re K(i tau) decreases in tau for tau ≥ 0). So the arcs are smaller by the factor exp(-c rq^2); their length is ≤ CV ≤ C rq^3, and 1/abs(sin pi z) ≤ Ce^{-pi abs(y)} on them by the choice of D_+, D_-. Tails: a_k ≤ e^{K(D)-Dk}, and (24.1) at e' = pi/2.

**(27.4) Cuts and arcs.** On the arcs Be = 2 Re(K-sg Y)-2e'y-2 Re K(i pi/2) ≤ -c'rq^2 with some c' > 0. As Be increases downwards, **a cut with Be(z_t) > -c'rq^2 never meets an arc: it lies in Om from conj(z_t) to z_t** ("full cut"). By (27.1) this includes all cuts with abs(xi_j) ≤ omega, xi_j = sg_jrq, for n large. On the other cuts abs(xi_j) ≥ c(M)rq, the total exponent C(M)-cxi_j^2 is ≤ -c(M)rq^2, and in absolute value ((27.2), lengths ≤ CV) their pieces in Om give o(1) relatively, in Case N2a too (Section 28; there C(M)-cxi_j^2 is replaced by the bound stated in that section).

## 28. Case N2a: kap rq -> oo

*Tops.* Here et = e_kap, and the tops lie on tau = th. By (23.3) Re Ups = Lam_p = p Re K(i th)-p int sg R d sg ≤ p Re K(i th)-c(Q+et V)sg^2. Further abs(K''(i th)) ≤ C(Q+et V) (as abs(G) ≤ C rq^2 and et ≥ 1/rq), so abs(K''(i th)) ≤ CR(i th), and arg K''(i th) stays away from ±pi/2. So Laplace's method applies directly on the horizontal line, with the error O(V^2/(Q+et V)^3+1/Xs) = O(1/M^2) (V ≤ (Q+et V)/et, et^2(Q+et V) ≥ cM^2). On the upper tops 1/(2i sin pi z) = -e^{i pi z}(1+O(e^{-cV})), dz = K''ds, and as in ABOVE_TWO.md, proof of Theorem A, the result is A e^{i pi Psi}wt(Y(i th))(1+o(1)), where wt(Y(i th)) = e^{i zeta H0/V}. The lower tops give A e^{-i pi Psi}e^{-i zeta H0/V}(1+o(1)).

*Cuts.* As in ABOVE_TWO.md, the difference of the two integrands at a cut is ≤ C abs(A_eta)^{kap/2}abs(A_eta-A_{eta'})/abs(sin pi z). By (23.2) its exponent at the top is Lam_p(z_t)+Ex_t(z_t) ≤ p Re K(i th)-c(Q+et V)sg_j^2-cM^2 by Lemma N2.3, and (27.2) gives a factor C/kap for the integral in y. Relative to the size e^{p Re K(i th)}abs(K''(i th))^{-kap/2} the sum over the cuts is, by (24.5),

&emsp;≤ sum_j C kap^{-1}rq^{-2}(1+M)exp(-cM^2-cxi_j^2) ≤ C rq^{-1}e^{-cM^2} (kap ≥ cM/rq, xi_j = sg_jrq),

against abs(K''(i th))^{-1/2} ≥ c(rq^2M)^{-1/2}. So the cuts are o(1) relatively, and the same bound covers the cuts that are not full. Arcs and tails: (27.3). So S_zeta = A[e^{i(pi Psi+zeta H0/V)}+e^{-i(pi Psi+zeta H0/V)}+o(1)], locally uniformly in zeta. The value and the zeta-derivative at 0 give Theorem N2 in Case N2a.

## 29. Cases N2b and N2c: comparison with one entire function

Here kap rq ≤ C1. We have abs(Delta)+kap V ≥ cDt, and Dt ≤ C(abs(Delta)+kap V) ≤ C rq^2, so Dt^{-1/2} ≥ c/rq. We compare the m_j with one entire function Cp(z) for all blocks and both half-planes:

- *Case N2b (kap V -> oo):* Cp(z) = ca e^{-i kap th(z-x_th)}+conj(ca)e^{i kap th(z-x_th)};
- *Case N2c (kap V ≤ C):* Cp(z) = ca+cb(z-x_th), ca, cb real.

In both cases Cp is real on the real axis, and ca (and cb) are chosen such that Cp(z_b) = m_1(z_b). (In Case N2b the second term at z_b is smaller by the factor e^{-c kap V}. In Case N2c Im z_b ≥ cV and abs(Re z_b-x_th) ≤ C(M)rq, so abs(cb) ≤ C abs(m_1(z_b))/V.)

Put g_j = (m_j-Cp)wt. Then

**(29.1)** S_zeta = sum_k(-1)^ka_k^2Cp(k)wt(k) *(first term)*  
&emsp;+(tops: A_{eta_j}g_j/(2i sin pi z))  
&emsp;+(cuts, second type: (A_{eta_j}-A_{eta_{j+1}})g_j/(2i sin pi z))  
&emsp;+(cuts, third type: A_{eta_{j+1}}(m_j-m_{j+1})wt/(2i sin pi z))+arcs, tails,

where for sg_j < 0 the indices are mirrored, and at the central cut the kept function is m_1. Arcs and tails for Cp: abs(Cp) ≤ C abs(m_1(z_b))exp(kap th max(abs(y)-y_b,0)) with y_b = Im z_b, and kap th = 2e_kap ≤ et ≤ e', so -2e'y+kap th max(y-y_b,0) ≤ 0 and (24.1) applies. On the tops and at the points z_t Cp satisfies the same bounds as m in (27.1).

**We show that all but the first term are o(Lv abs(m_1(z_b))Dt^{-1/2}).** Below, sizes of m, Cp, g are relative to abs(m_1(z_b)), and those of I_j relative to e^{-2x_jt}abs(m_1(z_b)). Let omega be fixed, n -> oo, then omega -> oo; constants may depend on M.

### 29.1 Third type and tops

*Third type.* abs(m_j-m_{j+1}) ≤ C kap abs(m_j)abs(A_{eta_j}/A_{eta_{j+1}}-1), so by (23.2) and (27.2) the integrand is ≤ C kap abs(m_j)int abs(S_2(t)e^{-2zt})dt. Here int kap abs(m_j)dy ≤ C abs(m_j(z_t)), and int abs(Delta)^{-1/2}dt ≤ C(M)rq^{-2} by (24.5). The sum over j converges by (27.1): total C(M)rq^{-2}Lv = o(rq^{-1}Lv).

*Tops.* abs(xi) ≥ omega: (27.1). On abs(xi) ≤ omega we have g = o(1):
- Case N2b: kap abs(L(z)-L(z_b)+s_z(z-z_b)) ≤ kap abs(s-s_z)^2sup abs(K'') ≤ C(omega)kap, and kap abs(s_z-i th)abs(z-z_b) ≤ C(omega)kap (1/rq times rq); the K''-factor changes m by a factor 1+O(kap l), and the O(kap) in m is harmless. The conjugate term of Cp changes over abs(z-z_b) ≤ C(omega)rq by e^{-c kap V}kap rq ≤ C rq/V.
- Case N2c: abs(g') ≤ C/V and rq/V -> 0.

(The m_j for different j differ at the same point only by a factor 1+O(kap), by the formula for m_j in Section 25. So the estimates started at z_b with m_1 hold for all j.) With (27.1) the tops give o(1/rq).

### 29.2 Second type: set-up

By (23.2) the term of a full cut j is ±(1/(pi i))int S_2(t)I_j(t)dt, I_j(t) = int_{conj(z_t)}^{z_t}g_j(z)e^{-2zt}dz, t between the two values eta. For the central cut abs(t) ≤ 2dl, for the others abs(t) ≥ dl/2.

*Derivatives.* log A_{eta_j} = 2L-log(2 pi K'')+log(1+eps), dL/dz = -s, ds/dz = 1/K''. So with Lemma N2.4, V ≤ C abs(K'')/e' and abs(K'')e'^2 ≥ c:

**(29.2)** m' = -kap s m+O(kap/(abs(K'')e'))m, **m'' = kap^2s^2m+O(kap/abs(K''))m** (kap ≤ Ce'), for y ≥ 0; the conjugate formulas for y < 0.

On a cut dy/abs(K'') = (abs(K'')/R)de'' ≤ de''+abs(d sg). The integral of abs(d sg) along cut j up to height e'' is ≤ abs(sg_j)+C(e''-et): by the proof of Lemma N2.3 abs(sg) decreases in (b), and sg moves by ≤ C(e''-et) in the set of (a). In particular abs(sg) ≤ abs(sg_j)+C(e''-et).

**(29.3)** Hence int(de''+abs(d sg)) ≤ C over the cut, and int e^{-cu}(de''+abs(d sg)) ≤ C((kap V)^{-1/2}+omega/rq) for abs(xi_j) ≤ omega, where u := kap(y_t-abs(y)) ≥ kap int_et^{e''}R ≥ c kap V(e''-et)^2.

*Cuts with abs(xi_j) > omega, full.* One integration by parts gives abs(I_j) ≤ C abs(t)^{-1}(abs(g_j(z_t))+int abs(g_j')dy) ≤ C abs(t)^{-1}e^{b_j}, where e^{b_j} is the bound for abs(m_j), abs(Cp) at z_t and b_j+Be(z_t) ≤ C(M)-cxi_j^2 (int kap abs(m), int abs(Cp'), int abs(wt') are bounded in this way). As abs(t) ≥ dl/2 and int abs(Delta)^{-1/2} ≤ C(M)rq^{-2}, the sum over these j is ≤ C(M)Lv rq^{-1}e^{-c omega^2/2}. The cuts that are not full: (27.4).

### 29.3 Second type, abs(xi_j) ≤ omega, Case N2b

We have abs(s-s_z) ≤ C(omega)/rq+C((y_t-abs(y))/V)^{1/2}, since abs(sg) ≤ abs(sg_j)+C(e''-et) and u ≥ c kap V(e''-et)^2. Also abs(L(z)-L(z_b)+i th(z-z_b)) ≤ sup abs(s-i th)abs(z-z_b), and abs(z-z_b) ≤ abs(y_t-abs(y))+C(omega)rq. Hence, for y ≥ 0, and for y < 0 with the conjugates,

&emsp;abs(g) ≤ C err0 e^{-cu}, err0 := C(omega)((kap V)^{-1/2}+rq^{-1}+kap l) -> 0.

(For large kap abs(s-i th)abs(z-z_b), u is large and abs(m), abs(Cp) ≤ Ce^{-cu} suffice; the second term of Cp is ≤ e^{-c kap V}e^{-cu}. kap l -> 0 as kap ≤ C1/rq ≤ C1V^{-1/3}.)

As Cp'' = -kap^2th^2Cp exactly, (m-Cp)'' = kap^2(s^2+th^2)m-kap^2th^2(m-Cp)+O(kap/abs(K''))m. The first two terms integrate to ≤ C kap err0 (abs(s^2+th^2) ≤ C abs(s-i th), int kap e^{-cu}dy ≤ C). The last one integrates to ≤ C kap int(de''+abs(d sg))e^{-cu} ≤ C kap err0 by (29.3). The derivatives of wt are O(1/V) and O(1/V^2), and 1/V ≤ C kap err0, as (kap V)^{-1/2} ≥ (kap V)^{-1}. So

**(29.4)** int abs(g)dy ≤ C err0/kap, int abs(g'')dy ≤ C err0 kap.

At the end points abs(g') ≤ C err0 kap (as kap/(abs(K'')e') ≤ C kap/rq), and abs(g(z_t)) ≤ C(omega)rq err0 kap+C(omega)kap ≤ CV^{-1/5}: here kap ≤ C1/rq ≤ C1V^{-1/3}, rq(kap V)^{-1/2}kap = (kap rq^2/V)^{1/2} ≤ C(rq/V)^{1/2}, rq ≤ CV^{1/2}.

Without, or with two, integrations by parts abs(I_j(t)) ≤ C min(err0/kap, err0 kap/t^2+V^{-1/5}/abs(t)). By (24.4) with len = 2^i kap, i ≥ 0, and abs(Delta)+len V ≥ cDt for these len:

&emsp;int abs(Delta(t))^{-1/2}abs(I_j)dt ≤ C Dt^{-1/2}(err0+V^{-1/5}l) = o(Dt^{-1/2}).

The number of these cuts is ≤ C(omega).

### 29.4 Second type, abs(xi_j) ≤ omega, Case N2c

Now kap ≤ C/V. We have abs(g) ≤ C, abs(g') ≤ C/V, abs(g(z_t)) ≤ C(omega)rq/V (also for g_j with j other than 1, since m_j and m_1 differ by a factor 1+O(kap)), and by (29.2), (29.3) int abs(g'')dy ≤ C(kap^2V+kap+1/V) ≤ C/V. Two integrations by parts: abs(I_j) ≤ C(omega)[rq/(V abs(t))+1/(Vt^2)]. The integral over abs(t) ≥ omega'/V of abs(Delta(t))^{-1/2}abs(I_j) is, by (24.4) on dyadic intervals, ≤ C(omega)abs(Delta)^{-1/2}[(rq/V)l+1/omega'].

*The part abs(t) ≤ t_1 := omega'/V (central cut only).* In (22.1) at s = t+i pi/2 the substitution y -> 2-y replaces the product, multiplied by e^{2K}, by its conjugate. So the proof of Lemma N2.1, applied at both ends y = 0 and y = 2 (the middle part is O(e^{-c abs(Delta)})), gives

&emsp;S_2(t) = 2 Re[e^{2K(t+i pi/2)}(4 pi Delta(t))^{-1/2}(1+O(1/abs(Delta(t))))].

With z' = Y(i pi/2) and Delta(t) = Delta+O(omega'), K(t+i pi/2) = K(i pi/2)+z't+O(omega'^2/V+omega'^3/V^2):

**(29.5)** S_2(t) = Lv[c_+e^{2z't}+conj(c_+)e^{2conj(z')t}+o(abs(Delta)^{-1/2})e^{2x't}], x' := Re z', c_+ = e^{2i Im K(i pi/2)}(4 pi Delta)^{-1/2}, for abs(t) ≤ omega'/V, if omega' -> oo slowly.

Let I(t) be the integral I_j(t) for the central cut. As Re z = x_0 on the central cut, abs(I(t)) ≤ CVe^{-2x_0t}, and abs(x'-x_0)abs(t) ≤ C(M)rq omega'/V -> 0. So the o-part gives o(omega')abs(Delta)^{-1/2}, which is o(abs(Delta)^{-1/2}) if omega' grows slowly enough. The main part is

&emsp;c_+int_{-t_1}^{t_1}e^{2z't}I(t)dt = c_+int g(z) sinh(2(z'-z)t_1)/(z'-z) dz

over the central cut z = x_0+iy, -y_b ≤ y ≤ y_b. Let phi1 = g/(z'-z). Here:

- abs(z'-z) ≥ c(rq+y_b-y), because Im z'-y_b = int_0^{et}(derivative of Im Y in tau) = int_0^{et}R ≥ c rq^2et ≥ c rq;
- abs(z'-z) ≤ C(M)(rq+y_b-y), because abs(z'-z_b) ≤ C(M)rq;
- abs(Re(z'-z))t_1 ≤ C(M)rq omega'/V -> 0, so cosh(2(z'-z)t_1) is bounded;
- g(z_b) = 0 and abs(g') ≤ C/V on the whole cut give abs(g) ≤ C(y_b-y)/V, so abs(phi1) ≤ C/V. (For y < 0 use abs(g) ≤ C and abs(z'-z) ≥ cV.)

phi1' = num/(z'-z)^2 with num := g'(z'-z)+g, num(z_b) = O(rq/V), num' = g''(z'-z). So abs(num(y)) ≤ C(M)[rq/V+int_y^{y_b}abs(g''(y1))(rq+y_b-y1)dy1], and by exchanging the integrations

&emsp;int abs(phi1')dy ≤ C(M)[int(rq/V)(rq+y_b-y)^{-2}dy+int abs(g''(y1))(rq+y_b-y1){int_{y<y1}(rq+y_b-y)^{-2}dy}dy1] ≤ C(M)[1/V+int abs(g'')dy1] ≤ C(M)/V.

Integrating sinh(2(z'-z)t_1) once by parts, the main part is ≤ abs(c_+)(C/t_1)(sup abs(phi1)+int abs(phi1')) ≤ C(M)abs(Delta)^{-1/2}/omega'. The conjugate term is treated in the same way at conj(z_b), where g vanishes too. (On the lower half of the cut g is given by the conjugate formulas; g is analytic on the cut, so the integrations by parts are along one smooth segment.)

With omega' -> oo slowly the second type is o(abs(Delta)^{-1/2}), and Dt = abs(Delta)(1+o(1)) here.

### 29.5 The first term, Case N2b

(-1)^ke^{-i kap th k} = e^{(i pi-i kap th)k} = e^{2i th k}, as kap th = pi-2th. So

&emsp;sum(-1)^ka_k^2Cp(k)wt(k) = ca e^{i kap th x_th-zeta x_th/V}F(i th+zeta/(2V))+conj(ca)e^{-i kap th x_th-zeta x_th/V}F(-i th+zeta/(2V)).

As kap V -> oo the height e_kap-Im zeta/(2V) is ≥ c kap, and Lemma N2.1 gives F = e^{2K}(4 pi K''(i th))^{-1/2}(1+o(1)) at i th+zeta/(2V) (K'' changes by O(1), and Dt -> oo), with K(i th+zeta/(2V)) = K(i th)+Y(i th)zeta/(2V)+O(1/V).

Further ca = m_1(z_b)e^{i kap th(z_b-x_th)}(1+o(1)). The function L(z)+i th z has at z = Y(i th) the value K(i th) and the derivative i th-s, so L(z_b)+i th z_b = K(i th)+O(et^2sup abs(K'')) = K(i th)+O(C(M)). So the first term is

&emsp;e^{pK(i th)}(4 pi K''(i th))^{-1/2}(2 pi K''(i th))^{-kap/2}e^{i zeta H0/V}(1+o(1))+the conjugate expression (at conj(zeta))  
&emsp;= A[e^{i(pi Psi+zeta H0/V)}+e^{-i(pi Psi+zeta H0/V)}+o(1)],

since (K''(s_z)/K''(i th))^{kap/2} -> 1 as kap l -> 0, and p^{-1/2} -> 2^{-1/2}. As Be at abscissa 0 and height e_kap is in [0,C(M)], Lv abs(m_1(z_b))Dt^{-1/2} and A are comparable up to C(M). So the errors found above are o(A).

### 29.6 The first term, Case N2c

abs(Delta)^{1/2}S_2(zeta/(2V))e^{-x_th zeta/V}/Lv is bounded for zeta in compact subsets of C: F(conj s) = conj F(s) and the period i pi give abs(S_2(t+i b)) = abs(S_2(t-i b)) for real t, b, and for 0 ≤ b ≤ C/V Lemma N2.1 applies at height b with abs(K'') ≥ abs(Delta)/2 and 2 Re(K-x_th s) ≤ 2 Re K(i pi/2)+C there. As abs(x'-x_th) ≤ C, the factor e^{2x't}e^{-x_th zeta/V}, t = zeta/(2V), is bounded too. So by (29.5) for real zeta and Vitali's theorem the formula (29.5), multiplied by e^{-x_th zeta/V}, holds locally uniformly for complex zeta with the error o(abs(Delta)^{-1/2})Lv, and so does its zeta-derivative.

sum(-1)^ka_k^2(k-x_th)wt(k) is V times that derivative, so the first term is

&emsp;Lv[(ca+cb(z'-x_th))c_+e^{i zeta Im z'/V}+the conjugate expression (at conj(zeta))+o(abs(Delta)^{-1/2}abs(m_1(z_b)))],

and ca+cb(z'-x_th) = Cp(z') = m_1(z_b)(1+O(C(M)rq/V)). This is again A[e^{i(pi Psi+zeta H0/V)}+e^{-i(pi Psi+zeta H0/V)}+o(1)]:
- K(i pi/2) = K(i th)+i e_kapY(i th)+O(e_kap^2(abs(Delta)+Ve_kap));
- kap L(z_b) = kap K(i th)-i kap th z_b+O(kap C(M));
- 2i e_kapY(i th)-i kap th z_b = i kap th(Y(i th)-z_b) = O(kap rq C(M));
- all these errors tend to 0 since kap ≤ C/V, and K''(i th) = Delta+O(1), Im z' = H0+O(1), Re z' = x_th+O(kap(abs(Delta)+kap V)) = x_th+O(1).

*End of the proof.* In Cases N2b and N2c, S_zeta/A = e^{i(pi Psi+zeta H0/V)}+e^{-i(pi Psi+zeta H0/V)}+o(1), locally uniformly for complex zeta. As H0/V is in [c,C], the value and the zeta-derivative at zeta = 0 give the formulas for S and S'. ∎
