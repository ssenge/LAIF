# Exponents near 2, part 3: the asymptotic formula in the one-sided case

This file proves Theorem N3, which is used in the proof of Theorem N in [`NEAR_TWO_1.md`](NEAR_TWO_1.md), Section 12. The general notation (f, T_i, K, Y, v, kap, th, e_kap, S, A, Psi, H0, V, Q, G, Delta) is listed there. The order of the constants is in NEAR_TWO_1.md, Section 13, Part 3.

**Theorem N3.** Let kap_n -> 0, kap_n ≥ 0, and let f_n satisfy abs(G_n)/(Q_n+V_n^{2/3}) -> oo at lam = 0. Then at lam = 0

&emsp;S = 2A[cos(pi Psi)+o(1)], S' = p Re Y(i th)S-2ApH0[sin(pi Psi)+o(1)].

The rate o(1) is not effective, since the proof passes to subsequences. This is always allowed, as the theorem is about all sequences.

## Notation of this file

lam = 0 and f = prod(1+T_iX) (constant factors of f do not matter). C, c > 0 are absolute unless a dependence is named.

| symbol | meaning |
|---|---|
| M, f_M, a_M, rho_M | Section 31 only: M is a finite index set there |
| h, t_i, P(h), N(h), q(h), J_h | the zeros seen from the radius e^{-h}: t_i = T_ie^{-h}, P(h) = sum_{t_i≤1}t_i, N(h) = sum_{t_i>1}1/t_i, q(h) = sum min(t_i,1/t_i)^2, J_h = number of the t_i > 1. (The sum q(h) is not one of the numbers q_i = 2T_i/(1+T_i^2) of the general notation) |
| phi, u = x+iy, b = b_+, eta | f(e^s) = const e^{J_hs}e^{phi(s)}, u = k-J_h = phi'(s), b the interpolation of the coefficients of e^{phi}, eta = 8 the end point of its path |
| R, I | real and imaginary part of phi'' = K'' |
| Lam_p | exponent of b^p/sin(pi u), Section 32 |
| y0, y(tau), x_th | y0 = Im phi'(i pi/2) = V/2, y(tau) = Im phi'(i tau), x_th = Re phi'(i th) |
| eps1, h0, W | the stopping point h0 (Section 32), W = P(h0) |
| Gam, sigma_h, del | pieces of the contour (Section 33); del = height above Im s = pi/2 |
| r, x', er | r is a ray parameter, x' = s'-s, er a relative error |
| h_B, Lz, J_z, tt_i, Xh, Phi_n, cf | Section 34 |
| x_c, s_c, t_c, t_x, s_v, u_v | Section 35 |
| s_b, w, sc, Lr, qc, rho, Nu, sig | normal form in Section 36: phi = w cosh sc+Lr, sc = s+s_b, Nu = w rho^3, sig = s_b/rho |
| s_t, de = de1+i de2, e' | s_t = -s_b+i pi/2, s = s_t+de; e' = -de2 is the height below Im s = pi/2 if de2 ≤ 0 |
| Dc, X1, x_t, Dom | bound for Re sc (36.1), half length of a path and x_t = Re phi'(s_t) (Lemma N3.4), domain of Lemma N3.5 |
| Pz | size of phi''(i th) (Section 37) |
| s_q, Q_q, ka, xi, Ut | the tip (Section 38) |

## 31. An interpolation without zeros

**Theorem Z.** Let M be a finite index set, tau_i > 0, f_M = e^X prod_{i in M}(X+tau_i), a_M(z) = (1/2 pi i)int f_M X^{-z-1}dX over a Hankel contour around (-oo,0]. Then a_M(abs(M)+u) ≠ 0 for Re u > -1, where abs(M) is the number of elements of M.

Proof. Put rho_M(u) = a_M(abs(M)+u-1)/a_M(abs(M)+u) where the denominator is not 0, and M_i = M without i. From f_M = (X+tau_i)f_{M_i}:

**(31.1)** a_M(z) = a_{M_i}(z-1)+tau_i a_{M_i}(z); with z = abs(M)+u = abs(M_i)+(u+1): a_M(z) = a_{M_i}(z)(rho_{M_i}(u+1)+tau_i).

Integrating d(f_MX^{-z}) over the contour gives 0, so z a_M(z) = (1/2 pi i)int X f_M' X^{-z-1}dX, and Xf_M' = Xf_M+abs(M)f_M-sum_i tau_i f_{M_i}. Divide by a_M(z) and use (31.1):

**(31.2)** rho_M(u) = u+sum_i tau_i/(rho_{M_i}(u+1)+tau_i).

Claim: for Re u > -1, a_M(abs(M)+u) ≠ 0 and Re rho_M(u) ≥ Re u. We use induction on abs(M). For M empty a_M(u) = 1/Gamma(u+1) and rho_M(u) = u. Step: Re(u+1) > 0, so by the induction hypothesis at u+1, a_{M_i}(abs(M_i)+u+1) ≠ 0 and Re rho_{M_i}(u+1) ≥ Re(u+1) > 0. So rho_{M_i}(u+1)+tau_i has a positive real part, (31.1) gives a_M ≠ 0, and (31.2) gives the inequality, as the terms of the sum have positive real parts. ∎

**Corollary Z.** Let Phi = e^{al X}e^{be/X}prod_i(1+tau_i/X), al > 0, be, tau_i ≥ 0, be+sum tau_i < oo (countably many factors), and b(u) = (1/2 pi i)int Phi X^{-u-1}dX (Hankel contour). Then b(u) ≠ 0 for Re u > -1.

Proof. For finite products with be = 0, Phi = X^{-abs(M)}f_M after scaling X (factors with tau_i = 0 are omitted), so b(u) = a_M(abs(M)+u) up to a factor without zeros. In general b is a locally uniform limit of such functions (e^{be/X} = lim(1+be/(mX))^m), and it is not identically 0, since b(0) > 0: Hurwitz. ∎

(The bound -1 is sharp: take X+tau, tau -> 0.)

## 32. Set-up

By reversal (X -> 1/X, that is, f(X) -> X^nf(1/X)) we may assume G > 0: S, S' and the right sides of the theorem transform in the same way. For real h let t_i, P(h), N(h), q(h), J_h be as in the table. As q_i ≥ min(T_i,1/T_i): q(0) ≤ 2Q, and Q(sg) at sg = -h is ≥ q(h)/2. G = sum T(1-T^2)/(1+T^2)^2, so G ≤ P(0), G = P(0)-N(0)+O(q(0)), V ≤ 2(P(0)+N(0)) and V ≥ P(0)+N(0). As G ≤ V/2, the hypothesis forces V -> oo, G -> oo. Hence P(0) -> oo, q(0) = o(P(0)), N(0) < P(0). Moreover, for d ≥ 0

**(32.1)** P(h+d) ≥ e^{-d}P(h), N(h+d) ≤ e^dN(h), q(h+d) ≤ e^{2d}q(h).

For each h put f(e^s) = const e^{J_hs}e^{phi(s)}, phi = sum_{t_i≤1}log(1+T_ie^s)+sum_{t_i>1}log(1+e^{-s}/T_i). Different h change phi by a linear function of s; the quantities below do not notice this. (The slope is an integer, a shift of k by J_h changes sum (-1)^k.. by a sign, and pi Psi changes by the corresponding multiple of pi, as p th = pi.) Put u = k-J_h, u = phi'(s), x = Re u, y = Im u, and

&emsp;b(u) = (1/2 pi i)int_{eta-i pi}^{eta+i pi}e^{phi(s)-us}ds, eta = 8 (also called b_+).

b is entire, real on the real axis, and equal to the coefficients of e^{phi} at integers.

**Exponents.** Let Lam_p(s) = p Re[phi(s)-us]-pi y at u = phi'(s). (With K in place of phi this is the Lam_p of NEAR_TWO_2.md, up to an additive constant.) Write phi'' = R+iI. Then

**(32.2)** dLam_p = -p Re[(s-i th)phi''(s)ds],

**(32.3)** Lam_p = (p/2)Lam_2+(kap pi/2)y.

**(32.4)** On Im s = pi/2: dLam_2/d sg = -2sg Q(sg), so **Lam_2(-h+i pi/2) = Lam_2(i pi/2)-2int_0^h h'Q(-h')dh' ≤ Lam_2(i pi/2)**. From there upwards, s = -h+i(pi/2+del): dLam_2/d del = -2(hI-del R).

**(32.5)** With y0 = Im phi'(i pi/2) = V/2 and y(tau) = Im phi'(i tau): Lam_p(i th) = p Re phi(i th) = p Re phi(i pi/2)+p int_th^{pi/2}y(tau)d tau, y(tau) ≥ y0-C(pi/2-tau)(Q+e_kap V) for tau ≥ th, and p e_kap = kap pi/2. So

&emsp;Lam_p(s)-Lam_p(i th) ≤ (p/2)[Lam_2(s)-Lam_2(i pi/2)]+(kap pi/2)[y(s)-y0+C kap(Q+kap V)].

(Here Lam_2(i pi/2) = 2 Re phi(i pi/2). The second bracket is called *the bracket in (32.5)*.)

**Main size:** A = p^{-1/2}(2 pi abs(phi''(i th)))^{(1-p)/2}e^{Lam_p(i th)}.

**Contour.** If Reg_+ is a simply connected region, symmetric to the real axis, in which b ≠ 0, then b^p (real on the real axis) is analytic there, and the sum of (-1)^ub(u)^p over the integers in Reg_+ is int_{dReg_+}b^p/(2i sin pi u)du. A boundary piece in a region where abs(b) ≤ C abs(e^{phi-us})abs(phi'')^{-1/2}, being the image of a curve of points s, contributes at most

**(32.6)** C int e^{Lam_p(s)}abs(phi'')^{1-p/2}abs(ds) (y ≥ 0; the other half by conjugation).

Real crossing points are half-integers; the last piece abs(y) ≤ 1 is replaced by a vertical segment, which changes the exponents by O(1+abs(sg)). To the right of a crossing at real s = sg > 0 (to the left: sg < 0) the remaining terms are ≤ sum e^{p(phi(sg)-u sg)}, a geometric series dominated by its first term.

*S'.* S'(0)-p Re Y(i th)S(0) has the additional factor p(u-x_th), which is ≤ CV on all pieces, while H0 = y(th) ≥ cV. On the main Gaussian u-x_th = iH0+O(abs(phi'')^{1/2}) in mean, abs(phi'') ≤ CV. So every estimate below that gives o(A) for S gives o(AH0) for S', and the main term gives -2ApH0[sin(pi Psi)+o(1)]. (In the geometric series outside the real crossing points the additional factor k-x_th grows linearly, which changes the sum by a factor ≤ CV as well.) So we only treat S.

**The stopping point.** eps1 > 0 is a small absolute constant (small against c2, Section 33). Let h0 := inf{h ≥ 0: N(h)+q(h) ≥ eps1P(h)} (oo if there is none).

**(32.7)** For h ≤ h0 at most e^2q(h) ≤ e^2eps1P(h) of the t_i lie in [1/e,1], so P(h-1) ≥ e(1-e^2eps1)P(h) ≥ 2P(h) (for h-1 ≥ 0); likewise P(h-d) ≥ P(h)/2 for 0 ≤ d ≤ 1. In integer steps and one last step: P(h-d) ≥ 2^{d-2}P(h) for 0 ≤ d ≤ h, in particular P(0) ≥ 2^{h0-2}P(h0) if h0 < oo; from (32.1) P(0) ≤ e^{h0}P(h0). At h0 > 0 (finite) one has N+q ≥ eps1P (in fact equality), and N+q ≤ Ceps1P for h ≤ h0+1.

(When h grows past a value where some t_i becomes 1, P jumps up by 1, N jumps down by 1, and q is continuous. So N+q-eps1P is continuous from the right and has only downward jumps. This gives the statements at h0.)

**The cases**, after passing to a subsequence, with W := P(h0):

- **Case N3a:** there is a constant B1 with inf_{h≤h0}P(h) ≤ B1 for all n (this includes h0 = oo).
- **Case N3b:** W -> oo, q(h0) ≥ eps0W for a constant eps0 > 0. Then h0 -> oo: by (32.1) q(h0)/W ≤ e^{3h0}q(0)/P(0), and q(0)/P(0) -> 0.
- **Case N3c:** W -> oo, q(h0)/W -> 0. Then N(h0) ≥ (eps1/2)W.

If Case N3a does not hold on any subsequence, inf_{h≤h0}P(h) -> oo, so h0 < oo and W -> oo, and one of the other two holds.

## 33. Where P dominates

**Lemma N3.1.** There are absolute eps1, c2, B0, C such that in the case h0 > 0, for s = sg+i tau, -h0-1 ≤ sg ≤ 2, abs(tau) ≤ pi/2+c2, h = -sg, P(h) ≥ B0:

&emsp;phi''(s) = P(h)e^{i tau}(1+O(eps1)), and b(phi'(s)) = e^{phi(s)-phi'(s)s}(2 pi phi''(s))^{-1/2}(1+er), abs(er) ≤ CP(h)^{-1/2} ≤ 1/2;

phi' is injective there.

Proof. For 0 ≤ h ≤ h0+1 and also for -10 ≤ h ≤ 0: N+q ≤ Ceps1P by (32.1), (32.7) (for h < 0 the zeros that cross 1 number at most Cq(0) = o(P)). For abs(Im s') ≤ 3pi/4 and abs(Re s'-sg) ≤ 5:

&emsp;abs(phi^{(j)}(s')-P(h)e^{s'+h}) ≤ C(N(h)+q(h)) ≤ Ceps1P(h), j = 0, 1, 2, 3,

since log(1+z)-z and its derivatives with respect to log z are ≤ C abs(z)^2 for abs(arg z) ≤ 3pi/4, and zeros with t > 1 contribute ≤ C/t. For abs(Im s') > 3pi/4 upper bounds suffice: log abs(1+z) ≤ Re z+abs(z)^2/2 for all z (from log(1+2 Re z+abs(z)^2) ≤ 2 Re z+abs(z)^2), and log abs(1+z) ≤ abs(z). So with x' = s'-s

**(33.1)** Re[phi(s')-phi(s)-phi'(s)x'] ≤ P(h){Re[e^{i tau}(e^{x'}-1-x')]+Ceps1 min(1,abs(x')^2)}, with equality up to the error term for abs(Im s') ≤ 3pi/4.

Let tau ≥ 0.

*Up:* x' = r e^{7 pi i/24} until Im x' = 2 or Im s' = pi. There cosh x'-1 and sinh x'-x' lie in the open second quadrant (NEAR_TWO_1.md, proof of Lemma N1.1), and so does e^{x'}-1-x'; near 0 its argument is 105 degrees. So Re[..] < 0 for 0 ≤ tau ≤ pi/2, and by compactness ≤ -c abs(x')^2 for tau ≤ pi/2+c2.  
If Im x' = 2 is reached (at Re x' = 1.53..), go right to Re x' = 4: e^{x'}-1-x' stays in the second quadrant (e^a cos 2-1-a < 0, e^a sin 2-2 > 0 with a = Re x'); at the end Re[..] ≤ -27. Then go up to Im s' = pi, a rise of at most (pi-2)(1+Ceps1)P (the derivative in Im s' is y-Im phi'(s') ≤ y ≤ (1+Ceps1)P).  
If Im s' = pi is reached first, go right on that line: Re e^{s'} decreases, and -x Re x' has slope ≤ P sin c2+Ceps1P.

*Along Im s' = pi to eta,* for Re x' ≥ 4: Re phi(t+i pi) ≤ Re phi(t+3 pi i/4), as abs(1+z) decreases in abs(arg z).  
**(33.2)** On Im s' = 3 pi/4, Re phi'' < 0 as long as P dominates. So the exponent there, which is ≤ -30P(h) at Re x' = 4 (there Re[e^{i tau}(e^{x'}-1-x')] ≤ e^4cos(3 pi/4)+Im x') and has negative slope, keeps decreasing; the step from 3 pi/4 to pi costs ≤ y pi/4 ≤ P.

*Down:* x' = -r e^{5 pi i/12}, 0 ≤ r ≤ 1/2: e^{x'}-1-x' = (x'^2/2)(1+x'/3+..) has an argument within 12 degrees of 150, plus tau between 0 and slightly more than 90 degrees: Re[..] ≤ -c abs(x')^2. Then go vertically down to Im s' = -pi. For -pi < Im s' < 0 we have Im phi'(s') < 0 ≤ y, so the exponent decreases on the way down. For 0 ≤ Im s' ≤ tau-0.48 its derivative in Im s' is y-Im phi'(s') ≥ P(sin tau-e^{-0.129}sin(Im s')-Ceps1) ≥ -Ceps1P, so the loss is ≤ Ceps1P. Then go right to eta, decreasing as above.

So with eps1, c2 small the part abs(x') ≥ c is O(e^{-cP}), and near x' = 0 the exponent is phi''x'^2/2+O(P abs(x')^3), with real part ≤ -cP abs(x')^2: relative error CP^{-1/2}.

*Injectivity:* phi'' = P(h)e^{i tau}(1+O(eps1)) on a region of width abs(tau) ≤ pi/2+c2, where e^s is injective with bounded distortion. For two points s1, s2 with the radii h1 ≤ h2 the number of zeros with l_i = log T_i between h1 and h2 is ≤ Ceps1P(h1) by (32.7), so J_h may be taken the same for both with an error of this size. So phi'(s1) = phi'(s2) gives abs(s1-s2) ≤ Ceps1, and in such a disc phi' is a small perturbation of a linear map. ∎

**Right part and main term (h0 > 0).** Gam: s = i th+re^{-i pi/4}, -r1 ≤ r ≤ th sqrt 2 (ending at the real point s = th). By (32.2) dLam_p/dr = -pr Im phi''(s), and Im phi'' = P(sin tau+O(eps1)). So Lam_p ≤ Lam_p(i th)-cP(0)r^2 on Gam, if r1 ≤ C c2 with c2 small. (Near the real end sin tau is small, but there the value is already ≤ Lam_p(i th)-cP(0), and the error O(eps1)P is absorbed.)

On the upper side 1/(2i sin pi u) = -e^{i pi u}(1+O(e^{-2 pi y})), and the exponent p(phi-us)+i pi u is its value at i th minus (p/2)phi''(i th)(s-i th)^2, up to O(P abs(s-i th)^3). So Lemma N3.1 and Laplace's method give A e^{i pi Psi}(1+o(1)); the conjugate comes from below. (From here on Ceps1 ≤ c2^2/100 is used.)

**The left side.** Let r1 = sqrt 2(c2+e_kap), so Gam ends at h = c2+e_kap, del = c2. Continue with sigma_h := -h+i(pi/2+c2), h increasing.

**(33.3)** For c2 ≤ h ≤ h0+1, P(h) ≥ B0: Lam_p(sigma_h) ≤ Lam_p(i th)-cc2hP(h), and the same for -h+i(pi/2+del), 0 ≤ del ≤ c2, with del in place of c2 in the last term.

Proof. In (32.4) I = P(cos del+O(eps1)) and del R ≤ Ceps1 del P (R ≤ Ceps1P above Im s = pi/2), so Lam_2(sigma_h) ≤ Lam_2(i pi/2)-cc2hP(h), as h ≥ c2, which is large against eps1. Further y(sigma_h) ≤ y0-c min(h,1)P(0)+Ceps1c2P(h) ≤ y0-C kap(Q+kap V) for large n. Use (32.5). ∎

**(33.4)** The part of (32.6) over sigma_h, c2+e_kap ≤ h ≤ h', is o(A) if P(h) ≥ B2 for these h, B2 absolute.

Proof. By (32.1) abs(phi''(i th))^{(p-1)/2} ≤ CP(0)^{(p-1)/2} ≤ C(e^hP(h))^{(p-1)/2}. So relative to A the integrand is ≤ Ce^{hp/2}P(h)^{1/2}e^{-cc2hP(h)} ≤ Ce^{-cc2hP(h)/2} for B2 large. Its integral over h tends to 0: for h ≤ (1/2)log P(0) we have P(h) ≥ P(0)^{1/2} -> oo, and otherwise h -> oo. ∎

## 34. Case N3a

Here inf_{h≤h0}P(h) ≤ B1, and P(0) -> oo, so h0 > 0. Let B ≥ max(B0,B2,2B1)+1 be a constant and h_B the first h with P(h) ≤ B. Then h_B ≤ h0, P(h) > B for h < h_B, P(h_B) = B (P decreases continuously between its jumps, and the jumps are upward), and h_B -> oo by (32.1). By (32.1) abs(phi''(i th)) ≤ CBe^{h_B}, so

**(34.1)** A ≥ c_Be^{-h_B(p-1)/2}e^{Lam_p(i th)}.

**(a)** *Suppose that for some such B, on a subsequence, int_0^{h_B}h'Q(-h')dh' ≥ C2'(B)h_B.* Reg_+ is bounded by Gam, sigma_h (h ≤ h_B), the segment s = -h_B+i tau, 0 ≤ tau ≤ pi/2+c2, and the conjugates; all of this is in the range of Lemma N3.1. On the segment x and y vary by ≤ CB, so by (32.4), (32.2) Lam_2 ≤ Lam_2(i pi/2)-2C2'h_B+CBh_B. With C2' = CB, C large, (32.5) and (34.1) show that the segment contributes o(A). So do the terms left of it. With Section 33 this proves Theorem N3 here.

**(b)** *Otherwise* int_{h_B/2}^{h_B}Q(-h)dh ≤ 2C2'(B) for every such B, for large n. A zero contributes (1/2)sech^2(h-l_i), l_i = log T_i, to Q(-h), so at most C3'(B) zeros have l_i in [h_B/2+1,h_B]. Put X = e^{-h_B}Xh, tt_i = T_ie^{-h_B}. Passing to a subsequence and choosing thresholds thr_n -> 0 slowly, let Lz = {i: tt_i > thr_n}, J_z = abs(Lz). Then T_i > 1 on Lz and

&emsp;f(X) = prod_{Lz}(T_i) X^{J_z}Phi_n(Xh), Phi_n(Xh) = prod_{i not in Lz}(1+tt_iXh)prod_{i in Lz}(1+1/(tt_iXh)),

and Phi_n -> Phi locally uniformly on C\{0}, where Phi is a function as in Corollary Z.

Indeed sum_{i not in Lz}tt_i ≤ P(h_B) ≤ B and the largest of these tt_i tends to 0; the zeros of Lz with tt_i ≤ 1 are at most C3' in number, with tt_i bounded below (this is what the slow choice of thr_n gives); sum_{tt_i>1}1/tt_i ≤ eps1B. And al > 0, because by (32.7) P(h_B-j) ≥ 2^{j-2}P(h_B), while at h_B-j only finitely many zeros with tt_i ≤ 1 do not contribute to al: for large fixed j the zeros in Lz with tt_i ≤ 1 have crossed 1, so P(h_B-j) is the contribution e^j sum_{i not in Lz}tt_i.

With u = k-J_z: a_k = cf e^{h_Bu}b_n(u), cf = prod_{Lz}T_i, where b_n is the interpolation of the coefficients of Phi_n, and b_n -> b_oo (the function b of Corollary Z for Phi) locally uniformly in u.

*Proof of this convergence.* We need an integrable majorant on the ray Xh = -e^t, t ≥ C(B), up to the end point of the path. Put h = h_B-t.
- By the argument of (33.2) the zeros with t_i = T_ie^{-h} ≤ 1 contribute to log abs(Phi_n) at most the real part of their sum at the angle 3 pi/4, that is ≤ -(0.7-Ceps1)P(h).
- Zeros outside Lz with t_i > 1 contribute at most sum log(1+t_i) ≤ sum(log t_i+1); by (32.7) at most e^2q(h+j+1) ≤ Ceps1P(h+j+1) ≤ Ceps1 2^{-j}P(h) of them have l_i in [h+j,h+j+1], so this is ≤ Ceps1P(h)sum_j(j+2)2^{-j} ≤ Ceps1P(h).
- Zeros in Lz contribute at most sum 1/(tt_i abs(Xh)) ≤ C(B).

So log abs(Phi_n) ≤ -cP(h)+C(B), and by (32.7) P(h) ≥ c 2^tB. Hence the integrand is ≤ C_ue^{-c abs(Xh)^a}, a = log 2, uniformly for bounded u (for the last bounded stretch, h < 0, the exponent decreases further). This is integrable, and dominated convergence applies.

As abs(1+Te^{i th}) ≥ max(1,T):

**(34.2)** e^{Lam_p(i th)} = abs(f(e^{i th}))^p ≥ cf^p (here Lam_p is taken with K in place of phi, and A accordingly).

*Choice of B'.* All this holds for every larger constant B' in place of B: h_{B'} ≤ h_B, h_B-h_{B'} ≤ C(B,B') by (32.7), and the zeros with l_i in [h_B/2+1,h_{B'}] (with the h_B of the first B) are among those counted before, so they are at most C3'(B); the zeros with smaller l_i have tt_i ≤ C(B,B')e^{-h_B/2} -> 0. Take B' ≥ 3B0, B' ≥ 4B (then h_{B'}+1 ≤ h_B ≤ h0 by (32.1)), so large that c2B' ≥ 8(C3'(B)+1), and write B for B' from now on; C3' is still the old number.

*Reg_+* is bounded by Gam, sigma_h for h ≤ h_B, then, with u1 = phi'(sigma_h) at h = h_B (counted from J_z; the shift against J_h is ≤ C3'), by the horizontal segment from u1 to -1/2+i Im u1 (Re u1 ≤ -c2B/2+C3' < -1/2), then by the vertical segment down to -1/2, and by the conjugates.

b ≠ 0 in Reg_+. For abs(u) > 3B this is Lemma N3.1. The points with abs(u) ≤ 3B and Re u < -1/2 lie on or above the horizontal segment (or its conjugate), so abs(u) ≥ Im u1 ≥ (1-Ceps1)B cos c2 ≥ B/2, and they lie to the right of the curve phi'(sigma_h), h ≤ h_B+1, because Im phi'(sigma_h) decreases in h and is Im u1 at h = h_B. The image under phi' of the part sg = -h_B-1, 0 ≤ tau ≤ pi/2+c2, has a modulus (counted from J_h) ≤ (1/e+Ceps1)B < Im u1. As phi' is injective on -h_B-1 ≤ sg ≤ 2, 0 ≤ tau ≤ pi/2+c2 (Lemma N3.1; h_B+1 ≤ h0+1, and P(h) ≥ B/e ≥ B0 there), these points are values of phi' at points of this set, and Lemma N3.1 applies again. (Here h_B belongs to the new B, and e is Euler's number.) In {Re u ≥ -1/2, abs(u) ≤ 3B} b ≠ 0 by Corollary Z and the uniform convergence b_n -> b_oo, for large n.

On the last two segments abs(a^p/sin pi u) ≤ C_Bcf^pe^{ph_B Re u} ≤ C_Bcf^pe^{-ph_B/2}, where a(u) = cf e^{h_Bu}b_n(u), and the terms with u ≤ -1 are ≤ C_Bcf^psum_{j≥1}(e^{-h_Bj})^p (the coefficients of Phi_n are bounded, as Phi_n is bounded on abs(Xh) = 1). By (34.1), (34.2) all this is ≤ C_Be^{-h_B/2}A = o(A). With Section 33 this proves Theorem N3 in Case N3a.

## 35. Case N3b

W -> oo, h0 -> oo, q(h0) ≥ eps0W; constants may depend on eps0. All of V(sg), abs(phi''(sg+i tau)) for 0 ≤ tau ≤ pi/2, and P+N at sg in [-h0-C',-h0+1] are between c(C')W and C(C')W; Q(-h) ≥ cq(h0) ≥ ceps0W for abs(h-h0) ≤ 1. By (32.4), with g0 := c eps0:

**(35.1)** Lam_2(-h0+i pi/2) ≤ Lam_2(i pi/2)-g0h0W.

On Im s = pi/2 Re phi'(t+i pi/2) increases with t (derivative Q(t) > 0). Let x_c be the smallest half-integer ≥ Re phi'(-h0+i pi/2) and s_c = t_c+i pi/2 the point with Re phi' = x_c; 0 ≤ t_c+h0 ≤ C/(eps0W).

For x ≥ x_c and 0 ≤ tau < pi/2 let s(tau;x) = sg(tau;x)+i tau be the curve Re phi' = x (NEAR_TWO_2.md, (21.4)): abs(d sg/d tau) ≤ tan tau, d sg/d tau = I/R, R ≥ c(Q(sg)+e'V(sg)), e' = pi/2-tau (NEAR_TWO_2.md, (21.1)); Im phi' increases along it. Let t_x be the point with Re phi'(t_x+i pi/2) = x, **t_x := oo if there is none** (Re phi' may stay bounded on Im s = pi/2). As x ≥ x_c, t_x ≥ t_c ≥ -h0.

**Lemma N3.2.** There is e1 = e1(eps0) > 0 such that points u = x+iy, x ≥ x_c, y ≥ 0, with saddle s = sg+i tau, sg < -h0-1, have e' ≥ e1, and there b(u) = e^{phi-us}(2 pi phi'')^{-1/2}(1+O(W^{-1/2})).

Proof. *Depth.* liminf sg(tau;x) ≥ -h0 as tau -> pi/2: a limit point t < -h0 would give Re phi'(t+i pi/2) = x ≥ x_c ≥ Re phi'(-h0+i pi/2), against strict monotonicity; and t = -oo is excluded for the same reason, as Re K'(t+i pi/2) decreases to 0 for t -> -oo, while Re K' = x+J_h ≥ Re K'(-h0+i pi/2) > 0 on the curve. So to reach sg < -h0-1 the curve crosses [-h0-1,-h0], where abs(I/R) ≤ CW/(ceps0W+ce'W) ≤ C/(eps0+e'). This takes a tau-interval of length at least e1 := ceps0, so e' ≥ e1 where sg < -h0-1. From e' = e1 on sg changes by at most log(1/sin e1). Hence

**(35.2)** -h0-C(eps0) ≤ sg < -h0-1, V(sg) is between cW and CW with constants depending on eps0, and y ≤ V(sg)/2 ≤ C(eps0)W.

*Stopping point.* t_v := min(t_x,-h0+C4) with C4 = C4(eps0) chosen below, s_v := t_v+i pi/2, u_v := phi'(s_v) = x_v+iy_v. For large n -h0 ≤ t_v ≤ 2, so the paths of Lemma N3.1 exist at s_v. Then

**(35.3)** x_v ≤ x and y_v ≥ y.

The first holds as t_v ≤ t_x. If t_v = t_x, y_v is the limit of Im phi' along the curve as tau -> pi/2, so y_v ≥ y. If t_v = -h0+C4, then y_v = V(t_v)/2 ≥ cP(h0-C4) ≥ c2^{C4}W by (32.7), and this is ≥ y by (35.2) for C4 large.

*Vertical part,* from s to sg ± i pi/2. The derivative of the exponent Re[phi(s')-us'] in Im s' is y-Im phi'(s'), zero at s' = s; Im phi' increases in Im s' on abs(Im s') ≤ pi/2; the second derivative is -R(s') ≤ -ce1W for abs(Im s') ≤ pi/2-e1/2. So the exponent (relative to s) is ≤ -ce1W(Im s'-tau)^2 near tau and ≤ -c(e1)W at both ends. abs(arg phi''(s)) ≤ tau ≤ pi/2-e1, so Laplace's method gives the main term with the relative error C(e1)W^{-1/2}.

*Horizontal part,* on Im s' = ±pi/2 from sg to t_v (sg < -h0-1 < t_v). The slope of the exponent is Re phi'(t ± i pi/2)-x ≤ 0 for t ≤ t_v ≤ t_x. So the exponent stays ≤ -c(e1)W, and the length is ≤ C4+C(eps0): a contribution O(e^{-cW}) relatively.

*Upper end part:* the up path of Lemma N3.1 with base point s_v. There Re(s'-s_v) ≥ 0, Im(s'-s_v) ≥ 0, and the exponent for u, counted from s_v, is that for u_v plus

&emsp;Re[(u_v-u)(s'-s_v)] = (x_v-x)Re(s'-s_v)-(y_v-y)Im(s'-s_v) ≤ 0.

*Lower end part:* the conjugate path with base point conj s_v, where Re(s'-conj s_v) ≥ 0 ≥ Im(s'-conj s_v); the exponent is that for conj u_v plus

&emsp;Re[(conj u_v-u)(s'-conj s_v)] = (x_v-x)Re(s'-conj s_v)+(y_v+y)Im(s'-conj s_v) ≤ 0.

By Lemma N3.1 the exponents for u_v, conj u_v are ≤ 0 along these paths, and on the long line Im s' = ±pi they decrease with slope ≤ -cP, so the integrals of their exponentials are ≤ C. With the start value -c(e1)W both parts are O(e^{-cW}) relatively. No length of the order of h0 enters. ∎

*Reg_+* is bounded by Gam, sigma_h (h ≤ -t_c ≤ h0), the segment t_c+i(pi/2+del), c2 ≥ del ≥ 0, the vertical u-line Re u = x_c from phi'(s_c) down to the real axis, and the conjugates. The images of sigma_h and of the segment lie in x ≤ x_c: from Im s = pi/2 upwards x falls by int I ≥ (c2/2)P(h) at the height c2, while Re phi'(-h+i pi/2)-x_c ≤ int_h^{h0}Q(-h')dh' ≤ Ceps1P(h) by (32.7). So they do not cross the vertical line. Points of Reg_+ with x < x_c or with a saddle above Im s = pi/2 belong to Lemma N3.1; the others are phi'(s(tau;x)), x ≥ x_c, with sg ≥ -h0-1 (Lemma N3.1) or sg < -h0-1 (Lemma N3.2). So b ≠ 0 in Reg_+.

*Sizes.* Gam, sigma_h: Section 33. On the segment (35.1), (32.4) and the estimate of dLam_2/d del in the proof of (33.3) (Lam_2 does not increase with del) give Lam_2 ≤ Lam_2(i pi/2)-g0h0W, with a smaller g0 (its abscissa is t_c instead of -h0; as t_c+h0 ≤ C/(eps0W), this changes Lam_2 by ≤ Ch0). On the line x is constant and dLam_2/dy = 2 tau-pi, so Lam_2 ≤ Lam_2(i pi/2)-g0h0W+CW. On both y ≤ y0-cP(0) (y ≤ CW there, y0 = V/2 ≥ P(0)/2, and P(0) ≥ 2^{h0-2}W), so the bracket in (32.5) is ≤ 0. The terms left of x_c are at most of the order of the bottom value e^{CW-g0h0W} (geometric series). With P(0) ≤ e^{h0}W everything is, relative to e^{Lam_p(i th)}, ≤ e^{CW-g0h0W}, and relative to A ≤ e^{CW-g0h0W}(e^{h0}W)^C = o(1), as W, h0 -> oo. This proves Theorem N3 in Case N3b.

## 36. Case N3c: normal form and two lemmas

### 36.1 The normal form

Classify the zeros at h = h0. N(h0) < P(h0) (for h0 = 0 by one-sidedness), N(h0) ≥ (eps1/2)W. Let s_b := h0+(1/2)log(P(h0)/N(h0)), 0 < s_b-h0 ≤ C(eps1), w := 2(P(h0)N(h0))^{1/2} ≥ c(eps1)W, sc = s+s_b:

**(36.1)** phi = w cosh sc+Lr, Lr = sum_{right}[log(1+te^{sc})-te^{sc}]+sum_{left}[log(1+ta e^{-sc})-ta e^{-sc}], t, ta ≤ C(eps1), qc := sum t^2+sum ta^2 ≤ C(eps1)q(h0) = o(w).

Here "right" stands for the zeros with t_i ≤ 1 at h0 and "left" for the others, with t = T_ie^{-s_b} and ta = e^{s_b}/T_i.

Put **rho = w^{-1/3}+qc/w -> 0, Nu = w rho^3 ≥ 1, sig = s_b/rho.**

*sig -> oo:* this is clear if s_b ≥ c. If s_b -> 0, then h0 = 0 (for h0 > 0, N(h0) ≤ eps1P(h0) and so s_b ≥ (1/2)log(1/eps1) ≥ 1), and w sinh s_b = P(0)-N(0) = G+O(Q), which is of larger order than Q+V^{2/3} ≥ c(qc+w^{2/3}) = cw rho.

Let s_t = -s_b+i pi/2 and s = s_t+de, de = de1+i de2. Let Dc := C(eps1)+12. For abs(Re sc) ≤ Dc, abs(Im s) ≤ 3pi/4: abs(Lr^{(j)}) ≤ Cqc (0 ≤ j ≤ 4), and for abs(Im s) > 3 pi/4 Re Lr ≤ Cqc. phi'' = i w sinh de+O(qc). So for abs(de) ≥ K0rho, abs(de) ≤ c: abs(phi'') = w abs(de)(1+O(1/K0))(1+O(abs(de)^2)), since qc ≤ w rho. Constants below depend on eps1 (absolute); K0 is a large absolute constant (NEAR_TWO_1.md, Section 13, Part 3, item 5).

If h0 > 0, then s_b-h0 ≥ 1, Lemma N3.1 and (33.3), (33.4) hold for sg ≥ -h0-1, and there all sizes are expressed by P(h); the contour uses the normal form only for sg ≤ -h0-1/2; Lemmas N3.3 and N3.5 use it for Re sc ≤ Dc. If h0 = 0 then s_b ≤ C(eps1), and the normal form covers all that is needed (sg ≤ 2).

b_+ = b has the end point eta = 8; b_- is defined in the same way with the end point -s_b-6. By reversal every statement on b_+ gives one on b_- with de1 -> -de1.

### 36.2 The saddle formula near the left tip

**Lemma N3.3.** Let c4 = tan 12 deg, c7 = tan 8 deg, c9 small. Let 0 ≤ tau ≤ pi/2+c2, abs(de) ≥ K0rho, Re sc ≤ Dc, sg ≤ 2, and: if de2 > 0 then de1 ≥ de2/c4; if de2 ≤ 0 then de1 ≥ -c7min(abs(de2),c9). Then

&emsp;b_+(phi'(s)) = e^{phi-phi's}(2 pi phi'')^{-1/2}(1+er), abs(er) ≤ C(w de_m^3)^{-1/2}, de_m = min(abs(de),1); so abs(er) ≤ CK0^{-3/2} ≤ 1/2.

(The condition sg ≤ 2 keeps the path below to the left of the end point eta = 8. For b_- the reversed condition is Re sc ≥ -2, as its end point is Re sc = -6.)

Proof. We use the paths of Lemma N3.1. The exponent is wGx(x') plus the part from Lr, Gx = i sinh de(cosh x'-1)+i cosh de(sinh x'-x').

(i) *abs(de) ≤ c8 (small):* arg(i sinh de) = 90 degrees+al up to O(c8^2), al = arg de in [-98,12] degrees.  
*Up* (x' = r e^{52.5i deg} to Im x' = 2, then right to Re x' = 4): arg(cosh x'-1) stays in [104,136] degrees on both parts, so the first term has its argument in [96,238]; arg(sinh x'-x') stays in [120,176], so the second one has its argument in [210,266] up to O(c8^2). Hence Re Gx ≤ -c(abs(de)abs(x')^2+abs(x')^3) on both parts.  
*The two ranges.* cosh x'-1 = 2 sinh^2(x'/2), and with x'/2 = p1+i q1 the argument of sinh(x'/2) is arctan(tan q1/tanh p1). It increases on the ray (where q1 = c'p1, and the logarithmic derivative 2c'/sin(2c'p1)-2/sinh(2p1) is positive, since the first term is ≥ 1/p1 and the second one ≤ 1/p1) from 52.5 to less than 68 degrees, and on the line q1 = 1 it decreases to more than 58 degrees; twice this is in [104,136]. On the ray sinh x'-x' = (x'^3/6)(1+x'^2/20+x'^4/840+..), where x'^3 has the argument 157.5 degrees and the bracket, for y1 = abs(x')^2 ≤ 6.4, has the argument arctan of a quotient that increases with y1, with a value below 18.5 degrees at the end; so arg(sinh x'-x') is in [157,176]. On the line x' = a+2i, a from 1.53.. to 4, it is 180 degrees minus arctan((cosh a sin 2-2)/(a-sinh a cos 2)). The derivative of this quotient has the sign of sin 2(a sinh a-cosh a)+sin 2 cos 2+2-2cos 2 cosh a > 0, so the argument decreases, to more than 123 degrees at a = 4.  
*Down* (x' = r e^{255i deg}, r ≤ 1/2): arg(cosh x'-1) is within 2 degrees of 150, and the sum is in [140,254] (90+al+150 with al in [-98,12], and 2 degrees of tolerance); arg i(sinh x'-x') is within 2 degrees of 135. The same bound follows.

(ii) *abs(de) ≥ c8:* let first sc be in the closed first quadrant strip 0 ≤ Re sc, 0 ≤ Im sc ≤ pi/2. Then cosh sc and sinh sc are in the closed first quadrant, and abs(cosh sc) ≥ c(c8)cosh(Re sc).  
*Up:* cosh x'-1 and sinh x'-x' lie in the open second quadrant, so Re Gx ≤ -c abs(x')^2cosh(Re sc).  
*Down* (x' = re^{255i deg}, r ≤ 1/2): arg(cosh x'-1) within 2 degrees of 150 gives  
&emsp;Re[cosh sc(cosh x'-1)] ≤ -(r^2/2)(0.84 Re cosh sc+0.46 Im cosh sc);  
sinh x'-x' has its argument within 1 degree of 45 and modulus ≤ 0.17r^3, so Re[sinh sc(sinh x'-x')] ≤ 0.13r^3 Re sinh sc ≤ 0.07r^2 Re cosh sc, as Re sinh sc ≤ Re cosh sc. Together this is ≤ -cr^2cosh(Re sc).  
These constants are uniform in Re sc ≥ 0: after division by cosh(Re sc) the coefficients cosh sc, sinh sc stay in a compact set (both tend to e^{i tau} as Re sc -> oo). So the bounds persist in the slightly larger region of the Lemma if c2, c9 are small against c8, independently of Dc. (For abs(de) ≤ c2/c4 the condition is that of (i); c2/c4 ≤ c8.)

*Rest of the paths.* On all these parts we follow wGx(x') and add the part from Lr at the end: for abs(Re x') ≤ 4 it is Re[Lr(s')-Lr(s)-Lr'(s)x'] ≤ Cqc, also for abs(Im s') > 3pi/4, by the upper bound Re Lr ≤ Cqc of 36.1. The derivatives below are those of wGx. From Re x' = 4 up to Im s' = pi: the value is ≤ -12 cosh(Re sc)w before, and the rise is ≤ (pi-2)y. If Im s' = pi is reached first: right on it, with slope -w sinh(Re sc')-w Re sinh sc < 0, sc' = s'+s_b. Then to eta by (33.2): on Im s' = 3 pi/4 Re phi'' = w cosh(Re sc')cos(3 pi/4)+O(qc) < 0, and further right P dominates as in Lemma N3.1. 
*After the down ray.* At r = 1/2 the values of cosh x'-1 and sinh x'-x' given in the proof of Lemma N1.1 yield, for Re sc ≥ 0 and tau ≤ pi/2, Re Gx ≤ -cosh(Re sc)(0.092 cos tau+0.0146 sin tau) ≤ -0.0146; in the region of the Lemma this holds with an error C(c2+c9)cosh(Re sc). Then the path goes down with Re sc' = Re sc-0.1294.., and the derivative of wGx in Im s' is w cosh(Re sc)sin tau-w cosh(Re sc')sin(Im s'). For Im s' ≤ 0 it is ≥ 0. For 0 ≤ Im s' ≤ tau-0.48 we have cosh(Re sc') ≤ 1.01 cosh(Re sc) and sin(Im s') ≤ 0.89 sin tau (c2, c9 small), so again it is ≥ 0. So wGx does not increase on the way down. Then right on Im s' = -pi: the derivative of wGx is -w sinh(Re sc')-w Re sinh sc, and it is positive only near or left of Re sc' = 0, so the rise is ≤ w(cosh(0.1295)-1)+C(c2+c9)w < 0.0085w+C(c2+c9)w. Together the exponent stays ≤ -0.006w+C(c2+c9)w+Cqc ≤ -0.005w, as qc = o(w).

*The part Lr* changes the exponent by ≤ C(eps1)qc min(abs(x')^2,1) ≤ (C(eps1)/K0)w de_m min(abs(x')^2,1), which is absorbed for K0 large (Dc enters only here). Near x' = 0 the exponent is phi''x'^2/2+O(w cosh(Re sc)abs(x')^3). ∎

### 36.3 The difference of the two interpolations

**Lemma N3.4.** For s = s_t+de, de2 = -e', de1 in [-c7min(e',c9),0], 0 ≤ tau ≤ pi/2, e' ≥ K0rho, u = phi'(s): with x_t = Re phi'(s_t)

&emsp;abs(b_+(u))abs(b_+(u)-b_-(u))e^{-pi y} ≤ C(we')^{-1}exp(Lam_2(s_t)+2s_b(x-x_t)+Cqc e'^2).

(This is the bound for the integrand on a cut for kap = 0.)

Proof. b_+-b_- is, up to signs, (2 pi)^{-1} times the integrals of e^{phi-us'} over Im s' = ±pi from -s_b-6 to eta. e^{phi} is the same on both lines, so the lower one is e^{-2 pi y} times the upper one in absolute value. Deform the upper one: a horizontal line s' = s_r+x', x' in [-X1,X1], X1 = 3, where s_r := -2s_b+i pi-s (so s_r+s_b = i pi-sc), then up to Im s' = pi at both ends, then along Im s' = pi.

On the line w cosh sc'-w sinh sc x' = -w cosh sc-w{cosh sc(cosh x'-1)-sinh sc(sinh x'-x')}, sc' = s'+s_b, and  
&emsp;Re{..} = cos tau[cosh(Re sc)(cosh x'-1)-sinh(Re sc)(sinh x'-x')] ≥ c cos tau(cosh x'-1), cos tau = sin e',  
as abs(Re sc) is small here. So the exponent of the product b_+(u)e^{-us'+phi(s')}e^{-pi y} is at most

&emsp;Re[phi(s)+phi(s_r)]-Re[u(s+s_r)]-pi y-cw sin e'(cosh x'-1)+Rx(x'), Rx(x') = Re[Lr(s_r+x')-Lr(s_r)-Lr'(s)x'],

and s+s_r = -2s_b+i pi gives -Re[u(s+s_r)] = 2s_bx+pi y, and w cosh sc+w cosh(s_r+s_b) = 0.

*The part from Lr, e' ≤ pi/4* (then Im s_r = pi/2+e' ≤ 3pi/4): Lr'(s_r)-Lr'(s) = O(qc abs(de)), because it vanishes at de = 0 (s_r = s there). For abs(x') ≤ 1  
&emsp;Rx ≤ Cqc(e'abs(x')+abs(x')^2) ≤ (c/2)we'abs(x')^2+C(qc^2/w)e' (for K0 large), and (qc^2/w)e' ≤ qc rho e' ≤ Cqc e'^2;  
for 1 ≤ abs(x') ≤ X1 Rx ≤ Cqc ≤ (C/K0)we', absorbed.  
For one zero (either group, sign ±) Lr(s)+Lr(s_r) is log(1-t^2 ± 2it ze) minus (± 2it ze), ze = cosh de, as e^{sc}-e^{-sc} = 2i cosh de. At ze = 1 the modulus of the first argument is 1+t^2, and this value is 2 Re Lr(s_t). The derivative in ze is O(t^2) for abs(de) ≤ c, and abs(ze-1) ≤ C abs(de)^2; for c ≤ e' ≤ pi/4 both terms are O(t^2). So Re[Lr(s)+Lr(s_r)] ≤ 2 Re Lr(s_t)+Cqc e'^2.

*The part from Lr, e' ≥ pi/4.* Now Im s_r ≥ 3pi/4, where a factor 1+te^{sc'} may vanish and Lr'(s_r) may be infinite; so Lr(s_r) is not split off. The whole part is Re[Lr(s)+Lr(s_r+x')-Lr'(s)x']. Here abs(Lr(s)), abs(Lr'(s)) ≤ Cqc (Im s ≤ pi/4), Re Lr(s_r+x') ≤ Cqc for abs(x') ≤ X1 by the upper bound log abs(1+z) ≤ Re z+abs(z)^2/2, and 2 Re Lr(s_t) ≥ -Cqc. So

**(36.2)** the part from Lr is ≤ 2 Re Lr(s_t)+Cqc ≤ 2 Re Lr(s_t)+C'qc e'^2, uniformly for abs(x') ≤ X1.

In both cases 2 Re phi(s_t)+2s_bx_t = Lam_2(s_t).

*Vertical ends:* s' = s_r ± X1+i vv, 0 ≤ vv ≤ tau. The part with w changes from vv = 0 by y vv-w cosh(X2)(cos(tau-vv)-cos tau), X2 = Re(s_r+s_b) ± X1, cosh X2 ≥ cosh(X1-1). The function cos(tau-vv)-cos tau is concave in vv on [0,tau], zero at 0, and 1-cos tau = sin tau tan(tau/2) ≥ (tau/2)sin tau at vv = tau, so it is ≥ (vv/2)sin tau. As y = w cosh(Re sc)sin tau+O(qc), the change is ≤ Cqc vv, because cosh(X1-1) = cosh 2 > 2cosh 1 ≥ 2cosh(Re sc). The vertical ends lie between the end points -s_b-6 and eta, as X1 < 5. The part from Lr is bounded there by its upper bound, with an error ≤ Cqc. At x' = ±X1 the exponent is already ≤ -cw sin e'(cosh X1-1), and Cqc ≤ (C/K0)we' is absorbed. *Im s' = pi:* then (33.2), on the left by reversal.

The Gaussian integral over x' gives (we')^{-1/2}, and abs(b_+) gives the other (we')^{-1/2} by Lemma N3.3. ∎

### 36.4 Injectivity

**Lemma N3.5.** Let Dom be the set of all s = s_t+de with 0 ≤ tau ≤ pi/2+c2, sg ≤ 2 and abs(de) ≥ K0rho that satisfy the conditions of Lemma N3.3 on de: de1 ≥ de2/c4 if de2 > 0, de1 ≥ -c7min(abs(de2),c9) if de2 ≤ 0. Then phi' is injective on Dom. By reversal the same holds on the reversed set, which is used for b_-.

Proof. In this proof s = s_t+de and s' = s_t+de' are two points of Dom, and sg' = Re s'. In Dom the argument of de is in [-98,12] degrees. This is a sector of opening 110 degrees, so for two points of Dom abs(de+de') ≥ cos(55 deg)(abs(de)+abs(de')) ≥ K0rho.

*Both points with Re sc ≤ Dc.* phi' = w sinh sc+Lr' = i w cosh de+Lr', and the segment between the two points stays in the region where abs(Lr'') ≤ Cqc. So phi'(s) = phi'(s') implies  
&emsp;2w abs(sinh((de+de')/2))abs(sinh((de-de')/2)) ≤ Cqc abs(de-de').  
As abs(Im(de-de')) ≤ pi/2+c2, the second factor is ≥ c abs(de-de'). The imaginary part of (de+de')/2 is in [-pi/2,c2], so the first factor is ≥ c min(abs(de+de'),1) ≥ cK0rho. If de ≠ de', we get cK0w rho ≤ Cqc ≤ Cw rho, which is false for K0 large.

*Otherwise* h0 > 0, as for h0 = 0 we have Re sc ≤ 2+s_b ≤ Dc. One point, say s, has sg > -h0+10. If sg' ≥ -h0-1, both points are in the range of Lemma N3.1. If sg' < -h0-1, count both values from J_{h0}. Then abs(phi'(s')) ≤ w cosh(s_b-h0)+Cqc = P(h0)+N(h0)+Cqc ≤ 3W. On the other hand h0 > 8, and by (32.7) P(h) ≥ 2^5W at the radius h = -sg (for h < 0 only o(P(0)) zeros have crossed 1), the shift from J_h to J_{h0} is ≤ Ceps1P(h), and abs(phi'(s)) ≥ P(h)/2 ≥ 2^4W. So the two values differ. ∎

## 37. Case N3c with kap ≤ c10s_b

(If h0 > 0 this holds for large n, as s_b ≥ 1 and kap -> 0.) Put **Pz := P(0) if h0 > 0, Pz := w sinh s_b if h0 = 0.** This is the size of abs(phi''(i th)): for h0 > 0 by Lemma N3.1, for h0 = 0 by the normal form (e_kap ≤ c10s_b, qc ≤ w rho = ws_b/sig; here s_b ≤ C(eps1)). For h0 > 0 only 2^{h0-2}W ≤ P(0) ≤ e^{h0}W is known, and only this is used. In both cases Pz ≤ Cws_be^{s_b}.

### 37.1 The pieces of the contour (upper half; s-coordinates)

**Piece 1.** *h0 > 0:* Gam and the main term as in Section 33 (Lam_p ≤ Lam_p(i th)-cP(0)r^2, cubic error P(0)^{-1/2}).  
*h0 = 0:* Gam from the real point s = th to i th and on to the point with de2 = min(c2,c4de1), with Lemma N3.3. Im phi'' = w sinh(de1)cos(de2)+O(qc) ≥ cw sinh s_b while de1 ≥ s_b/2 and cos de2 ≥ c. By (32.2) Lam_p ≤ Lam_p(i th)-cPz r^2 for abs(r) ≤ cs_b, and it decreases beyond on the right (near the real end, where cos de2 -> 0, the error r qc is absorbed by the loss already present). The cubic error is w cosh(s_b)Pz^{-3/2} ≤ C(ws_b^3)^{-1/2} ≤ Csig^{-3/2} -> 0 (ws_b^3 = sig^3w rho^3 ≥ sig^3). The part de1 < s_b/2 is not reached.  
So Piece 1, with its conjugate, gives 2A[cos(pi Psi)+o(1)].

**Piece 2.** *h0 > 0:* first sigma_h, c2+e_kap ≤ h ≤ h0+1/2, with (33.3), (33.4). Then (h0 > 0), or from the start (h0 = 0): s = s_t+de1+i min(c2,c4de1), de1 decreasing until abs(de) = K0rho. Here h = s_b-de1. Integrate (32.4) in del from 0 to de2: I ≥ cw sinh de1, and R ≤ Cqc above Im s = pi/2, so the term with del R contributes ≤ Cqc de2^2 ≤ (C/K0)w de1 h de2 (qc ≤ w rho ≤ (C/K0)w de1, and h ≥ de2, which holds at the end of Gam, where de2 = h-e_kap, and afterwards, as h grows and de2 decreases). Hence  
&emsp;Lam_2 ≤ Lam_2(i pi/2)-cw sinh(de1)h de2.

**Piece 3.** A path near the tip from de_A = K0rho e^{12i deg} to de_B = K0rho e^{-98i deg}; see Section 38.

**Piece 4,** the cut: de = -c7min(e',c9)-ie', e' from K0rho to pi/2; right of it we use b_+, left of it b_-.

**Piece 5,** the top of Reg_-: de = K0rho e^{i al}, al from -98 to -130 degrees, then de = re^{-130i deg} until de2 = -pi/2 (real s); here b_- is used, with Lemma N3.3 by reversal (the reversed angles are -82 to -50 degrees).

### 37.2 The bracket in (32.5) is ≤ 0 on Pieces 2, 3, 5 and at de_B

*h0 > 0:* on Im s = pi/2 y falls by int I dh ≥ c min(h,1)P(0) from h = 0 to h ≤ h0+1/2 (I = P(h)(1+O(eps1)), P(h) ≥ e^{-h}P(0)), and it keeps falling further left as long as de1 ≥ K0rho. At height de2 > 0 y changes by at most Cqc de2 (in the range of Lemma N3.1: Ceps1c2P(h)), and on 3, 4, 5 it exceeds its value at s_t by at most C(K0)w rho^2. Both are o(w), and w ≤ CP(0). So y0-y ≥ cP(0) on all these pieces (c depends on c2), while kap(Q+kap V) ≤ C kap P(0) = o(P(0)).

*h0 = 0* (s_b ≤ C(eps1), V ≤ C(eps1)w): on Piece 2  
&emsp;y0-y ≥ w(cosh s_b-cosh de1)+w cosh de1(1-cos de2)-Cqc(h+de2) ≥ cws_bh, h ≥ cs_b (c depends on c2 and eps1), as qc ≤ ws_b/sig.  
On 3, 4, 5 y exceeds its value at s_t by at most C(K0)w rho^2 = C(K0)ws_b^2/sig^2: y = w cosh de1cos de2+O(qc abs(de))+const; on 4 it decreases; on 5 Re(de^2) = r^2cos 260 deg < 0 and cosh de1cos de2-1 ≤ -0.086r^2, which beats qc r for K0 large. So y0-y ≥ cws_b^2. And  
&emsp;kap(Q+kap V) ≤ c10s_b(C(eps1)ws_b/sig+c10s_bC(eps1)w) ≤ half of this divided by the constant C of (32.5), for c10 small (depending on eps1) and n large.

### 37.3 Piece 2, last part

Relative to A the integral (32.6) is ≤ C Pz^{(p-1)/2}int(w sinh de1)^{1-p/2}e^{-cw sinh(de1)h de2}abs(ds).

*de1 ≤ c:* h ≥ cs_b, the exponent is ≤ -cws_br^2, r = de1 ≥ cK0rho. With Pz ≤ Cws_be^{s_b} the piece is  
&emsp;≤ Ce^{Cs_b}(s_b/(K0rho))^{kap/2}(ws_b)^{1/2}int_{cK0rho}e^{-cws_br^2}dr ≤ Ce^{Cs_b}sig e^{-cK0^2sig Nu} -> 0,  
as ws_b rho^2 = sig Nu, and sig Nu ≥ s_bw^{1/3} (since sig Nu = s_bw rho^2 and rho ≥ w^{-1/3}) beats Cs_b.

*de1 ≥ c* (only if s_b ≥ c): h ≥ c(1+h0) (for h0 > 0 h ≥ h0+1/2; for h0 = 0 h ≥ cs_b ≥ c), so the exponent is ≤ -cw(1+h0), against Pz^C ≤ (we^{Cs_b})^C, s_b ≤ h0+C(eps1): o(A).

### 37.4 Piece 4

*Branches.* At the real end of the cut both logarithms of b_+, b_- are real, and along the cut both functions are e^{phi-us}(2 pi phi'')^{-1/2}(1+er) with abs(er) ≤ 1/2. So the logarithms differ by less than pi in imaginary part; they belong to the same branch. Hence abs(b_+^p-b_-^p) ≤ C max(abs(b_+),abs(b_-))^{1+kap}abs(b_+-b_-), and abs(b_-) ≤ C abs(b_+).

*Exponent for kap = 0.* x-x_t = Re[iw(cosh de-1)]+O(qc abs(de)) = -w sinh de1 sin de2+O(qc abs(de)) ≤ -c(c7c9)we'^2 for K0 large. By Lemma N3.4 the exponent is ≤ Lam_2(s_t)-cs_bwe'^2+Cqc e'^2 ≤ Lam_2(i pi/2)-(c/2)s_bwe'^2, as qc ≤ ws_b/sig.

*The factor abs(b)^{kap}.* Re[phi-us] has the differential -sg dx+tau dy along the cut, with sg < 0 and dy ≤ 0. For e' ≤ c9 also dx ≤ 0 (K0 large). For e' > c9 de1 is constant and dx/de' = -w sinh(c7c9)cos e'+O(qc), which can be positive only on an interval of length ≤ Cqc/w next to e' = pi/2; there -sg = s_b+c7c9, so -sg dx contributes at most C(1+s_b)qc^2/w to Re[phi-us]. In the exponent of abs(b)^{kap} this is multiplied by kap, and kap(1+s_b) ≤ Cs_b (kap ≤ c10s_b, and kap -> 0); so it is ≤ Cs_bqc^2/w = o(s_bw), which is absorbed by (c/2)s_bwe'^2, as e' ≥ c9. So up to this term Re[phi-us] is at most its value at de_B, where 2 Re[phi-us] = Lam_2+pi y. There Lam_2 ≤ Lam_2(i pi/2)+CK0^3w rho^3, and the part with y is covered by the bracket. The loss kap CK0^3Nu is ≤ (c/4)K0^2sig Nu for large n (kap -> 0, sig -> oo), which is absorbed at e' ≥ K0rho.

With abs(du) ≤ Cwe'de' the piece is, relative to A,  
&emsp;≤ Ce^{Cs_b}sig^{kap/2}(ws_b)^{1/2}int_{K0rho}e^{-cs_bwe'^2}de' ≤ Ce^{Cs_b}sig e^{-cK0^2sig Nu} -> 0.

### 37.5 Piece 5

phi-us = w(cosh sc-sc sinh sc)+s_bu+[Lr-Lr'sc]. The pure part of 2 Re[phi-us]-pi y, relative to s_t, is  
&emsp;2w Re i(sinh de-de cosh de) = (2/3)wr^3 sin(-390 deg)(1+..) ≤ -cwr^3 on the whole ray  
(de = re^{-130i deg}; sin(-390 deg) = -1/2; r ≤ (pi/2)/sin 50 deg < 2.06; at the real end sc = -a, a = 1.318.., and cosh a-a sinh a = -0.28 < 0). *Proof of this inequality.* Let F1(r) = Re i(sinh de-de cosh de), al0 = 50 deg and z1 = re^{i al0} = p1+i q1, so de = -z1. As d(sinh z-z cosh z) = -z sinh z dz, dF1/dr = -Im(e^{i al0}z1 sinh z1). For 0 < q1 ≤ pi/2 the argument of sinh z1 is arctan(tan q1/tanh p1), which increases with r from 50 to 90 degrees (as in the proof of Lemma N3.3 (i)), so the argument of e^{i al0}z1 sinh z1 increases from 150 to 190 degrees. Hence F1 first decreases and then increases, F1(0) = 0 and F1 = -0.28.. at the real end. So F1 < 0 on the whole ray, and F1/r^3, which tends to -1/6 for r -> 0, is ≤ -c.

The weight is 2s_b(x-x_t) ≤ -cs_bwr^2, and the part from Lr is O(qc r^2) ≤ (C/K0)wr^3. So Lam_2 ≤ Lam_2(s_t)-cwr^3-cs_bwr^2 on the ray. On the arc r = K0rho the first term may be +CK0^3Nu, which is absorbed by cs_bwr^2 = cK0^2sig Nu. The integral is then estimated as in 37.3. The terms left of the real end: geometric series.

## 38. The tip (Piece 3)

Let s_q be the point next to s_t on Im s = pi/2 at which Im phi'' = 0: abs(s_q-s_t) ≤ Crho (from Im phi'' = w sinh de1+O(qc)). Q_q := phi''(s_q) ≥ 0 is real, Q_q ≤ Cw rho. ka := Q_q/(w rho). With u = phi'(s_q)+w rho^2Ut, s' = s_q+rho xi:

**(38.1)** phi(s')-us' = phi(s_q)-us_q+Nu[ka xi^2/2+i xi^3/6-Ut xi]+O(w rho^4abs(xi)^4+qc rho^3abs(xi)^3).

**(38.2)** 2 Re[phi(s_q)-us_q]-pi y = Lam_2(s_q)+2 abs(Re s_q)w rho^2 Re Ut, and Lam_2(s_q) ≤ Lam_2(i pi/2)-2int_0^{abs(Re s_q)}hQ(-h)dh.

**(38.3)** y at the tip is Im phi'(s_t)+O(K0^2w rho^2): the bracket in (32.5) is ≤ 0, see 37.2.

### 38.1 Nu bounded

Pass to a subsequence with Nu -> Nu_0, ka -> ka0 ≥ 0. On the paths of Lemma N3.3 (angles 52.5 and 255 degrees, which are valleys of i xi^3) the convergence in (38.1) is dominated, uniformly for bounded Ut, so

&emsp;e^{-phi(s_q)+us_q}b_+/rho -> a_oo(Ut) = (1/2 pi i)int exp(Nu_0[ka0xi^2/2+i xi^3/6-Ut xi])d xi.

With xi = i ka0+xi1: a_oo(Ut) = e^{(linear in Ut)}(1/2 pi i)int exp(Nu_0[i xi1^3/6-(Ut-i ka0^2/2)xi1])d xi1 = const e^{(linear in Ut)}Ai(c'e^{-i pi/6}(Ut-i ka0^2/2)), c' = c'(Nu_0) > 0. So its zeros are only at

&emsp;Ut = i ka0^2/2+r_je^{210i deg}, r_j ≥ r_1(Nu_0) > 0.

*The path.* de_A, de_B correspond to Ut = ka xi+i xi^2/2+O(K0) (s_q and s_t differ by O(rho)): Ut_A = (K0^2/2)e^{114i deg}+O(K0), Ut_B = (K0^2/2)e^{-106i deg}+O(K0) = (K0^2/2)e^{254i deg}+O(K0). Path: horizontal from Ut_A to Re Ut = -c11, c11 < (1/2)r_1cos 30 deg, down to Im Ut = Im Ut_B, horizontal to Ut_B. For K0 large the ray of zeros meets neither horizontal segment (Im Ut_A > 0 is large; the direction of Ut_B, 254 degrees, is below the ray) and stays to the left of the vertical one. So b_+ ≠ 0 on the path and to the right of it near the tip, for large n.

*Size.* Re Ut ≤ -c11 on the path, so by (38.2) the integral of abs(b_+^p/sin pi u)abs(du) is ≤ C(K0)w rho^2rho^pe^{Lam_p(i th)}e^{-c11sig Nu}. (Here abs(Re s_q) ≥ s_b/2 and s_b w rho^2 = sig Nu.) Relative to A this is

&emsp;C(K0)(w^3rho^8s_b)^{1/2}sig^{kap/2}e^{-c11sig Nu}e^{Cs_b} ≤ C(K0)Nu^{3/2}sig e^{-c11sig Nu/2} -> 0

(w^3rho^8s_b = Nu^3 sig; for s_b > 1 the factor e^{Cs_b} from Pz ≤ Cws_be^{s_b} is beaten by sig Nu ≥ s_bw^{1/3}).

### 38.2 Nu -> oo

Then qc/w is of larger order than w^{-1/3}, rho = (qc/w)(1+o(1)), and ka is in [c,C]. Path: the image of the polygon xi: xi_A -> ka -> 0 -> -iK0/2 -> xi_B, where xi_A, xi_B belong to de_A, de_B. phi''/(w rho) = ka+i xi+o(1) takes values in the convex cone -12 < arg < 110 degrees, with modulus ≥ c, on the polygon and in the region to its right (abs(xi) ≤ CK0). For arg phi'' = be in this cone Re[phi''x'^2] ≤ -c abs(phi'')abs(x')^2 on both paths (105 degrees+be and 150 degrees+be lie strictly between 90 and 270 degrees), and the cubic term is good. So the formula of Lemma N3.3 holds there with the error CNu^{-1/2}, and b_+ ≠ 0.

*Injectivity.* Here Ut = ka xi+i xi^2/2+o(1) = (i/2)(xi-i ka)^2+i ka^2/2+o(1), with the o(1) also for the derivative, for abs(xi) ≤ 2K0. Seen from i ka, the polygon and the region to its right lie in a sector of opening < 120 degrees, at a distance ≥ c. So for two of its points abs((xi-i ka)+(xi'-i ka)) ≥ c, and Ut(xi) = Ut(xi') implies xi = xi', as in the proof of Lemma N3.5. If one of the points has abs(xi) ≥ 2K0, then abs(de+de') ≥ K0rho/2: for abs(xi') ≤ K0 this is clear, as s_q-s_t = O(rho), and for abs(xi') ≥ K0 both points lie in a sector of opening < 120 degrees seen from s_t. With this bound both parts of the proof of Lemma N3.5 apply (in the second part the point near the tip has sg' < -h0-1).

*Size.* By (38.2) and Q(-h) ≥ cQ_q for abs(h-abs(Re s_q)) ≤ 1: Lam_2(s_q) ≤ Lam_2(i pi/2)-cw rho s_b min(1,s_b), while Lam_2(s)-Lam_2(s_q) ≤ C(K0)(s_bw rho^2+w rho^3), which is smaller by the factor rho/min(1,s_b)+rho^2/(s_b min(1,s_b)) -> 0. The factor e^{-cNu sig^2} (s_b ≤ 1) or e^{-cw rho s_b} (s_b > 1; w rho ≥ w^{2/3}) beats C(K0)(Nu sig)^Ce^{Cs_b}.

### 38.3 Conclusion for kap ≤ c10s_b

All pieces except Piece 1 are o(A); b_+ ≠ 0 in Reg_+, b_- ≠ 0 in Reg_-. Indeed by Lemma N3.5 the images of Pieces 1, 2, 4 and of the arc abs(de) = K0rho, -98 ≤ arg de ≤ 12 degrees, form with the real axis a simple closed curve, and the points inside are values of phi' in Dom, where Lemma N3.3 (or N3.1) gives b_+ ≠ 0. Piece 3 changes this region only near the tip (it leaves the end points of the arc on the outer side, so the new boundary is simple too), where the statement was shown in 38.1 and 38.2. For b_- use reversal. So Theorem N3 holds if kap ≤ c10s_b.

## 39. Case N3c with kap ≥ c10s_b

Then s_b -> 0, h0 = 0, e_kap ≥ cs_b = c sig rho, so we_kap^3 ≥ c sig^3 -> oo, and qc = o(we_kap). On Im s = th, abs(sg) ≤ c: R ≥ cwe_kap, abs(phi''(i th)) ≤ C(we_kap+ws_b+qc) ≤ Cwe_kap.

*Contour.* Top of Reg_+: s = i th+g, -s_b ≤ g ≤ e_kap, then s = i th+e_kap+re^{-i pi/4} down to the real axis. Top of Reg_-: g from -s_b to -s_b-e_kap, then in the direction e^{-3 pi i/4} down to the real axis. Cut: s = -s_b+i tau, abs(tau) ≤ th. For b_+ all of this is in Lemma N3.3 (de2 = -e' ≤ -ce_kap, de1 ≥ 0, sc in the first quadrant), for b_- by reversal (de1 ≤ 0); at the cut both hold. All points have abs(Im s) ≤ th < pi/2, where Re phi'' > 0, so phi' is injective on this convex strip. The image curves are simple, and the points inside are values of phi' at points covered by Lemma N3.3 (for b_- by reversal; there Re sc ≥ -(e_kap+th) > -2, and for b_+ sg ≤ e_kap+th < 2). (abs(de) ≥ K0rho holds as e_kap/rho ≥ c sig -> oo.)

*Tops.* By (32.2) on Im s = th dLam_p/dg = -pgR, so Lam_p ≤ Lam_p(i th)-cwe_kap g^2. Laplace's method on both tops together (the two formulas are the same function up to 1+o(1)) has the cubic error w(we_kap)^{-3/2} = (we_kap^3)^{-1/2} -> 0. This is A e^{i pi Psi}(1+o(1)).  
After the turns  
&emsp;dLam_p/dr = -p{e_kap(R+I)/sqrt 2+rI} on the right, and -p{(s_b+e_kap)(R-I)/sqrt 2-rI} on the left.  
abs(I) = w abs(sinh de1)cos de2+O(qc), with I of the good sign up to O(qc), R ≥ cwe_kap always, and R ≥ cw where cos de2 ≤ 1/2. The error e_kapO(qc) = o(we_kap^2) is absorbed by e_kapR. The error rO(qc) = r o(we_kap) is absorbed by r abs(I) ≥ crwe_kap where cos de2 ≥ 1/2, and by e_kapR ≥ cwe_kap near the real end. So dLam_p/dr ≤ -cwe_kap^2, and these parts are ≤ C(we_kap)^{1/2}(we_kap^2)^{-1}e^{-cwe_kap^3}A = C(we_kap^3)^{-1/2}e^{-cwe_kap^3}A = o(A) (abs(phi'')^{-kap/2} is ≤ C(we_kap)^{-kap/2}).

*Cut.* At depth e' ≥ e_kap the integrand is ≤ C abs(b^{kap})abs(b_+(b_+-b_-))e^{-pi y}. By Lemma N3.4 the exponent for kap = 0 is ≤ Lam_2(s_t)+Cs_bqc e'+Cqc e'^2 (x-x_t = O(qc e')). Further Lam_2(i th) = Lam_2(i pi/2)+2int_0^{e_kap}e''R de'' ≥ Lam_2(s_t)+c1we_kap^3.

- *e' ≤ pi/4:* here Cqc e'^2 must be sharpened. At de1 = 0 one zero gives abs(1-t^2 ± 2it cos e') ≤ 1+t^2, and the subtracted term is imaginary, so Re[Lr(s)+Lr(s_r)] ≤ 2 Re Lr(s_t). The term C(qc^2/w)e' from Rx(x') is ≤ Cqc rho e' = o(1)we_kap^2e'.
- *e' ≥ pi/4:* use (36.2), with an extra Cqc = o(we_kap). It is absorbed by the term -c kap w(e'^2-e_kap^2) ≤ -cwe_kap below, as e_kap is comparable to kap.

Re[phi-us] decreases from i th along Im s = th to -s_b+i th (its differential is -sg R d sg+th I d sg, up to Cqc s_b), and down the cut it changes by int s_b dx-int tau abs(dy). Here int tau abs(dy) ≥ int tau R de'' ≥ cw(e'^2-e_kap^2), and dx = O(qc)de' gives a first part ≤ Cs_bqc e' = o(1)we_kap^2 (s_b ≤ Ce_kap, qc = o(we_kap)). The term o(1)we_kap^2e' is ≤ o(1)we_kap^3 for e' ≤ 2e_kap and ≤ o(1)kap w(e'^2-e_kap^2) for e' ≥ 2e_kap. So the total exponent relative to Lam_p(i th) is

&emsp;≤ -c1we_kap^3+o(1)we_kap^2e'+o(1)kap we_kap^2-c kap w(e'^2-e_kap^2) ≤ -(c1/2)we_kap^3-(c/2)kap w(e'^2-e_kap^2).

With abs(du) ≤ Cwe'de' and the factor (we')^{-1} the integral over e' is ≤ C(kap w)^{-1/2}e^{-cwe_kap^3} (use e'^2-e_kap^2 ≥ (e'-e_kap)^2), so relative to A it is ≤ C(we_kap)^{1/2}(kap w)^{-1/2}e^{-cwe_kap^3} ≤ Ce^{-cwe_kap^3} -> 0.

The terms outside the real ends: geometric series. So Theorem N3 holds if kap ≥ c10s_b. With Section 38.3 this is Case N3c, and with Sections 34 and 35 Theorem N3 is proved. ∎
