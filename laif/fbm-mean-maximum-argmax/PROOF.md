# Mean maximum of fractional Brownian motion: an exact identity and where the formula 1/(H sqrt(2 pi)) is strictly too large

Labels: PROVED (by hand), COMPUTER-ASSISTED (exact integer and ball arithmetic, plus proof), NUMERICAL, OPEN. Numbers in brackets refer to the list in README.md.

**Notation.** B = B_H is fractional Brownian motion on [0,1]: centred Gaussian, B_0=0, Var(B_t-B_s)=|t-s|^{2H}, 0<H<1. f(H)=E max_{[0,1]} B, F(H)=sqrt(2 pi) H f(H).
The formula proposed in [1] is F=1. The bridge is B conditioned on B_1=0; argmax = time at which the maximum is taken. N(0,v): centred normal law with variance v. e in Section 1 is a smoothing width, in Section 2 it is H-1/2.
**Known tools used.** Gaussian integration by parts, Cameron-Martin shifts, the comparison inequality of Sudakov and Fernique, the Borell-TIS concentration inequality, and the description of the Brownian bridge seen from its maximum as a normalised excursion (Vervaat, Ann. Probab. 7, 143 (1979)). The Gaussian tools are in Adler and Taylor, Random Fields and Geometry (Springer, 2007), Chapters 2 and 14, and Bogachev, Gaussian Measures (AMS, 1998).

## 1. The identity
**Theorem 1 (PROVED).** Let tau be the argmax on [0,1] of the fBm bridge (B conditioned on B_1=0). Then
    f(H) = sqrt(2/pi) E[ tau^{2H-1} ],   i.e.   F(H) = 2H E[tau^{2H-1}].
Hence the conjecture F(H)=1 says exactly that E tau^{2H-1} equals its value 1/(2H) for a uniform tau.

**Theorem 1' (PROVED).** Let X be a centred Gaussian process with stationary increments, C^1 paths, v(t)=Var(X_t-X_0) in C^1, spectral measure
of full support, sigma^2=v(T). Let Y be X-X_0 conditioned on X_T=X_0, tau its argmax on [0,T]. Then
    d/dT E max_{[0,T]}(X-X_0) = sigma/sqrt(2 pi) * E h(tau),  h(s) = (v'(s)+v'(T-s))/(2 sigma^2)   (for a.e. T).

*Proof of 1'.* Put D = X_T-X_0 and let theta be the argmax of X on [0,T] (a.s. unique, as Var(X_s-X_u)>0 for s != u).
(i) If 0<theta<T then X'_theta=0. If theta=0 then X'_0<=0 and D<0. If theta=T then X'_T>=0 and D>0. So
sgn(D) X'_theta = |X'_0| 1{theta=0} + |X'_T| 1{theta=T}. Time reversal (X_{T-s}-X_T has the law of X_s-X_0) gives both terms the same mean.
The maximum over [0,T] is absolutely continuous in T with derivative X'_T 1{theta_T=T} for a.e. T. Hence
    2 d/dT E max = E[ sgn(D) X'_theta ].                                                         (1)
(ii) Write X_s-X_0 = c(s) D + Y_s with Y independent of D, c(s)=Cov(X_s-X_0,D)/sigma^2 = (v(s)+sigma^2-v(T-s))/(2 sigma^2), so c'=h.
Let pi_b(ds) be the probability density proportional to exp(b(X_s-X_0)) on [0,T], and m_b(x)=E[ int h dpi_b | D=x ].
Given D=x, int X'_s pi_b(ds) = x int h dpi_b + int Y'_s pi_b(ds). Gaussian integration by parts for the second term gives
    E int Y'_s pi_b(ds) = b E int int [C(s,s)-C(s,u)] pi_b(ds)pi_b(du),  C(s,u)=Cov(Y'_s,Y_u).
With g(s,u)=Var(Y_s-Y_u)=v(s-u)-sigma^2(c(s)-c(u))^2 we have C(s,s)-C(s,u)=(1/2) d_s g = (1/2)v'(s-u) - sigma^2 (c(s)-c(u))h(s).
v' is odd, so its part vanishes under the symmetric measure pi_b x pi_b (this is where stationarity enters).
Symmetrising the rest gives -b sigma^2 E Cov_{pi_b}(c,h) = -sigma^2 m_b'(x).
(iii) With p the N(0,sigma^2) density, p'(x)=-x p(x)/sigma^2, so
E[sgn(D) int X' dpi_b] = int sgn(x)( x m_b - sigma^2 m_b' ) p dx = -sigma^2 int sgn(x) (m_b p)' dx = 2 sigma^2 p(0) m_b(0) = (2 sigma/sqrt(2 pi)) m_b(0).
(iv) b -> infinity. The left side tends to E[sgn(D) X'_theta] (dominated by sup|X'|). For D=0, Y has a unique argmax up to the pair {0,T},
where h takes the same value; so m_b(0) -> E h(tau). With (1) this is the claim. []

*Check (exact, by hand).* X_t = xi cos t + eta sin t, 0<T<pi (degenerate spectrum, but the statement can be computed directly): sigma=2 sin(T/2).
The bridge is +-R times an arc symmetric about T/2; tau=T/2 or an endpoint, probability 1/2 each. The right side is (1+cos(T/2))/(2 sqrt(2 pi)).
Left side: E R (T+2 sin(T/2))/(2 pi), E R=sqrt(pi/2) (Cauchy's perimeter formula); its derivative is the same number.

**Lemma 2 (PROVED, bound at the edge).** Let X=B^e be B convolved with e^{-|x|/e}/(2e) (e=0: X=B), T in [T0,1], tau the (smallest) argmax of its bridge on [0,T].
For every a>0 there is C (locally uniform in H in (0,1), uniform in e and T) with P(tau<d) <= C d^{1-H-a} for all d in [e, T/8], d>0.
*Proof.* v_e(t)=Var(X_t-X_0) <= t^{2H} (the spectral density is multiplied by (1+e^2 l^2)^{-2}), and v_e is non-decreasing in t>0: it is, up to a constant,
the convolution of |t|^{2H} with an even unimodal density. So 0<=c<=1.
Let E0={ max_{[0,d]}X >= X_s-d^H for all s in [0,T], |X_T-X_0|<=d^H }. Since Y is independent of D, {tau<d} and {|D|<=d^H} imply E0, so
P(tau<d) <= P(E0)/P(|D|<=d^H) <= C d^{-H} P(E0).
Shift: let chi be smooth, =1 on [0,1], supported in [-1,2], and psi(s)=6 d^H chi(s/d). Its Cameron-Martin norm squared is a constant times
int |chi^(l)|^2 (1+(e/d)^2 l^2)^2 |l|^{1+2H} dl, bounded because e<=d. On E0 the path X+psi lies in
E1={ max_{[0,d]}X >= X_s+5d^H for s in [2d,T]; X_0-X_T <= 7d^H }.
By Cameron-Martin and Hoelder, P(E0) <= P(E1)^{1-1/r} exp((r-1)|psi|^2/2) for every r>1.
Counting: let E1^(j) be E1 shifted by jd, j even, 0<=j<T/d-2; all have probability P(E1). Let j_1<...<j_q be those that occur, m_j the maximum over [jd,(j+1)d].
Then m_{j_i} >= m_{j_{i+1}}+5d^H, and m_{j_q} >= X_{j_1 d+T}+5d^H, because j_1 d+T lies in [j_q d+2d, j_q d+T]. Also X_{j_1 d+T} >= X_{j_1 d}-7d^H.
So 5 q d^H <= 7 d^H + max_j (oscillation of X on block j). The oscillations are at most C/d many Gaussian suprema at scale d^H, hence E q <= C sqrt(log(1/d)).
There are at least c/d indices, so P(E1) <= C d sqrt(log(1/d)). Take r large. []

*Proof of Theorem 1.* Apply 1' to X=B^e (C^1 paths, full spectrum) and integrate over T from T0 to 1. As e->0, E max_{[0,T]}(B^e-B^e_0) -> T^H f(H), so the left side
tends to (1-T0^H) f(H). On the right, the bridges converge weakly in C (v_e <= v gives tightness); the limit bridge has a unique argmax in (0,T):
increments are nondegenerate except for the pair {0,T}, and P(tau<d)->0 by Lemma 2 with e=0. So tau_e -> tau in law, and h_e -> h locally uniformly on (0,T).
Uniform integrability of h_e(tau_e): for H>=1/2 the functions v_e' are bounded uniformly. For H<1/2, v_e'(s)<=C s^{2H-1} for s>=e and <=C e^{2H-1} for s<=e
(convolve 2H|y|^{2H-1}sgn y with (1/(4e))(1+|x|/e)e^{-|x|/e}, splitting at y=s/2). By Lemma 2, with 1-H-a>1-2H for a<H, E[v_e'(tau_e);tau_e<d] -> 0 as d->0, uniformly
in e and T (dyadic sum; the part tau_e<e is at most C e^{2H-1} e^{1-H-a}). The other endpoint follows by reversal.
Hence (1-T0^H) f(H) = int_{T0}^1 T^H/sqrt(2 pi) E h_T(tau_T) dT. By scaling and reversal E h_T(tau_T)=(2H/T) E tau^{2H-1}, and the integral is
(2H/sqrt(2 pi)) E tau^{2H-1} (1-T0^H)/H. []

**Corollary 3 (PROVED).** f(H) < sqrt(2/pi) 2^{1-2H} for 1/2<H<1 and f(H) > sqrt(2/pi) 2^{1-2H} for 0<H<1/2.
(Jensen; tau is symmetric about 1/2 and not constant.) So for 1/2<H<1: H <= F(H) < 2H 2^{1-2H} <= 1.0615 (lower bound: x^{2H-1}>=x).

## 2. Second order at H=1/2
Now e=H-1/2 is a small real number of either sign. The constant c below is not the function c(t) of Section 1, and the small exponent a is not the function a(s,u).
For 0<s<u<1 put r=u-s, l=1-r and let E_{s,u} be the mean height of two excursions on the circle [0,1)/~:
    E_{s,u}(x)=k sqrt((x-s)(u-x)/r) for x in (s,u),   E_{s,u}(x)=k sqrt((x+1-u)(s-x)/l) for x in (u-1,s) mod 1,   k=2 sqrt(2/pi).
    q(r)=(2 pi)^{-1/2}(r l)^{-3/2},
    a(s,u) = -[ int_0^u ln(u-x) dE - int_0^s ln(s-x) dE - r int_0^1 ln(1-x) dE ],   E=E_{s,u}.                      (5)
**Theorem 4.** Let tau_{1/2+e} be the argmax of the bridge for H=1/2+e.
(i) PROVED: (E ln tau_{1/2+e}+1)/e -> I2 := int int_{s<u} ln(u/s) a(s,u) q(u-s) ds du as e->0, an absolutely convergent integral. Consequently, with c=-2 I2,
    F(1/2+e)=1-c e^2+o(e^2),   f(1/2+e)=sqrt(2/pi)(1-2e+(4-c)e^2+o(e^2)).
(ii) COMPUTER-ASSISTED: 0.226 < c < 0.257.
So there is e0>0 with f(H) < 1/(H sqrt(2 pi)) for 0<|H-1/2|<e0. The proof gives no value of e0, so it covers no named H. The deviation is small: about 0.24 per cent at |H-1/2|=0.1 by the expansion.
NUMERICAL: c=0.2404014; it agrees to 7 digits with pi^2/2-4 ln2-4 ln^2 2, the value obtained from the formal first-order law of the bridge argmax in [4, eq. (80)]. That this closed form is exact is OPEN.

### From the limit to the expansion
Suppose (E ln tau_{1/2+e}+1)/e -> I2. As e->0, tau_{1/2+e} tends in law to a uniform U (the bridge covariances converge), and by Lemma 2 all powers of ln tau are uniformly integrable. With U uniform, (1+2e)E U^{2e}=1, so F-1=(1+2e)(E[tau^{2e}]-E[U^{2e}]) = (1+2e)[2e(E ln tau+1) + 2e^2 (E ln^2 tau - E ln^2 U) + o(e^2)], and the bracket E ln^2 tau - E ln^2 U -> 0
by weak convergence and Lemma 2. []

### Proof of (i)
**Coupling.** W is Brownian motion on R, B^H_t=c_H[ int_{-inf}^0 ((t-x)^e-(-x)^e)dW + int_0^t (t-x)^e dW ], c_{1/2}=1, c_H smooth in H. Let Y_e(t)=B^H_t-c(t)B^H_1 be its bridge,
Y=Y_0=W_t-tW_1, Z_e=(Y_e-Y)/e. On [0,1] W=Y+tW_1 with W_1 independent of Y. So Z_e = T_e Y + N_e, N_e centred Gaussian and independent of Y, and
T_e y(t) = e^{-1}( c_H[J_e y(t)-c(t)J_e y(1)] - y(t) ),   J_e y(t)=int_0^t(t-x)^e dy = t^e y(t)+e int_0^t (t-x)^{e-1}(y(x)-y(t))dx   (y(0)=y(1)=0).
From the last formula, for every small a>0 and |e| small, T_e maps C^{1/2-a/2} to C^{1/2-a} with a norm bounded uniformly in e, and T_e y -> T_0 y uniformly, where
    T_0 y(t)=c_H' y(t)+int_0^t ln(t-x)dy - t int_0^1 ln(1-x)dy   (c_H' = dc_H/dH at H=1/2, not the derivative of c(t)).
By scaling, Var(Z_e(s)-Z_e(u)) <= C|s-u|^{1-2a}; N_e has no larger increments. So the Hoelder norm of N_e of order 1/2-a has uniform Gaussian tails.
**Excursion picture (Vervaat).** Y is a loop. tau_0 is uniform, and h(y)=Y(tau_0)-Y(tau_0+y) (circle) is a normalised Brownian excursion independent of tau_0, i.e. a BES(3) bridge.
Let eta be the circle Hoelder norm of order 1/2-a of Z_e; eta <= C|h|_{1/2-a/2}+|N_e|, a bound that does not involve tau_0.
If tau_e is at circle distance in [r,2r] from tau_0, then h(y) <= |e| eta (2r)^{1/2-a} for some |y| in [r,2r].
**Lemma A.** For 0<r<=1/4, z>0, m>=0: P( min_{[r,2r]}h <= z, |h|_{1/2-a/2}>m ) <= C (z/sqrt r) exp(-c m^2). Hence P(dist(tau_e,tau_0) in [r,2r] | tau_0) <= C|e| r^{-a}.
*Proof.* P(min<=z) <= C z/sqrt r: for BES(3) from 0, P(inf_{[r,inf)} R<=z)=E min(1,z/R_r)<=Cz/sqrt r, and the bridge has bounded density on [0,3/4].
At the first time in [r,2r] with h<=z the rest of the path is, by the strong Markov property, a BES(3) bridge from a height <=z to 0, whose Hoelder norm has uniform Gaussian tails.
Reverse time and use the last such time for the initial part; the two parts cover [0,1]. For the second claim sum over eta in (2^j,2^{j+1}]. []
**Lemma B (small jumps and the singularity of ln).** For r0->0, limsup_{e->0} |e|^{-1} E[ |ln tau_e - ln tau_0| ; dist(tau_e,tau_0)<r0 ] -> 0, and the same for the part where tau_0 or tau_e lies in (0,k), as k->0.
*Proof.* Take dist in [r,2r], t=tau_0 uniform. If t>=4r without wrapping, the difference is <=Cr/t; integrated this gives C|e|r^{1-a}ln(1/r). Otherwise t lies in a set of measure <=6r.
The term |ln t|, and |ln tau_e| when tau_e>=r^2, give C|e|r^{1-a}ln(1/r). Now let tau_e in [d,2d], d<r^2. The window seen from tau_0 has length d at distance about r.
The density of h there is <=C x^2 r^{-3/2}, and from height x>z the level z is hit within time d with probability <=C(z/x)exp(-(x-z)^2/(Cd)).
So P(min over the window<=z, |h|>m) <= C r^{-3/2}(z d+z^3) exp(-c m^2), with the same two-sided Markov argument. With z=|e| eta(2r)^{1/2-a} the sum over dyadic d in [|e|^{10},r^2] weighted with ln(1/d) and the measure 6r
is <= C|e|r^{2-a}ln(1/r) + C|e|^3 ln^2(1/|e|) r^{1-3a}. For tau_e<|e|^{10} Lemma 2 gives E[|ln tau_e|;tau_e<|e|^{10}]=O(|e|^3).
Sum over dyadic r<r0. The second statement follows from the same estimates with t or tau_e restricted. []
**Large jumps.** Fix r0. Claim: for e->0+ the measures e^{-1}P(tau_0 in ds, tau_e in du) on dist(s,u)>=r0 converge weakly to q(|u-s|) E[(Z_0(u)-Z_0(s))^+ | tie at s,u] ds du, where "tie" means that Y has equal heights at s and u and is below elsewhere.
Split the circle into arcs I_1,...,I_n of length 1/n < r0/8, M_i=max_{I_i}Y attained at t_i, M_i^e=max_{I_i}Y_e. Pairs i,j at distance >= r0/2 suffice.
(a) *Bounded density.* Let F_ij be generated by the paths inside I_i and I_j relative to their left ends, by the two gap bridges (minus their linear interpolation), and by W_1 and the past (W_x)_{x<0}. The last two are independent of Y and the same for all e; they determine N_e. As e->0, N_e -> N_0 uniformly in probability, so along a subsequence almost surely; the limit below does not depend on the subsequence, so it suffices to prove it along such subsequences. The loop is then determined by F_ij and one real variable x = Y(left end of I_j)-Y(left end of I_i). By the Markov property of the loop the density of x given F_ij is proportional to
exp(-(x-m_1)^2/(2g_1)-(x-m_2)^2/(2g_2)), g_1,g_2 the gap lengths, m_1,m_2 functions of F_ij. As g_1,g_2>=r0/4 it is bounded by C(r0) and continuous. Also M_i-M_j=-x+b with b a function of F_ij,
and the loop, hence T_eY and Z_e, is an affine function of x with values in C^{1/2-a}.
(b) *Expansion.* M_i^e=M_i+e(Z_0(t_i)+o(1)): lower bound by evaluating at t_i, upper bound because the argmax of Y_e on I_i tends to t_i and Z_e -> Z_0 uniformly. All errors are at most 2 sup|Z_e| <= C(eta_F+|x|), eta_F F_ij-measurable, independent of e and with Gaussian tails: it contains sup |N_e(t)| over t in [0,1] and 0<|e|<=e1, which is finite because the Gaussian family N_e(t) extends to e=0 with a version continuous in (e,t) (Kolmogorov), so Fernique's theorem applies.
(c) *Dominated convergence.* {tau_0 in I_i, tau_e in I_j} lies in {0<M_i-M_j<=2e sup|Z_e|}. Substitute M_i-M_j=e h in the x-integral given F_ij: e^{-1}P(..|F_ij) = int dh 1{0<h<Z_e(t_j)-Z_e(t_i)+o(1)} 1{others below} rho(b-eh|F_ij).
On the event h <= C(eta_F+|x|), x=b-eh, so for small e h <= C'(eta_F+|b|), and the integrand is dominated by C(r0)1{h<=C'(eta_F+|b|)}, which has finite mean. As e->0 the integral tends to
rho(b|F_ij)(Z_0(t_j)-Z_0(t_i))^+ 1{M_i=M_j is the top}, for almost every F_ij.
(d) *Competing arcs, adjacent ones included.* "Others below" can fail in the limit only if some M_k, k not i,j, equals the common top value given M_i=M_j. For arcs k in a gap, and also for the arcs adjacent to I_i or I_j,
the maximum of a Brownian path over I_k has no atom given the other arcs, and it equals M_i only if the maximum is attained at the common end point, which has probability 0. So this contributes o(1), not a rate.
(e) *Test functions.* Summing over pairs, for a function of (s,u) that is constant on I_i x I_j the limit is as claimed; continuous functions follow by refining the arcs (total mass bounded by Lemma A).
Here q is the tie density: for a window du at distance r, P(min h<=z)/z -> sqrt(2/pi)(r l)^{-3/2} int x erfc(x/sqrt(2du))dx = (2 pi)^{-1/2}(r l)^{-3/2}du.
Given a tie, the loop is minus two independent excursions of lengths r and l, with mean -(E_{s,u}-E_{s,u}(0)). Adding the flows s->u and u->s, (x)^+-(-x)^+=x, and T_0 is linear and bounded, so the net weight of ln u-ln s is
q E[Z_0(u)-Z_0(s)|tie]=q a(s,u); the c_H' term (c_H' = dc_H/dH at H=1/2) cancels since the loop has equal heights at s and u. With Lemma B this proves the limit. For e<0 replace Z by -Z; the quotient has the same limit.
The paragraph above then gives the expansion of F. []

### Closed form of a, derived from (5)
Put s=ly, p=1-u=lz, z=1-y, w=1-s=p+r, L=ln(u/s), A=k/sqrt l, E0=E(0)=A sqrt(ps), Phi=atan sqrt(s/p), Psi1=atan sqrt(s/(pr)), Psi2=atan sqrt((1+p)s/(wp)).
**Step 1 (parts).** E vanishes at s and u. On (s,u): int_s^u ln(u-x)dE = int_s^u E/(u-x)dx = (k/sqrt r) int_s^u sqrt((x-s)/(u-x))dx = k pi sqrt r/2.
On (0,s), where E=A sqrt((x+p)(s-x)), the boundary term sits at x=0 only:
int_0^s [ln(u-x)-ln(s-x)]dE = -E0 L + I(u)-I(s),  I(c):=int_0^s E/(c-x)dx for c>=s. With J:=int_0^1 ln(1-x)dE this gives
    a = -[ k pi sqrt r/2 - E0 L + I(u)-I(s) - r J ],   J = I(1)+J2+J3,                                              (6)
J2=int_s^u E/(1-x)dx, J3=int_u^1 ln(1-x)dE = lim_{d->0}[ int_d^p E~(v)/v dv + E0 ln d ], v=1-x, E~(v)=A sqrt((p-v)(s+v)) (at x=u E=0).
**Step 2 (I).** Substitute x=s sin^2 f - p cos^2 f; then s-x=l cos^2 f, x+p=l sin^2 f, x=0 is f0=pi/2-Phi, x=s is pi/2. With m=c-s,
I(c)/A = int 2 l^2 sin^2 f cos^2 f/(m+l cos^2 f)df = 2 int [ l sin^2 f + m - m(m+l)/(m+l cos^2 f) ]df,
int_{f0}^{pi/2} sin^2 f df = Phi/2+sqrt(ps)/(2l),  int df/(m+l cos^2 f) = (m(m+l))^{-1/2}[ atan( sqrt(m/(m+l)) tan f ) ]. Hence
    I(c)/A = l Phi + sqrt(ps) + 2m Phi - 2 sqrt(m(m+l)) atan( sqrt((m+l)s/(mp)) ).
c=s: m=0. c=u: m=r, m+l=1. c=1: m=w, m+l=1+p. So I(u)-I(s)=2A[ r Phi - sqrt r Psi1 ] and I(1)=A[ l Phi+sqrt(ps)+2w Phi-2 sqrt(w(1+p)) Psi2 ].
**Step 3 (J2).** With v=1-x in (p,w): J2=(k/sqrt r) int_p^w sqrt((v-p)(w-v))/v dv = (k pi/sqrt r)[ (p+w)/2 - sqrt(pw) ] = (k pi/sqrt r)[ p+r/2-sqrt(pw) ].
**Step 4 (J3).** Let R=(p-v)(s+v)=ps+(p-s)v-v^2. Then int sqrt R/v dv = sqrt R + ((p-s)/2) int dv/sqrt R + ps int dv/(v sqrt R), int_0^p dv/sqrt R = 2 f0 = pi-2Phi (same substitution),
int_d^p dv/(v sqrt R) = (ps)^{-1/2} ln(4ps/(dl))+o(1) (primitive -(ps)^{-1/2} ln((2ps+(p-s)v+2 sqrt(ps R))/v)). So J3 = A[ -sqrt(ps) + (p-s)(pi/2-Phi) + sqrt(ps) ln(4ps/l) ].
**Step 5 (sum).** Insert in (6). First, k pi sqrt r/2 - r J2 = k pi sqrt r[1/2-p-r/2+sqrt(pw)] = k pi sqrt r[(s-p)/2+sqrt(pw)], since 1-r=s+p.
Second, 2A[r Phi-sqrt r Psi1] - 2rA[w Phi - sqrt(w(1+p)) Psi2] = 2A S with S = r s Phi + r sqrt(w(1+p)) Psi2 - sqrt r Psi1, since 1-w=s. The terms +-sqrt(ps) in I(1) and J3 cancel. So
    a = -{ k pi sqrt r [(s-p)/2+sqrt(pw)] + 2A S - A sqrt(ps) L - r A[ l Phi+(p-s)(pi/2-Phi)+sqrt(ps) ln(4ps/l) ] }.   (7)  []
In sim/sign_certificate.py S is written, with Q=sqrt(r w(1+p)), as r s Phi + sqrt r Q (Psi2-Psi1) - sqrt r (1-Q)Psi1, 1-Q=(2s+sp+l(p-s-sp))/(1+Q), Psi2-Psi1=atan((x2-x1)/(1+x1x2)),
x1=sqrt(s/(pr)), x2=sqrt((1+p)s/(wp)), x2-x1=-l sqrt(sp)/( sqrt(rw)(sqrt(r(1+p))+sqrt w) ), because r(1+p)-w=-lp. These are identities and avoid cancellation.

### Proof of (ii)
With r=1/(1+e^{-X}), y=1/(1+e^{-Y}): I2=int int G dXdY, G=(2/pi) L (a/k) r^{-1/2} l^{1/2} yz (ds du = l dr dy, dr = r l dX, dy = yz dY).
**Box.** sim/sign_certificate.py encloses the integral of G over [-10,14]x[-16,16]: Arb balls with first derivatives; on each small box, midpoint value times area, with error <= area*(rad G_X w_X+rad G_Y w_Y)/4
(the linear part at the midpoint integrates to zero, the mean of |X-X_mid| is w_X/4). Output, 351536 boxes: midpoint sum -0.1206214, error <= 0.0045383.
**Bound 1 for a (all r).** From (6): |a| <= k sqrt r B,  B = 3pi/2+1+2 sqrt r+pi r/2+(pi/2) sqrt(rl) ln(4/p). Indeed
E0 L <= k sqrt(ps/l) sqrt(r/s) <= k sqrt r (ln(1+x)<=sqrt x);
0 <= I(s)-I(u) = r int_0^s E/((s-x)(u-x))dx <= r k int_0^inf dv/(sqrt v (v+r)) = k pi sqrt r (E <= k sqrt(s-x));
0 <= rI(1) <= rk int_0^s dx/sqrt(s-x) <= 2kr;  0 <= rJ2 <= k pi sqrt r (r/2) (sqrt(pw)>=p);
|J3| <= int_0^p |ln v| |E~'(v)|dv, |E~'(v)| <= A l/(2 sqrt((p-v)(s+v))) <= k sqrt l/(2 sqrt(v(p-v))), and int_0^p ln v/sqrt(v(p-v))dv = pi ln(p/4), so r|J3| <= k sqrt r (pi/2) sqrt(rl) ln(4/p).
**Bound 2 for a (l<=0.01).** From (7): |a| <= k sqrt l [14+L/2+ln(1/l)/2]. Indeed pi|(s-p)/2+sqrt(pw)| <= pi(l/2+sqrt l) <= 3.4 sqrt l. In S: r s Phi <= (pi/2)l; sqrt r Q|Psi2-Psi1| <= sqrt r Q|x2-x1| <= l^2/2;
0 <= 1-Q <= (2l+2l^2)/1.97, so sqrt r(1-Q)Psi1 <= 1.7l. So 2A|S| <= 6.6 k sqrt l. A sqrt(ps)L <= k sqrt l L/2.
r A l pi/2 <= 1.6 k sqrt l, and with v=yz<=1/4: A sqrt(ps)|ln(4ps/l)| <= k sqrt l [ln(1/l)/2+sqrt v|ln 4v|] <= k sqrt l [ln(1/l)/2+0.4]. The numbers add to at most 12.
**Tail X<-10.** g=e^X=r/l, L=ln(1+g/y), int_0^1 L dy=(1+g)ln(1+g)-g ln g <= g(1.01+|ln g|). Here B <= 5.75+0.011 ln(1/z) and int_0^1 L ln(1/z)dy <= ln2 int L + 1.7g.
So int int|G| <= (2/pi) int_{-inf}^{-10} e^X(5.9+5.8|X|)dX = (2/pi)e^{-10}*69.7 <= 0.0021.
**Tail X>14.** l<=e^{-X}, L<=X+ln(1/y)+10^{-6}. With int(X+ln(1/y))dy=X+1 and int(X+ln(1/y))^2dy=(X+1)^2+1, bound 2 gives
int int|G| <= (2/pi) int_14^inf e^{-X}(X^2+15.6X+15.2)dX <= (2/pi)e^{-14}*500 <= 0.0003.
**Tails |Y|>16, -10<X<14.** sqrt l B <= 10.8+0.61 ln(1/z) (use l ln(1/l)<=1/e, sqrt r l<=0.385), L <= max(X,0)+ln2+ln(1/y), and int_{-10}^{14}(max(X,0)+ln2)dX<=114.8. Let D=e^{-16}, so y<D or z<D.
y<D: <= 10.9 D(114.8+24*17.1) <= 5800D. z<D: <= 115 D(10.8+0.61*17) <= 2500D. Together (2/pi)*8300 e^{-16} <= 0.0006.
**Result.** All tails <= 0.0030, hence -0.12817 < I2 < -0.11308 and **0.226 < c < 0.257**. []


## 3. Strict inequality for small H
f is non-increasing in H (Sudakov-Fernique: |t-s|^{2H} decreases in H for |t-s|<=1).
**Lemma 5 (PROVED).** Put x=2^{-H}, a_k^2=x^{2(k-1)}(1-x^2)/2. On the binary tree of depth N let W^(N) be the maximum over leaves of the sum of independent N(0,a_k^2) edge weights,
the last level having variance x^{2(N-1)}/2. Then E max over {j2^{-N}: 0<=j<2^N} of B_H <= E W^(N), and E W^(N) <= U(x) := sqrt( ln2 (1+x)/(1-x) ).
*Proof.* Two leaves that split at level k have tree distance squared x^{2(k-1)}=(2^{-(k-1)})^{2H} >= |t-s|^{2H}; use Sudakov-Fernique.
Leaves of W^(N) embed with the same covariance into depth N+M, whose last level can be split into a_{N+M} plus an independent term of size x^{N+M}/sqrt 2; this term adds at most
x^{N+M} sqrt((N+M)ln2) -> 0. So it suffices to bound the tree with weights a_k at all levels. Let phi_k(l)=(1/l) ln E e^{l M_k}, M_k the maximum over the subtree below level k-1.
phi_k is non-decreasing in l and phi_k(l) <= ln2/l + l a_k^2/2 + phi_{k+1}(l). Take l_k=sqrt(2 ln2)/a_k, increasing in k. Then E M_1 <= sum_k a_k sqrt(2 ln2) = U(x). []
**Theorem 6 (PROVED).** f(H) <= sqrt( ln2 coth(H ln2/2) ) for all 0<H<=1. Hence f(H) < 1/(H sqrt(2 pi)) for 0<H<=0.0794
(H^2 ln2 coth(H ln2/2) is increasing in H and below 1/(2 pi) at 0.0794).
**Theorem 7 (COMPUTER-ASSISTED).** f(H) < 1/(H sqrt(2 pi)) for 0<H<=0.1438.
*Proof.* W^(m+1) = max_{i=1,2}(a Z_i + x W_i^(m)) with a^2=(1-x^2)/2. By Borell-TIS (variance 1/2) and Lemma 5, P(W^(m)>w) <= exp(-(w-U)^2) for w>=U and all m.
sim/small_H_certificate.py starts from this law and iterates the recursion with exact integer masses on a grid of step 1/40. Each rounding moves the law up in increasing convex order:
mean-preserving splitting between neighbouring grid points, lost mass to the top state, a rounded up. max(a Z_i + x W_i) is increasing and convex in all variables, so the order is preserved.
Cut tails enter through a separately summed error (factor 2x per step). Gaussian integrals are Arb balls. The output bounds E W^(m) for all large m, hence f(H), at rational x.
Between grid values use that f is non-increasing. Fourteen values of x cover [0.0793, 0.1438]; Theorem 6 covers the rest. []

Theorem 6 is close to an unrefereed preprint [5], which states f(H) <= sqrt(3 ln2/H) for all H; that bound would give the strict inequality for H<0.0765.

## 4. What is open
- f(H) <= 1/(H sqrt(2 pi)) for all H, by Theorem 1 equivalent to E tau^{2H-1} <= 1/(2H). All numerical values we have agree with it.
- The strict inequality at any named H in (0.1438,1) other than 1/2.
- The exact value of c.
