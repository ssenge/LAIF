# Exponents near 2, part 1: the theorem, the plan of the proof, and the case of bounded Delta

C_n: f = sum a_j X^j of exact degree n, all a_j > 0, only real zeros. T_p f = sum a_j^p X^j. E = {p > 0 : T_p f real-rooted for all f, all n}.

**Theorem N.** There is delta > 0 with [2,2+delta] in E.

The proof has three parts: this file, [`NEAR_TWO_2.md`](NEAR_TWO_2.md) and [`NEAR_TWO_3.md`](NEAR_TWO_3.md). It uses [`ABOVE_TWO.md`](ABOVE_TWO.md) and [`LARGE_EXPONENTS.md`](LARGE_EXPONENTS.md). Sections and formulas are numbered 11 to 17 in this file, 21 to 29 in part 2 and 31 to 39 in part 3; Theorems, Lemmas and Propositions carry the letter N and the number of the part.

| | statement | place |
|---|---|---|
| **Theorem N** | **[2,2+delta] in E for some delta > 0** | Section 12 |
| Corollary N | E contains [2,oo) if and only if it contains the open interval from 2+delta to 3-delta_3 | Section 12 |
| Theorem N1 | no multiple zero if p is near 2, the variance is large and Delta is bounded | this file, Sections 15 to 17 |
| Theorem N2 | asymptotic formula for p -> 2+ if Im Delta is at most of the order of Re Delta+v^{2/3}, and abs(Delta) -> oo | part 2 |
| Theorem N3 | the same formula if Im Delta is of larger order than Re Delta+v^{2/3} | part 3 |

The number delta is not computed: the proof is by contradiction, along sequences, and gives no value.

## Notation used in all three parts

| symbol | meaning |
|---|---|
| f, T_i | f in C_n, f = C prod(1+t_iX), t_i > 0; T_i = t_ie^lam. After scaling X we take lam = 0, and then f = C prod(1+T_iX) |
| K, Y, v | K(s) = log f(e^s), Y = K', v(lam) = K''(lam) (local variance at radius e^lam) |
| kap, th, e_kap | kap = p-2, th = pi/p, e_kap = pi/2-th = pi kap/(2p) = kap th/2 |
| S(lam) | T_p f(-e^{p lam}) = sum (-1)^k a_k^p e^{p lam k} |
| A, Psi, H0 | as in ABOVE_TWO.md, Theorem A: with s0 = lam+i th, A = p^{-1/2}(2 pi abs(K''(s0)))^{(1-p)/2}e^{p Re K(s0)}, pi Psi = p Im K(s0)-((p-1)/2)arg K''(s0), H0 = Im Y(s0) |
| q_i, V, Q, G, Delta | q_i = 2T_i/(1+T_i^2), V = sum q_i, Delta = K''(lam+i pi/2), Q = Re Delta, G = Im Delta |
| sg, tau, e', e'' | s = sg+i tau; e' (also e'') = pi/2-tau is the height of s below the line Im s = pi/2 |
| P, N, J_0 | for lam = 0: P = sum_{T_i≤1}T_i, N = sum_{T_i>1}1/T_i, J_0 = number of the T_i > 1 |
| w, s_b, Rm | normal form of f near a radius: up to a factor const e^{js}, j an integer, f(e^s) = e^{w cosh(s+s_b)}Rm(s+s_b) (Section 15 for bounded Delta; Section 36 in one case of part 3, where the logarithm Lr of the factor Rm is used, as a function of s) |
| b_+, b_- | analytic interpolations of Laurent coefficients, integration path ending on the right or on the left |
| C, c | positive constants, which may change from line to line; they are absolute or depend only on what is named |

In the text e^{..} is the exponential function, and a bare "e" is written only for its base (Euler's number); heights always carry a prime or an index. "conj" is the complex conjugate. "For large n" refers to the index n of a sequence, not to the degree.

One factor 1+T_iX contributes T_i/(1+T_i)^2 to v, and iT_i/(1+iT_i)^2 to Delta. With c_i = (1-T_i^2)/(1+T_i^2) this gives

**(11.1)** Delta = (1/2)sum q_i^2+(i/2)sum q_ic_i, so Q = (1/2)sum q_i^2 ≥ 0, G = (1/2)sum q_ic_i, abs(G) ≤ V/2, and 2v ≤ V ≤ 4v, Q ≤ V/2, abs(Delta) ≤ 2v.

(The middle inequalities: q_i(1+T_i^2) = 2T_i, (1+T_i^2) ≤ (1+T_i)^2 ≤ 2(1+T_i^2). The last one: K'' at i pi/2 has terms of modulus q_i/2, so abs(Delta) ≤ V/2 ≤ 2v.)

Further symbols of this file: psi (Section 15), gc(s) = cosh s-s sinh s, u = w sinh s, Sn(zeta), Fh_+-, Kc, ep (cut-off height), Reg_+-, CUT, LINES, ARCS (Section 15), ph, Wt, H (Section 16), Un, a1, M1, xk, om, Ab (Case N1b), Mx, Ac (Case N1c), wgt, Hb, W_l, s_l (Section 17). Here Ab and Ac are positive amplitudes and Hb is the function H for the weight without factors.

## 11. The three regimes

Let p_n -> 2, p_n > 2, let f_n be polynomials of any degrees with positive coefficients and only real zeros, and let lam_n be real with S = S' = 0 at lam_n. By scaling, lam_n = 0. The following facts exclude this.

1. **Bounded variance.** ABOVE_TWO.md, Proposition D(i): for every V' there is delta(V') > 0 such that for abs(p-2) < delta(V') no T_p f has a multiple real zero -e^{p lam} with v(lam) ≤ V'.
2. **Bounded Delta.** Theorem N1: for every C there are V', delta > 0 such that for v(lam) ≥ V', abs(K''(lam+i pi/2)) ≤ C and 2 ≤ p ≤ 2+delta there is no multiple zero at lam.
3. **Balanced case.** Theorem N2: if v_n -> oo, abs(Delta_n) -> oo and abs(Im Delta_n) ≤ C0(Re Delta_n+v_n^{2/3}) with a constant C0, then at lam = 0

&emsp;**(11.2)** S = 2A[cos(pi Psi)+o(1)], S' = p Re Y(i th)S-2ApH0[sin(pi Psi)+o(1)].

4. **One-sided case.** Theorem N3: if abs(Im Delta_n)/(Re Delta_n+V_n^{2/3}) -> oo, then (11.2) holds as well.

In ABOVE_TWO.md, Theorem A, the formula (11.2) is proved with an error C/v for p ≥ p- > 2, where C depends on p-. That dependence cannot be removed (Proposition D(ii) there): for bounded Delta and p -> 2 the formula is false, and other limit functions appear (Section 17). Theorems N2 and N3 say that it stays true as soon as abs(Delta) -> oo.

How the regimes are treated:
- *Bounded Delta.* On each side of the radius almost all zeros are far away, and near the radius f is e^{w cosh s} times a factor that stays bounded. After normalization S converges to an entire function, and all possible limits have only simple zeros.
- *Balanced case.* The squares a_k^2 are interpolated as in ABOVE_TWO.md, Section 2, by T_2 f. For p -> 2 the constants there degenerate. They are replaced by estimates in terms of Delta, and a_k^{kap} is compared with one entire function, so that a_k^2 is kept exactly.
- *One-sided case.* The coefficients a_k themselves are interpolated. The contour is led around the left end of the region where the zeros on one side dominate. That the interpolation has no zeros there, up to the end of the support, follows from Theorem Z in part 3.

## 12. Proof of Theorem N

E is closed (LARGE_EXPONENTS.md, Proposition 2) and contains 2 (Malo-Schur). We show: *there is delta > 0 such that for 2 < p < 2+delta no f, lam satisfy S(lam) = S'(lam) = 0.* By ABOVE_TWO.md, Lemma 2, T_p f then has only simple real zeros for every f of every degree, so p is in E; and as E is closed, 2+delta is in E too.

Suppose there is no such delta. Then there are p_n -> 2+, polynomials f_n and radii, scaled to lam_n = 0, with S = S' = 0 at 0.

*(a) v_n -> oo.* Otherwise v_n ≤ V' on a subsequence for some V', against Proposition D(i) of ABOVE_TWO.md.

*(b) abs(Delta_n) -> oo.* Otherwise abs(Delta_n) ≤ C on a subsequence for some C. As v_n -> oo and p_n -> 2+, Theorem N1 for this C gives a contradiction for large n.

*(c)* Put R_n = abs(Im Delta_n)/(Re Delta_n+v_n^{2/3}). If R_n is bounded on a subsequence, say by C0, Theorem N2 applies to this subsequence. Otherwise R_n -> oo on a subsequence. As 2v_n ≤ V_n ≤ 4v_n, also abs(Im Delta_n)/(Re Delta_n+V_n^{2/3}) -> oo, and Theorem N3 applies.

In both cases (11.2) holds with S = S' = 0. As A > 0, the first formula gives cos(pi Psi) = o(1). As p > 0 and H0 = Im Y(i th) > 0, the second one gives sin(pi Psi) = o(1). This contradicts cos^2+sin^2 = 1. ∎

**Corollary N.** Let delta be as in Theorem N, and let delta_3 > 0 be the number delta of ABOVE_TWO.md, Theorem C, for q = 3. Then E contains [2,oo) if and only if it contains all p with 2+delta < p < 3-delta_3.

Proof. By ABOVE_TWO.md, Corollary C1, E contains [2,oo) if and only if it contains all p with 2 < p < 3-delta_3. Those with p ≤ 2+delta are in E by Theorem N. ∎

## 13. The order of the constants

Each constant depends only on constants that come earlier in its own list. The three parts have separate lists. The statements N1, N2, N3 are about sequences (N1 is proved by contradiction along a sequence), so the index n of the sequence goes to infinity after all constants have been fixed.

**Part 1 (Theorem N1).** C is given (the bound for abs(Delta)). C' denotes constants depending on C. Then m0 = m0(C) (Section 15: w ep^3 ≥ m0 makes the interpolations zero-free). In Case N1b: a1 (the bound of kap w^{1/3} along the sequence), then M1 = M1(C,a1) ≥ m0^{1/3}, then C'' (depending on M1); the cut-off om -> oo slowly with n.

**Part 2 (Theorem N2).** C0 is given; then in this order
1. D = D(C0) (24.1), D1 = D1(C0) (24.2), the constants c, C in (24.3) to (24.5), which depend on C0, D, D1;
2. C2, C3 (Section 25, the two cases of the proof of Lemma N2.3), large against the constants of (24.3);
3. c5 = c5(C0) (step width dl = c5et), small against C0, C2, C3;
4. c6 (Lemma N2.2, absolute, small) and c6' (Section 26), small against c6; these two do not depend on 1 to 3;
5. M0; if kap rq is bounded, C1 with kap rq ≤ C1; then M ≥ M0, chosen after C1. If kap rq -> oo, M = rq e_kap -> oo is given by the sequence;
6. omega and omega' (cut-offs). They are fixed while n -> oo and tend to infinity afterwards, that is, slowly with n. Constants C(M), C(omega) are named.

**Part 3 (Theorem N3).**
1. Absolute constants of the geometry: c4 = tan 12 deg, c7 = tan 8 deg; c8 (Lemma N3.3 (i)); then c2 ≤ c4c8 and c9 (pure inequalities in Lemma N3.1 and in Lemma N3.3 (ii)). The compactness argument in Lemma N3.3 (ii) is uniform in Re(s+s_b) ≥ 0, so c2 and c9 do not depend on eps1 or Dc. X1 = 3 (Lemma N3.4).
2. eps1, small against c2 (Lemma N3.1, (33.3), Section 34). Then B0 and B2 (Lemma N3.1, (33.4)).
3. Dc and the constants C(eps1) of the normal form (36.1).
4. c10, depending on 1 to 3.
5. K0, depending on 1 to 4; it must be large against C(eps1)/(c7c9), C(eps1)/c4 and similar quotients, and large enough for Lemma N3.5. So all constants in 1 to 5 are absolute.
6. Constants of the given sequence. Case N3a: B1, then B, C2'(B), C3'(B), then B'. Case N3b: eps0, then g0 and e1, then the bound C(eps0) for sg in Lemma N3.2, then C4. Case N3c, if Nu is bounded: the limit Nu_0 of Nu, then r_1(Nu_0) and c11(Nu_0), and constants C(K0,Nu_0).
7. At last n -> oo. The quantities h0, W, w, sig, rho, kap are not chosen, they belong to the sequence: kap -> 0; in Case N3a h_B -> oo; in Case N3b W, h0 -> oo; in Case N3c w, sig -> oo and rho -> 0. So they pass any bound required in 1 to 6.

There is no circle in part 3: eps1 is chosen after c2, and c2 without reference to eps1; C4 is chosen after the bound for sg, which does not involve C4; B' is chosen after C3'(B), and C3' is the same for B'.

## 14. Classical theorems used

- **Malo-Schur.** If sum a_jX^j and sum b_jX^j have nonnegative coefficients and only real zeros, then so has sum a_jb_jX^j. (Used for 2 in E.)
- **Hurwitz.** If analytic functions g_n on a domain converge locally uniformly to g, and g is not identically 0, then for each zero z of g of order k and each small disc about z, g_n has exactly k zeros in the disc for large n, counted with multiplicity. In particular: if all g_n have no zero, then g has none; if g_n has a zero of multiplicity ≥ 2 at z_n and z_n -> z in the domain, then g has a zero of multiplicity ≥ 2 at z.
- **Montel, Vitali.** A locally bounded sequence of analytic functions on a domain has a locally uniformly convergent subsequence; if it converges pointwise on a set with a limit point in the domain, it converges locally uniformly.
- **Polya (zeros of cosine transforms).** Only the following form is used: if wgt is positive and strictly increasing on [0,1), continuously differentiable with wgt' > 0 on (0,1), and integrable (possibly unbounded at 1), then all zeros of the entire function int_0^1 wgt(t)cos(zt)dt are real and simple. This is Lemma N1.4 in Section 17, where a proof is given.
- **Laguerre-Polya class.** This is the set of locally uniform limits on C of real polynomials with only real zeros. If g is in the class, not 0 and not of the form ae^{bz}, then (g'/g)' < 0 at every real point where g is not 0. The class is closed under g -> cg+Tg' for real c, T, under real shifts and under multiplication by e^{bz}, b real, and a real entire function of exponential type, not 0, that is bounded on the real line and has only real zeros belongs to it.
- **Airy function** (part 3): Ai is entire, all its zeros are real, negative and simple.
- **Gamma function** (part 3): 1/Gamma(u+1) = (1/2 pi i) int e^X X^{-u-1}dX over a Hankel contour around (-oo,0].
- **Laplace's method** in the form (L1) of ABOVE_TWO.md, Section 2, and with explicit error terms where they are stated.

## 15. Bounded Delta: normal form and interpolation

**Theorem N1.** For every C there are V', delta > 0 such that for all n, f in C_n: if v(lam) ≥ V', abs(K''(lam+i pi/2)) ≤ C and 2 ≤ p ≤ 2+delta, then -e^{p lam} is not a multiple zero of T_p f.

Proof (Sections 15 to 17). Otherwise there are f_n, lam_n = 0 (scaling), p_n = 2+kap_n -> 2 with kap_n ≥ 0, v_n -> oo, abs(Delta_n) ≤ C, with S = S' = 0 at 0. We drop the index n. All limits are along this sequence or a subsequence.

**15.1 Normal form.** By (11.1), sum q_i^2 = 2Q ≤ 2C, and q_i ≥ min(T_i,1/T_i), so sum_{T≤1}T^2+sum_{T>1}T^{-2} ≤ 2C. Hence, with P, N, J_0 as in the notation, v = P+N+O(1) and 2G = sum q_ic_i = 2(P-N)+O(1), so P-N = O(1), and P, N -> oo. Put w = 2(PN)^{1/2} = v+O(1), s_b = (1/2)log(P/N) = O(1/v). Then Pe^s+Ne^{-s} = w cosh(s+s_b), and

&emsp;f(e^s) = cf e^{J_0s}psi(s+s_b), psi(s) = e^{w cosh s}Rm(s), Rm(s) = Rm0(s-s_b), cf > 0,  
&emsp;Rm0(s) = prod_{T≤1}(1+Te^s)e^{-Te^s} prod_{T>1}(1+e^{-s}/T)e^{-e^{-s}/T}.

C' denotes constants depending on C. We have abs(Rm) ≤ C' and abs(Rm') ≤ C' for abs(Re s) ≤ 5, as abs((1+x)e^{-x}) ≤ e^{abs(x)^2}, and by Cauchy's estimate. Further abs(Rm) ≥ 1/C' for abs(Re s) ≤ 5, abs(Im s) ≤ pi/2: there abs(1+Te^s) ≥ 1, and at most C' of the factors have abs(x) > 1/2. In this region log Rm, real on the real axis, is O(C').

Let psi = sum b_ke^{ks}, b_k > 0 on the support. Then a_k = cf b_{k-J_0}e^{(k-J_0)s_b}, and with

**(15.1)** Sn(zeta) = sum (-1)^kb_k^pe^{pk zeta/w} we have S(lam) = ± cf^pe^{pJ_0lam}Sn(w(lam+s_b)).

So Sn has a zero of multiplicity ≥ 2 at the bounded point ws_b. We show that Sn, divided by constants, converges on a subsequence locally uniformly on C to a function that is not 0 and has no multiple zeros. By Hurwitz's theorem this is a contradiction. In the following zeta stays in a compact set.

**15.2 Interpolation.** Put gc(s) := cosh s-s sinh s, u = w sinh s, and s1 = 1.3, enlarged by O(1/w) so that w sinh s1 has distance ≥ 1/4 from the integers; cosh s1-s1 sinh s1 < -0.23. For 0 < ep < 1 let Rec_ep = {s = sg+i tau: 0 ≤ sg ≤ s1, abs(tau) ≤ pi/2-ep}, Reg_+ = w sinh(Rec_ep) (sinh is injective there), Reg_- = -Reg_+. Define

&emsp;b_+-(u) = (1/2 pi i)int_{+-4-i pi}^{+-4+i pi}psi(s)e^{-us}ds.

These are entire functions of u, real for real u, and equal to b_k at integers k.

**Lemma N1.1.** Uniformly for s0 in Rec_ep, u = w sinh s0 and w ep^3 ≥ 1: b_+(u) = e^{w gc(s0)}(2 pi w cosh s0)^{-1/2}(Rm(s0)+er), abs(er) ≤ C'(w ep^3)^{-1/2} (principal root). By s -> -s the same formula holds for b_- on Reg_-.

Proof. Let s0 = sg0+i tau0, tau0 ≥ 0 (conjugation), and Gx(x) = cosh(s0+x)-(s0+x)sinh s0-gc(s0) = cosh s0(cosh x-1)+sinh s0(sinh x-x). Both cosh s0 and sinh s0 lie in the closed first quadrant, abs(cosh s0)+abs(sinh s0) ≥ 1, abs(cosh s0) ≥ c ep.

*Up.* x = x1+ix2 = r e^{7 pi i/24}, r ≥ 0, until Im(s0+x) = pi or x2 = 2. There cosh x-1 and sinh x-x lie in the open second quadrant: cosh x1 cos x2 < 1, sinh x1 cos x2 < x1, sin x2 > 0, cosh x1 sin x2 > x2 (x2 = 1.303..x1, x2 ≤ 2; the ranges of the two arguments on this path are computed in NEAR_TWO_3.md, proof of Lemma N3.3 (i)). So Re Gx ≤ -c abs(cosh s0)r^2-c abs(sinh s0)r^3.  
If x2 = 2 is reached first, go right on that line to Re s = 4; the four inequalities persist and Re Gx decreases. Then go up to 4+i pi: there Re(cosh s-s sinh s0) ≤ -0.41 cosh 4+pi cosh 1.3 < -5, while Re gc(s0) ≥ -1.3 sinh 1.3 > -2.3 (for w large; s1 differs from 1.3 by O(1/w)).  
If Im s = pi is reached first, go right on this line to 4+i pi; there Re Gx decreases, since its derivative is -sinh(Re s)-Re sinh s0.

*Down.* x = -r e^{5 pi i/12}, 0 ≤ r ≤ 1/2: Re Gx ≤ -c abs(cosh s0)r^2-c Im(sinh s0)r^3. Indeed the quadratic term has its argument in [5 pi/6,4 pi/3]; the cubic term belonging to Im sinh s0 has the good sign; the one belonging to Re sinh s0 ≤ Re cosh s0 is absorbed by the quadratic term; the higher terms are smaller. At the end point r = 1/2 we have x = -0.1294..-0.4829..i, cosh x-1 = -0.1069..+0.0602..i, sinh x-x = 0.0144..+0.0146..i, and so  
&emsp;Re Gx ≤ -cosh sg0(0.092 cos tau0+0.0146 sin tau0) ≤ -0.0146.  
Then go vertically down to Im s = -pi. With sg' = sg0-0.129.. and Im s = u' ≤ tau0-0.48 the derivative of Re Gx in u' is cosh sg0 sin tau0-cosh(sg')sin u' ≥ 0, so Re Gx decreases on the way down. Then go right to 4-i pi. The derivative there is -sinh(Re s)-Re sinh s0, positive only for Re s < 0, so the increase is at most cosh(0.1295)-1 < 0.0085.

So the part away from abs(x) ≤ 1/2 is O(e^{-cw}) relatively. Near s0 the exponent is w cosh s0 x^2/2+O(w abs(x)^3), Rm(s0+x) = Rm(s0)+O(abs(x)), and abs(e^y-1) ≤ abs(y)max(1,abs(e^y)); this gives the relative error C'(w abs(cosh s0)^3)^{-1/2}+C'(w abs(cosh s0))^{-1/2}. ∎

**Lemma N1.2.** b_-(u)-b_+(u) = (sin(pi u)/pi)Kc(u), Kc(u) = int_{-4}^4psi(y+i pi)e^{-uy}dy. For u = iw sin tau, abs(tau) ≤ pi/2-ep, w ep^3 ≥ 1: Kc = e^{-w gc(i tau)}(2 pi/(w cos tau))^{1/2}(Rm(i pi-i tau)+O(C'(w ep^3)^{-1/2})), where gc(i tau) = cos tau+tau sin tau.

Proof. The first formula is Cauchy's theorem for the rectangle with corners ±4±i pi, as psi has period 2 pi i. For the second one shift the path to y = -i tau+x: the exponent is -w[cosh x cos tau+tau sin tau]+iw sin tau(sinh x-x). On the vertical ends the real part, divided by w, is -cosh 4 cos y'-y' sin tau with y' in [0,tau] (for tau ≥ 0). It is convex in y', so it is ≤ max(-cosh 4, -cosh 4 cos tau-tau sin tau) ≤ -gc(i tau)-c ep. The rest is as in the proof of Lemma N1.1. ∎

*Zero-free regions.* By Lemma N1.1, if w ep^3 is at least a constant m0 = m0(C), b_+ has no zero on Reg_+, and log b_+ (real on the real axis) is defined there; the same holds for b_- on Reg_-. On the common side u = iw sin tau Lemmas N1.1 and N1.2 give, with e' = pi/2-abs(tau),

**(15.2)** abs(b_-/b_+-1) ≤ C' exp(-2w(sin e'-e' cos e')) ≤ C'e^{-cw ep^3},

since sin e'-e' cos e' increases and is ≥ ce'^3. We choose m0 also so large that C'e^{-c m0} < 1/2. Then the two logarithms, which are both real at u = 0, agree on the common side up to this order.

Put Fh_+-(u) = b_+-(u)^pe^{pu zeta/w}pi/sin(pi u). The integers k with abs(k) < w sinh s1 are in Reg_+ or Reg_- (0 lies on the common side; Fh_--Fh_+ is regular at 0, and the half residues add up). So

**(15.3)** Sn(zeta) = (1/2 pi i)[int_{dReg_+}Fh_++int_{dReg_-}Fh_-]+tails = CUT+LINES+ARCS+tails, CUT = (1/2 pi i)int_{-iw cos ep}^{iw cos ep}(Fh_--Fh_+)du;

LINES are the parts with tau = ±(pi/2-ep), and ARCS those with abs(Re s) = s1.

*Tails.* b_k ≤ psi(±s1)e^{-abs(k)s1} ≤ C'e^{w(cosh s1-s1 sinh s1)}e^{-s1(abs(k)-w sinh s1)}, so the tails are O(e^{-0.4w}).

*LINES, ARCS.* abs(e^{pu zeta/w}) ≤ C', abs(du) = w abs(cosh s)abs(ds), abs(b)^2 ≤ C'e^{2w Re gc}/(w abs(cosh s)). So abs(Fh du) ≤ C'e^{Bw}e^{kap w Re gc}(w abs(cosh s))^{-kap/2}abs(ds), where for Im u ≥ 0 and s = sg+i tau

**(15.4)** Bw = 2w cos tau(cosh sg-sg sinh sg)-w(pi-2 tau)cosh sg sin tau, Re gc = cos tau(cosh sg-sg sinh sg)+tau cosh sg sin tau.

(On ARCS near the real axis abs(sin(pi u)) ≥ c, as w sinh s1 has distance ≥ 1/4 from the integers and Re u changes there by O(1/w) while abs(Im u) ≤ 1.)  
On LINES: Bw = 2w[cosh sg(sin ep-ep cos ep)-sg sinh sg sin ep] ≤ C'w ep^3-cw ep sg^2. On ARCS: Bw ≤ -cw cos tau.

*CUT.* Fh_--Fh_+ = pb_+^{p-1}(b_--b_+)(1+O(e^{-cw ep^3}))e^{pu zeta/w}pi/sin(pi u), so with Lemmas N1.1, N1.2 and du = iw cos tau d tau

**(15.5)** CUT = (p/2 pi)int_{abs(tau)≤pi/2-ep} b_+^{kap}[Rm(i tau)Rm(i pi-i tau)+O(C'(w ep^3)^{-1/2})]e^{ip zeta sin tau}d tau.

## 16. Bounded Delta: the three cases

After passing to subsequences, Rm -> Rm_oo locally uniformly on abs(Re s) < 5 with abs(Rm_oo(±i pi/2)) ≥ 1/C', and one of three cases holds: kap w converges; or kap w -> oo and kap w^{1/3} is bounded; or kap w^{1/3} -> oo. (Note w/v -> 1.)

**Case N1a: kap w -> x0 in [0,oo).** Let ep = w^{-1/3}(log w)^{1/4}. Then kap w Re gc and kap w are bounded, and kap log w -> 0. LINES ≤ exp(C'(log w)^{3/4})(w ep)^{-1/2} -> 0; ARCS ≤ C'int e^{-cw cos tau}d tau -> 0. In (15.5) b_+^{kap} -> e^{x0(cos tau+tau sin tau)} uniformly. With t = sin tau:

**(16.1)** Sn(zeta) -> H(zeta) = (1/pi)int_{-1}^1e^{2i zeta t}e^{x0 ph(t)}Wt(t)dt/sqrt(1-t^2), ph(t) = sqrt(1-t^2)+t arcsin t, Wt(sin tau) = Rm_oo(i tau)Rm_oo(i pi-i tau).

H is not 0, as Wt is analytic near (-1,1) and not 0, and the Fourier transform is injective. By Proposition N1.3 H has no multiple zero.

**Case N1b: xk := kap w -> oo, kap w^{1/3} ≤ a1.** Let ep = M1w^{-1/3} with a constant M1, M1^3 ≥ m0(C), chosen below, and Un = e^{xk pi/2}xk^{-1/2}. Constants C'' may depend on M1. We have kap log w -> 0. We first bound absolute values in (15.3).

*CUT.* abs(Fh_--Fh_+)abs(du) ≤ C''e^{xk gc(i tau)}d tau. This follows from
&emsp;**(16.2)** b_-^p-b_+^p = (b_-^2-b_+^2)b_+^{kap}+b_-^2(b_-^{kap}-b_+^{kap}),  
abs(b_-^2-b_+^2) = abs(b_--b_+)abs(b_-+b_+) and abs(b_-^{kap}-b_+^{kap}) ≤ C''kap abs(b_--b_+)abs(b_+)^{kap-1}. With e' = pi/2-abs(tau), gc(i tau) ≤ pi/2-ce'^2. So the total is ≤ C''Un, and the part with e' > om xk^{-1/2} is o(Un) if om -> oo.

*LINES.* Re gc ≤ (pi/2)cosh sg+ep^3, so Bw+xk Re gc ≤ xk pi/2+C''-(cM1-Ca1)w^{2/3}sg^2. For M1 large the total is ≤ C''e^{xk pi/2}w^{-1/3} ≤ C''Un (as xk ≤ a1w^{2/3}), and the part with sg > om w^{-1/3} contributes o(Un).

*ARCS.* The exponent is ≤ -cM1w^{2/3}+Ca1w^{2/3}, so ARCS = o(1) for M1 large.

*Linearization.* L(u) := w gc(s) has dL/du = -s and L(iw) = w pi/2. For a point u of the contour with Im u > 0 consider the segment from iw to u. It stays on one side of the slit {iy : y ≥ w}, that is, in the closed right half-plane for b_+ and in the closed left one for b_-. With y' = s-i pi/2 we have u/w-i = 2i sinh^2(y'/2), so abs(y') ≤ C abs(u/w-i)^{1/2} along the segment, and at its end abs(u/w-i) ≤ C(e'+abs(sg))^2. Hence

&emsp;abs(L(u)-L(iw)+(i pi/2)(u-iw)) ≤ sup abs(s-i pi/2)abs(u-iw) ≤ Cw(e'+abs(sg))^3.

On the parts of the contour that remain after removing the o(Un)-parts above (e' ≤ om xk^{-1/2} on CUT, abs(sg) ≤ om w^{-1/3} on LINES), with Im u > 0, kap times this is ≤ C(om^3xk^{-1/2}+om^3kap) -> 0 for om -> oo slowly, and u/w -> i. So there, by Lemma N1.1 and kap log w -> 0,

&emsp;b_+-^{kap}e^{pu zeta/w} = e^{2i zeta}e^{xk pi/2}e^{-i kap pi(u-iw)/2}(1+o(1)).

The factor 1+o(1) is not the same for b_+ and b_-. On CUT, where a difference is taken, we use (16.2): by the above estimate of b_-^{kap}-b_+^{kap} its second term is ≤ C''kap abs(b_-)abs(b_--b_+)abs(b_+)^{kap}, which contributes O(kap Un) = o(Un), and in its first term only b_+^{kap} occurs. Hence the part of (15.3) with Im u > 0 is e^{2i zeta}e^{xk pi/2}I2+o(Un), where I2 is the same part of the contour integral with b_+-^2e^{-i kap pi(u-iw)/2} in place of b_+-^pe^{pu zeta/w}.

*The comparison integral.* The same bounds hold for this integrand: abs(e^{-i kap pi(u-iw)/2}) = e^{kap pi(Im u-w)/2}, on CUT Im u-w = -w(1-cos e') ≤ -cwe'^2, on LINES Im u-w ≤ w(cosh sg-1) ≤ Cw sg^2, which is absorbed for M1 large as before, and likewise on ARCS. Its part with Im u ≤ 0 is O(C''e^{-xk pi/2}). So by residues, exactly as in (15.3),

&emsp;I2 = sum (-1)^kb_k^2e^{-i kap pi k/2}e^{-xk pi/2}+o(xk^{-1/2}) = e^{-xk pi/2}(1/2 pi)int_{-pi}^{pi}psi(s_k+i al)psi(s_k-i al)d al+o(xk^{-1/2}), s_k = i(pi/2-kap pi/4).

Here psi(s_k+i al)psi(s_k-i al) = e^{2w sin(kap pi/4)cos al}Rm(s_k+i al)Rm(s_k-i al), and 2w sin(kap pi/4) = xk pi/2+O(w kap^3) -> oo, w kap^3 = O(1). Laplace's method at al = 0 gives I2 = Ab(Rm(i pi/2)^2+o(1)) with Ab > 0, Ab ≥ c''xk^{-1/2}.

The part of (15.3) with Im u < 0 is the conjugate expression at conj(zeta). So Sn(zeta)/(e^{xk pi/2}Ab) -> 2 abs(Rm_oo(i pi/2))^2cos(2 zeta+b0) with a real b0 = 2 arg Rm_oo(i pi/2). This function is not 0 and has only simple zeros.

**Case N1c: kap -> 0, kap w^{1/3} -> oo.** Let ep = pi/2-pi/p = e_kap = pi kap/(2p), th = pi/p, so w ep^3 -> oo. *Upper LINES*, those of Reg_+ and Reg_- together, traversed from left to right: pi/sin(pi u) = -2 pi i e^{i pi u}(1+O(e^{-cw})), and we get the integral over -s1 ≤ sg ≤ s1 of

&emsp;exp(Mx(sg))(2 pi w cosh s)^{-p/2}(Rm(s)+o(1))^pe^{pu zeta/w}w cosh s, s = sg+i th, Mx(sg) = pw gc(s)+i pi w sinh s, Mx'(sg) = -pw sg cosh s, Mx(0) = pw cos th.

So Re Mx ≤ Mx(0)-cw ep sg^2. The relevant width (w ep)^{-1/2} is o(ep), so cosh s = (sin ep)(1+o(1)) there; elsewhere (w abs(cosh s))^{1-p/2} is not larger. The cubic part of Mx is O(w abs(sg)^3), which at this width is O((w ep^3)^{-1/2}) = o(1). Result: Ace^{2i zeta}(Rm(i pi/2)^2+o(1)), Ac = p^{-1/2}(2 pi w sin ep)^{(1-p)/2}e^{pw sin ep}. The lower LINES give the conjugate expression at conj(zeta).

*CUT.* CUT ≤ C'int exp(kap w gc(i tau))(w cos tau)^{-kap/2}d tau ≤ C'(w sin ep)^{-kap/2}e^{kap w gc(i th)}/(kap w ep), as d gc(i tau)/d tau = tau cos tau. Since kap th = pi-2th = 2ep,  
&emsp;pw sin ep-kap w gc(i th) = 2w(sin ep-ep cos ep) ≥ cw ep^3,  
so CUT/Ac ≤ C'e^{-cw ep^3}(w ep^3)^{-1/2} -> 0.

*ARCS.* The exponent is pw cos tau(cosh s1-s1 sinh s1)-(pi-p tau)w cosh s1 sin tau ≤ -cw ep for 0 ≤ tau ≤ th, so ARCS/Ac -> 0. The same holds for the tails.

So Sn/Ac -> 2 abs(Rm_oo(i pi/2))^2cos(2 zeta+b0), which is not 0 and has only simple zeros. In all three cases we have the contradiction announced after (15.1). With Proposition N1.3 this proves Theorem N1. ∎

## 17. The transition functions

**Proposition N1.3.** Let x0 ≥ 0 and Wt as in (16.1). Then H has only real zeros, all simple.

Proof. *The weight Wt.* For one factor with T ≤ 1 (for T > 1 replace (T,i) by (1/T,-i)):

&emsp;(1+Te^{i tau})(1-Te^{-i tau})e^{-T(e^{i tau}-e^{-i tau})} = (1-T^2+2iTt)e^{-2iTt}, t = sin tau.

In the limit n -> oo the T_i ≤ 1 have, on a subsequence, limits T_l with sum T_l^2 ≤ 2C, and so have the 1/T_i for T_i > 1. The factors with T_i -> 0 (or 1/T_i -> 0) contribute lim prod = exp(-(Q0/2)(e^{2i tau}+e^{-2i tau})) = exp(-Q0(1-2t^2)), Q0 ≥ 0. So with signs, T_l in [-1,1] without 0, sum T_l^2 < oo, Q0 ≥ 0:

**(17.1)** Wt(t) = const e^{2Q0t^2}prod_l(1-T_l^2+2iT_lt)e^{-2iT_lt}, const > 0.

*No factors.* wgt(t) = e^{x0 ph(t)+2Q0t^2}(1-t^2)^{-1/2} is even, positive, integrable, and strictly increasing on (0,1): ph' = arcsin t, so (log wgt)' ≥ x0 arcsin t+t/(1-t^2) > 0. By Lemma N1.4 below int_0^1wgt(t)cos(2 zeta t)dt has only real, simple zeros. Call this function, normalized like H, Hb. It is of exponential type, bounded on the real line and has only real zeros, so it is in the Laguerre-Polya class.

*One factor.* Multiplying the weight by 1-T^2+2iTt is the operator g -> cg+Tg' with c = 1-T^2, and multiplying it by e^{-2iTt} is the shift zeta -> zeta-T. Both preserve the Laguerre-Polya class, so all functions below are in this class. **If g2 = cg+Tg', T ≠ 0, g ≠ 0 in this class and not of the form ae^{bz}, has a zero of order k ≥ 2 at z0, then g has a zero of order k+1 at z0.**  
Indeed all zeros are real. If g(z0) ≠ 0, then g2/g = c+Tg'/g has the derivative T(g'/g)' ≠ 0 at z0, so the zero of g2 is simple. So g has some order j ≥ 1 at z0; then g2 has the order j-1 there, that is j = k+1.  
(Fourier transforms of integrable functions on [-1,1] tend to 0 on the real line, so none of our functions is ae^{bz} with a ≠ 0. The case c = 0, T = ±1, is included.)

*Finitely many factors.* A zero of order ≥ 2 of H would give one of order ≥ 3 of a shift of Hb, or H is Hb itself: impossible.

*Infinitely many factors.* Let W_l be H with the first l factors removed from (17.1), with the same normalization, and s_l = T_1+...+T_l. If H has a zero of order ≥ 2 at z0, then by the one-factor statement, applied l times, W_l has a zero of order ≥ l+2 at z0-s_l. W_l is the transform of a function on [-1,1] whose integral in absolute value is bounded by C, so abs(W_l^{(j)}) ≤ C2^j on the real line, and by Taylor's formula for real z

&emsp;abs(W_l(z)) ≤ C(2 abs(z-z0+s_l))^{l+2}/(l+2)!.

As abs(s_l) ≤ (l sum T^2)^{1/2} = O(l^{1/2}), W_l(z) -> 0 for each real z. But W_l tends locally uniformly to a positive multiple of Hb, and Hb is not 0: contradiction. The zeros of H are real, since H is a limit of functions of the class. ∎

(For x0 = 0, Q0 = 0 and without factors H(zeta) is, up to a constant factor, the Bessel function of order 0 at the point 2 zeta.)

**Lemma N1.4 (a theorem of Polya, in the form used above).** Let wgt be continuously differentiable on [0,1), wgt(0) > 0, wgt' > 0 on (0,1), and int_0^1wgt(t)dt < oo. Then all zeros of U(z) = int_0^1wgt(t)cos(zt)dt are real and simple.

Proof. For n ≥ 2 let a_k = n int_{k/n}^{(k+1)/n}wgt(t)dt, 0 ≤ k ≤ n-1, and pn(x) = sum_k a_kx^k. As wgt increases strictly, 0 < a_0 < a_1 < ... < a_{n-1}.

*The zeros of pn lie in abs(x) < 1.* We have (1-x)pn(x) = a_0+sum_{k=1}^{n-1}(a_k-a_{k-1})x^k-a_{n-1}x^n. For abs(x) ≥ 1 the first two terms have together a modulus ≤ abs(x)^{n-1}(a_0+sum(a_k-a_{k-1})) = a_{n-1}abs(x)^{n-1} ≤ a_{n-1}abs(x)^n. So a zero with abs(x) ≥ 1 requires equality everywhere, that is, abs(x) = 1 and a_0, (a_1-a_0)x of the same argument, so x = 1. But pn(1) > 0.

*U has only real zeros.* Let x_1, ..., x_{n-1} be the zeros of pn. For x = e^{i theta}, theta real,

&emsp;**(17.2)** d arg pn(e^{i theta})/d theta = sum_j Re(x/(x-x_j)) > (n-1)/2,

as Re(1/(1-r)) > 1/2 for abs(r) < 1. All zeros are in the unit disc, so arg pn(e^{i theta}) increases by 2 pi(n-1) on [0,2 pi], and Re pn(e^{i theta}) vanishes at 2(n-1) or more points of the unit circle. These are zeros of x^{n-1}(pn(x)+pn(1/x)), a polynomial of degree 2(n-1) which is not 0 at x = 0. So it has no other zeros, and

&emsp;U_n(z) := (1/n)sum_k a_kcos(kz/n) = (1/(2n))(pn(e^{iz/n})+pn(e^{-iz/n}))

has only real zeros. By the choice of the a_k, U(z)-U_n(z) = sum_k int_{k/n}^{(k+1)/n}wgt(t)(cos(zt)-cos(zk/n))dt, which is ≤ C_r/n for abs(z) ≤ r. So U_n -> U locally uniformly, and U(0) > 0. By Hurwitz's theorem U has only real zeros.

*The zeros are simple.* Let E1(z) = int_0^1wgt(t)e^{izt}dt; for real z its real part is U(z). First, E1(z0) ≠ 0 for real z0. This is clear for z0 = 0. For z0 ≠ 0 integrate by parts, with e^{iz0t}-e^{iz0} as the antiderivative of iz0e^{iz0t}:

&emsp;iz0e^{-iz0}E1(z0) = wgt(0)(1-e^{-iz0})+int_0^1wgt'(t)(1-e^{-iz0(1-t)})dt.

There is no boundary term at t = 1, as (1-t)wgt(t) ≤ int_t^1wgt -> 0, and the integral converges absolutely for the same reason. The real part is wgt(0)(1-cos z0)+int_0^1wgt'(t)(1-cos(z0(1-t)))dt > 0. Second, (1/n)pn(e^{iz/n}) -> E1(z) locally uniformly, as for U_n, and by (17.2) the imaginary part of its logarithmic derivative is ≥ (n-1)/(2n) at real z. So Im(E1'/E1) ≥ 1/2 on the real line. If U(z0) = U'(z0) = 0 for a real z0, then E1(z0) and E1'(z0) are both purely imaginary, and E1'/E1 is real at z0: contradiction. ∎
