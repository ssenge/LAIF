# Relaxation of a critically driven, collectively decaying spin
Numbers in square brackets refer to the list at the end.

Setting: L rho = (1/S) D[J] rho, J = S^- + i w S, D[J]rho = J rho J^+ - (1/2){J^+J, rho}. This equals H = w S_x with jump S^(-1/2) S^-.
m = eigenvalue of S_z. A^+ is the adjoint of A, except that S^+ and S^- are the raising and lowering operators; s_min, s_max are the smallest and largest singular values. L^\* = Heisenberg generator. sigma = steady state = (J^+J)^(-1)/Z = T T^+/Z, T = J^(-1) (known [1]; J is triangular with diagonal iwS, so invertible; J sigma J^+ = 1/Z gives L sigma = 0. Unique: 1, J, J^+ generate the irreducible spin algebra and sigma is faithful).
C denotes constants independent of S. Labels: PROVED (written proof here), NUMERICAL (floating point), HEURISTIC, OPEN.

Units: H = w S_x and the jump operator S^(-1/2) S^- fix the unit of time. The critical drive is w = 1; the critical window is w = 1 + delta S^(-2/3).

## 0. Summary of scaling
S_z typical ~ S^(2/3), so **typical S_z/S ~ S^(-1/3); only the rms is ~ S^(-1/6)**, because the limit law has a tail 1/P^2.
Relaxation takes at least c S^(1/3) (Theorems 3, 5). For delta > -3/8 it takes at most C S log S and the eigenvalue gap is at least c/S (Theorem 6). No upper bound for the eigenvalue gap is proved, and the true power between S^(1/3) and S log S for the mixing time is OPEN.
The scaling, the window and the normalisation constant c(delta) were found before by non-rigorous arguments [2]. The model is that of cooperative resonance fluorescence [3], [7], also called boundary time crystal [8]; [7] was not read.
Constants in Theorems 1-3 are uniform for delta in compact sets, by the same bounds.

## 1. Steady state. PROVED
Embed C^(2S+1) in L^2(R): basis vector m -> S^(1/3) \* indicator of the cell of width S^(-2/3) at P = m S^(-2/3), after the diagonal gauge psi(m) = (-i)^m phi(m). Let w = 1 + delta S^(-2/3), delta fixed, Phi(P) = P^3/6 + delta P, and let t be the integral operator with kernel t(P,P') = 1\_{P'>P} exp(Phi(P)-Phi(P')).

**Theorem 1.** S^(1/3) T -> t in Hilbert-Schmidt norm, up to sign and phase. Hence S^(2/3) Z -> c(delta) = sqrt(pi) int_0^inf r^(-1/2) exp(-r^3/12 - 2 delta r) dr, sigma -> t t^+/c in trace norm, and S_z/S^(2/3) converges in law to the density

    pi(P) = c^(-1) int_P^inf exp(2Phi(P)-2Phi(P')) dP'.  c(0) = (sqrt(pi)/3) 12^(1/6) Gamma(1/6) = 4.97605.

Proof. With a_l^2 = S(S+1) - l(l-1) = N^2 - (l-1/2)^2, N = S+1/2, J phi = g reads (up to phase) a\_{m+1} phi(m+1) - wS phi(m) = g(m). Solving downwards from m = S:

    |T(m,m')| = (wS)^(-1) prod_{l=m+1}^{m'} a_l/(wS) for m' >= m, and 0 otherwise.   (1)

All products have one sign in this gauge. Put n = m'-m, X = (m+m')/2. The sum of (l-1/2)^2 over the n factors is n X^2 + n(n^2-1)/12. From 1-u <= e^(-u),

    prod a_l^2/(wS)^2 <= exp( C n S^(-2/3) - c0 (n X^2 + n(n^2-1)/12)/S^2 ).   (2)

In the variables r = n S^(-2/3), x = X S^(-2/3), the kernel of S^(1/3)T is S \* T(m,m') (cell size S^(-2/3)). For fixed (r,x), 1-u = e^(-u+O(u^2)) gives convergence of its square to exp(-x^2 r - r^3/12 - 2 delta r) = t^2. By (2) it is dominated for n >= 1 by C exp(C r - c1 x^2 r - c1 r^3), integrable over r>0, x in R (the x-integral gives r^(-1/2)); replacing r, x by points of the same or a neighbouring cell changes only constants, as cells with n>=1 have comparable r and cells in x can be summed directly. The diagonal n = 0 contributes (2S+1) S^(-4/3) -> 0. So squared kernels converge in L^1 and pointwise, hence kernels converge in L^2. T -> TT^+ is continuous from Hilbert-Schmidt to trace norm. The x-integral of t^2 gives c(delta). QED

**Theorem 2.** For w = 1 + delta S^(-2/3): S^(1/3) E_sigma[(S_z/S)^2] -> 2/c(delta). So rms(S_z/S) ~ sqrt(2/c) S^(-1/6), = 0.63398 S^(-1/6) at w = 1.
Proof. Z sigma_mm = sum\_{m'} |T(m,m')|^2. In (2), n X^2 + n^3/12 = n(m^2 + m n + n^2/3) >= n m^2/4. So for |m| >= A S^(2/3), A large, Z sigma_mm <= C/m^2, and m^2 Z sigma_mm <= C. For fixed y = m/S in (-1,1), y != 0, the products in (1) are locally geometric with ratio 1-y^2 (tails exponentially small by the same bound), so S^2 Z sigma_mm -> 1/(1-(1-y^2)) = 1/y^2. Dominated convergence: sum_m (m/S)^2 sigma_mm = Z^(-1) S^(-1) (int\_{-1}^{1} dy + o(1)) = 2/(S Z)(1+o(1)). The part |m| < A S^(2/3) contributes at most A^2 S^(-2/3). QED
NUMERICAL (check.py): S^(2/3)Z = 5.461, 5.248, 5.135 and rms\*S^(1/6) = 0.640, 0.632, 0.630 at S = 100, 400, 1600.

## 2. An exact identity and an elementary lower bound on relaxation. PROVED
**Lemma.** For F = f(S_z), d(m) = f(m-1)-f(m), e(m) = d(m+1) = f(m)-f(m+1), any w:

    L^*F = (1/2S) [ J^+ e J + V ],  V(m) = (S(S+1)-m^2+m) d(m) - w^2 S^2 e(m).

Proof. L^\*F = (1/2S)(J^+[F,J] + h.c.) (h.c. = adjoint of the preceding term) and [F,J] = S^- d. Thus L^\*F = (1/2S)(2 S^+S^- d - iwS(S^- d - d S^+)). Now S^- d = e S^-, d S^+ = S^+ e, and J^+ e J = S^+ e S^- + iwS(S^+ e - e S^-) + w^2S^2 e with S^+ e S^- = S^+S^- d. Insert. QED (Also checked numerically to 1e-10.)

**Theorem 3.** Let w = 1 + delta S^(-2/3), h in C_c^2(R), F = h(S_z/S^(2/3)), and 0 <= rho_0 <= M sigma. Then |d/dt tr(rho_t F)| <= C_h (1+M) S^(-1/3) for all t. Consequently:
(a) there are c, eta > 0 with sup over states of ||rho_t - sigma||\_1 >= eta for all t <= c S^(1/3): the trace-norm mixing time is at least c S^(1/3);
(b) the largest g with ||e^{tL^\*}X||\_KMS <= e^{-gt}||X||\_KMS on tr(sigma X)=0 (gap of the KMS-symmetrised generator), <X,Y> = tr(sigma^(1/2)X^+sigma^(1/2)Y), satisfies g <= C S^(-1/3).
Proof. rho_t <= M sigma for all t (positivity, sigma stationary). So |tr rho_t J^+eJ| <= M tr(J sigma J^+ |e|) = M Z^(-1) sum|e| <= M C S^(2/3) (sum|e| <= total variation of h). Next V = S^2(d-e) + (S+m-m^2)d + (1-w^2)S^2 e; d, e = O(S^(-2/3)) with |m| <= C S^(2/3) on the support, d-e = O(S^(-4/3)), 1-w^2 = O(S^(-2/3)); so ||V|| <= C S^(2/3). Divide by 2S.
(a) Take 0<=h<=1 nonconstant, rho_0 = sigma^(1/2)F sigma^(1/2)/tr(sigma F) <= sigma/tr(sigma F). By Theorem 1 tr(rho_0F) - tr(sigma F) tends to Var_KMS(h)/tr(sigma_inf h) > 0 (strict Cauchy-Schwarz: sigma_inf = tt^+/c is faithful as t^+ is injective, h not constant). The difference moves at speed <= C S^(-1/3).
(b) Let 0<=h<=1. For X = F - tr(sigma F): -<X, L^\*X> = -tr(sigma^(1/2)F sigma^(1/2) L^\*F) <= C S^(-1/3) by the first part for the unnormalised operator sigma^(1/2)F sigma^(1/2) <= sigma (M=1; trace <= 1 is all that was used), and <X,X> tends to a positive number. QED

**Warning for the GNS choice (PROVED).** -2Re tr(sigma X^+ L^\*X) = (1/S) tr(sigma |[J,X]|^2), which vanishes for X = S^-. On complex observables the GNS-symmetrised gap is exactly 0 for every S and w. The right real form is N(X) = tr sigma(X^+X + XX^+), equivalently GNS on self-adjoint X; there the dissipation is strictly positive (Theorem 6). Symmetrised gaps are lower bounds for the eigenvalue gap, never upper bounds.

## 3. Limit equation for S_z and its eigenvalues
**Limit generator (motivation only; Theorem 5 derives G independently).** K = q + i p^2/2, D[K]. For functions of p the action closes exactly: D[K]^\* f(p) = (1/2) f'' -+ (1/2)p^2 f' (sign = orientation of p). With P = S_z/S^(2/3): G f = (1/2)f'' + (P^2/2 + delta) f'. This is Brownian motion in the saddle-node normal form, leaving at +inf and re-entering at -inf; pi is its stationary density, of the type known from [5].

**Proposition 4 (PROVED).** delta = 0. Numbers lambda != 0 for which rho in L^1, rho != 0, solves (1/2)rho'' - ((P^2/2)rho)' = -lambda rho with equal probability flux at +-inf are exactly lambda = (1/2) mu_n e^{+-i pi/3}, n >= 1, where 0 < mu_1 < mu_2 < ... are the eigenvalues of the self-adjoint problem

    -psi'' + s psi = mu psi/s on (0,inf), psi(0) = 0.

So Re lambda = mu_n/4. NUMERICAL (Laguerre basis, 41 functions): mu_1 = 2.140700, mu_2 = 5.480942; mu_1/4 = 0.535175; lambda_1 = 0.53518 +- 0.92695 i.
Proof. rho is a tempered distribution; the flux (P^2/2)rho - rho'/2 has derivative lambda rho in L^1, so it has limits at +-inf. Fourier transform R(k) = int rho e^{-ikP}: R is continuous, bounded and R'' = (-ik + 2i lambda/k) R for k != 0. Integrating the equation over R, equal fluxes give lambda R(0) = 0. For k > 0 put k = e^{i pi/6}s: psi_ss = (s - mu/s) psi with mu = 2 lambda e^{-i pi/3}. Solutions extend analytically off 0; at infinity they behave like s^(-1/4)exp(-+(2/3)s^(3/2)), and on arg s = -pi/6 as on arg s = 0 the recessive solution is the same one and the other grows, so boundedness selects it. With R(0)=0 it vanishes at s = 0. Hence mu is an eigenvalue of the real problem: multiply by conj(psi) and integrate on s>0: int |psi'|^2 + s|psi|^2 = mu int |psi|^2/s, so mu is real positive; the inverse operator is compact in the weight 1/s (Hardy at 0, s at infinity), so the spectrum is discrete; simple as recessive solutions are unique. For k < 0 the conjugate equation gives mu = 2 lambda e^{+i pi/3}. Conversely put R = psi_n(e^{-i pi/6}k) for k > 0 and R = 0 for k < 0. At 0+, R = R'(0+)k + O(k^2) (the kink at 0 gives a delta in R'', which the factor k in the equation removes), so rho = const P^(-2)(1+o(1)) at both ends with the same constant: rho in L^1, equal fluxes. QED

Left eigenfunction: f_1(P) = int\_{-inf}^P rho_1(-u)du + const satisfies G f_1 = -lambda_1 f_1 (differentiate; f' obeys the equation of rho(-P)), f_1(inf) = f_1(-inf) since int rho_1 = 0, bounded, f_1 - f_1(inf) = O(1/P), f_1' = O(P^(-2)).

**Theorem 5 (PROVED).** w = 1. Let rho_0^S = sigma^(1/2) h(S_z/S^(2/3)) sigma^(1/2)/norm, h >= 0 in C_c^inf fixed. Then for all t >= 0

    lim_S tr( rho^S(S^(1/3)t) f_1(S_z/S^(2/3)) ) = a_h e^{-lambda_1 t}, and h can be chosen with a_h != 0.

**Corollary.** liminf_S sup_rho ||rho(S^(1/3)t) - sigma||\_1 >= c e^{-mu_1 t/4}, c > 0, all t. If along some sequence S_k -> inf ||rho_t - sigma||\_1 <= M e^{-gamma S_k^(-1/3)t} for all initial states with M independent of k, then gamma <= mu_1/4 = 0.5352. (We do not claim that mu_1/4 is sharp: at small S the exact value of S^(1/3) gap(S) is already smaller.) The mixing time to accuracy eta is at least (4/mu_1) S^(1/3)(log(1/eta) - C)(1+o(1)).
(tr(sigma f_1) -> pi(f_1) = 0 because lambda_1 != 0.) This concerns one observable, special initial states and fixed rescaled times: lambda_1 is **not** shown to be a limit of eigenvalues of L. The same proof works for every lambda_n.

Proof of Theorem 5. *Symbols.* P_n = coherent projector at n = (x,y,z) in the unit sphere, dnu = (2S+1)dn/4pi, int P_n dnu = 1, Q_rho = tr(rho P_n). With D_a = nabla_a + i(n x nabla)\_a: S_a P_n = (S n_a + D_a/2)P_n and P_n S_a = (S n_a + conj(D_a)/2)P_n (spin 1/2 by the Pauli algebra; general S by the product rule on 2S factors). Let j = x - iy + iw. Left and right multiplications give, after integration by parts, with F = int f P_n dnu:

    L^*F = int (Lf) P_n dnu, Lf = v.grad f + S^(-1)Bf, v_z = wy - x^2 - y^2, v_x = xz,

where B is a second order operator with smooth S-independent coefficients (up to 1/S corrections) and B1 = 0 (int b P_n dnu = 0 for the zeroth-order coefficient b, a polynomial of low degree, and f -> int f P_n dnu is injective on degrees <= 2S; this also excludes a zeroth-order term at order S^0). At n0 = (0,1,0), w = 1, j = 0, D\_+ = D\_- = d_x + i d_z and the conjugates are d_x - i d_z; the second order part is (1/4)(d_x^2+d_z^2) - (1/4)(d_x^2-d_z^2) = (1/2)d_z^2.
Near n0, v_z = (z^2-x^2)/2 + O(|x|^3+|z|^3) (in fact quartic).
*Lemma A.* Let g = phi(S^(1/3)z)chi(x,y), 0 <= g <= 1, phi, chi smooth, phi of compact support, Area = area of supp g on the sphere. Then int |j|^2 g Q_sigma dnu <= C S^(-1/3) Area + o(S^(-2/3)), C independent of chi, the o-term depending on chi (hence on eps; S -> inf is always taken before eps -> 0).
Proof. J^+P_nJ = (S conj(j) + D\_+/2)(S j + conj(D)\_-/2)P_n (conj(D)\_- = conj(D_x) - i conj(D_y)). Pair with sigma and use J sigma J^+ = 1/Z:

    Z^(-1) int g dnu = int Q_sigma [S^2|j|^2 g + E]dnu, |E| <= C(S + S|j||grad g| + |grad^2 g| + |grad g| + 1)1_{supp g} <= C(S + S^(4/3)|j|)1_{supp g}.

The left side is <= C S^(5/3) Area. Let a = S^2 int |j|^2 g Q_sigma. By Cauchy-Schwarz a <= C S^(5/3)Area + C S + C S^(1/3) sqrt(a~), a~ the same quantity with a slightly larger cut-off. Trivially a~ <= C S^2, so a <= C S^(4/3); using this for a~, the last term is O(S). QED
Consequences (|j| >= |x|, and |j| >= 1 for y < 0): in the strip |z| <= A S^(-1/3), the Q_sigma-mass outside {|x|<eps, y>0} is <= C\_{A,eps}S^(-2/3), and int x^2 over the part {|x|<2 eps, y>0} is <= (C_A eps + o(1))S^(-2/3).
*Slow equation.* For h1 in C_c^inf let f = h1(S^(1/3)z)chi(x/eps)1\_{y>0}. For rho <= M sigma, Q_rho <= M Q_sigma, and

    Lf = S^(-1/3)[(1/2)h1'' + (1/2)P^2 h1'](S^(1/3)z)chi + errors.

Errors integrated against Q_rho: x^2 S^(1/3)|h1'| gives C eps S^(-1/3); the cubic terms are <= C(eps x^2 + S^(-1)) S^(1/3); v_x chi'/eps = O(S^(-1/3)/eps) on mass C_eps S^(-2/3); S^(-1)(B - d_z^2/2)f = O((eps + S^(-1/3))S^(-1/3)).
So tr(rho_t F) has slope S^(-1/3)[mu(G h1) + O(eps) + o(1)], mu the law of P = S^(1/3)z under Q_rho. The averaged symbol int phi(S^(1/3)z)P_n dnu differs from phi(S_z/S^(2/3)) by O(S^(-1/6)) in operator norm (binomial smearing), so this law is asymptotically that of S_z/S^(2/3); removing chi costs o(1).
*Limit.* In time units S^(1/3) the maps t -> mu_t^S(h1) are equicontinuous and mu_t^S <= M pi^S with pi^S -> pi (tight). Any subsequential limit satisfies mu_t(1) = 1, mu_t <= M pi and d/dt mu_t(h1) = mu_t(G h1) (eps -> 0) for h1 in C_c^inf (integrated form).
*Eigenfunction.* Put f~ = f_1 - f_1(inf) and test with theta(P/R)f~ (C_c^inf since f_1 is smooth). The commutator terms are P^2 R^(-1)|f~| + R^(-1)|f_1'| + R^(-2)|f~| = O(1) on R <= |P| <= 2R, of mu_t-mass O(1/R). So d/dt mu_t(f~) = -lambda_1 mu_t(f_1); as mu_t(1) = 1, mu_t(f_1) = e^{-lambda_1 t}mu_0(f_1). The limit is unique, so the whole sequence converges.
*Amplitude.* mu_0(f_1) is proportional to tr(s^(1/2)h s^(1/2)f_1), s = sigma_inf. If it vanished for all h >= 0 in C_c^inf then, by linearity and bounded approximation, for h = conj(f_1); but tr(s^(1/2)f_1^\* s^(1/2)f_1) = ||s^(1/4)f_1 s^(1/4)||\_HS^2 > 0. QED
Corollary: apply Theorem 5 and ||rho-sigma||\_1 >= |tr((rho-sigma)f_1)|/sup|f_1|. QED

NUMERICAL (finite.py): the exact Lindblad eigenvalue pair times S^(1/3) is 0.6258+-0.8635i (S=50), 0.5891+-0.8859i (200), 0.5817+-0.8909i (300). Linear extrapolation in S^(-1/3) from the last two: 0.530+-0.925i, against 0.5352+-0.9270i.

## 4. Lower bound for the gap: order 1/S. PROVED
**Proposition 6.0 (all w > 0).** Every eigenvalue -lambda != 0 of L has Re lambda >= kappa := s_min(J)^2/(2S s_max(J)^2), and ||rho_t - sigma||\_1 <= sigma_min^(-1/2) e^{-kappa t}. For w = 1 + delta S^(-2/3), delta fixed (any sign, S large enough that w > 0), kappa >= c S^(-7/3).
Proof. Let N(X) = tr sigma(X^+X + XX^+). From L^\*(X^+X) - L^\*(X^+)X - X^+L^\*X = |[J,X]|^2/S, the same for X^+, and tr sigma L^\* = 0,

    -dN(X_t)/dt = (1/S) tr sigma(|[J,X_t]|^2 + |[J,X_t^+]|^2) >= (sigma_min/S)(||[S^-,X_t]||^2 + ||[S^+,X_t]||^2) (Hilbert-Schmidt norms).

On the spherical tensor (l,m) the last bracket is 2(l(l+1)-m^2) >= 2 for l >= 1, so it is >= 2||X_0||^2, X_0 the traceless part of X_t. If tr sigma X = 0, then tr sigma X^+X = min_a tr sigma|X_0 + a|^2 <= ||sigma||\_op ||X_0||^2, likewise for X^+, so N(X_t) <= 2||sigma||\_op ||X_0||^2. As sigma_min/||sigma||\_op = s_min^2/s_max^2, N(X_t) <= e^{-2 kappa t}N(X). An eigenvector of L^\* gives the first claim. For self-adjoint centred X with ||X||\_op <= 1, ||X_t||\_op^2 <= tr sigma X_t^2/sigma_min; duality gives the second. Finally s_max <= (1+w)S + 1/2 and s_min^(-2) <= tr T^+T = Z = O(S^(-2/3)) by Theorem 1. QED
This replaces sigma by its extreme eigenvalues. The next theorem avoids that loss.

**Theorem 6.** Fix -3/8 < delta_0 <= delta_1, w = 1 + delta S^(-2/3), delta_0 <= delta <= delta_1. There is c > 0, independent of S and delta, with

    tr(sigma |[J,X]|^2) >= c tr(sigma X^2) for all X = X^+ with tr(sigma X) = 0.   (P)

Hence every eigenvalue -lambda != 0 of L has Re lambda >= c/(2S), and ||rho_t - sigma||\_1 <= C S^(2/3) e^{-ct/(2S)} for all initial states: the mixing time is at most C S log(S+2) (written C S log S below, for S >= 2).
The size S_0 from which the argument below applies grows without bound as delta_0 -> -3/8; for smaller S the constant c is only known to be positive.
**The power is optimal for this method:** the best c in (P) at w = 1 is at most 3 + o(1).

*From (P) to the rates.* L^\*(X^+X) - L^\*(X^+)X - X^+L^\*X = |[J,X]|^2/S and tr sigma L^\* = 0 give d/dt tr sigma X_t^2 = -(1/S)tr sigma|[J,X_t]|^2 <= -(c/S) tr sigma X_t^2 for self-adjoint X; for complex X = A+iB use N(X) = 2 tr sigma(A^2+B^2), and apply this to an eigenvector of L^\*. For self-adjoint ||X|| <= 1, centred: ||X_t||^2 <= sigma_min^(-1) tr sigma X_t^2, and sigma_min^(-1) = Z s_max(J)^2 <= C S^(4/3). Duality. QED

*Step 0: flat form.* <A,B> = tr A^+B, ||.|| Hilbert-Schmidt. Put Y = XT. T commutes with J and JT = 1, so tr sigma X^2 = ||Y||^2/Z, tr sigma|[J,X]|^2 = ||[S^-,Y]||^2/Z, and tr sigma X = <T,Y>/Z = 0. On the spherical tensor (l,m) ||[S^-,.]||^2 is l(l+1)-m(m-1): zero for m = -l and >= 2l >= 2 otherwise (l >= 1). The kernel is A = span{(S^-)^k, 0<=k<=2S} = polynomials in J. With v = orthogonal projection of Y on A,

    ||[S^-,Y]||^2 >= 2 d^2, d := ||Y - v||. So (P) follows from ||v|| <= C d.

Write v = gT with g = vJ in A, and R = X - g, so ||RT|| = d. As T is in A and Y is orthogonal to T, also <T,v> = 0.

*Step 1: J^+J and JJ^+ are comparable:* C^(-1) JJ^+ <= J^+J <= C JJ^+.
J^+J - JJ^+ = 2S_z, so it suffices that |||S_z|^(1/2) T|| and ||T |S_z|^(1/2)|| (operator norms) are bounded. Let L = S^(2/3), n = m'-m >= 0, M = max(|m|,|m'|). In (2) n(m^2+mn+n^2/3) is >= n m^2/4, >= n m'^2/4 (it is also m'^2-m'n+n^2/3) and >= n^3/12; hence

    |T(m,m')| <= (C/S) exp(-c n M^2/S^2 - c n^3/L^3).

For each n >= 1, M^(1/2)e^{-cnM^2/S^2} <= C (S^2/n)^(1/4), so row and column sums of |T| with weight |m|^(1/2) or |m'|^(1/2) are <= (C/S)(S^(1/2) + S^(1/2) sum\_{n>=1} n^(-1/4)e^{-cn^3/L^3}) <= C S^(-1/2)L^(3/4) = C. Schur test. QED
Consequence, as T^+T = (JJ^+)^(-1), TT^+ = (J^+J)^(-1) and g commutes with T: ||gT^+||^2 = tr g T^+T g^+ <= C ||gT||^2 = C||v||^2, and ||g^+T^+|| = ||Tg|| = ||v||.

*Step 2: duality.* Let D = g^+ - g = R - R^+ (X is self-adjoint), W = iD = W^+, K = TWT^+ = K^+. Then tr(RK) = tr(RT W T^+), |tr RK| <= d ||WT^+||, and tr(R^+K) is the conjugate of tr(RK). So |tr DK| <= 2d||WT^+|| <= C d ||v||.
On the other hand tr DK = i tr(T^+DTD). Expanding, with Tg = gT = v and g^+T^+ = v^+,

    tr(T^+DTD) = -2||v||^2 + 2 Re b(v), b(v) = tr(T^+ g^2 T) = <T, vJv>.

So **||v||^2 - Re b(v) <= C d ||v||**, and it remains to show Re b(v) <= (1-theta)||v||^2 when <T,v> = 0.

*Step 3: b is an exact Hankel form of a Markov chain.* T = sum t_k (S^-)^k, t_k = (-1)^k (iwS)^(-k-1). Write v = sum phi_k t_k (S^-)^k and omega_k = |t_k|^2 ||(S^-)^k||^2 (powers of S^- are orthogonal). Then ||v||^2 = sum omega_k|phi_k|^2, <T,v> = sum omega_k phi_k, and, as t_jt_k = t\_{j+k}/(iwS) = -t\_{j+k+1},

    b(v) = sum_{j,k} (omega_{j+k} - omega_{j+k+1}) phi_j phi_k, omega_i = 0 for i > 2S.

From ||(S^-)^k||^2 = (k!)^2 (2S+k+1)!/((2k+1)!(2S-k)!),

    q_k := omega_{k+1}/omega_k = ((k+1)/(k+3/2)) (N^2 - (k+1)^2/4)/(w^2S^2), N = S+1/2.

With a = 1/(2k+3), b = (k+1)^2/(4N^2): q_k = (1-a)(1-b)N^2/(w^2S^2), and N^2/(w^2S^2) = 1 - 2 delta/L + O(1/S), L = S^(2/3). As a, b <= 1, a+b-ab >= (a+b)/2, so 1-q_k >= c/L if a+b >= C/L with C large. Otherwise ab = O(L^(-2)), and a+b >= (min_x(1/(2x)+x^2/4) + o(1))/L = (3/4+o(1))/L (minimum at x = k/L = 1). Hence 1-q_k >= (3/4 - 2 max(0,-delta) - o(1))/L >= c/L for all k and S >= S_0: this is the only place where delta > -3/8 is used. So p(j,k) = (omega\_{j+k}-omega\_{j+k+1})/omega_j is a transition matrix (telescoping sum), reversible for omega: from j the chain moves to the residual life of a variable with survival function omega. With phi = phi' + i phi'', Re b = b(phi') - b(phi'') (because of the minus sign the lower end of the spectrum of p is needed as well), both centred; so the claim is: **all eigenvalues of p except the simple eigenvalue 1 have modulus <= 1-theta, uniformly in S and delta.**

*Step 4: spectral gap of the chain (Harris).* Order of choices: A and C_2 from (iii), then C_1, then eps, then K, then R, then S_0. Let G(k) = Gamma(k+3/4)/Gamma(k+1), which is comparable to (k+1)^(-1/4), and V(k) = 1 + L^(1/4)G(k) + C_1 (k/L)^(1/2). Claim: pV <= gamma V + K with gamma < 1, K uniform.
(i) j <= eps L. Pure case omega^0_k = (1/2)B(k+1,1/2) = (1/2) int_0^1 x^k (1-x)^(-1/2)dx (this has ratio (k+1)/(k+3/2)). Since sum_k x^k Gamma(k+3/4)/k! = Gamma(3/4)(1-x)^(-3/4),

    p^0G(j)/G(j) = [Gamma(3/4)^2/sqrt(pi)] Gamma(j+1)Gamma(j+3/2)/(Gamma(j+3/4)Gamma(j+7/4)) <= Gamma(3/4)^2/sqrt(pi) = 0.8472,

by log-convexity of Gamma (equal sums, wider spread below). For j+k <= 2 eps L the true weights p differ from p^0 by a factor 1+O(eps): the extra factors in omega multiply to e^{O(eps)}, and 1-q_i = (1/(2i+3))(1+O(eps)) because (i^2/S^2 + 1/L)(2i+3) = O(eps). For k > eps L, L^(1/4)G(k) <= K_eps. Also E_j (k/L)^(1/2) <= K, because 1-q_i >= c i^2/S^2 for i >= A L gives an exponential tail on scale L. Take eps small: factor 0.9.

(ii) eps L <= j <= A L: 1-q_i <= C/L for i <= (A+1)L, so p(j,k) <= C/L for k <= L; larger k have the exponential tail of (i). So pV(j) <= K.
(iii) j >= A L: c i^2/S^2 <= 1-q_i <= min(1, C i^2/S^2) for i >= j. So E_j k <= C S^2/j^2 and E_j (k/L)^(1/2) <= C L/j <= C. With M = L^3/j^2 (S^2 = L^3): if M >= 1, P_j(k <= n) <= C(n+1)/M for n <= M (note M <= j), so E_j (k+1)^(-1/4) <= C M^(-1/4); if M < 1 this bound is trivial. Thus E_j L^(1/4)G <= C_2 (j/L)^(1/2). Choose C_1 = 4C_2: pV(j) <= V(j)/4 + K.
Minorisation: take R > 2K/(1-gamma), as Harris' theorem requires (K and gamma are fixed before R). {V <= R} lies in {cL <= j <= C'L}; for such j and L <= k <= 2L, omega\_{j+k}/omega_j >= c and 1-q\_{j+k} >= c/L, so p(j,k) >= c/L there. Harris' theorem in the form of [6] gives a contraction factor alpha < 1, depending only on the uniform constants, for the seminorm sup |phi(x)-phi(y)|/(2+beta V(x)+beta V(y)). An eigenfunction that is not constant has positive seminorm, so |eigenvalue| <= alpha. p is self-adjoint in l^2(omega), so this is the spectral gap. QED
With steps 2-4: theta||v||^2 <= C d||v||, i.e. ||v|| <= C d; ||Y||^2 = d^2+||v||^2 <= C||[S^-,Y]||^2. This proves (P) for S >= S_0. For S <= S_0 the best constant in (P) is positive (if the left side vanishes, d = 0 in step 0, X = g is self-adjoint and a polynomial in S^-, hence a constant) and continuous in delta on [delta_0,delta_1] (w > 0 there); finitely many S. QED

*Optimality.* w = 1, X = S_x = (J+J^+)/2: tr sigma S_x = 0 (tr sigma J = <T,1>/Z is imaginary), [S^-,S_x] = -S_z, so the left side of (P) is tr sigma S_z^2 = (2S/Z)(1+o(1)) by Theorem 2. For the right side: tr sigma J^+J = (2S+1)/Z; tr sigma JJ^+ = that - 2 tr sigma S_z = (2S/Z)(1+o(1)); tr sigma J^2 = <T,J>/Z = [-(2S+1) + (2/3)(2S+1)(1+1/S)]/Z. Sum: tr sigma S_x^2 = (2S/(3Z))(1+o(1)). Ratio 3. QED
So the norm N cannot give a rate better than 3/(2S): it contracts slowly at time 0 on S_x, although the long-time decay may be much faster. Going below 1/S needs a different, time-averaged or S-dependent twisted norm.

NUMERICAL (poincare.py): best c in (P) at w = 1: 1.041, 1.015, 0.986, 0.947, 0.914, 0.900, 0.890 for S = 1, 2, 3, 5, 8, 10, 12. Second and lowest eigenvalue of p: 0.378, -0.479 (S=10), 0.406, -0.309 (100), 0.460, -0.279 (300), 0.515, -0.259 (1000). The second eigenvalue still grows slowly; the scale-invariant part p^0 suggests a creep towards 0.847 with 1/log^2 corrections (HEURISTIC), so 0.5 is not the limit. Constant in step 1: 8.1, 6.3, 5.9 at S = 10, 100, 300.

**OPEN:** any upper bound S^(-1/3) for the true eigenvalue gap (Theorem 5 controls fixed rescaled times only; a non-normal generator could have all eigenvalues far to the left); a gap lower bound better than 1/S; closing S^(1/3) against S log S for the mixing time; well-posedness of the limit equation, that is, whether the weak diffusion equation in the proof of Theorem 5 determines the law of S_z/S^(2/3) uniquely (proved is only that every subsequential limit law satisfies it, and that the mean of f_1 has a unique limit); (P) for delta <= -3/8, where some weights p(j,k) are negative.
**Fixed w > 1.** Proposition 6.0 gives gap >= c_w/S. This is not new as an order: the unrefereed public record [4] claims a proof of the sharper statement gap ~ c/S with a computed constant.

## 5. Outlook. HEURISTIC, not used above
In the variable c = q/p^2, which labels the classical orbits, the limit generator D[q+ip^2/2] acts like a multiplicative random walk. A formal calculation then suggests continuous spectrum starting at g\* = 0.0888 (limit.py) in a symmetric L^2 setting, so that gap\*S^(1/3) would tend to 0.0888 with corrections of order 1/(log S)^2, and a mixing time of order S^(1/3) log S. Exact diagonalisation gives

| S | 12.5 | 25 | 50 | 100 | 200 | 300 |
|---|---|---|---|---|---|---|
| gap\*S^(1/3) | 0.3726 | 0.3287 | 0.2937 | 0.2656 | 0.2430 | 0.2317 |

These sizes neither confirm nor exclude this picture.

## References
- [1] Exact steady-state density operator for a collective atomic system in an external field. Phys. Lett. A (1979). doi:10.1016/0375-9601(79)90003-3.
- [2] Critical steady states of all-to-all squeezed and driven superradiance: An analytic approach. Phys. Rev. A 109, 013709 (2024).
- [3] Non-equilibrium phase transitions in cooperative atomic systems. Prog. Theor. Phys. Suppl. 64, 307 (1978).
- [4] Half-trace criterion and spin-visible 1/N spectrum of the driven collective spin. Physics Commons, submission 7144 (2026), unrefereed public record: https://github.com/OpenRSI-Foundation/physics-commons/issues/7144.
- [5] Green's functions for a particle in a one-dimensional random potential. Phys. Rev. 139, A104 (1965).
- [6] Yet another look at Harris' ergodic theorem for Markov chains. Seminar on Stochastic Analysis, Random Fields and Applications VI (2011).
- [7] Observables and moments of cooperative resonance fluorescence. Phys. Rev. A 22, 1179 (1980).
- [8] Boundary time crystals. Phys. Rev. Lett. 121, 035301 (2018). arXiv 1708.05014.
