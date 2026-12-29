# The mean-field SU(d) interchange model at its spinodal temperatures: proofs

Labels: PROVED, NUMERICAL, OPEN. Everything in Sections 0 to 8 is PROVED by hand, using three cited theorems, named in 0.4. Numbers in square brackets refer to the list at the end.

**What is taken from earlier work.** The model, the split into three symmetry sectors, the rates of the diagram chain and the three inputs of 0.4 are from [1]; the 1/n law caused by a rotating order parameter is known for classical O(n)-models [6, Theorem 2] and for d = 2 [2]. The exponent 1/3 and the window 2/3 at a mean-field spinodal are known for the classical Potts model [5]. For the classical mean-field Ising model at its critical field, [6, Proposition 4.3] proves a lower bound of order N^{-1/3} through an auxiliary Schrödinger operator; the limiting operator there, quartic plus linear, is up to scaling the one of Section 4 at mu = 0.

d >= 3 is fixed. c, C are positive constants that do not depend on n and may change from line to line. "n large" is assumed throughout.

## 0. Model, reduction, theorems

**0.1 Model.** H = -(1/n) sum_{i<j} T_ij on (C^d)^{⊗n}, rho = e^{-beta H}/Z. Jumps J_i^a = (2d)^{-1/2} (a-th Gell-Mann matrix on site i), 1 <= a <= d^2-1.
Bohr parts A(w) = sum_{E-E'=w} P_E A P_E'. Metropolis weight gamma(w) = min(1, e^{-beta w}).
L(X) = sum_{A,w} gamma(w) ( A(w)* X A(w) - (1/2){A(w)*A(w), X} ). Inner product <X,Y> = Tr(rho^{1/2} X* rho^{1/2} Y).
E_beta(X) = <X,-LX> = (1/2) sum_{A,w} e^{-beta|w|/2} ||[A(w),X]||^2. gap = smallest non-zero eigenvalue of -L.

**0.2 Reduction ([1], Prop. 3.1, Thm 3.5).** By Schur-Weyl duality (C^d)^{⊗n} = ⊕_l V^l ⊗ W^l over partitions l of n with at most d rows; P_l = projection on block l. The spaces
A_d = span{P_l}, K_d = comm(S_n) ∩ comm(SU(d))^⊥, comm(S_n)^⊥ are invariant and orthogonal, so gap is the minimum of the three bottoms.
On A_d the generator is a reversible Markov chain. Write l_i for the *shifted* rows, l_i = lambda_i + d - i (strictly decreasing). A move takes a box from row i to row j != i:
  rate r(lambda -> mu) = n p_i(lambda) q_j(nu) m_ij,  nu = lambda - e_i, mu = nu + e_j,
  p_i(lambda) = dim W^nu/dim W^lambda = (l_i/n) prod_{k≠i} (1 - 1/(l_i - l_k)),
  q_j(nu) = dim V^mu/(d dim V^nu) = (1/d) prod_{k≠j} (1 + 1/(l_j(nu) - l_k(nu))),
  m_ij = min(1, exp(beta (l_j - l_i + 1)/n)).
(m: H = -(1/n) * (content sum), the added box has content l_j + 1 - d, the removed one l_i - d.) Also sum_i p_i = sum_j q_j = 1, all factors are >= 0, and p_i, q_j <= 2^d.
Stationary law pi(lambda) = Z^{-1} f^l dim V^l e^{-beta E_l}, f^l = dim W^l = n! D(l)/prod l_i!, dim V^l = c_d D(l), D(l) = prod_{i<j}(l_i - l_j).

**0.3 Notation.** x = lambda/n, y_i = l_i/n (|x-y| <= C/n), h = 1/n (step). u = (1/d,...,1/d). w(s) = s e^{-beta s}. F(x) = (beta/2) sum x_i^2 - sum x_i log x_i.
g_k(r) = (k + d/(r-1)) log r, r > 1. beta_min = min_{r>1} g_1(r), attained at r_*; x_* = (r_*,1,...,1)/(r_*+d-1), written x_* = (X, b, ..., b).
a = (1-X)/d,  alpha = (r_*+d-1)^2 (2(r_*-1) - d log r_*) / (2d(d-1) r_*(r_*-1)),  kappa = (1-X)(X-b)/d,
Lam_d = a^{1/3} alpha^{2/3},  m_d = kappa / (alpha^{1/3} a^{2/3}).
e(mu) = lowest eigenvalue of -d²/ds² + (s²+mu)²/4 - s on L²(R). Always e(mu) > 0.
For a function f on diagrams, G(f) = sum_mu r(lambda->mu)(f(mu)-f(lambda))², and G(f,g) its polarisation.

**0.4 Inputs taken from [1].** (I1) Thm 3.2(i): -L >= 1/n on K_d. (I2) Thm 3.2(ii): -L >= c(beta,d) > 0 on comm(S_n)^⊥, locally uniform in beta. (I3) Thm 3.7 (first proved in [4]): u is the unique maximiser of F on the ordered simplex for beta < beta_c,
where beta_min < beta_c < d; for beta > beta_c the unique maximiser is v = (r,1,..,1)/(r+d-1) with r > r_*, g_1(r) = beta. We read the proofs of (I1) and (I2) (Appendices F and G of [1]), not that of (I3).

**Theorem 1 (lower spinodal, with window; every d >= 3). PROVED.** Fix tau in R, beta_n = beta_min(d) + tau n^{-2/3}. Then
  lim n^{1/3} gap(L_{beta_n}) = Lam_d e(-m_d tau),
for the full Davies generator. The same limit holds for the Young-diagram chain alone. In particular gap = Theta(n^{-1/3}) at beta_min(d).

**Theorem 2 (upper spinodal; every d >= 3). PROVED.** At beta = d: gap of the full generator = Theta(1/n), gap of the Young-diagram chain = Theta(n^{-1/3}).
The upper bounds C/n and C n^{-1/3} also hold at beta = d + tau n^{-1/3}, tau fixed.

**Theorem 3 (away from the window; every d >= 3). PROVED.** For fixed 0 < beta < beta_min(d): gap = Theta(1). For fixed beta > d: gap = Theta(1/n), and the Young-diagram chain has gap >= c/log n.

## 1. Two general tools

**1.1 Dirichlet form on comm(S_n).** Let X = ⊕ X_l ⊗ 1 in comm(S_n), |X_l|² = tr(X_l* X_l)/dim V^l, so ||X||² = sum pi(l)|X_l|². X commutes with H. For a jump A put A_{ml} = P_m A P_l. Then
  E_beta(X) = (1/2) sum_{l,m} Z^{-1} e^{-beta max(E_l,E_m)} sum_A || A_{ml} X_l - X_m A_{ml} ||²_HS.        (1.1)
*Proof.* [A(w),X] has blocks A_{ml}X_l - X_mA_{ml} with E_m-E_l = w; distinct blocks are orthogonal; a block Y from l to m has ||Y||² = Z^{-1}e^{-beta(E_l+E_m)/2}||Y||²_HS; multiply by e^{-beta|w|/2}. ∎
sum_A A_{ml}* A_{ml} commutes with SU(d) x S_n and lives on block l, so it is a scalar s_{ml}; taking X in A_d in (1.1) gives pi(l) r(l->m) = Z^{-1}e^{-beta max} f^l dim V^l s_{ml} for l≠m.

**1.2 Lyapunov bound.** For every phi > 0 on diagrams and X in comm(S_n):  E_beta(X) >= sum_l pi(l) |X_l|² (-L phi/phi)(l).
*Proof.* 2Re<a,b> <= (phi_m/phi_l)|a|² + (phi_l/phi_m)|b|² gives ||A_{ml}X_l - X_mA_{ml}||² >= (1-phi_m/phi_l)||A_{ml}X_l||² + (1-phi_l/phi_m)||X_mA_{ml}||². Sum over A with the scalars s_{ml}, s_{lm} (the jumps are Hermitian), drop l = m, and use reversibility: the result is sum_l pi(l)|X_l|² sum_m r(l->m)(1-phi_m/phi_l). ∎

**1.3 Comparison with beta = 0.** At beta = 0 and for X in comm(S_n) (such X commute with H, and all Bohr weights are 1), L_0 X = sum_i (tr_i(X)/d ⊗ 1_i - X). On all operators the right side is a sum of commuting projections minus the identity, with gap exactly 1 for the normalised trace; comm(S_n) is invariant, so the gap of L_0 there is at least 1. (For X not commuting with H the formula for L_0 fails; it is not used there.) The content sum is sum_i (lambda_i²/2 - (i-1/2)lambda_i) >= n²/(2d) - dn, hence e^{-beta E_l} >= e^{beta n/(2d) - beta d} for all l, and by (1.1)
  E_beta(X) >= K_n e^{-beta d} E_0(X),  K_n = d^n e^{beta n/(2d)}/Z,  X in comm(S_n).        (1.2)
Clearly K_n <= e^{beta d}.
**Lemma 1.** For beta in a compact subset of [0, beta_c): K_n >= c; and pi(|x-u| >= delta) <= e^{-c(delta) n}; for every eps there is R with pi(|x-u| >= R n^{-1/2}) <= eps.
*Proof.* 1/K_n <= C sum_l pi_0(l) exp((beta n/2)|x-u|²), pi_0 = f^l dim V^l/d^n = c_d n! D(l)²/(d^n prod l_i!).
Since n!/prod lambda_i! <= e^{n H(x)}, H(x) = -sum x log x, the terms with |x-u| >= delta sum to at most n^C exp(n max_{|x-u|>=delta}(F(x)-F(u))), exponentially small by (I3).
For |x-u| <= delta Stirling gives n!/prod lambda_i! <= C n^{-(d-1)/2} e^{nH(x)}, prod_i l_i!/lambda_i! >= c n^{d(d-1)/2}, D² <= C(1+n|x-u|)^{d(d-1)}, and F(x)-F(u) <= -c|x-u|² because beta < d.
So this part is at most C n^{-(d-1)/2} sum_x (n^{-1/2}+n^{1/2}|x-u|)^{d(d-1)} e^{-cn|x-u|²} <= C, with small tail for |x-u| >= R n^{-1/2}. Since pi = pi_0 e^{-beta E}d^n/Z and d^n e^{beta n/2d}/Z = K_n <= C, the same sums bound pi. ∎
**Lemma 2.** beta as in Lemma 1, B_R = {|x-u| <= R n^{-1/2}}. If X in comm(S_n), tr X = 0, then sum_{B_R} pi(l)|X_l|² <= C_R E_beta(X).
*Proof.* On B_R, pi/pi_0 <= C K_n e^{beta R²/2} <= C_R. So the left side is <= C_R ||X||²_0 <= C_R E_0(X) <= C_R' E_beta(X). ∎
**Proposition 3.** beta as above. If -L phi/phi >= theta > 0 off B_R and >= -q on B_R (q >= 0), then the gap of L on comm(S_n) is at least theta/(1+(theta+q)C_R).
*Proof.* Let X ⊥ 1 and X' = X - (tr X/d^n)1. Then E(X') = E(X), ||X'|| >= ||X||. By 1.2 and Lemma 2, theta||X'||² <= E(X') + (theta+q) sum_{B_R} pi|X'_l|² <= (1+(theta+q)C_R)E(X'). ∎

## 2. Action of the chain on smooth functions

**Lemma 4.** Let t_1,...,t_N be real with mutual distances >= h, N <= d. sum_j K(t_j) prod_{k≠j}(1 ± h/(t_j-t_k)) = sum_{T≠∅} (±h)^{|T|-1} K[T], K[T] the divided difference on {t_j: j in T}.
Hence it equals sum_j K(t_j) + O(h Lip K); and if K is C^{1,1} (K' Lipschitz), sum_j K(t_j) ± h sum_{j<k}K[t_j,t_k] + O(h² Lip K').
*Proof.* Expand the product over subsets S of the other nodes; with T = S∪{j} the terms with fixed T are (±h)^{|T|-1} sum_{j in T}K(t_j)/prod_{k in T, k≠j}(t_j-t_k). The recursion K[t_1..t_m] = (K[t_2..]-K[..t_{m-1}])/(t_m-t_1) gives |K[T]| <= C Lip K h^{-(|T|-2)} for |T| >= 2 and <= C Lip K' h^{-(|T|-3)} for |T| >= 3. ∎
For psi let S_psi(lambda) = sum psi(y_i).
**Lemma 5.** psi in C²: L S_psi = B[psi](y) + O(h||psi''||), where
  B[psi](y) = (1/d) sum_{i,j} y_i min(1,e^{beta(y_j-y_i)})(psi'(y_j)-psi'(y_i)) = -(1/d) sum_{i<j} e^{beta min(y_i,y_j)} (psi'(y_i)-psi'(y_j))(w(y_i)-w(y_j)).
*Proof.* n(S_psi(mu)-S_psi(lambda)) = psi'(y_j)-psi'(y_i)+O(h||psi''||), m_ij = min(1,e^{beta(y_j-y_i)})+O(h). Apply Lemma 4 first to the j-sum (nodes l(nu)/n; if nu is not a diagram then p_i = 0), then to the i-sum; the functions are Lipschitz with constant O(||psi''||). For y_i > y_j the two terms of a pair add to (psi'_j-psi'_i)(y_ie^{beta(y_j-y_i)}-y_j) = -e^{beta y_j}(psi'_i-psi'_j)(w_i-w_j). ∎
So the drift of y is b_i(y) = -(1/d) sum_j e^{beta min(y_i,y_j)}(w_i-w_j), B[psi] = sum b_i psi'(y_i).
Also by Lemma 4: G(S_psi,S_chi) = h sum_{ij}p_iq_jm_ij(psi'_j-psi'_i)(chi'_j-chi'_i)+O(h²) = O(h).

**Lemma 6 (first correction).** For psi in C^4: L S_psi = B[psi](y) + h C[psi](y) + O(h²), with C[psi] continuous in y and
 d C[psi] = sum_{ij} y_i m_ij (psi''_i+psi''_j)/2 + beta sum_{y_j<y_i} y_i m_ij (psi'_j-psi'_i) - sum_{i<k} (yK_0)[y_i,y_k] - sum_i y_i psi''_i + sum_i y_i sum_{j<k} G_{y_i}[y_j,y_k],
 G_s(t) = m(t-s)(psi'(t)-psi'(s)), K_0(s) = sum_j G_s(y_j), m(z) = min(1,e^{beta z}), m_ij = m(y_j-y_i).
*Proof.* Put psi_h(t) = (psi(t+h)-psi(t))/h, s_i = y_i-h, t_j = l_j(nu)/n = y_j - h 1_{j=i}. The exact summand is G^h_{s_i}(t_j) with G^h_s(t) = m(t-s)(psi_h(t)-psi_h(s)); it vanishes for j = i, as it must. The kink of m sits at t = s where the bracket vanishes, so G^h_s is C^{1,1} in t, and likewise in s. Use the second form of Lemma 4 twice.
sum_j G^h_{s_i}(t_j) = sum_j G^h_{s_i}(y_j) - h psi''(y_i) + O(h²). Finally psi_h(t)-psi_h(s) at s = y_i-h equals psi'(t)-psi'(y_i) + (h/2)(psi''(t)+psi''(y_i)) + O(h²), and m(z+h) = m(z)(1+beta h 1_{z<0}) + O(h²), up to |z| <= h where the bracket is O(h). ∎

**Corollary 7 (two special cases).**
(a) Near u: if |y-u| <= rho0 small, C[psi] = (1/d)[(1-1/d) sum psi''(y_i) + 2 sum_{i<k} psi'[y_i,y_k]] + O((rho0+h)||psi''||), norm over the hull of the y_i. The h² remainder in Lemma 6 is O(h²(||psi''||+||psi'''||+h||psi''''||)) there.
*Proof.* m = 1+O(rho0), y_i = 1/d+O(rho0). The five terms become sum psi''; O(rho0||psi''||); + sum_{i<k}psi'[y_i,y_k]; -(1/d) sum psi''; + sum_{j<k}psi'[y_j,y_k]; then divide by d. ∎
(b) Let 2 <= k <= d, p = (A^k, B^{d-k}) with kA+(d-k)B = 1, A > B, w(A) = w(B) (or k = d, p = u). S = sum_{i<=k}(y_i-ym)², ym the mean of y_1..y_k. Then L S = drift + h(2(k²-1)/d + o(1)) as y -> p, n -> ∞.
*Proof.* With ym frozen, S = S_psi - S_chi²/k, psi = (s-ym)² near A and 0 near B, chi = s-ym near A and 0 near B; S_chi = 0 at the current point, so L S = L S_psi - G(S_chi)/k.
At y = p: psi' = 0 at all nodes, psi'' = 2 at the top nodes, m = B/A for a move from top to low, 1 otherwise. The five terms of dC[psi] are
 2Ak²+2Bk(d-k);  0;  k(k-1)(kA+(d-k)B);  -2Ak;  k(k-1)(kA+(d-k)B). Their sum, with kA+(d-k)B = 1, is 2k + 2k(k-1) - 2Ak = 2k²-2Ak.
G(S_chi)/k = (h/(dk))·2k(d-k)B + o(h) = (2h/d)(1-kA)+o(h). The difference is (h/d)(2k²-2). ∎

**2.1 The Lyapunov function V.** V = S_psi with psi' = w, i.e. V(y) = sum_i ∫_0^{y_i} s e^{-beta s} ds. By Lemma 5
  L V <= -D + C h,  D(y) = (1/d) sum_{i<j} e^{beta min(y_i,y_j)}(w_i-w_j)² >= 0,   |V(mu)-V(lambda)| <= C h(D^{1/2}+h),  G(V) <= C h (D + h).
**2.2 Zeros of D on the simplex.** w increases on [0,1/beta] and decreases afterwards, so all w_i equal means x = u or x = p_k(r) := (r^k,1^{d-k})/(kr+d-k), 1 <= k <= d-1, r > 1, with log r = beta(r-1)/(kr+d-k), i.e. g_k(r) = beta. Note g_k = g_1 + (k-1)log r > g_1 for k >= 2.
**2.3 The function g_1.** r(r-1)² g_1'(r) = Q0(r) := (r-1)² + d(r-1) - d r log r. Q0(1) = Q0'(1) = 0, Q0' = 2(r-1) - d log r, Q0'' = 2 - d/r increases and is negative at 1. So Q0' and then Q0 are first negative, then positive; Q0 has one zero r_* > 1, Q0'(r_*) > 0. Thus g_1 decreases from g_1(1+) = d to beta_min on (1,r_*), then increases to infinity, and g_1''(r_*) = Q0'(r_*)/(r_*(r_*-1)²) > 0.
**2.4 Critical points.** beta < beta_min: only u. beta = beta_min: u and x_*. beta = d: for k >= d/2, g_k(r)-d >= d[(r+1)log r/(2(r-1)) - 1] > 0, so no p_k. For k < d/2 finitely many (g_k is analytic, not constant, g_k = d+(k-d/2)(r-1)+O((r-1)²) at 1, g_k -> ∞). For k = 1 exactly one, r > r_*: this is v. beta > d: finitely many p_k, for k = 1 exactly one (v), and u.
**2.5 Values of V.** On the ray x(r) = p_1(r), dV = (w(x_1)-w(x_2))dx_1, and w(x_1)-w(x_2) has the sign of g_1(r)-beta. A minimiser of V on the simplex is a zero of D (moving mass to a zero coordinate lowers V). Also V has a negative second derivative at p_k, k >= 2, in the direction +,- of two top coordinates since A > 1/beta and w'(A) < 0. Hence:
 for beta <= beta_min, u is the unique minimiser, V-V(u) ≍ |x-u|² and D ≍ |x-u|² near u (w'(1/d) = (1-beta/d)e^{-beta/d} > 0); this persists for beta slightly above beta_min by continuity.
 for beta >= d, v is the unique minimiser (V(v) < V(u) along the ray), V-V(v) ≍ |x-v|² and D ≍ |x-v|² near v (w'(v_2) > 0 as v_2 < 1/beta, and w(x_1)-w(x_2) crosses zero with positive slope along the ray as g_1'(r) > 0).
**2.6 The module log Y.** Let o = u (beta near or below beta_min) or o = v (beta >= d), Y = V(y)-V(o)+K h with K large. Then Y ≍ |x-o|²+h near o, Y ≍ 1 elsewhere. There are R, c, C with
  L log Y + 4G(log Y) <= -c for R h^{1/2} <= |x-o| <= delta_o;  <= C on B_R(o);  <= C h elsewhere.
*Proof.* log is concave: L log Y <= LV/Y <= (-D+Ch)/Y. |ΔV|/Y <= C h^{1/2}, so G(log Y) <= 4G(V)/Y² <= Ch(D+h)/Y². Near o, for |x-o| >= R h^{1/2}: D/Y >= c, h/Y <= C/R². ∎
**2.7 Sums.** If phi = e^U and |ΔU| <= 1 on every move then L phi/phi <= L U + G(U) (e^s <= 1+s+s² for s <= 1), and G(U_1+..+U_m) <= m sum G(U_i).

## 3. Theorem 3, beta < beta_min, on comm(S_n)
phi = e^{MV+log Y}, o = u. Off B_R and off the delta_u-ball D >= c, so with M large and 2.1, 2.6, 2.7: -L phi/phi >= c off B_R, >= -C on B_R. Proposition 3: gap on comm(S_n) >= c. With (I2) the full gap is >= c.
Upper bound: X = sum_i O_i, O a traceless Hermitian one-site matrix. X commutes with H, so [J_i(w),X] is the w-part of [J_i,X] = [J_i,O_i], and E(X) <= (1/2) sum_{i,a}||[J_i^a,O_i]||² <= Cn. Tr rho X = 0. Averaged over an orthonormal family of O's, ||X||² = Tr rho X² is c sum pi(l)[sum_i lambda_i(lambda_i+d+1-2i) - n²/d] >= c n² sum pi(l)|x-u|², because sum_i lambda_i(d+1-2i) >= 0 for ordered rows.
By the proof of Lemma 1, pi(l) <= C n^{-(d-1)/2} near u, so pi(|x-u| >= c n^{-1/2}) >= 1/2 for c small, and ||X||² >= cn for some O. So gap <= C. ∎ (Theorem 3, first half)

## 4. The first row near x_*, and a one-dimensional problem
**4.1 Drift of lambda_1.** beta = beta_min + tau h^{2/3}. Let |x-x_*| <= delta (so y_1 is separated from the others), s = lambda_1/n - X. Let U, D_1 be the total rates of lambda_1 -> lambda_1 ± 1. Moves into row 1 have m = 1, and Lemma 4 gives
  U = n(1-x_1)/d + O(1),   D_1 = n x_1 (1/d) sum_{j>=2} e^{-beta(x_1-x_j)} + O(1).
By Jensen sum_{j>=2}e^{beta x_j} >= (d-1)e^{beta(1-x_1)/(d-1)}, so  D_1 - U >= n R(x_1) - C,  and D_1-U <= nR(x_1) + Cn sum_{j>=2}(x_j - (1-x_1)/(d-1))² + C, where
  R(x_1) = (1/d)[(d-1)x_1 e^{-beta(x_1-x')} - (1-x_1)], x' = (1-x_1)/(d-1).
With r = x_1/x': R = ((d-1)x'/d)(e^{E}-1), E = log r - beta(r-1)/(r+d-1) = (r-1)(g_1(r)-beta)/(r+d-1). At beta_min, g_1(r)-beta_min = g_1''(r_*)(r-r_*)²/2+..., dx_1/dr = (d-1)/(r+d-1)², hence R = alpha s² + O(|s|³) with
 alpha = ((d-1)b/d)·((r_*-1)b)·(g_1''(r_*)/2)·((r_*+d-1)²/(d-1))², b = 1/(r_*+d-1), which is the formula in 0.3. Also dR/dbeta = -(1-X)(X-b)/d = -kappa at x_*. So
  R = alpha s² - kappa tau h^{2/3} + O(|s|³ + h^{2/3}|s| + h^{4/3}).        (4.1)
Moreover U/n, D_1/n = a + O(delta + h^{2/3}).
**4.2 Scaling.** T = (alpha/a)^{1/3} n^{1/3} s, mu = -m_d tau, W(T) = e^{-(T³/3+mu T)}. Conjugation with W^{1/2} turns -f''+(T²+mu)f' on L²(W) into -d²+(T²+mu)²/4-T; so e(mu) = inf ∫f'²W/∫f²W over C_c^∞. The spectrum is discrete; e(mu) = 0 would need f constant, but W is not integrable. So e(mu) > 0.
**Lemma 8.** For 0 < E < e(mu) there is Psi with -Psi''+(T²+mu)Psi' = E Psi, Psi' > 0, c_E <= Psi <= 1, Psi' <= C/(1+T²), Psi'' bounded, |Psi'''| <= C(1+T²).
*Proof.* Near +∞ solve (W Psi')' = -E W Psi, Psi(+∞) = 1, by the contraction Psi = 1-∫_T^∞Psi', Psi'(T) = E W(T)^{-1}∫_T^∞ W Psi (note W(T)^{-1}∫_T^∞W <= C/T²), and continue as an ODE solution.
Positivity: if T0 is the largest zero, f = Psi 1_{T>T0} has ∫f'²W = E∫f²W (WPsi' -> 0 at +∞), and f is in the form domain, so e(mu) <= E, a contradiction. So Psi > 0, Psi' = E W^{-1}∫_T^∞WPsi > 0, Psi <= 1, and Psi' <= E W^{-1}∫_T^∞ W <= C/(1+T²) on all of R (for T -> -∞ the integral is dominated by its lower end).
Limit at -∞: near -∞ a second contraction, WPhi'(T) = E∫_T^{T1}WPhi, Phi(-∞) = 1, gives a solution Phi -> 1; the other solutions are multiples of Phi∫_{-∞}^T(WPhi²)^{-1} = O(W^{-1}T^{-2}), which are in L²(W) near -∞ with finite form. If Psi(-∞) = 0, Psi is such a multiple, so Psi is an L²(W) eigenfunction with form value E < e(mu), impossible. Derivative bounds: from the equation. ∎
**Lemma 9.** f(lambda) = Psi(T(lambda_1)). On |x-x_*| <= delta:  L f <= n^{-1/3}[-Lam_d E f + C_E(delta + n^{-1/3})]; and |f(mu)-f(lambda)| <= C n^{-2/3}.
*Proof.* Taylor: L f = -(D_1-U)h f' + ((D_1+U)h²/2) f'' + O(h² sup|f'''|), derivatives in s. f' = (alpha/a)^{1/3}n^{1/3}Psi' >= 0, so by the one-sided bound of 4.1 and (4.1) the first term is <= -(alpha s² - kappa tau h^{2/3} - C delta s² - C delta h^{2/3} - Ch) f' <= n^{-1/3}[-Lam_d(T²+mu)Psi' + C delta + Cn^{-1/3}], using T²Psi' <= C.
The second is Lam_d n^{-1/3}Psi'' + O(delta n^{-1/3}), as a(alpha/a)^{2/3} = Lam_d. The third is O(h²·n(1+T²)) = O(h + delta² n^{-1/3}). Add and use the equation. ∎

## 5. Theorem 1, lower bound
Fix E < e(mu) and delta small. chi = chi(x) a Lipschitz-smooth cutoff, 1 for |x-x_*| <= delta, 0 for |x-x_*| >= 2delta. P = 1+chi(f-1), so c_E <= P <= 1. phi = e^{MV}Y^eta P, o = u, eta = n^{-1/6}.
For a product: L(gP)/(gP) = L g/g + L P/P + sum r (g(mu)/g-1)(P(mu)/P-1). On the support of chi, |g(mu)/g-1| <= C_M h, |P(mu)-P| <= C n^{-2/3}; so the last sum is O_M(n^{-2/3}).
L P = chi L f + (f-1) L chi + G(chi,f) <= C_{delta,E} everywhere (Lemma 9; |L chi| <= C_delta; G(chi,f) <= C_delta n^{-2/3}), and L P/P = L f/f where chi = 1 at the point and its neighbours.
L g/g <= M L V + 2M²G(V) + eta L log Y + 2 eta² G(log Y) <= -(M/2) D + C_M h + eta·[bound of 2.6].
Regions, n large:
 - B_R(u): -L phi/phi >= -C eta - C_M h =: -q_n, q_n -> 0.
 - rest of the delta_u-ball: >= c eta - C_M h, much larger than n^{-1/3}.
 - |x-x_*| <= delta/1.01: >= n^{-1/3}(Lam_d E - C_E'(delta + o(1))) .
 - elsewhere D >= c_delta: >= M c_delta/2 - C_{delta,E} - 1 >= 1 for M = M(delta,E).
Proposition 3 with theta = n^{-1/3}(Lam_d E - C'delta - o(1)), q = q_n gives gap(L on comm(S_n)) >= theta/(1+o(1)). Let n -> ∞, delta -> 0, E -> e(mu): liminf n^{1/3}gap >= Lam_d e(mu). By (I2) the sector comm(S_n)^⊥ does not matter. ∎
Remark. K_d is included: the bound (I1), 1/n, would not be enough here.

## 6. Theorem 1, upper bound
**6.1 Law near x_*.** On |x-x_*| <= 2delta Stirling is uniform: pi(l) = C_n Delta'(l)² e^{nF(x)+O(1)}, Delta' the Vandermonde product of rows 2..d. For fixed x_1, F is strictly concave in (x_2..x_d) near x_* (second derivative beta-1/x_j < 0, since b < 1/beta), with maximum at equal rows. So for |s| <= Cn^{-1/3}, conditionally on lambda_1 and on |x-x_*| <= delta:
 E sum_{j>=2}(x_j-x')² <= C h, and the event |x-x_*| > delta/2 has probability <= e^{-cn} (same computation as in Lemma 1).
**6.2 Marginal.** m(k) = pi(lambda_1 = k, |x-x_*| <= delta). Reversibility, with E_k the conditional mean: m(k)E_k[U] = m(k+1)E_{k+1}[D_1] + O(ne^{-cn})(m(k)+m(k+1)). By 4.1 and 6.1, E_{k+1}[D_1]-E_k[U] = nR + O(1). So for |s| <= Cn^{-1/3}, m(k+1)/m(k) = 1-(alpha s²-kappa tau h^{2/3})/a + O(h). Summing O(n^{2/3}) steps:
  m(k) = m(k_0)(W(T)/W(0))(1+o(1)) uniformly, k_0 the site at T = 0.
**6.3 Trial function.** xi in C_c^∞ with ∫xi'²W <= (e(mu)+eps)∫xi²W; g(lambda) = xi(T(lambda_1))chi(x), chi supported in |x-x_*| <= delta, 1 on half of it. Then sum pi g² = (1+o(1))sum_k m(k)xi(T)², and moves of lambda_1 contribute sum_k m(k)·na(1+o(1))·h²(alpha/a)^{2/3}n^{2/3}xi'(T)² to E(g), i.e. n^{-1/3}Lam_d xi'² per unit mass; moves changing chi cost at most Cn e^{-cn}sum m. Finally (sum pi g)² <= pi(supp g) sum pi g² and pi(supp g) -> 0 by Lemma 1.
So limsup n^{1/3}gap <= Lam_d(e(mu)+eps). With Section 5 this proves Theorem 1. ∎

## 7. Ordered phase: local Poincaré inequality, and the 1/n bounds (beta >= d)
**7.1 Lemma 10.** beta >= d, v as in (I3). For g on diagrams there is a number c_g with, for every R,
  sum_{B_R(v)} pi (g-c_g)² <= C_R E(g) + e^{-cn} sum pi (g-c_g)².
*Proof.* Comparison chain. On (C ⊕ M_{d-1})^{⊗n} take the product state with weight v_1 on C and (1-v_1)·(normalised trace) on M_{d-1}, and L~ = sum_i (E_i-1), E_i = averaging site i. The E_i are commuting orthogonal projections, so the gap is 1. The S_n x U(d-1)-invariant elements are spanned by the projections onto (k,l'), k = number of sites of the first kind, l' a diagram with n-k boxes and at most d-1 rows; L~ preserves this span, so its gap there is >= 1. It is a chain with one-box moves, rates <= Cn, stationary law
 pi~(k,l') = binom(n,k) v_1^k (1-v_1)^{n-k} f^{l'} dim V^{l'}_{d-1}/(d-1)^{n-k}.
Near v identify (k,l') with lambda = (k,l'). From the formulas in 0.2 (row shifts of l' and of rows 2..d coincide),
 pi~/pi = C_n [l_1!/(k! prod_{j>=2}(l_1-l_j)²)] v_1^k v_2^{n-k} e^{beta E_l}. As v is critical, log v_i = beta v_i + const, so the last factors are C_n' exp(beta n x·v - beta n|x|²/2 + O(1)) = C_n'' exp(-(beta n/2)|x-v|²+O(1)). The bracket is n^{-(d-1)} up to bounded factors for |x-v| <= delta0.
 Both laws give mass >= 1/2 to B_{R0}(v) for R0 large: pi~ by the variance of the binomial and the computation of Lemma 1 for (d-1, beta = 0), valid for d-1 >= 2; pi by the computation of Lemma 1, F having a unique non-degenerate maximum at v (lower rows: beta-1/v_2 < 0; ray: dF/dx_1 has the sign of beta-g_1(r), and g_1' > 0). Hence C_n'' is bounded above and below:
  pi~ = pi e^{-(beta n/2)|x-v|²+O(1)} for |x-v| <= delta0.        (7.1)
 Allowed moves there have rate >= cn in the original chain: rows are >= cn, and an allowed removal has l_i-l_k >= 2 for k > i, an allowed addition l_k-l_j >= 2 for k < j (in nu), so each factor of p_i, q_j is >= 1/2. So pi~ r~ <= C pi r on moves.
 Let chi = 1 for |x-v| <= delta0/2, 0 for |x-v| >= 0.9 delta0, and choose c_g with sum pi~ chi(g-c_g) = 0. Then sum_{B_R}pi(g-c_g)² <= C_R sum pi~ chi²(g-c_g)² <= C_R E~(chi(g-c_g)) <= C_R[C E(g) + C sum_{|x-v|>=0.4delta0} (n h²) pi~ (g-c_g)²], and pi~ <= e^{-cn}pi there. ∎
**7.2 Consequence.** If -L phi/phi >= theta off B_R(v), >= -q on it, then the gap of the diagram chain is >= theta/(2+C(theta+q)) as soon as e^{-cn} is much smaller than theta. (Apply 1.2 to X = g-c_g, with sum pi g = 0, and ||g-c_g|| >= ||g||.)
**7.3 Upper bound C/n.** beta > beta_c. With X = sum_i O_i as in Section 3, E(X) <= Cn, Tr rho X = 0, and for a suitable O ||X||² >= c n² sum pi |x-u|² >= c'n², since pi concentrates at v ≠ u (also at beta = d+tau n^{-1/3}, by continuity of v). So gap <= C/n.
**7.4 Saddles.** Let p = p_k (2 <= k <= d-1, a zero of D), or p = u with k = d and beta > d. S as in Corollary 7(b). Near p: L S >= c(S+h).
*Proof.* Noise: Corollary 7(b), k >= 2. Drift, from Lemma 5 with psi' = 2(y_i-ym) on top, 0 below: top-top pairs give (2/d) sum e^{beta min}(-w'(xi))(y_i-y_j)² >= cS as w'(A) < 0 (for k = d: w'(1/d) < 0 as beta > d); top-low pairs give -(2/d) sum_j e^{beta y_j} sum_{i<=k}(y_i-ym)(w(y_i)-w(ym)) >= 0. ∎
Let f = K h + S, ell = log f/log n (|ell| <= 2). |ΔS| <= Ch(S^{1/2}+h), G(S) <= Ch(S+h). log(1+s) >= s-s² (s >= -1/2) gives L log f >= LS/f - CG(S)/f² >= c(S+h)/(Kh+S) - Ch(S+h)/(Kh+S)² >= c/(2K) for K large. So near p
  L ell >= c/log n,  G(ell) <= C/(K log² n).        (7.2)
**7.5 Theorem 3, beta > d.** U = MV + log Y - sum_p chi_p kappa_0 ell_p, o = v, p over all zeros of D except v (2.4: they are p_k, k >= 2, and u), chi_p cutoffs near p, kappa_0 = 1. Near p: LU+G(U) <= -c/log n + C_M h + C/log² n·(1/K) <= -c/(2 log n). In the shells of chi_p, |L(chi_p ell_p)|: chi L ell enters with a good sign, |ell L chi| <= C, G(chi,ell) -> 0; D >= c there and M large wins. Near v: 2.6. So gap of the diagram chain >= c/log n by 7.2. With (I1), (I2): full gap >= c/n; with 7.3: Theta(1/n). ∎

## 8. Theorem 2: the diagram chain at beta = d
Here eps = n^{-1/3}, so h = eps³. The full gap: upper bound 7.3, lower bound (I1), (I2) and the bound c eps for the diagram chain proved now.
**8.1 Variables near u.** z_i = y_i - mean(y), sum z_i = 0, rho = |z|, m = rho²/d, p_j = sum z_i^j, Q = sum (z_i²-m)² = p_4 - p_2²/d. Q <= C rho^4. In 8.2, 8.3 use y_i = 1/d+z_i; the true y_i differ by the common shift (d-1)h/2, which changes w(y_i)-w(y_j) by a common factor 1+O(h) and by O(h|z_i-z_j|), i.e. the drift by O(h rho) (error (S) below).
With beta = d: w(1/d+z) = (ed)^{-1}(1+dz)e^{-dz} = (ed)^{-1} - (d/(2e))z² + O(z³). So w' = -(d/e)z+O(z²), b_i = (d/2)(z_i²-m)+O(rho³), |b| <= C rho².
Let N(z) = V(u)-V(1/d+z), so grad N = -(w_i) (up to its mean), D²N = O(rho), N = O(rho³), and along the drift N' = D.
For d odd: H = N. For d even: ray Z = {z_a = (a^{d/2},(-a)^{d/2})}, H = N - nu(p_2), nu(d a²) := N(z_a). On the ray dN/da = -(d/2)(w(1/d+a)-w(1/d-a)) = O(a³), so nu = O(p²), nu' = O(p), nu'' = O(1) (p = p_2).
**8.2 Lemma 11 (deterministic).** There are delta, c0, C (depending on d) such that for |z| <= delta, with H' = b·grad H:
 H' >= c0 Q, |H| <= C Q/rho, |grad H| <= C Q^{1/2} (tangential part), |b·grad Q| <= C rho Q, |b·z| <= C(Q/rho + rho^4).
*Proof.* Q = 0 with z ≠ 0 forces z_i = ±m^{1/2}, sum 0, so d even and z on the ray (up to order).
Region I: Q >= c* rho^4 (all z if d is odd, by homogeneity and compactness). w_i-w_j = -(d/2e)(z_i²-z_j²)+O(rho³) gives D >= c Q - C rho^5; nu'·2b·z = O(rho^5); so H' >= (c/2)Q for delta small. The others: |H| <= C rho³, |grad H| <= C rho², |b·grad Q| <= C rho^5, |b·z| <= C rho³.
Region II (d even, near the ray): z = z_a+v, v with sum zero in each half, |v| <= c' rho; rho² = da²+|v|²; z_i²-m = ±2a v_i+v_i²-|v|²/d gives Q ≍ rho²|v|². All functions below are invariant under S_{d/2} x S_{d/2} and C^{1,1} (the kinks of e^{beta min(y_i,y_j)} multiply w_i-w_j), so their v-gradient vanishes at z_a.
 D: pairs inside a half contribute >= c a²|v|² (|w'| >= ca there). Cross pairs form a smooth function; with g = w_i-w_j, |g| <= C(a³+a|v|), |d_v g| <= Ca|v|, its second v-derivative is >= -C(a³+a|v|)|v|². So D(z) >= D(z_a) + (c/2)a²|v|².
 Lambda(z) = nu'(p_2)·2b·z: the drift preserves the ray and H = 0 on it, so D(z_a) = Lambda(z_a). b·z = -(1/2d)sum e^{beta min}(w_i-w_j)(z_i-z_j) is O(a^4) at z_a and changes by O(rho|v|²); nu' = O(rho²) changes by O(|v|²). So |Lambda(z)-Lambda(z_a)| <= C rho³|v|². Hence H' = D-Lambda >= (c/4)a²|v|² >= c0Q.
 |H| <= |N(z)-N(z_a)|+|nu(da²)-nu(rho²)| <= C rho|v|²+C rho²|v|² <= CQ/rho. grad H = 0 at z_a and D²H = O(rho): |grad H| <= C rho|v| <= CQ^{1/2}. b·grad Q vanishes to second order on the ray with second derivatives O(rho³): <= C rho³|v|² <= C rho Q. b·z: shown. ∎
**8.3 The function k.** q~ = (rho²+eps²)^{1/2}, T1 = Q/q~, T2 = eps³ rho²/q~², k = H + k1 T1 + k2 T2.
**Lemma 12.** There are constants 0 < k1 << k2 << 1 and then delta = delta(k1,k2) > 0 (of order k1, chosen last) and c3 = c3(k1,k2) > 0 such that for |z| <= delta, n large:
 L k >= c3 (Q + h rho + eps^4),  |k| <= C(Q/rho + eps³),  G(k) <= C h L k.
*Proof.* Expansions of L on functions of S_psi's: L Phi(S_a) = sum Phi_a L S_a + (1/2) sum Phi_ab G(S_a,S_b) + third order; L S_a by Lemma 6 and Corollary 7(a). (Expansions in y about the frozen mean; sum z_i = 0 is conserved.)
 (N) Lp_2 = 2b·z + 2(d²-1)h/d + O(h rho + h²), G(p_2) = 8hp_2/d + O(h(rho³+h rho+h²)), and for p_4: Corollary 7(a) gives C[p_4] = (1/d)[12(1-1/d)p_2 + 8 sum_{i<j}(z_i²+z_iz_j+z_j²)] = (8-12/d²)p_2, error O(rho³). Hence C-part of L p_2² = 2p_2·2(d²-1)/d+8p_2/d = 4(d²+1)p_2/d and
   L Q = b·grad Q + 4(1-4/d²) h rho² + O(h rho³ + h²(rho+h)).   Note 1-4/d² > 0 since d >= 3.
 (S) The shift of 8.1 adds O(h rho|grad|) to every drift term: for N, Q/q~ this is O(h rho³).
 (H) L N = D - hC[psi_V]+O(h²), where C[psi_V] = (1/d)[(1-1/d)sum w'(y_i)+2sum_{i<j}w[y_i,y_j]]+O(rho·rho+h) and both sums vanish at first order in z (sum z_i = 0), so it is O(rho²+h). L nu(p_2) = nu' L p_2+O(G(p_2)) = nu'·2b·z+O(h(rho²+h)). So L H >= c0Q - Ch(rho²+h).
 (T1) L T1 = L Q/q~ - Q L p_2/(2q~³) + second order (the terms below, second differences of one move add O(h²)). |b·grad Q|/q~ <= CQ; Q|b·z|/q~³ <= C Q rho³/rho³ = CQ; Q h/q~³ <= CQ if rho <= A eps and <= Q/A³ if rho >= A eps; cross term G(Q,p_2)/q~³ <= C h rho²Q^{1/2}/q~³ <= C hQ^{1/2}/q~ <= Q + C h²/q~²; G(p_2)Q/q~^5 <= ChQ/q~³. Third order: |D^jT1| <= C q~^{3-j}, so O(h²). Hence
   L T1 >= -C1Q + c1 h rho²/q~ - C1h²/q~² - C(h rho²+h²).
   For rho >= A eps, A a large constant: h²/q~² <= h rho/A³, so L T1 >= -C1Q + (c1/4)h rho - Ch rho²- Ch². For rho < A eps: L T1 >= -C1Q - C1 eps^4 - o(eps^4).
 (T2) The errors of L p_2 and G(p_2) in (N) and the third-order terms change the noise of T2 only by relative errors O(delta + eps), below half of 2(d²-5)/d for delta small. T2 = eps³F(p_2), F = p/(p+eps²), F' = eps²/q~^4, F'' = -2eps²/q~^6. The next two expressions are for F; T2 carries the extra factor eps³. Noise of F: h eps²q~^{-4}[2(d²-1)/d - 8rho²/(d q~²)] >= h eps² q~^{-4}·2(d²-5)/d > 0. Drift of F: at most 2eps²|b·z|/q~^4, with |b·z| <= C(Q/rho+rho^4) and Q/rho <= C rho Q^{1/2}. The shift error (S) for T2 is O(eps³·h rho·eps²rho/q~^4) = O(eps^8 rho²/q~^4) with rho² <= delta², below half the noise eps³·h eps²/q~^4 = eps^8/q~^4 for delta small. Hence
   k2 L T2 >= k2 c_A eps^4 1_{rho<A eps} - (c0/8)Q - C k2² eps^{10}rho²/q~^8 - C eps^5; the third term is <= C k2²eps^8/q~^4·(eps²rho²/q~^4), so <= half the noise term for k2 small (noise = k2 c eps^8/q~^4).
 Sum: choose A, then k2, then k1 with k1C1 <= c0/8 and k1C1 <= k2c_A/4, and last delta, depending on k1, with C delta <= k1c1/16 (errors h rho²): the first claim, since eps^4 <= h rho for rho >= eps, and h² , eps^5 = o(eps^4).
 Size: Lemma 11, Q/q~ <= Q/rho, T2 <= eps³.
 G(k): |k(mu)-k(lambda)| <= h|grad k|+Ch²(q~+eps³q~^{-2}), |grad k| <= C(Q^{1/2}+eps^5rho/q~^4) <= C(Q^{1/2}+eps²) (|grad Q| <= 4rho Q^{1/2}). So G(k) <= n·C h²(Q+eps^4)+Ch³(rho²+eps²) <= C h(Q+eps^4). ∎
**8.4 The module near u.** theta_B(s) = ∫_0^s (sigma²+B eps^6)^{-2/3}dsigma, B a large constant. |theta_B| <= C eps^{-1}. |theta_B''| <= C theta_B'/(B^{1/2}eps³), and one move changes k by at most C h delta² <= eps³, so by Lemma 12, for B large,
  L theta_B(k) >= theta_B'(k)L k - C theta_B'(k)G(k)/(B^{1/2}h) >= (1/2)theta_B'(k) L k.
 It is >= c4 > 0: if Q/rho <= eps³, then |k| <= C eps³ and theta_B' L k >= c eps^{-4}eps^4. If Q/rho > eps³, then theta_B' L k >= cQ/(Q/rho)^{4/3} = c rho^{4/3}Q^{-1/3} >= c as Q <= C rho^4.
 Also G(eps k3 theta_B(k)) <= C eps²k3²theta_B'²G(k) <= C k3² eps² eps^{-4} h theta_B' L k = C k3²eps theta_B'L k, less than a tenth of eps k3 theta_B'L k/2 for k3 small.
**8.5 Assembly.** Order of the constants: A, k2, k1, delta, B, k3, then M (depending on all of these), then n large. Near u, M enters only through C_M h, so there is no circle. o = v, U = MV + log Y - chi_u k3 eps theta_B(k) - sum_{p=p_k, 2<=k<d/2} chi_p ell_p. chi_u cutoff on |z| <= delta.
 Near u: LU+G(U) <= -c eps + C_M h(1+...) : here L V <= Ch and G(V) <= Ch(D+h), with D <= C(Q+h): MLV+4M²G(V) <= C_M h. So <= -(c/2)eps.
 Shell of chi_u, quadratic term: from Delta(chi theta) = chi(lambda) Delta theta + theta(mu) Delta chi and eps|theta_B| <= C,
   G(chi_u eps k3 theta_B(k)) <= 2 chi_u² G(eps k3 theta_B(k)) + C k3² n h² <= 2 chi_u G(eps k3 theta_B(k)) + C.
 By 8.4 the first term, also after multiplication by the number of summands of U, is at most half of chi_u eps k3 L theta_B(k) for k3 small. (It is not O(1) by itself: on k = 0 it is of order k3² n Q.) What remains is O(1).
 Shell of chi_u, other terms: chi L theta_B has the good sign; eps|theta_B||L chi| <= C; |G(chi,eps theta_B(k))| <= C eps theta_B'(k)(h|grad k|+h²) <= C eps^4(Q^{1/2}+eps²)/(k²+B eps^6)^{2/3} <= C; -M D <= -Mc_delta wins for M large.
 Near and around the saddles: as in 7.5, -c/log n. Near v off B_R(v): -c. On B_R(v): <= C. Elsewhere D >= c: <= -1.
 So -L phi/phi >= c eps off B_R(v), >= -C on it. By 7.2 the diagram chain has gap >= c n^{-1/3}. ∎
 In the shell bound: for Q^{1/2} >= eps², |k| may be as small as 0, then eps^4Q^{1/2}/(B eps^6)^{2/3} = O(Q^{1/2}) = O(1).
**8.6 Upper bound C n^{-1/3} for the diagram chain, beta = d+tau n^{-1/3}.** g = xi(rho/eps), xi = 1 on [0,1], 0 beyond 2, Lipschitz. E(g) <= n·C h²eps^{-2}pi(rho <= 3eps) = C eps pi(rho <= 3 eps). For rho <= 3eps Stirling gives pi(l) = C_n D(l)² exp(n(F(x)-F(u))+O(1)), n(F-F(u)) = n(((beta-d)/2)rho²+O(rho³)) = O(1), so pi(rho <= 3eps) <= C pi(rho <= eps) <= C sum pi g².
 sum pi g = o(||g||) as pi(rho <= 3eps) -> 0 (F(u) < F at the ordered maximiser, (I3)). So gap <= C n^{-1/3}. ∎ Theorem 2 is proved.

## 9. What is not proved
- NUMERICAL: values of e(mu), e.g. e(0) = 0.354123; Lam_3 e(0) = 0.06245.
- OPEN: sharp constant for the diagram chain at beta = d. Heuristic: lowest eigenvalue of -(1/d)·(Laplacian on traceless Hermitian d x d matrices) + (d³/16) sum(z_i²-m)², conjugation-invariant sector, times n^{-1/3}; for d = 3 it equals the lowest radial eigenvalue of -(1/3)Lap_{R^8}+(9/32)|z|^4 = 4.0453 (NUMERICAL).
- OPEN: lower bounds for the gap at beta = d + tau n^{-1/3}, tau ≠ 0, and the sharp constant of the 1/n gap for beta >= d.
- OPEN: how the 1/n regime turns into the exponential one just below d. Heuristic: n(d-beta)³ of order log n.
- OPEN: gap of the diagram chain for beta > d in the presence of saddles (c/log n is proved, a constant is expected).

## References
[1] On the metastability of the mean-field interchange model for local dimension >= 3. Preprint, 2026. arXiv 2610.01987.
[2] Spectral gap of the Davies generator for the mean-field Heisenberg model. Preprint, 2026. arXiv 2607.21798.
[4] The free energy in a class of quantum spin systems and interchange processes. J. Math. Phys. 57, 073303 (2016).
[5] Glauber dynamics for the mean-field Potts model. J. Stat. Phys. 149, 432 (2012). arXiv 1204.4503.
[6] Spectral gap in mean-field O(n)-model. Commun. Math. Phys. (2020). arXiv 1909.12241.
(Numbers as in README.md.)
