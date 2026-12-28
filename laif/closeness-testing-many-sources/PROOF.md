# Closeness testing with non-identically distributed samples

Theorems A, B and C have complete written proofs; no proof uses a computation. Not peer reviewed.
Uniformity and identity testing with c = 2 and T = O(sqrt(k)/eps^2) are not claimed here: they are Theorem 2.1 of arXiv 2510.06147.

## 1. Model
k >= 1, 0 < eps <= 2. Unknown distributions p_1..p_T and q_1..q_T on [k]; pbar = (1/T) sum p_t, qbar = (1/T) sum q_t.
For every t the tester gets c independent samples from p_t and c from q_t; all samples are independent. It must output
"equal" with probability >= 2/3 if pbar = qbar, and "far" with probability >= 2/3 if |pbar - qbar|_1 >= eps. Nothing is assumed otherwise.

## 2. Theorem A (c = 3)
If T >= 207 k^{2/3}/eps^{4/3} and T >= 2975 sqrt(k)/eps^2, then c = 3 samples per distribution suffice.

### 2.1 Test
Samples of p_t: X_t, Y_t, Z_t. Samples of q_t: X'_t, Y'_t, Z'_t. Let m = min(k, T), rho = m/T <= 1.
(i) Independent coins B_t, B'_t ~ Bernoulli(rho). a_i = #{t: B_t = 1, Z_t = i} + #{t: B'_t = 1, Z'_t = i}, |A| = sum_i a_i.
(ii) Replace element i by 1 + a_i copies (i,b). Each of X_t, Y_t, X'_t, Y'_t with value i goes to a copy (i,b), b uniform, independently.
     The new domain has k' = k + |A| elements.
(iii) U = counts of the X_t minus counts of the X'_t, V = counts of the Y_t minus counts of the Y'_t, both in Z^{k'}. W = <U, V>.
(iv) Output "far" if and only if W >= tau := T^2 eps^2 / (2 k').

### 2.2 What is conditioned on
F = sigma-field of (B_t, B'_t, Z_t, Z'_t)_t. The vector a, k' and tau are F-measurable. (X, Y, X', Y') is independent of F, so given F its law
is unchanged. The copies b use fresh randomness. Hence given F all 4T relabelled samples are independent, the relabelled X_t and Y_t have law
P_t(i,b) = p_t(i)/(1+a_i), the relabelled X'_t and Y'_t have law Q_t(i,b) = q_t(i)/(1+a_i). Put P = (1/T) sum P_t, Q = (1/T) sum Q_t,
d = P - Q, w = P + Q, beta = |w|_2. Then |d|_1 = |pbar - qbar|_1, and d = 0 if pbar = qbar.

### 2.3 Lemma 1 (mean and variance given F)
E[W|F] = T^2 |d|_2^2 and Var[W|F] <= T^2 beta^2 + 2 T^3 beta |d|_2^2.
Proof. Given F, U and V are independent with the same mean M = T d and the same covariance
C = sum_t (diag P_t - P_t P_t^T + diag Q_t - Q_t Q_t^T), since each count vector is a sum of independent one-hot vectors.
E W = <M, M>. E W^2 = tr(E[UU^T] E[VV^T]) = tr((C + M M^T)^2) = tr C^2 + 2 M^T C M + |M|^4, so Var W = tr C^2 + 2 M^T C M.
C is positive semidefinite, and T diag(w) - C = sum_t (P_t P_t^T + Q_t Q_t^T) is positive semidefinite.
So tr C^2 = tr(C^{1/2} C C^{1/2}) <= tr(C^{1/2} T diag(w) C^{1/2}) = T sum_j w_j C_jj <= T^2 sum_j w_j^2 = T^2 beta^2.
Also M^T C M <= T^3 sum_j w_j d_j^2 <= T^3 beta (sum_j d_j^4)^{1/2} <= T^3 beta |d|_2^2. QED

### 2.4 Lemma 2 (flattening)
E[beta^2] <= 2/m, E|A| = 2m, Var|A| <= 2m.
Proof. a_i is a sum of independent indicators with success probabilities r_j in {rho p_t(i), rho q_t(i)}, of total mean g_i = m (pbar_i + qbar_i).
E[1/(1+a_i)] = E int_0^1 s^{a_i} ds = int_0^1 prod_j (1 - (1-s) r_j) ds <= int_0^1 e^{-(1-s) g_i} ds <= 1/g_i if g_i > 0.
beta^2 = sum_i (1+a_i) ((pbar_i + qbar_i)/(1+a_i))^2 = sum_i (pbar_i + qbar_i)^2/(1+a_i). Taking expectations, each i with g_i > 0 contributes
at most (pbar_i + qbar_i)/m, the others contribute 0; the sum is 2/m. |A| is a sum of 2T independent Bernoulli(rho) variables. QED

### 2.5 Conclusion
G = {beta^2 <= 40/m and |A| <= 2m + sqrt(40 m)}. By Markov and Chebyshev P(not G) <= 1/20 + 1/20 = 0.1.
On G, m >= 1 gives |A| <= 2m + 6.33 m < 8.4 m <= 8.4 k, so k' <= 9.4 k. Put x = beta k'/(T eps^2). On G
x <= sqrt(40) * 9.4 * k/(sqrt(m) T eps^2) < 59.5 k/(sqrt(m) T eps^2).
If T >= k, then m = k and x <= 59.5 sqrt(k)/(T eps^2) <= 59.5/2975 = 1/50. If T < k, then m = T and x <= 59.5 k/(T^{3/2} eps^2) <= 1/50,
because 207^{3/2} > 2978.
Case pbar = qbar: d = 0, E[W|F] = 0, Var <= T^2 beta^2, so on G P(W >= tau | F) <= T^2 beta^2/tau^2 = 4 x^2 <= 0.0016.
Case |pbar - qbar|_1 >= eps: by Cauchy-Schwarz |d|_2^2 >= eps^2/k', so tau <= E[W|F]/2 and on G
P(W < tau | F) <= 4 Var/E^2 <= 4 beta^2/(T^2 |d|_2^4) + 8 beta/(T |d|_2^2) <= 4 x^2 + 8 x <= 0.1616.
Total error <= 0.1 + 0.1616 < 1/3 in both cases. QED

## 3. Lower bound, for 0 < eps <= 1 only
Take p_t = p and q_t = q for all t. Then the tester sees cT i.i.d. samples of p and of q and solves ordinary closeness testing, so any i.i.d. lower bound
on the number of samples per side holds for cT, hence up to the factor c for T. With the i.i.d. bound Omega(max(k^{2/3}/eps^{4/3}, sqrt(k)/eps^2))
(arXiv 1308.3946) Theorem A is tight up to constants for eps <= 1 and k >= 2. The range matters: at eps = 2 the averages have disjoint supports and
T >= 7 sqrt(k) with c = 1 is enough. Output "far" iff N = 0, where N is the number of pairs (s,t) with X_s = X'_t. For disjoint supports N = 0 always. For a common average b, as in Lemma 1,
E N = T^2 |b|_2^2 and Var N <= T^2 |b|_2^2 + 2 T^3 |b|_2^3, so P(N = 0) <= k/T^2 + 2 sqrt(k)/T <= 1/49 + 2/7 < 1/3. So no tightness is claimed for eps close to 2.
For c = 2, Theorem B is tight for eps <= k^{-1/2} and k >= 2, where sqrt(k)/eps^2 is the larger term. For larger eps see section 6.

## 4. Theorem B (c = 2)
If T >= 692 (k/eps^2)^{3/4} and T >= 1910 sqrt(k)/eps^2, then c = 2 samples per distribution suffice.

### 4.1 Test
Samples X_t, Y_t of p_t and X'_t, Y'_t of q_t. L = max(128, ceil(T^{1/3}), ceil(T/k)), an integer. phi(s) = min(1, L/s), phi(0) = 1.
N_i, N'_i = number of t with Y_t = i, Y'_t = i; S = N + N', D = N - N'; M_i = #{t: X_t = i} - #{t: X'_t = i}.
c_i = D_i phi(S_i), G = sum_i M_i c_i. Output "far" iff G >= 7 sqrt(L T).
Notation: h_i = T(pbar_i + qbar_i), D0_i = T(pbar_i - qbar_i), lam_i = min(1, L/h_i), Sig = sum_i lam_i D0_i^2. sum_i h_i = 2T.
S_i and D_i are sums/differences of independent indicators: E S = h, E D = D0, Var S = Var D <= h.
Facts: lam_i h_i <= L; P(S_i <= h_i/2) <= e^{-h_i/8} (Chernoff).

### 4.2 Variance: Var G <= 14 L T + 27 L Sig
X is independent of Y, so E[G|Y] = sum D0_i c_i, and Var G = E Var(G|Y) + Var(sum D0_i c_i).
(a) As in Lemma 1, Var(G|Y) <= sum h_i c_i^2. Claim E c_i^2 <= 7 lam^2 (h + D0^2). If h <= L: c^2 <= D^2, E D^2 <= h + D0^2.
If h > L: |c| <= L always. On S >= h/2, c^2 <= 4 lam^2 D^2. On S < h/2 the contribution is <= L^2 e^{-h/8} = lam^2 h (h e^{-h/8}) <= 2.95 lam^2 h.
Hence E Var(G|Y) <= 7 sum (lam^2 h^2 + lam^2 h D0^2) <= 7 (2 L T + L Sig).
(b) Efron-Stein, comparing with the value after deleting one sample: Var f <= sum_t E (f - f_{-t})^2 over all 2T samples Y_t, Y'_t.
Adding a sample at i when s = n + n' others are there changes c_i by 1 in modulus if s + 1 <= L, and by 2 n' L/(s(s+1)) (or with n) <= 2L/(s+1)
if s >= L; L is an integer, so these are all cases, and the change is <= 2 min(1, L/(s+1)). Since 1 + S_i^{(-t)} >= S_i,
E min(1, L/(1+S^{(-t)}))^2 <= 1 = lam^2 if h <= L, and <= 4 lam^2 + e^{-h/8} <= 5 lam^2 if h > L, because h^2 e^{-h/8} <= 34.7 <= L^2.
So Var f <= sum_i h_i D0_i^2 * 4 * 5 lam_i^2 <= 20 L Sig.

### 4.3 Mean: E G >= Sig/2 - 17 T/L
E G = sum D0_i E c_i.
Heavy, h >= L/2. |phi(s) - phi(h)| <= lam |s-h|/max(s,L) (four cases s, h below or above L). So |E c - lam D0| <= lam E[|D||S-h|/max(S,L)].
If h <= 2L then max(S,L) >= h/2. If h > 2L then 1/max(S,L) <= 2/h + (1/L) 1[S < h/2]. With |D| <= |D0| + |D - D0|:
E[|S-h|/max(S,L)] <= 2/sqrt(h) + (h/L) e^{-h/8} 1[h > 2L] <= 0.26, and E[|D-D0||S-h|/max(S,L)] <= 2 + (h^{3/2}/L) e^{-h/16} 1[h > 2L] <= 2.01,
using L >= 128. So D0 E c >= lam (0.74 D0^2 - 2.01 |D0|) >= lam (D0^2/2 - 4.21). There are at most 2T/(L/2) = 4T/L heavy i: total loss <= 16.9 T/L.
Light, h < L/2. |c - D| <= (S-L)_+ <= (S-h)^4/(L-h)^3, and E(S-h)^4 <= 3h^2 + h, so |E c - D0| <= e := 8(3h^2+h)/L^3, and
D0 E c >= D0^2/2 - e^2/2 with e^2/2 <= 36.5 h/L^3. Total loss <= 73 T/L^3 <= 0.005 T/L.

### 4.4 Signal and conclusion
|pbar - qbar|_1 >= eps gives (T eps)^2 <= Sig * sum_i 1/lam_i <= Sig (k + 2T/L) <= 3k Sig, as L >= T/k.
pbar = qbar: D0 = 0, E G = 0 exactly, Var G <= 14 L T, so P(G >= 7 sqrt(LT)) <= 14/49 < 0.286.
Far: L^3 >= T gives T/L <= sqrt(LT), so E G - 7 sqrt(LT) >= Sig/2 - 24 sqrt(LT). If Sig >= 450 sqrt(LT) then, with L <= T,
P(G < 7 sqrt(LT)) <= (14/450^2 + 27/450)/(1/2 - 24/450)^2 < 0.302.
It remains that T^2 eps^2 >= 1350 k sqrt(LT). If L <= 2 T^{1/3}: enough T >= (1910 k/eps^2)^{3/4}, and 1910^{3/4} < 290.
If L <= 2T/k: enough T >= 1910 sqrt(k)/eps^2. If L = 128: enough T >= (15275 k/eps^2)^{2/3}, which is <= 692 (k/eps^2)^{3/4} because k/eps^2 >= 1/4.
Also T >= 692 * 4^{-3/4} > 128, so L <= T. QED

## 5. Previous results, for comparison
arXiv 2311.11194v2, distance dTV: Theorem 1.7, closeness, c = 3, T >= alpha k^{2/3}/eps^{8/3}; the version proved in its Appendix G (Theorem 36) assumes
eps > k^{-1/3}. Claim 1.1, learning with c = 1, T = O(k/eps^2), gives closeness too. So the baseline is min(k^{2/3}/eps^{8/3}, k/eps^2), and for constant
eps Theorem A gives no improvement in k. Nothing sublinear is stated there for closeness with c = 2; Claim 1.2: c = 1 fails for T <= k/2.
|.|_1 = 2 dTV, so Theorems A and B hold with eps replaced by 2 eps in terms of dTV.

## 6. Theorem C: with c = 2 the exponent 3/4 is necessary
There are absolute constants c0 > 0 and k0 such that for k >= k0, k^{-1/20} <= eps <= 1/4 and every T <= c0 (k/eps^2)^{3/4}, no test with c = 2 samples per
source succeeds with probability 2/3 on every instance. With Theorem B, the order for c = 2 is (k/eps^2)^{3/4} in this range. For constant eps:
order k for c = 1, k^{3/4} for c = 2, k^{2/3} for c >= 3.
If T < k^{0.6} the i.i.d. bound of section 3 suffices. So let k^{0.6} <= T <= c0 (k/eps^2)^{3/4}, hence T <= k^{0.83}. C denotes constants independent of c0, T, k, eps.

### 6.1 Element types and patterns
A type is (b, b'; x_1..x_m; y_1..y_n), b, b' >= 0 (background mass), x_j, y_j in [0,1]. Balance: Del = b - b' + sum x - sum y. NULL type: Del = 0.
Pattern of an element: numbers of background hits (Poisson(4b) on the p side, Poisson(4b') on the q side), and for each side the number of sources x_j that hit it
exactly once and exactly twice in two draws. Generating function of the pattern law, with z = 4(Z-1), s = u-1, r = v-2u+1 (u, v mark single and double hits):
  Phi = e^{b z + b' z'} prod g(x_j) prod g'(y_j),  g(x) = 1 + 2xs + x^2 r,  and g' the same in s', r'.
Signed measures on patterns are identified with their generating functions. M = ideal generated by s, r, s', r' (equivalently u-1, v-1, u'-1, v'-1).
sig = g(1) - 1 = 2s + r, sig' = 2s' + r'. "Null combination" = finite signed combination of null types.

### 6.2 Reduction to patterns
Let W_1, W_0 be finite measures on types and M_1, M_0 the induced intensities on nonzero patterns. Instance: draw a Poisson process of types with intensity W_i, give the
elements distinct random labels in {1..k-1}; label 0 is a dust element. Per side use T_b = ceil(T/2) background sources, all equal to D_p with D_p(e) = b_e/T_b and the rest on 0, and
T - T_b cluster sources in random order: for every element e and every x in its p-list one source with mass x on e and 1-x on 0; unused sources are point masses at 0. Same for q.
If there are too many elements or cluster sources, or sum b_e > T_b, use point masses at 0 everywhere (bad event). Then T pbar(e) = b_e + sum x, so
pbar = qbar EXACTLY if all types are null (the dust element follows from total mass).
Conditions used: (R1) under W_i the expected number of elements is <= k/3, the expected number of cluster sources per side is <= T/8, its variance is o(T^2);
(R2) int b dW_i <= 0.6 T_b, int b^2 dW_i = o(T), and |int b dW_1 - int b dW_0| = O(1), same for b'.
Lemma 6.0. Under (R1), (R2) the total variation distance of the data of the two instances is at most TV(Poisson process M_1, Poisson process M_0) + o(1).
Proof. The bad event has probability o(1). A cluster source touches one label besides 0, so given the patterns the cluster pairs are: n1 pairs {e,0}, n2 pairs (e,e) for each e, all
others (0,0), in random order: a fixed kernel of the patterns. The 2T_b background samples are i.i.d. from D_p; take them from Poisson(4T_b) >= 2T_b (w.h.p.) samples in random order.
The count at e is Poisson(4b_e), independent over e, which is part of the pattern. The count at 0 is Poisson(4(T_b - sum b_e)). Replace it by an independent Poisson(4(T_b - B)),
B = int b dW_0. As TV(Poi(l),Poi(l')) <= |sqrt l - sqrt l'|, the cost is C E|sum b_e - B|/sqrt(T) <= C (sqrt(int b^2 dW_i) + O(1))/sqrt(T) = o(1). QED
Also chi^2(Poisson M_1 | Poisson M_0) = exp(sum_pi (M_1-M_0)^2/M_0) - 1 and TV <= (1/2) sqrt(chi^2).

### 6.3 Algebra
(N) Explicit null combinations (all nodes small, in particular x <= 1/2 where g(2x) occurs); Taylor coefficients at 0 of families of null types, exact finite combinations when there is no background (polynomials in y):
  n3 = 2s+2s' = [y] g(y)g'(y);  n2 = r+r'+4ss' = [y^2] g(y)g'(y);  n0 = r+r'+sig sig' = sum of the coefficients of y^2, y^3, y^4 of g(y)g'(y);
  A = 4s^2-2r = [x^2] (g(x)^2 - g(2x)) g'(x)^2;  A' its mirror image.
(P) r = (n0 - A - n2)/2 + e with e = 2s(s+s') - sig sig'/2 in M^2; r' = (n0 - A' - n2)/2 + e' with e' = 2s'(s+s') - sig sig'/2 in M^2. (Expand.)
(I2) For a null type Phi and 0 < x <= 1:
   2s Phi = (1/x) g(x) Phi - (1/x) Phi - x r Phi,   -2s Phi = (1/x) g'(x) Phi - (1/x) Phi - n3 Phi - x r' Phi.
   With (P): each of +2s Phi and -2s Phi equals (1/x)(one unbalanced type) + a null combination of weight <= C/x - x e Phi (or - x e' Phi).
(L) (z-z')^2 = -4 sig sig' + 8s (z+2s'-z'-2s) + 4C2 + 4C2' - (z+z')^2 - 4 n1 + 4A + 4A' + 4 n0, where, with F(b) = e^{bz} g'(b) (null) and mirror image F',
   z+2s' = [b]F,  C2 = z^2/2 + 2zs' + r' = [b^2]F,  (z+z')^2 = 2[b^2] e^{b(z+z')},  n1 = (z+2s')(2s+2s') = [b x] F(b) g(x) g'(x).
   Proof: 2z^2 + 2z'^2 - (z+z')^2 = 4C2+4C2'-8(zs'+z's)-4(r+r')-(z+z')^2; insert n1 and 16(s^2+s'^2) = 4A+4A'+8(r+r').
Lemma 6.1. Let b be a null type without background. There are finitely many null types tau_j and reals kap_j, nu_j with sum kap_j = sum nu_j = 0 and
   -sig sig' (Phi_b - 1) = 2s sum_j kap_j Phi_{tau_j} + sum_j nu_j Phi_{tau_j}.                                                     (I1)
Proof. Fix m larger than the number of sources of b plus 2, on each side. Let l be a linear functional on V_m = span of all types with <= m sources per side that vanishes on null types.
G(x;y) = l(Phi_{x;y}) is a polynomial, symmetric in x and in y, of degree <= 2 in each variable, and zero on {sum x = sum y} in the cube, which is Zariski dense in that hyperplane.
So G = Del * R, R symmetric and of degree <= 1 in each variable. Hence R(x;y) = rho(prod(1+x_j a) prod(1+y_j a')) for a linear functional rho on polynomials in a, a' of degree <= m in each.
For null tau with < m sources: l(g(x)Phi_tau) = x R(tau,x) = x R(tau) + x^2 (R(tau,1) - R(tau)), so l(2s Phi_tau) = R(tau). Since -sig sig' = g(1) + g'(1) - 1 - g(1)g'(1),
l(-sig sig' Phi_tau) = R(tau,1; .) - R(. ; tau,1) = rho((a-a') Psi_tau), Psi_tau = prod(1+x_j a) prod(1+y_j a').
Claim: every polynomial Q(a,a') of degree <= m-1 in each variable with (d_a - d_a')Q(0) = 0 is a combination of Psi_tau, tau null. Otherwise some rho kills all null Psi_tau but not Q; then the
R of rho vanishes for sum x = sum y, so R = Del * R', and R' is constant because R has degree <= 1 in each variable; so rho is a multiple of (d_a - d_a') at 0, a contradiction.
Q = (a-a')(Psi_b - 1) vanishes to second order at 0, so Q = sum kap_j Psi_{tau_j}; Q(0) = 0 gives sum kap_j = 0. Then P = -sig sig'(Phi_b - 1) - 2s sum kap_j Phi_{tau_j} is killed by every such l,
so P is a null combination; evaluating at s=r=s'=r'=0 gives sum nu_j = 0. QED   Example: b = (1;1): kap = -4 on (1;1/2,1/2) and +4 on (1/2,1/2;1).
Finite closed set. J = 50. Modulo M^{J+1} the functions Phi_tau - 1 (tau null, no background) span a finite-dimensional space; let B be a finite set of null types whose Phi_b - 1 span it,
with (1/2;1/2) in B. Then for b in B, with constants kap_{bb'}, nu_{bb'}:
   -sig sig' (Phi_b - 1) = 2s sum_{b' in B} kap_{bb'} (Phi_{b'} - 1) + sum_{b' in B} nu_{bb'} (Phi_{b'} - 1) + E_b,  E_b in M^{J+1}.       (I1')

### 6.4 Moving the signal to high mass
For lam in R_+^B let Law_lam = exp(sum_b lam_b (Phi_b - 1)): independent Poisson(lam_b) numbers of clusters b, a mixture of null types. Fix a smooth probability density w supported in (1,2)^B and
U_t = int w(mu) Law_{t mu} dmu, U_0 = 1. Then dU_t/dt = int w sum_b mu_b (Phi_b - 1) Law_{t mu} dmu, and (Phi_{b'} - 1) Law_{t mu} = t^{-1} d/dmu_{b'} Law_{t mu}.
Let t0 = T^{0.01}, H = T^{1/3}. Use (I1) for t <= t0, and (I1') with integration by parts in mu for t >= t0:
   -sig sig' = -sig sig' U_H - I_1 - I_2,                                                                                              (A)
   I_1 = int_0^{t0} int w [2s Y*(mu) + Z*(mu)] Law_{t mu} dmu dt, with Y*, Z* null combinations of a fixed finite list with bounded coefficients,
   I_2 = int_{t0}^H int { t^{-1} [2s y1(mu) + y2(mu)] + w(mu) E(mu) } Law_{t mu} dmu dt, y1, y2 bounded and supported in [1,2]^B, E(mu) = sum mu_b E_b.
Insert (A) in (L), and apply (I2) to every term 2s * (signed null measure) with the sign chosen so that the unbalanced types appear on the LEFT side. Parameter x: x_1 = T^{-1/6-0.04} in the terms of (L) and
in I_1, x_t = (t/H)^{3/4} in I_2. The background Taylor coefficients in (L) are replaced by difference quotients: nodes b1 xi_i, b1 = T^{-0.01}, 70 fixed xi_i in [0,1/2], weights <= C b1^{-j}
for order j <= 2, remainder O(b1^{70-j}). Result:
   (z-z')^2 + A+ = -4 sig sig' U_H + nu + Err,                                                                                         (S)
A+ a positive measure on types, nu a signed measure on null types, and Err = the terms x e Phi, x e' Phi, w E Law and the difference-quotient remainders.

### 6.5 The two instances
del = 5 eps/2 <= 5/8, K = floor(k/4), h0 = T_b/(2K) <= C T/k, Lam = K h0^2 del^2/2. Then Lam <= C T^2 eps^2/k <= kapp T^{2/3} with kapp = C c0^{4/3}.
Light elements: L_0 = the null type b = b' = h0; L_1 = the types (h0(1+del), h0(1-del)) and its mirror image, probability 1/2 each.
   W_1 = Bg + K L_1 + Lam (A+ + nu-),   W_0 = Bg + K L_0 + Lam nu+,     W_0 contains null types only.
Bg (null types, constant cb): Bg = cb T int_{t0}^H (t/H)^{1/4} t^{-1} avg_{[1,2]^B} Law_{t mu} dt/t + cb (T/H) avg Law_{H mu} + T^{0.97} [V_0 + t0^{-1} int_0^{t0} avg V_1 Law_{t mu} dt],
V_1 = m1 sources 1/2 on each side, V_0 = the same with b = b' = 1, m1 a large constant.
By (S): M_1 - M_0 = [K(L_1 - L_0) - Lam (z-z')^2] + Lam (-4 sig sig' U_H + Err).                                                        (D)
Far: a light element has |b - b'| = 2 h0 del, and there are >= 0.9 K of them w.h.p., so T |pbar - qbar|_1 >= 1.8 K h0 del = 0.9 T_b del >= 1.12 T eps under W_1. Under W_0, pbar = qbar.
(R1): an element at level t has at most C t sources in the mean. Bg: <= C cb T + T^{0.98+}. Stage I_2: Lam int (C/x_t) C t dt/t = C Lam H^{3/4} int t^{-3/4} dt <= C Lam H <= C kapp T.
Terms of (L) and I_1: <= C Lam b1^{-2} + C Lam b1^{-1}/x_1 + C Lam t0^2/x_1 <= T^{0.9}. So <= T/8 for cb, kapp small. Variance <= C T H = o(T^2). Elements: K + O(T) <= k/3.
(R2): int b dW = K h0 + O(T^{0.97}) <= 0.6 T_b; int b^2 dW <= C K h0^2 + C T^{0.97} = o(T), as K h0^2 <= C T^2/k. int b dW_1 - int b dW_0 is the z-derivative of (D) at the origin z = s = r = ... = 0:
the light term has a factor (z-z')^2; sig sig' U_H, x e Phi, x e' Phi, E Law and the remainders with a factor s vanish there with their z-derivative; the other remainders have z-derivative 0 at the origin, because the difference quotients are exact up to degree 69 in b.

### 6.6 Bound on X = sum_pi (M_1 - M_0)^2/M_0 <= sum_pi (M_1 - M_0)^2/Bg
Lemma 6.2. For fixed e in M^j, mu in [1,2]^B, t >= 1: sum_pi (e Law_{t mu})^2/Law_{t mu} <= C t^{-j}.
Proof. The cluster (1/2;1/2) gives each of the four unit patterns (one single or one double hit on one side, nothing on the other) with positive probability. By Poisson thinning Law = Q * Rest with Q a product of four
Poisson laws of parameters >= t/C. For a signed q, sum (q*Rest)^2/(Q*Rest) <= sum q^2/Q by Cauchy-Schwarz, and sum ((u-1)^i Poi(l))^2/Poi(l) = i!/l^i. QED
For integrals over (t, mu) use sum (int psi q)^2/(int beta Law) <= int (psi^2/beta) sum q^2/Law. The square of a sum of finitely many terms costs a constant. Terms of (D):
(1) -4 Lam sig sig' U_H, sig sig' in M^2, against cb (T/H) Law_{H mu}: <= C Lam^2 H^{-2} H/(cb T) = C Lam^2/(cb T H) <= C kapp^2/cb.
(2) Lam x_t e Law (or e') in I_2, density C Lam x_t in dt/t: <= C Lam^2/(cb T) int x_t^2 t^{-2} t (H/t)^{1/4} dt/t = C Lam^2/(cb T) H^{-5/4} int t^{1/4} dt/t <= C Lam^2/(cb T H) <= C kapp^2/cb.
(3) Lam w E Law in I_2: density C Lam t in dt/t: <= C Lam^2/(cb T) int t^2 t^{-(J+1)} t (H/t)^{1/4} dt/t <= C T^{1/3 + 1/12 - 0.48} -> 0.
(4) Lam x_1 e Phi_tau Law in I_1: a finitely supported pattern measure is <= C V_1 pointwise, so <= C (Lam x_1 t0)^2/T^{0.97} <= C T^{-0.03}.
(5) Terms of (L): x_1-errors <= C (Lam b1^{-1} x_1)^2/T^{0.97} <= C T^{-0.03}; remainders <= C (Lam b1^{68})^2/T^{0.97} -> 0. Here z^j e^{cz} with c <= 1/2 is dominated by C V_0.
(6) Light term: K e^{h0(z+z')}(cosh(h0 del (z-z')) - 1) - Lam (z-z')^2 has pattern coefficients <= C Lam h0 V_0, so <= C (Lam h0)^2/T^{0.97} -> 0, as h0 <= C T/k <= T^{-0.2}.
So X <= C kapp^2/cb + o(1). Fix cb small for (R1), then c0 (hence kapp) small so that X <= 1/25. Then TV <= (1/2) sqrt(e^{1/25} - 1) + o(1) < 0.11.
A test with success probability 2/3 on every instance would give TV >= 1/3 - o(1). Contradiction. QED

### 6.7 Remarks
Size of the constants: the proof uses J = 50, and the weights in (I1') grow very fast (largest |kap| = 164 for J = 3 and 3.5*10^5 for J = 4). They have to be beaten by T^{0.02} and T^{0.03}, so c0 and k0 are far beyond practical sizes.
For Lemma 6.1 the types tau_j may need up to two sources per side more than b, and one more in the part with the factor 2s; with fewer sources the statement fails for some b.
Why c = 3 escapes: with three samples l(Phi) may have degree 3 in each variable, R degree 2, and the last step of the claim in 6.3 fails; the third sample is the weight in Theorem A.
2311.11194v2 expects in section 1.1 that the closeness result for c = 3 (order k^{2/3} for constant eps) holds for c = 2 as well, and names a more careful reuse of the samples for c = 2 as an open direction.
Theorem C shows that no test with c = 2 reaches the rate of c = 3 for eps in the stated range. Open: k^{-1/2} < eps < k^{-1/20}, where the same order is expected (light elements of larger mass).
Checks by computation (they support the text, no proof depends on them): sim/check_c2_lower.py covers (L), (I2), A, n0, n3, and Lemma 6.1 for six types b, by rank tests modulo a 61-bit prime, each with wrong variants
that are rejected, and the Poisson formula of Lemma 6.2 in floating point. sim/exact.py confirms the identities of 6.3, Lemma 6.1 for five types and (I1') for J <= 4 in exact rational arithmetic, and (A) for J = 3 and the
decay in Lemma 6.2 numerically; sim/generic.py confirms Lemma 6.1 for seven types over a prime field and shows that the same statement fails for c = 3. Not covered by any computation: 6.2, 6.5 and the estimates of 6.6.
In particular the step that gives the exponent 3/4 rests on the written proof alone.
