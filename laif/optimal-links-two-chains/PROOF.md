# Optimal links between two chain layers

Numbers in square brackets refer to the list at the end.
Labels: PROVED (written proof here), COMPUTED, OPEN, KNOWN (from earlier work).
[] marks the end of a proof. id = identity map. ceil and floor = rounding up and down.

## 0. Setting
Path 1..n (n >= 2), L its Laplacian. Two copies, k links of weight d > 0 joining equal nodes j in S, |S| = k.
Symmetric/antisymmetric vectors split the two-layer Laplacian into L and L + 2d 1_S. Let mu(S) = lowest eigenvalue of L + 2d 1_S, nu = 2 - 2cos(pi/n).
Then lambda_2 = min(nu, mu(S)).
If k = n, mu = 2d. From here **1 <= k < n**, rho = n/k > 1. T(w) = d/sin w.

**Facts.** (F1) L + 2d 1_S is irreducible with nonpositive off-diagonal entries: the lowest eigenvalue is simple, its eigenvector u is positive, and any positive eigenvector belongs to it.
(F2) mu(S) > 0: quadratic form 0 would need u constant and zero on S.
(F3) mu(S) < 2: take j not in S; e_j has Rayleigh quotient deg(j) <= 2 and is not an eigenvector. So mu(S) = 2 - 2cos w with a unique w = w(S) in (0, pi/2).
(F4) mu(S) is strictly increasing in d (derivative 2 sum_S u_j^2 / |u|^2 > 0).

**Lemma 1 (phases).** Let mu(S) = 2 - 2cos w, S = {j_1 < ... < j_k}. There are reals 1/2 = c_0 < c_1 < ... < c_k = n + 1/2 such that x_i = j_i - c_{i-1}, y_i = c_i - j_i satisfy w x_i, w y_i in (-pi/2, pi/2) and
 tan(w x_i) + tan(w y_i) = 2T(w).   (1)
Conversely, if w in (0, pi), j_1 < ... < j_k lie in 1..n and such c_i exist, then mu(S) = 2 - 2cos w.

*Proof.* Set u_0 = u_1, u_{n+1} = u_n: then u_{j-1} + u_{j+1} = 2cos(w) u_j holds at every unmarked j in 1..n, ends included. (This is reflection to a ring of 2n nodes with mirror j -> 2n+1-j. A marked end node n is a neighbour of its mirror n+1, gap 1; nothing special happens, since two values at distance 1 also fix a function R cos(w(x-c)).)
Left piece, x = 0..j_1: u_0 = u_1 gives u = R cos(w(x - 1/2)). Between j_i and j_{i+1}: u = R cos(w(x - c)), R > 0. Along integers the phase w(x-c) moves in steps w < pi. Choose c so that the phase at j_i is in (-pi/2, pi/2) (possible, u > 0). If the phase left this interval before or at j_{i+1}, its first value outside would be in [pi/2, 3pi/2), where cos <= 0: contradiction with u > 0. The same argument covers the first piece (phase at x = 1 is w/2 < pi/2), and the last by symmetry. So all phases are as claimed.
At j = j_i: u_{j-1}/u_j = cos w + sin w tan(w x_i), u_{j+1}/u_j = cos w + sin w tan(w y_i), and the eigenvalue equation says that their sum is 2cos w + 2d. This is (1). Order: tan a + tan b > 0 implies a + b > 0, so c_i > c_{i-1}.
Converse: on [j_i, j_{i+1}] take R_i cos(w(x - c_i)) with R_i chosen successively to match at j_{i+1}. Phases at both ends are in (-pi/2, pi/2), hence so are those in between, u > 0, and (1) gives the eigenvalue equation. Use (F1). []

## 1. Sharp bound — PROVED (method KNOWN, [4])
**Theorem 1.** For all n, 1 <= k < n, d > 0, |S| = k: w(S) <= W(rho), where W(rho) is the smallest root in (0, pi/rho) of
 tan(rho w/2) = d/sin w.   (2)
Equality iff n/k is an odd integer and S is the set of centres of the k consecutive blocks of n/k nodes.

*Proof.* Write the two tangents in (1) as T + t and T - t. The derivative of arctan(T+t) + arctan(T-t) has the sign of (T-t)^2 - (T+t)^2 = -4Tt, so t = 0 is the only maximum: w(x_i + y_i) <= 2 arctan T, equality iff x_i = y_i. Sum over i: n w <= 2k arctan T(w), i.e. F(w) := arctan(d/sin w) - rho w/2 >= 0 at w = w(S).
F(0+) = pi/2, F(pi/rho) < 0, F is strictly decreasing on (0, pi/2], and w(S) < pi/2. If W < w(S), then W < pi/2 and F(w(S)) < 0: contradiction.
Equality iff x_i = y_i = rho/2 for all i, so j_i = 1/2 + (i - 1/2)rho. j_1 - 1/2 = rho/2 is half an odd integer, so rho is an odd integer; then j_i are the block centres, and Lemma 1 (converse) gives equality. []

## 2. Exact optimum for every n and k  — PROVED
For w in (0, pi), |w x| < pi/2 let Y(x) = arctan(2T - tan(w x))/w, l(x) = x + Y(x), Phi(c, j) = j + Y(j - c) = c + l(j - c), and
 G(c) = G_w(c) = max of Phi(c, j) over integers j with w|j - c| < pi/2.
The window has length pi/w > 1, so G is defined.

**Lemma 2.** (a) l > 0; Y is a strictly decreasing involution; l(x) = l(Y(x)); l increases strictly up to x_0 = arctan(T)/w, then decreases strictly; l <= 2x_0; l -> 0 at the ends.
(b) Exactly one x_- has Y(x_-) = x_- + 1. The maximising j are exactly the integers in [c + x_-, c + x_- + 1]: one, or two if c + x_- is an integer.
(c) G(c+1) = G(c) + 1, G(c) > c, G is strictly increasing in c, and jointly continuous in (w, c).

*Proof.* (a) a = wx, b = wY(x): l' = 1 - cos^2 b/cos^2 a, positive iff |b| > |a|; as a + b > 0 this is a < b, i.e. x < x_0. (b) Y(x) - x - 1 decreases strictly from pi/w - 1 > 0 to -pi/w - 1 < 0. Since l(x_-) = l(x_- + 1) and x_- < x_0 < x_- + 1, l is larger strictly inside and smaller strictly outside. (c) d Phi/dc = -Y' = cos^2 b/cos^2 a > 0. Let c < c', G(c) = Phi(c, j). If j is admissible for c', G(c') >= Phi(c', j) > G(c). If not, j <= c' - pi/(2w), so G(c) < j + pi/(2w) <= c' < G(c'). Continuity: extend Phi(c, j) by the value c outside the window (continuous since l -> 0); G is a locally finite maximum of these. []

**Lemma 3 (order).** Let gcd(n,k) = 1 and G^k(c_0) = c_0 + n, c_i = G^i(c_0). Then c_i + m -> i n/k + m (0 <= i < k, m integer) is an order-preserving bijection onto (1/k)Z.
*Proof.* For i <= i' let H = G^{i'-i} + (m' - m); it commutes with G and is increasing. H(c_0) > c_0 gives H^k(c_0) > c_0, i.e. (i'-i)n/k + m' - m > 0; same for < and =. Apply G^i to compare the points. Bijection: gcd = 1. []

**Theorem 2.** For all n, 1 <= k < n and all d > 0 the sets S with |S| = k that maximise mu(S) are exactly
 j_i = ceil((2i-1)n/(2k)), i = 1..k, where each j_i for which (2i-1)n/(2k) is an integer may independently be replaced by j_i + 1.
In particular they do not depend on d. With g = gcd(n,k): one set if n/g is odd, 2^g sets if n/g is even.

*Proof.* Let w* = max w(S). By Lemma 1 and monotonicity, c_i = Phi(c_{i-1}, j_i) <= G(c_{i-1}) gives, for an optimal S,
 G_{w*}^k(1/2) >= n + 1/2.   (3)
(i) gcd = 1. By l <= 2x_0, G_w^k(1/2) <= 1/2 + 2k arctan(T)/w, which equals n + 1/2 at w = W(rho) >= w*. By continuity some w_2 in [w*, W] has G_{w_2}^k(1/2) = n + 1/2. Determine the greedy choices at w_2. By Lemma 2(b), j_i in [c_{i-1} + x_-, c_{i-1} + x_- + 1]. By Lemma 3, whether c_{i-1} - m lies below or above -x_- depends only on (i-1)rho - m compared with one cut value.
 *No tie:* with tau in (1/k)Z the largest image of an orbit point below -x_-: j_i = ceil((i-1)rho - tau). Put tau = -t/k. The numbers (i-1)n + t run through all residues mod k, so sum j_i = (n+1)(k-1)/2 + t. The reflected choice n+1-j_i, read backwards, also closes the orbit: its cuts n+1-c_i satisfy (1), from 1/2 to n+1/2 = G^k(1/2), and since G is strictly increasing every step must be a maximising one. As there is no tie the choice is unique, hence symmetric: sum j_i = k(n+1)/2, so t = (n+1)/2, n is odd and j_i = ceil(((2i-1)n + 1)/(2k)) = ceil((2i-1)n/(2k)) (the numerator (2i-1)n is odd, so it is not divisible by 2k and adding 1 does not change the ceiling).
 *Tie:* c_{i-1} + x_- is an integer for exactly one i (the c_{i-1} are distinct mod 1). There are two choices, with sums s, s+1; reflection maps this pair to itself and s -> k(n+1) - s, so 2s + 1 = k(n+1): k odd, n even. The lower choice is j_i = ceil((i-1)rho - tau) with sum s, so t = n/2, j_i = ceil((2i-1)n/(2k)). The tie sits where (2i-1)n/(2k) is an integer: only i = (k+1)/2, j = n/2, the other choice being n/2 + 1.
 The two cases are separated by the parity of n (gcd = 1). Because rho > 1 the j_i are strictly increasing and lie in 1..n. By Lemma 1 (converse) each such S has w(S) = w_2, so w_2 = w*. If S' is any optimal set, (3) is an equality at w* = w_2, so all its steps are maximising ones and S' is in the list.
(ii) g > 1. Put n' = n/g, k' = k/g, w' the optimum for (n',k'). At w', G^{k'}(1/2) = 1/2 + n', hence G^k(1/2) = 1/2 + n by (c), and concatenated optimal blocks give S with w(S) = w'. So w* >= w'. If G_{w*}^{k'}(1/2) < 1/2 + n', then G_{w*}^k(1/2) < 1/2 + n, against (3). So >= holds, and as in (i) some w_2 in [w*, W(rho)] has equality for (n',k'). Step (i) turns ANY solution w_2 of G^{k'}(1/2) = n' + 1/2 into a set S with w(S) = w_2, so w_2 <= w' <= w* <= w_2. So w* = w'. For an optimal S all steps are maximising ones, the cuts at multiples of k' are 1/2 + multiples of n', and S is a concatenation of optimal blocks. (2i-1)n/(2k) = (2i-1)n'/(2k') gives the formula. []

**Corollary 3 (ratio law).** max mu = m_d(n/k) depends only on n/k and d, and is strictly decreasing in n/k (n/k = 1 included, with m_d(1) = 2d).
*Proof.* The first part is (ii). For rho_1 < rho_2 use a common k and n_1 < n_2. At w' = w*(n_2,k): G^k(1/2) = n_2 + 1/2 > n_1 + 1/2, and at W(rho_1) > W(rho_2) >= w' it is <= n_1 + 1/2; so there is a solution w > w' for n_1, and by (i) and (ii) it is the value w(S) of a set. For n/k > 1: the constant test vector gives mu(S) <= 2dk/n < 2d. []

**Corollary 4 (rounding).** m_d(ceil rho) <= m_d(rho) <= m_d(floor rho) with m_d(1) = 2d, and m_d(rho) <= 2 - 2cos W(rho) for rho > 1. For an integer r = n/k >= 2:
 r odd: tan(r w/2) = d/sin w;  r even: tan((r-1)w/2) + tan((r+1)w/2) = 2d/sin w (smallest positive root);
for r even all 2^k sets "one of the two middle nodes in each block" are optimal.
**Algorithm.** For any n,k,d the optimal set is explicit; its value is one lowest eigenvalue of a tridiagonal matrix.

## 3. lambda_2: saturation, uniqueness, number of links — PROVED
max lambda_2 = min(nu, m_d(n/k)). Let D_k(n) be the smallest d with m_d(n/k) >= nu.
**Theorem 5.** (a) k = 1: lambda_2 < nu for every d; the optimal set is node (n+1)/2 (n odd), nodes n/2 and n/2+1 (n even), for every d.
(b) 2 <= k < n: D_k(n) is finite, and D_k(n) >= sin(pi/n) tan(pi/(2k)), with equality iff n/k is an odd integer. Also D_n(n) = 1 - cos(pi/n) = sin(pi/n) tan(pi/(2n)).
(c) k = 2: D_2(n) = sin(pi/n) if n = 2 mod 4; tan(pi/n) if n = 0 mod 4; 2 sin(pi/(2n)) if n odd.
(d) For d <= D_k(n) the maximisers of lambda_2 are exactly those of Theorem 2. For d > D_k(n) they are all S with mu(S) >= nu; if the set of Theorem 2 is unique (n/g odd), it stays the unique maximiser of lambda_2 up to a second threshold, strictly above D_k(n) or infinite.
(e) Links needed for lambda_2 = nu: none suffice if d < 1 - cos(pi/n); otherwise the smallest number is the first k with d >= D_k(n), and k >= pi/(2 arctan(d/sin(pi/n))). Two links suffice iff d >= D_2(n) (about pi/n): **one link never saturates, two do from d of order pi/n on.**
*Proof.* (b) mu(S) >= nu means w(S) >= pi/n; by Theorem 1 this needs F(pi/n) >= 0, i.e. arctan(d/sin(pi/n)) >= pi/(2k). Equality case from Theorem 1. Finiteness follows from (c), as adding nodes raises mu.
(a) F(pi/n) >= 0 would need arctan = pi/2. (c) Optimal symmetric set {j, n+1-j}, j = ceil(n/4) (for n = 4m take {m, 3m+1}). At w = pi/n the middle cut is (n+1)/2, so the two phases are x = pi(2j-1)/(2n) and pi/2 - x, and (1) reads 2/sin 2x = 2d/sin(pi/n): d = sin(pi/n)/sin((2j-1)pi/n). Here 2j-1 = n/2 (n = 2 mod 4), n/2 - 1 (n = 0 mod 4), (n +- 1)/2 (n odd). For n = 2: k = n, mu = 2d = 2 at d = 1.
(d) (F4) and finiteness of the number of sets. (e) (a), (b); D_k is nonincreasing in k. []

## 4. The ratio lambda_N/lambda_2
lambda_N = largest eigenvalue of L + 2d 1_S; small ratio = good synchronisability in the bounded case.
**Theorem 6 (counterexample) — PROVED.** Let k = 2, n = 2 mod 4, n >= 6, d >= 1. The block centres do NOT minimise lambda_N/lambda_2: {1, n} is strictly better.
*Proof.* Both sets have lambda_2 = nu: centres since d >= 1 > sin(pi/n) (Theorem 5c), {1,n} since j = 1 gives the threshold sin(pi/n)/sin(pi/n) = 1. For {1,n} every absolute row sum is at most max(4, 2d + 2) = 2d + 2, so lambda_N <= 2d + 2. For the centres (inner nodes for n >= 6) a diagonal entry is 2d + 2 and e_j is no eigenvector, so lambda_N > 2d + 2. []
**Theorem 7 (weak links) — PROVED.** Let n/k = r be an odd integer, n >= 3, k < n. There is d_0(n,k) > 0 such that for 0 < d < d_0 the block centres are the unique minimiser of lambda_N/lambda_2.
*Proof.* Let N_j = |S cap [1,j]|, E_S = sum_{j<n} (N_j - jk/n)^2. Second-order perturbation theory: mu = 2dk/n - (4d^2/n) E_S + O(d^3) (E_S = 1_S^T L^+ 1_S, written through the flux). lambda_N = lambda_max(L) + 2d sum_S v_j^2 + O(d^2), with v_j^2 = (2/n) sin^2(pi(j-1/2)/n), lambda_max(L) = 4cos^2(pi/2n). So log(lambda_N/lambda_2) = const(d) + d[2E_S/k + (2/lambda_max(L)) sum_S v_j^2] + O(d^2).
For the centres S_c write `E_c` for E_S at S = S_c; `N^c_j` is the nearest integer to jk/n with distance <= (r-1)/(2r). Changing N_j by m units raises the square by at least m^2 - |m|(r-1)/r >= |m|/r. With M = sum |N_j - `N^c_j`|: 2(E_S - `E_c`)/k >= 2M/n. Summation by parts: |sum_S v^2 - `sum_{S_c}` v^2| <= M max|v_{j+1}^2 - v_j^2| <= M (2/n) sin(pi/n), so the second term changes by at most M (2/n) tan(pi/2n) < 2M/n for n >= 3. Finitely many S. []
**COMPUTED:** on a grid d = 10^-3..10^3 the centres win up to about the saturation value D_k and lose above it, for (n,k) = (6,2), (10,2), (14,2), (9,3), (12,4); for k = 1, n = 3,5,7,9,11 they win everywhere.
**OPEN:** centres optimal for the ratio for all d <= D_k; k = 1 for all d; the true optimum for large d.

## 5. Extensions
**5a Rings — PROVED.** N >= 3 nodes on a ring, 1 <= k < N. Theorem 1 holds with n = N, equality iff N/k is an integer (any parity) and gaps are equal. For all N, k, d the maximisers of mu are exactly the rotations of the balanced set {ceil(iN/k) mod N : i = 0..k-1}; max mu depends only on d and N/k.
*Proof.* Lemma 1 holds with c_k = c_0 + N, c_0 free, plus one more condition: the amplitudes R_i must return to R_0 after one turn. As R_{i-1} cos(w x_i) = R_i cos(w y_i), this says product cos(w x_i) = product cos(w y_i). The bound: sum as in Theorem 1; equality iff all gaps are N/k.
 *Step 1, a closing orbit.* Let H_k(w) = max_c (G_w^k(c) - c) (periodic and continuous in c). For an optimal S, H_k(w*) >= N; and H_k(W) <= N. So some w_2 in [w*, W] has H_k(w_2) = N. Fix any c with G^k(c) = c + N and maximising steps j_1, ..., j_k.
 *Step 2, one period.* Let g = gcd(N,k), k' = k/g, N' = N/g. Then H_{k'}(w_2) = N': if H_{k'} < N', then H_k < N; if G^{k'}(c') > c' + N', then G^k(c') > c' + N. So G^{k'} <= id + N', and since the k steps add up to N, G^{k'}(c) = c + N'.
 *Step 3, amplitudes and ties.* The composite g_S of the smooth maps Phi(., j_i) satisfies g_S(x) <= G^k(x) <= x + N near c with equality at c. So g_S'(c) = product of cos^2(w y_i)/cos^2(w x_i) = 1, which is the amplitude condition. No property of the j_i beyond being maximising steps is used, so this holds for every choice of maximising steps. If some step were tied, switch this ONE step and keep all others (the cuts do not change, since both choices give the same next cut): its factor cos^2(w y)/cos^2(w x) is replaced by its inverse, and it is not 1 because x and y = x + 1 with x + y > 0 have |x| != |y|. Both products cannot be 1. So there are no ties.
 *Step 4, the nodes.* Lemma 3 for (N',k') and Lemma 2(b) give j_i = ceil((i-1)N/k - tau) with tau in (1/k')Z. Because N/k > 1 these are strictly increasing with j_{i+k} = j_i + N, i.e. distinct mod N and in cyclic order; so S is a genuine set of k nodes.
 *Step 5, conclusion.* By Steps 3 and 4 and the converse part of Lemma 1, S has a positive eigenvector, w(S) = w_2, hence w_2 = w*. The sets of Step 4 are rotations of the balanced set (shifting the index by a changes tau by multiples of 1/k' through all classes mod 1, because gcd(N',k') = 1). Conversely all rotations have the same mu, and any optimal S has maximising steps because H_k(w*) = N, so it is among them.
 *Dependence on N/k only.* Let N_1/k_1 = N_2/k_2 and take a common multiple ring. Its optimal set is balanced, hence periodic with period N'; its positive eigenvector is simple and so has the same period, and it descends to both smaller rings, where it is a positive eigenvector for the balanced set. So all three values agree. []
**Remark 8 (chain against ring).** For the same n >= 3, k and d the chain value is at most the ring value, with equality iff n/gcd(n,k) is odd.
*Proof.* For the optimal chain set G^k(1/2) = 1/2 + n, so H_k(w) >= n at the chain optimum w. As in Step 1 some w_2 in [w, W] has H_k(w_2) = n, and by Step 5 w_2 is the ring optimum, so it is at least w. If equal, 1/2 is a maximiser and by Step 3 there is no tie, so n/g is odd (Theorem 2). If n/g is odd, the optimal set of each block is symmetric, x_i = y_{k'+1-i}, so the amplitudes close and S is a ring set with the same w; by its formula it is a rotation of the balanced set, hence ring-optimal. []
So for n/g odd the chain optimum also follows from the ring result; for n/g even it does not (the free ends cost something, and there are 2^g optimal sets).
Two ring layers: lambda_2 = min(2 - 2cos(2 pi/N), mu(S)).

**5b Unequal weights, fixed total — PROVED for the bound.** Links d_i >= 0 on k < n nodes, sum d_i = D > 0: n w <= 2k arctan(D/(k sin w)). For n/k odd, equal weights D/k at the block centres are the unique maximiser of mu over positions and weights together (ring: N/k integer, equal gaps, up to rotation). This is about mu; lambda_2 = min(nu, mu) can have further maximisers once mu > nu.
*Proof.* w(x_i + y_i) <= 2 arctan(d_i/sin w) and arctan is strictly concave on [0, inf). (For d_i = 0, x_i + y_i = 0.) [] OPEN for other n/k.

**5c More than two layers — PROVED.** M identical chain (ring) layers; at each j in S the M copies of j are coupled by the same connected weighted graph with Laplacian eigenvalues 0 = s_1 < s_2 <= ... <= s_M. Then
 lambda_2 = min(nu, lowest eigenvalue of L + s_2 1_S) (for rings nu is replaced by 2 - 2cos(2pi/N)), lambda_N = largest eigenvalue of L + s_M 1_S.
(i) Everything on mu and lambda_2 (Sections 1 to 3, 5a, 5b) holds with 2d replaced by s_2 (complete graph: M d; chain of layers: d(2 - 2cos(pi/M))).
(ii) Section 4 does NOT carry over in this way, since the ratio also sees s_M. Theorem 6 holds if "d >= 1" is replaced by "s_2 >= 2". Theorem 7 holds for inter-layer weights tending to 0 in fixed proportion if s_M/s_2 < cot(pi/(2n)) (sufficient; complete graph: always for n >= 3).
(iii) Without this condition it can fail: M = 3 layers coupled as a chain (s_2 = d, s_3 = 3d), n = 3, k = 1. For small d the end node has a smaller ratio than the centre.
*Proof.* Diagonalise the inter-layer Laplacian: blocks L + s_m 1_S, monotone in s_m. (ii) Theorem 6: both sets have lambda_2 = nu for s_2 >= 2; for {1,n} row sums give lambda_N <= s_M + 2, for the centres lambda_N > s_M + 2. Theorem 7: the coefficient in log(lambda_N/lambda_2) becomes s_2 E_S/k + (s_M/lambda_max(L)) sum_S v_j^2; a change of size M_0 = sum |N_j - `N^c_j`| raises the first term by at least s_2 M_0/n and lowers the second by at most s_M tan(pi/2n) M_0/n. (iii) n = 3, lambda_max(L) = 3: centre E = 2/9, v^2 = 2/3; end E = 5/9, v^2 = 1/6. Centre minus end: -s_2/3 + s_M/6 = d/6 > 0. []

**5d Continuous version — KNOWN in the main case.** Loop of length l, k repulsive deltas of strength a: k_0 l <= 2k arctan(a/(2k_0)), equality iff equal gaps. This was conjectured in [3] and is already proved, with a machine-checked proof, in [4]. Neumann interval [0, l]: reflect to a loop of length 2l with 2k deltas; the unique optimum is x_i = (2i-1)l/(2k). Corollary of the known result (a delta at an end point counts with its mirror and gives x_i != y_i, never optimal). Unequal strengths with fixed total: by concavity equal strengths at equal gaps win; small addition.

## 6. What is standard, and relation to known theorems
Standard: Lemma 1, Theorem 1, 5a (equality case), 5b, 5d: phase (Pruefer) argument plus an arctan inequality, given for the loop in [4]. 5c: block diagonalisation. That orbits of a monotone degree-one circle map give balanced sequences (Lemma 3) is classical. Balanced sets also minimise convex pair repulsion on a lattice (known, see [6], Section 6); mu(S) is not a sum of pair terms, except that for d -> 0 the problem becomes the convex quadratic E_S.
**Balanced words and products of 2x2 matrices.** The ring problem is a trace condition tr = 2 for a product of N - k free steps R and k marked steps. Two families of theorems on extremal products of two matrices are close: (a) the pair of matrices with rows (1,1),(0,1) and a(1,0),a(1,1) ([7], Theorem 5.14; [6], Theorem 6), (b) certain pairs of real matrices of determinant 1 and trace >= 2 that are conjugate to nonnegative matrices [8]. They do not give 5a:
- the theorems in [7], [6], [8] maximise growth over all words, not the trace at fixed letter numbers at one energy (this alone would not exclude a transfer; the next point does);
- their hypotheses fail at w = w*. A nonnegative matrix of determinant 1 has trace >= 2, but tr R = 2cos w < 2. Using whole gaps as letters does not help: for the step B_g "gap g, one marked node", tr B_g = 2cos(gw) + 2T sin(gw) = 2 sqrt(1+T^2) cos(gw - arctan T). If N/k is not an integer, the gaps that occur are r = floor(N/k) and r+1; and (r+1)w* > 2 arctan T by strict decrease in N/k, while (r+1)w* < pi, because by Lemma 1 the phases at both ends of a gap lie in (-pi/2, pi/2). Hence -2 < tr B_{r+1} < 2, and neither B_{r+1} nor -B_{r+1} is conjugate to a nonnegative matrix. For links of infinite strength, [5] gives algorithms for the best nodes on chains and rings.

The preprint [9] is closest: its Theorem 3.2 says that for a "balanced pair" of matrices, scaled to determinant 1 and trace >= 2, the trace at fixed letter numbers is largest exactly for balanced cyclic words. By its Definition 1.1 both matrices, after division by the square root of the determinant and up to a sign, must have trace >= 2. The free step R has determinant 1 and 0 < tr R = 2cos w < 2, so {R, marked step} is not such a pair at any w in (0, pi/2), and the pair of whole gaps fails by the trace of B_{r+1} above. So [9] does not give 5a either. At energies <= 0 it does apply (the free and the marked step x -> t - 1/x have t >= 2 and t + 2d, so their fixed points are nested as Definition 1.1 requires): det(L + 2d 1_S + e), e >= 0, is largest exactly for balanced sets. This does not determine mu, which lies at a positive energy. Should another general theorem give the ring case, then by Remark 8 it would also give the chain sets for n/g odd, but not the case n/g even with its 2^g sets, the ratio law across chain lengths, the thresholds or Section 4.

Known for two links ([2], abstract): optimal positions 1/4 and 3/4 by simulation, four optimal sets for n = 4N and one otherwise, and a proposed expression for the threshold strength. Theorem 2 and Theorem 5(c) at k = 2 prove such statements; the abstract of [1] states a proof for one and two links and thresholds. Only the abstracts of [1] and [2] were read, so the formulas are not compared.

## 7. Checks (sim/check.py) — COMPUTED
All sets S, d = 0.05, 1, 20. Paths n <= 12, all k < n (24,498 matrices): maximisers equal the list of Theorem 2, bound and equality case, ratio law. Rings N <= 12 (24,492 matrices): maximisers equal the rotations of the balanced set. Near ties were re-decided with 80 digits. Strict decrease in n/k confirmed for all pairs; (12,11) against (11,10) at d = 20 with 80-digit arithmetic (difference 9.45e-17). Remark 8 for n <= 12, d = 1; the three-layer example of 5c. D_2(n) for n = 3..40 by eigenvalues of all pairs on both sides of the threshold.
Second threshold of Theorem 5(d) (first d at which another set also saturates): (6,2) 0.6057 against D = 0.5; (10,2) 0.3336/0.3090; (14,2) 0.2320/0.2225; (9,3) 0.2063/0.1975; (12,4) 0.10910/0.10721.

## References
- [1] Optimal inter-layer connections for maximizing synchronizability in two-layer chain network. Chaos 35, 083127 (2025), doi 10.1063/5.0279141.
- [2] Analysis of the synchronizability of two-layer chain networks with two inter-layer edges. Scientia Sinica Informationis 51, 1931 (2021), doi 10.1360/ssi-2021-0048.
- [3] An optimization problem for finite point interaction families. J. Phys. A: Math. Theor. 52, 405302 (2019). arXiv 1906.01229.
- [4] Machine-checked proof of the conjecture in [3] for repulsive interactions, with review reports (November 2026): github.com/lefttosolve2/open-math-agents, issue 143853 and file proofs/arxiv-1906.01229.lean.
- [5] Optimal k-leader selection for coherence and convergence rate in one-dimensional networks. IEEE Trans. Control Netw. Syst. 4, 523 (2017), doi 10.1109/TCNS.2016.2520201.
- [6] Optimizing properties of balanced words. EPTCS 63, 240 (2011), doi 10.4204/EPTCS.63.30.
- [7] Joint spectral radius: theory and approximations. PhD thesis, Universite catholique de Louvain (2005).
- [8] The finiteness conjecture holds in (SL2 Z>=0)^2. Nonlinearity 34, 5234 (2021), doi 10.1088/1361-6544/ac0484.
- [9] Lyapunov maximizing measures for balanced pairs of matrices. Preprint (2025), arXiv 2512.07340.
