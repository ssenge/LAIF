# omega_1 <= omega_3 for the KMP process on every weighted graph

## 1. Setting and results
Omega_k = multisets of size k from [n] (n >= 2), uniform measure (site weights 1). For a block B, N_B averages a function on Omega_k over all
redistributions of the particles in B; it is an orthogonal projection of l^2(Omega_k). L = sum_B w_B (I - N_B), w_B >= 0.
H_k = "new" functions: f with sum_x (xi_x + 1) f(xi + e_x) = 0 for all xi in Omega_{k-1}. N_B preserves H_k ([1], Proposition 3.13).
omega_k = least eigenvalue of L on H_k. H_1 = functions on [n] with mean zero, and there N_B is averaging over B.
For g on [n] write Var g = sum_x g(x)^2 - (sum g)^2/n = |g - mean|^2.

**Theorem A (PROVED).** Every graph (blocks of size 2 only) with arbitrary weights w >= 0 on n >= 2 vertices has omega_1 <= omega_3. If n >= 3 and the graph is connected, omega_1 < omega_3.

**Theorem B.** Every weighted hypergraph on n <= 4 vertices has omega_1 <= omega_3. PROVED by hand for n <= 3 (Section 5); COMPUTER-ASSISTED (exact rational arithmetic) for n = 4 (Section 6).

**What was known.** The inequality is the first step of the odd chain omega_1 <= omega_3 <= omega_5 <= ... in Conjecture 4.16 of [1].
- [2], (2.50), gives omega_2 <= omega_3 for every hypergraph. So omega_1 <= omega_3 whenever omega_1 <= omega_2.
- [2], Remark 1.7(i), gives omega_1 < omega_2 on every connected weighted path with n >= 3. Hence omega_1 < omega_3 there.
- [1], Corollary 4.15, treats hypergraphs with all weight on (n-1)-sets; [3], an unrefereed preprint, treats pairwise disjoint hyperedge complements.

So for graphs the new case is omega_2 < omega_1 with n >= 4 (n = 3: [1], Corollary 4.15). It occurs: by [2], Theorem 1.6(b), on every complete graph with equal weights, n >= 3.
Direct check: f(xx) = 1, f(xy) = -2/(n-1) lies in H_2 and has Rayleigh quotient (n+1)/3, while omega_1 = n/2. The proof below does not distinguish the cases.

**Status of the full conjecture.** OPEN here: omega_1 <= omega_3 for hypergraphs with n >= 5 (Section 7). The later step omega_3 <= omega_5 is claimed to fail for a hypergraph on 11 vertices in [3]; this does not touch the statements here.

## 2. Transfer principle
**Lemma 1.** Let g_i = T_i f (i in a finite set) be linear maps from H_3 to functions on [n], c_i > 0. Suppose for all f in H_3
 (N) sum_i c_i Var(T_i f) >= |f|^2;
 (E) sum_i c_i |(I-N_B) T_i f|^2 <= |(I-N_B) f|^2 for each B with w_B > 0.
Then omega_1 <= omega_3.
Proof. Let f be an eigenfunction for omega_3. I-N_B kills constants, so T_i f may be centred. Then
omega_3 |f|^2 = sum_B w_B |(I-N_B)f|^2 >= sum_i c_i sum_B w_B |(I-N_B)T_i f|^2 >= omega_1 sum_i c_i Var(T_i f) >= omega_1 |f|^2. QED

## 3. The maps and the norm inequality (N); n >= 4, m := n-2
Write f(xyz) for the value at e_x+e_y+e_z. The maps (functions of x), with coefficients:
- T_yz f = f(xyz), y<z, coefficient 5/9;
- phi_y = sum_{z != y} f(xyz) - 3 f(xyy), coefficient 1/36;
- psi_y = sum_{all z} f(xyz), coefficient kappa = 1/(4m);
- h(x) = f(xxx), coefficient gamma = 1/(9m).

Notation: g(x,y) = f(xxy) (x != y), s(x,y) = g(x,y)+g(y,x), c(y) = sum_x g(x,y), r(y) = c(y) - 3h(y),
D = sum_{x<y<z} f(xyz)^2, G = sum_{x != y} g(x,y)^2, S = sum_{x<y} s(x,y)^2, H = sum h^2. So |f|^2 = D+G+H.
Condition f in H_3 at xi = e_y+e_z (y != z) and xi = 2e_y:
 (3.1) sum_{x != y,z} f(xyz) = -2 s(y,z);   (3.2) sum_{x != y} g(y,x) = -3h(y).
Hence r(y) = sum_{x != y} s(x,y). Also sum_y c(y) = -3 sum h, so sum r = -6 sum h.

Values and totals, from (3.1), (3.2):
- T_yz: total -s(y,z). Summed Var: 3D + G - S/n.
- phi_y: value -(g(x,y)+5g(y,x)) at x != y, -6h(y) at x = y; total 9h(y)-c(y) = 6h(y)-r(y).
  Using sum_{x != y} g(x,y)g(y,x) = S-G: summed Var = 16G + 10S + 36H - (1/n) sum (r-6h)^2.
- psi_y: value -s(x,y) at x != y, -2h(y) at x = y; total h(y)-c(y) = -(r+2h)(y). Summed Var = 2S + 4H - (1/n) sum (r+2h)^2.
- h: Var = H - (sum h)^2/n.

G and the main H-term cancel exactly, and the left minus right side of (N) is
 Q = (2/3)D + S(5/18 - 5/(9n) + 1/(2m)) + H/m + (1/(9m))(H - (sum h)^2/n) - (1/(36n)) sum (r-6h)^2 - (1/(4nm)) sum (r+2h)^2.

**Lemma 2.** S >= (1/m)[ sum r^2 - (sum r)^2/(2(n-1)) ]. Proof: expand sum_{x<y} ( s(x,y) - (r(x)+r(y))/m + R/((n-1)m) )^2 >= 0, R = sum r. QED
Split h = h0 + h', r = r0 + r' into constant and mean-zero parts; r0 = -6h0. All sums of squares split, and Lemma 2 reads
S >= sum r'^2/m + n r0^2/(2(n-1)). Drop D. Multiply Q by nm. The coefficient of S becomes (5nm - 10m + 9n)/18 = (5m^2+9n)/18.

*Mean-zero part*, per vertex:  h'^2 (1 + n/9) + ((n-5)/3) r'h' + r'^2 A, with
A = -(n+7)/36 + (5m^2+9n)/(18m) = (9n-27+18n/m)/36 >= (n-1)/4.
[h^2: n - m - 1 + n/9, since H/m gives n, (r-6h)^2 gives -m, (r+2h)^2 gives -1. rh: m/3 - 1. r^2: -m/36 - 1/4.]
Positive definite, because ((n-5)/3)^2 < 4(1+n/9)(n-1)/4 = (n+9)(n-1)/9, i.e. n^2-10n+25 < n^2+8n-9, i.e. n > 34/18.

*Constant part*, per vertex, in units h0^2 (r0 = -6h0; the gamma term gives 0):
1 - 2(n-5) - (n+7) + (5m^2+9n)/(n-1) = (2n^2-4n+16)/(n-1) > 0.
[Here n r0^2/(2(n-1)) shared among n vertices is 18 h0^2/(n-1), times (5m^2+9n)/18; 5m^2+9n = 5n^2-11n+20.]

So Q >= 0, which is (N). Moreover Q = 0 forces h = r = 0, then S = 0 and D = 0.

## 4. The edge inequality (E); n >= 4
Let the edge be {1,2}; y,z denote other vertices (m of them). Differences:
delta_yz = f(1yz)-f(2yz) (y<z), e_z = f(1zz)-f(2zz), u_z = f(11z)-f(12z), v_z = f(12z)-f(22z),
p = f(111)-f(112), q = f(112)-f(122), t = f(122)-f(222).
Differences of the relations f in H_3 at xi = 2e_1, e_1+e_2, 2e_2, and at e_1+e_z, e_2+e_z:
 (4.1) sum_z u_z = -3p-2q,  sum_z v_z = -3t-2q;   (4.2) sigma_z := sum_{y != z} delta_yz = -2e_z - 2(u_z+v_z).
Put a = (u+v)/2, d = (u-v)/2, P = (p+t)/2, Delta = (p-t)/2, off = sum_{y<z} delta_yz^2.

*Right side of (E).* I-N_B gives the sum of squared deviations over the redistributions on {1,2} for each outside configuration (2, 3 or 4 values):
 2|(I-N_B)f|^2 = off + sum e^2 + (4/3) sum(u^2+v^2+uv) + (1/2)(3p^2+4q^2+3t^2+4pq+4qt+2pt)
 = off + sum e^2 + 4 sum a^2 + (4/3) sum d^2 + 4P^2 + 2q^2 + 4Pq + 2Delta^2.

*Left side.* For g on [n], 2|(I-N_B)g|^2 = (g(1)-g(2))^2. The differences are: for T: delta_yz, u_z, v_z, q; for phi:
phi_1: sum u + q - 3p = -(6p+q), phi_2: -(6t+q), phi_z: u_z+v_z+sigma_z-3e_z = -(5e_z+2a_z);
for psi: -(2p+q), -(2t+q), -(e_z+2a_z); for h: p+q+t = 2P+q. Twice the left side is therefore
 (5/9)[off + 2 sum a^2 + 2 sum d^2 + q^2] + (1/36)[2(6P+q)^2 + 72 Delta^2 + sum(5e+2a)^2]
 + kappa[2(2P+q)^2 + 8Delta^2 + sum(e+2a)^2] + gamma(2P+q)^2.

*Difference* J (twice right minus twice left):
 J = [ (4/9)off - (1/(4m)) sum(e+2a)^2 ] + [ (2/9) sum d^2 - (2/m) Delta^2 ]
   + sum[ (11/36)e^2 - (5/9)ea + (25/9)a^2 ] + 2(P+5q/6)^2 - (11/(18m)) (2P+q)^2.
(The P,q part without the last term is 2P^2 + (10/3)Pq + (25/18)q^2, a perfect square.)

1. sum_z sigma_z^2 <= 2(m-1) off by Cauchy-Schwarz and sigma_z = -2(e_z+2a_z), so off >= 2 sum(e+2a)^2/(m-1).
   The first bracket is >= beta sum(e+2a)^2, beta = 8/(9(m-1)) - 1/(4m) > 0.
2. By (4.1) sum d = -3Delta, so sum d^2 >= 9Delta^2/m and the second bracket is >= 0.
3. By (4.1) sum a = -L with L = 3P+2q. Minimising over e, (11/36)e^2-(5/9)ea+(25/9)a^2 >= (250/99)a^2, so for m >= 3 the third sum is >= C L^2/m, C = 250/99.
   For m = 2 keep beta = 55/72: the e-minimum of (1/72)(77e^2+180ea+420a^2) is C a^2 with C = (1/72)(24240/77) = 1010/231 > 4.
4. With w = P+5q/6: 2P+q = -2w + (4/3)L. By Cauchy-Schwarz (2P+q)^2 <= (2 + 16m/(9C)) (2w^2 + C L^2/m).
   So the rest is >= (1-theta)(2w^2 + C L^2/m), theta = (11/(18m))(2 + 16m/(9C)).
   m >= 3: theta = 11/(9m) + 484/1125 <= 11/27 + 484/1125 < 0.84. m = 2: theta < (11/36)(2 + 32/36) < 0.89.
Hence J >= 0, which is (E). With Lemma 1, omega_1 <= omega_3 for all graphs on n >= 4 vertices.

**Strictness.** Let the graph be connected, so omega_1 > 0, and suppose omega_3 = omega_1 with eigenfunction f != 0. Then equality holds in (N), and in (E) at every edge.
From (N): h = 0, D = 0, S = 0, so g is antisymmetric. At an edge {1,2}: p = -g(1,2) and t = g(2,1) = -g(1,2), so Delta = 0;
J = 0 then forces d = 0, w = L = 0 (so P = q = 0), and a = e = 0 (the form in e,a is positive definite).
So u_z = g(1,z) = 0 for all z, and g(1,2) = -P = 0. Every vertex lies on an edge, so g = 0 and f = 0, a contradiction. QED (n >= 4)

## 5. n <= 3, all hypergraphs
n = 2: the only block acts as 0 on H_k, all omega_k = w.
n = 3: the block {1,2,3} has N = 0 on H_k. For B = {1,2,3}\{x}, N_B is the projection on new functions of eta_x alone, a line spanned by zeta_x = zeta(eta_x);
zeta is orthogonal to polynomials of degree < k with weight k-j+1 at eta_x = j. For k = 3, zeta = (1/4,-1,3/2,-1); for k = 1, zeta = (1/2,-1).
New functions of eta_x alone form a line: the lift of b(eta_x) is eta_x b(eta_x-1) + (k-eta_x) b(eta_x), which maps degree j to degree j with leading factor k-j != 0 for j < k,
so all polynomials in eta_x of degree < k are lifts, and a new function of eta_x is orthogonal to them.
E[zeta(eta_y) | eta_x] is N_B with B = {1,2,3}\{x} applied to the new function zeta(eta_y); so it is new and depends on eta_x alone, and is a multiple of zeta(eta_x). Evaluating at eta_x = k gives <zeta_y,zeta_x>/|zeta_x|^2 = zeta(0)/zeta(k) = -1/2 (k=1), -1/4 (k=3).
The top eigenvalue of sum w_x N_x equals that of the Gram matrix G_k with diagonal w_x and off-diagonal -(1/2) or -(1/4) times sqrt(w_x w_y).
G_3 = (G_1 + diag(w))/2 and max w <= lambda_max(G_1), so lambda_max(G_3) <= lambda_max(G_1), i.e. omega_1 <= omega_3.
*Strictness for connected graphs*: at least two w_x are positive, so lambda_max(G_1) > max w (a 2x2 block with non-zero off-diagonal entry), so omega_1 < omega_3.
This finishes Theorem A. (n = 3 is also covered by [1], Corollary 4.15.)

## 6. n = 4, all hypergraphs (COMPUTER-ASSISTED)
**Lemma 3.** Let T_i : H_3 -> H_1 map functions fixed by N_B to functions fixed by N_B, and sum_i T_i^* T_i = I. Then (N) and (E) hold with c_i = 1 for this B.
Proof. (I-N_B)T_i f = (I-N_B)T_i (I-N_B)f, so sum_i |(I-N_B)T_i f|^2 <= sum_i |T_i(I-N_B)f|^2 = |(I-N_B)f|^2. QED
The centred T_yz (y <= z) have this property for every B: if f depends only on the configuration outside B, then f(xyz) is constant in x on B.
So it suffices to find a positive semidefinite 10x10 matrix C with sum C_{pq} T_p^* T_q = I on H_3. With entries depending only on the type of the two pairs:
| pairs | yy,yy | yy,zz | yy,yz | yy,zw | yz,yz | yz,yw | yz,wv disjoint |
|---|---|---|---|---|---|---|---|
| C | 1025/363 | -70/121 | 1403/1452 | -1295/1452 | 159/121 | 0 | -1 |

verify.py derives this from the linear system over the rationals and checks C >= 0 by exact LDL^T. It also re-checks (N) and (E) of Sections 3 and 4 exactly for n = 4,...,7.

## 7. Limits of the method and open part
- NUMERICAL (semidefinite programs, floating point): the best factor t with omega_3 >= t omega_1 that maps built linearly from the T_yz can give for graphs is
  about 7/6, 1.246, 1.280, 1.301 for n = 3,...,6 and 1+2/n (to the digits shown) for tested n between 7 and 1000. By the bound omega_3 <= (n+2)/2 on the complete graph ([2], Remark 2.10), no factor above 1+2/n is possible for all graphs. For all hypergraphs it is about 0.989 (n=5), 0.954 (n=6): the method cannot prove the hypergraph case there.
- NUMERICAL: local minimisation of omega_3/omega_1 over hypergraph weights, n = 3,...,7, found no counterexample. For n = 3,...,5 the smallest ratio found is that of equal weights on all (n-1)-sets,
  (n-1-6/((n-1)n(n+1)))/(n-1-1/(n-1)); for n = 6, 7 the searches were short.
- CONJECTURED: that ratio is the minimum for every n. OPEN: omega_1 <= omega_3 for hypergraphs with n >= 5.

## References
[1] Aldous-type spectral gaps in unitary groups. arXiv 2603.00353, 2026.
[2] Aldous' spectral gap phenomena in stochastic exchange models. arXiv 2609.10450, 2026.
[3] Odd-degree eigenvalues of the KMP process on hypergraphs. Preprint, not peer reviewed, 2026. doi:10.5281/zenodo.24433750.
