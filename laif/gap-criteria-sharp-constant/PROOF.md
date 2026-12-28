# The sharp constant in weighted finite-size gap criteria on Z^D

Status marks: PROVED (written proof below), EXACT CHECK (fractions, a check of examples, not part of a proof), NUMERICAL, OPEN. References [1]-[3] are at the end; [1] and [2] are preprints.

## 0. Setting

D >= 2. B = {0,...,l}^D, N = l(l+1)^(D-1) = number of edges of B in each direction. Lambda = (Z/L)^D.
An edge is (x,j), joining x and x+e_j.

**Class H_d.** H = sum_e P_e on Lambda, local space C^d, each P_e an orthogonal projection on the two ends of e, translation
invariant (P may depend on the direction j), ker H != 0. H_j = sum of the P_e with direction j, so H = sum_j H_j.

**Weights.** A finite family w = (w^r_j(x)), r = 1..R, j = 1..D, of real numbers (signs allowed), w^r_j supported on the edges of B
(extended by 0 to Z^D). The case R = 1 is the usual one. W^r_t = sum_{x,j} w^r_j(x) P_(x+t,j).

**Criterion.** A real K and M_1..M_D >= 0 such that

    (1)   K H^2 - sum_r sum_{t in Lambda} (W^r_t)^2  >=  - sum_j M_j H_j      for all H in the class.

S^r_j = sum_x w^r_j(x). For p in the simplex {p_j >= 0, sum p_j = 1} put Q(p) = sum_r (sum_j S^r_j p_j)^2 and

    (2)   t(w,K,M) = sup_p  N (sum_j M_j p_j) / Q(p).

With R = 1, w >= 0 and all M_j = M this is t = N M/(min_j S_j)^2, the threshold used in [1, eq. (3)] and, for product weights, in [2, eq. (3)].

**Lemma 0 (what the threshold does). PROVED.** Let (1) hold with K > 0, let gamma be the gap of H_B and lambda the gap of H,
L >= l+2. Then lambda >= min_p [Q(p)/(N K)] (gamma - t(p)), where t(p) is the quotient in (2). In particular gamma > t gives
lambda >= (gamma - t) min_p Q(p)/(NK) > 0.

Proof. Translations commute with H, so there is a unit vector phi with H phi = lambda phi whose expectations are translation
invariant. Put p_j = L^D <phi,P_(x,j) phi>/lambda; then sum p_j = 1. Let G_t be the projection onto ker H_(B+t), and
phi' = (1-G_t) phi. W = W^r_t vanishes on ker H_(B+t), so <W> = <phi', W phi> <= |phi'| |W phi|, and |phi'|^2 <= <H_(B+t)>/gamma.
Hence <W^2> >= gamma <W>^2/<H_(B+t)> = gamma (lambda/L^D)(sum_j S^r_j p_j)^2/N. Sum over t and r and insert in (1):
K lambda^2 >= gamma lambda Q(p)/N - lambda sum_j M_j p_j. Divide by lambda K. []

T_D = torsional rigidity of the unit cube = max over u in H^1_0((0,1)^D) of (int u)^2/int|grad u|^2 = int psi, -Delta psi = 1.

## Main theorem. PROVED

(a) **Lower bound, every l.** Let d >= 3, L >= l+2, and let (1) hold for all H in H_d on Lambda, with any family of weights
(direction dependent, not products, no smoothness), any real K and any M_j. Then

    t(w,K,M) >= N / ( 2 [ sqrt(D T_D (l+2)^(D+2)) + sqrt((D-1)(l+1)^D) ]^2 )  =  (1 - O_D(1/l)) / (2 D T_D l^2).

(b) **Construction.** For every eta > 0 there is l_0 such that for l >= l_0 and L > 2l+2 there is a single (R=1) set of weights w >= 0
and K, M > 0 for which (1) holds for all H in H_d, for every d, and t <= (1/(2 D T_D) + eta)/l^2. The prefactor in Lemma 0 tends,
as eta -> 0 along the construction, to (int psi)^2/int psi^2 > 0.

(c) Hence, for every d >= 3 and with L > 2l+2, the infimum t*_l of the thresholds over all (w,K,M_j) for which (1) holds for ALL H in H_d satisfies
**lim l^2 t*_l = 1/(2 D T_D)**. Direction dependence at leading order, signed weights, families of weights and direction-dependent M_j do not improve the constant.

Values: 7.11354 for D = 2 (T_2 = 0.0351443, NUMERICAL evaluation of a series); (4/pi + o(1)) D for large D (Section 3a; also in [1]).

(d) **Products are strictly worse.** For D >= 2 the functional (1/2)|f'|^2 |f|^(2(D-1))/(int f)^(2D) on H^1_0(0,1) attains its infimum, and the infimum is larger than 1/(2 D T_D).
By [1, Theorem 1.1] this infimum is the best constant in the product-weight class of [3] (same symmetric unimodal profile in every direction), 7.12131 at D = 2 and (e/2 + o(1)) D for large D; the large-D law is also in [2]. This identification is cited, not proved here.
So the gain is small: products are 0.11 % larger at D = 2 and about 6.7 % larger (factor pi e/8) for large D.

(e) **Two extensions of (a).** (i) The bound in (a) also holds for sup_p inf t(p), the infimum over all (w,K,M_j) for which (1) holds: choosing the weights after p is known does not help.
(ii) It also holds for weights w^(r,t)_j that vary with the translate t, with Q(p) = L^(-D) sum_(r,t) (sum_j S^(r,t)_j p_j)^2.

Remark (d = 2). If (1) is only required for translation invariant qubit Hamiltonians, Lemma 2 below is not available and the lower bound is OPEN.
If (1) is required for all, not only translation invariant, H, then (a) holds for d = 2 as well: see the remark after Lemma 2.

## 1. Two necessary conditions

Notation: (T_j w)(x) = w(x-e_j), d_j w = w - T_j w on Z^D, |.| the l^2 norm; for families |w_j|^2 = sum_r |w^r_j|^2.

One-particle models. Let C^d = span{|0>} + C^m, m = d-1. For a unit vector (a,b) in C^m + C^m let v_(x,j) = |a>_x|0> + |0>|b>_(x+e_j) and
P_(x,j) = |v><v|. Then |0...0> is in ker H, so H is in the class; the sector with exactly one site outside |0> is invariant under all P_e
and is l^2(Lambda; C^m), on which v = a delta_x + b delta_(x+e_j). Test (1) with psi(x) = L^(-D/2) phi, phi a unit vector in C^m.
By translation invariance sum_t |W_t psi|^2 = sum_x |Y(x)|^2, where Y = W_0 applied to the constant function phi.
B embeds in Lambda, so this sum can be computed on Z^D.

**Lemma 1 (known: [1], Theorem 1.2, proofs of (a) and (b); (b) uses a translation invariant spin-1/2 model). PROVED.** M_j >= (1/2)|d_j w_j|^2.
Proof. Only P_(.,j) != 0; m = 1, a = 1/sqrt2, b = -omega/sqrt2, omega = exp(i s), s real. c = <v,1> = (1-conj(omega))/sqrt2.
H psi = c(1-omega)/sqrt2 psi = h psi, h = |c|^2 = |1-omega|^2/2. Y = (c/sqrt2)(w_j - omega T_j w_j), so sum|Y|^2 = (h/2)|w_j - omega T_j w_j|^2.
(1) gives K h^2 + M_j h >= (h/2) sum_r |w^r_j - omega T_j w^r_j|^2. Divide by h and let s -> 0; K drops out. []

**Lemma 2. PROVED.** For j != k: |w_j - w_k|^2 <= 2 (M_j + M_k).
Proof. Only directions j,k are nonzero; m = 2, alpha, beta orthonormal in R^2, U = rotation by a small angle s.
Direction j: (a,b) = (alpha,-beta)/sqrt2. Direction k: (a,b) = (U alpha, -U beta)/sqrt2. The two symbols q = (alpha-beta)/sqrt2 and q' = Uq are unit vectors.
Let phi = (q-q')/z, z = |q-q'|, z^2 = 2(1-cos s). Then <q,phi> = z/2, <q',phi> = -z/2, and on constants H acts as |q><q| + |q'><q'|, so
H psi = h psi with h = z^2/2, <H_j> = <H_k> = z^2/4 = h/2. Further
Y = (z/(2 sqrt2)) [ w_j alpha - (T_j w_j) beta - w_k U alpha + (T_k w_k) U beta ], so
sum|Y|^2 = (h/4) ( |w_j-w_k|^2 + |T_j w_j - T_k w_k|^2 + O(s) ).
(1): K h^2 + (M_j+M_k) h/2 >= sum_r sum|Y|^2 >= (h/4)(|w_j-w_k|^2 + O(s)). Divide by h, let s -> 0. []

Remark. Without translation invariance, put P != 0 on two edges only, (x,j) and (x,k), sharing the site x, equal to |b 0><b 0| and |b' 0><b' 0| (first
factor: shared site) with b, b' qubit vectors at a small angle. On the normalised difference of b00 and b'00 one gets
|w_j-w_k|^2 <= M_j+M_k, already for d = 2 (this test is Step 2 of the proof of Theorem 1.2(a) in [1], there with d = 3).

## 2. Proof of (a) and (e)

Let tau solve sum_j A_j tau = 1 on B, where A_j = d_j^* d_j compressed to functions on B (Dirichlet: value 0 outside B). T_l := sum_x tau(x).
- sum_j |d_j tau|^2 = <tau,1> = T_l, and by symmetry |d_j tau|^2 = T_l/D.
- The A_j commute (sine basis) and are >= 0, so sum_j |A_j tau|^2 <= |sum_j A_j tau|^2 = |B| = (l+1)^D.
- T_l <= (l+2)^(D+2) T_D. Indeed let U be the multilinear interpolation of tau on the cube [-1,l+1]^D, zero on its boundary. int U = sum tau = T_l.
  The derivative of U in direction j is a convex combination, with multilinear weights in the other variables, of difference quotients of tau;
  by Jensen int |partial_j U|^2 <= |d_j tau|^2. The variational definition of T_D, scaled, gives (l+2)^(D+2) T_D >= T_l^2/T_l.

Put u^r = (1/D) sum_j w^r_j, s_r = sum_x u^r(x) = (1/D) sum_j S^r_j, m = (1/D) sum_j M_j. All functions vanish outside B, hence

    (3)   s_r = <u^r, sum_j A_j tau> = sum_j <d_j w^r_j, d_j tau> + sum_j <u^r - w^r_j, A_j tau>.

The point of (3): only the longitudinal differences d_j w_j occur, which Lemma 1 controls, and the correction carries A_j tau, which is of order 1,
while d_j tau is of order l. By Cauchy-Schwarz in j and x and Minkowski in r,

    (sum_r s_r^2)^(1/2) <= T_l^(1/2) (sum_j |d_j w_j|^2)^(1/2) + (l+1)^(D/2) (sum_j |u - w_j|^2)^(1/2).

Lemma 1: sum_j |d_j w_j|^2 <= 2Dm. Lemma 2: sum_j |u-w_j|^2 = (1/D) sum_{j<k} |w_j-w_k|^2 <= (2/D) sum_{j<k}(M_j+M_k) = 2(D-1)m. Therefore

    sum_r s_r^2 <= 2m [ sqrt(D T_l) + sqrt((D-1)(l+1)^D) ]^2.

In (2) take p_j = 1/D: Q(p) = sum_r s_r^2 and t >= N m/sum_r s_r^2. (If all s_r = 0, then Q(p) = 0 and the threshold is infinite or undefined; such weights give no criterion.) Insert T_l <= (l+2)^(D+2) T_D. []

The sign of the weights was not used. **Proof of (e).** (i) Only p_j = 1/D was used, so t(p) at this p is bounded below for every admissible (w,K,M_j), and sup_p inf >= inf at this p.
(ii) Replace sum_t (W^r_t)^2 in (1) by the sum over t of the squares of W^(r,t) = sum w^(r,t)_j(x) P_(x+t,j). Conjugate (1) by all translations of Lambda and average. H, H^2, H_j do not change,
and the sum of squares becomes sum_(r,t) sum_(t') (sum_(x,j) L^(-D/2) w^(r,t)_j(x) P_(x+t',j))^2. This is (1) for the family L^(-D/2) w^(r,t), indexed by (r,t), whose Q is the one in (ii). Apply (a). []

## 3. Proof of (b)

**Profiles.** Fix small eps > 0. Choose f in C_c^infinity((0,1)^D), f >= 0, invariant under all reflections x_i -> 1-x_i and all permutations,
with int|grad f|^2 <= (1/T_D + eps)(int f)^2. (Mollify max(psi-c,0), c small, then average over the symmetry group; averaging keeps int f and does not raise the energy.)
E := int (partial_j f)^2, the same for all j, so int|grad f|^2 = D E; and int partial_i f partial_j f = 0 for i != j by reflection.
Choose g_1..g_D in C_c^infinity({f>0}), each even under all reflections, orthogonal in L^2 to f and to each other, with int g_j^2 = E/4
(possible: the space of even functions is infinite dimensional). Extend by 0 and set, for x in Z^D,

    w_j(x) = F_j((x+e_j/2)/l),   F_j = f + g_j/l.

For large l: w_j >= 0 since f is bounded below on supp g_j; and w_j lives on edges of B since midpoints of its support lie in the open cube (0,l)^D.

**Overlaps.** For edges e = (x,j), e' = (x+s,k) let q(e,e') = sum_y w_j(y) w_k(y+s), and m = s + (e_k-e_j)/2 the difference of midpoints. By Poisson summation
(all derivatives of F_j F_k(.+h) are bounded uniformly in h and l), with h = m/l,

    l^(-D) q = R(h) + G_jk(h)/l + V_jk(h)/l^2 + O(l^-3)   uniformly in s,
    R(h) = int f f(.+h),  G_jk(h) = int f g_k(.+h) + int g_j f(.+h),  V_jk(h) = int g_j g_k(.+h).

G_jk(0) = 0, and grad G_jk(0) = int f grad g_k + int g_j grad f = 0, because odd functions integrate to 0. So |G_jk(h)| <= C|h|^2.
R(h) = |f|^2 - (E/2)|h|^2 + O(|h|^4); V_jk(h) = (E/4) delta_jk + O(|h|); |V_jk| <= E/4.
Write q = l^D (|f|^2 - E delta(e,e')/l^2) (this defines the deficit delta). For bounded m, up to O(1/l):

| pair | m.m (square of the length of m) | deficit |
|---|---|---|
| e = e' | 0 | -1/4 |
| same direction, s != 0 | at least 1 | m.m/2 - 1/4 >= 1/4, equality only for unit vectors s |
| different directions, sharing a site | 1/2 | 1/4 |
| different directions, disjoint | more than 1/2 | m.m/2 > 1/4 |

For unbounded m: there are c, h_0, c' > 0 with R(h) <= |f|^2 - c|h|^2 for |h| <= h_0 and R(h) <= |f|^2 - c' for |h| >= h_0
(R is continuous, tends to 0, and R(h) = R(0) only for h = 0). Hence deficit >= 1/4 for all |m| >= m_0 and l large.

**Choice of K.** Let 0 < eps' < 1/4, K = l^D (|f|^2 - (1/4-eps')E/l^2). For l large:
(i) q(e,e') <= K for all e != e'; (ii) for edges sharing a site, 0 <= K - q <= l^(D-2)(eps' E + C/l) (collinear and perpendicular neighbours both have deficit 1/4 + O(1/l));
(iii) q(e,e) - K <= l^(D-2)(E/2 - eps' E + C/l).

**Squaring.** L > 2l+2, so for a pair e,e' at most one displacement s in Z^D contributes to sum_t W_t^2, and the coefficient of P_e P_e' there is q(e,e') (0 if none; then K-q = K > 0). So

    K H^2 - sum_t W_t^2 = sum_e (K-q(e,e)) P_e + sum_{pairs, disjoint} 2(K-q) P_e P_e' + sum_{pairs sharing a site} (K-q)(P_e P_e' + P_e' P_e).

Disjoint P commute, so the second sum is >= 0. For the third use PQ+QP >= -(P+Q), which is (P+Q)^2 >= 0. Each edge shares a site with 4D-2 others. So (1) holds with
all M_j = M = l^(D-2)( E/2 + (4D-3) eps' E + C/l ). No property of H beyond "projections, disjoint ones commute" was used.

**Threshold.** S_j = l^D(int f + O(1/l)), N <= (l+1)^D. By (2), l^2 t = l^2 N M/(min S_j)^2 -> (E/2 + (4D-3)eps' E)/(int f)^2, and
E/(2 (int f)^2) = int|grad f|^2/(2D (int f)^2) <= (1/T_D+eps)/(2D). Take eps, eps' small first, then l large, depending on eps, eps', D only.
Prefactor: S^2/(NK) -> (int f)^2/int f^2; as eps -> 0, f/int f -> psi/int psi in H^1_0 (uniqueness of the maximiser), which gives the stated limit. []

(c) is (a) and (b).

**Proof of (d).** Let Phi(f) be the functional in (d), f_n a minimising sequence with int f_n = 1. By Cauchy-Schwarz |f_n| >= 1, so |f_n'|^2 <= 2 Phi(f_n) is bounded.
A subsequence converges weakly in H^1_0 and strongly in L^2 to some f with int f = 1, and Phi(f) <= lim inf Phi(f_n). So the infimum is attained.
For u(x) = f(x_1)...f(x_D), Phi(f) = int|grad u|^2/(2D (int u)^2) >= 1/(2D T_D), with equality only if u is a multiple of psi. But psi is not a product for D >= 2:
if psi = prod f_i(x_i), then -sum_i f_i''(x_i) prod_{k != i} f_k(x_k) = 1; fixing the other variables, each f_i'' is an affine function of f_i, so bounded;
letting x_1 -> 0 and x_2 -> 0 makes every term tend to 0, a contradiction. []

## 3a. T_D for large D. PROVED
psi = int_0^infinity exp(s Delta) 1 ds with the Dirichlet Laplacian of the cube, so T_D = int_0^infinity h(s)^D ds, where h is the heat content of the unit interval,
h(s) = (8/pi^2) sum_{n odd} n^(-2) exp(-n^2 pi^2 s) = 1 - 4 sqrt(s/pi) + O(s) for small s. Put s = y/D^2: h(y/D^2)^D -> exp(-4 sqrt(y/pi)). For small s_0 and s <= s_0, h(s) <= 1 - sqrt(s), so
h(y/D^2)^D <= exp(-sqrt(y)); the part s > s_0 is exponentially small in D since h(s) <= h(s_0) exp(-pi^2 (s-s_0)). By dominated convergence
D^2 T_D -> int_0^infinity exp(-4 sqrt(y/pi)) dy = pi/8, so 1/(2 D T_D) = (4/pi + o(1)) D. []

## 4. How the perpendicular overlap is lowered relative to the parallel ones

With equal profiles at the bond midpoints the perpendicular neighbours have deficit 1/4 and the collinear ones 1/2; the best K then costs more than E/2.
For product weights, [1, Theorem 1.1(d)] and [2, eq. (16)] repair this by shifting the site weights against the bond weights by O(1/l), which is already a direction-dependent change of relative size 1/l.
Part (b) does the same for profiles that are not products, with small orthogonal bumps in the interior; they leave the energy unchanged at leading order.
By Lemma 2, a difference of larger order between directions is impossible.

## 5. Checks

- NUMERICAL (sim/check.py, floating point, D = 2). Weights psi + (+-) g/l with g antisymmetric under x <-> y: l^2 t = 8.829, 8.275, 7.775, 7.465, 7.294, 7.205 for l = 10, 20, 40, 80, 160, 320, all pairs of edges tested; the limit is 7.1135.
  Inequality (1) in the one-particle sector, l = 3, L = 7, three random models: smallest eigenvalue > 0. Lemmas 1 and 2 at s = 0.001 with random weights: 2.87324 against 2.87323; 1.95239 against 1.95211.
- EXACT CHECK (sim/exact_check.py, fractions, D = 2). Explicit non-product weights: t = 240659/534252 for l = 3 (l^2 t = 4.054) and t = 89352100/272481049 for l = 4 (l^2 t = 5.247), with all overlaps summed and Lemmas 1 and 2 satisfied;
  for l = 3 inequality (1) is confirmed for one model in the one-particle sector on 81 sites. These weights are not optimal.

## 6. Scope

**What is excluded.** A threshold below the bound in (a), for every criterion that
(i) uses sum_r sum_t (W^r_t)^2 with W linear in the P_e of a box of side l;
(ii) compares it with one scalar K times H^2 and with constants M_j, one for each direction, for all H with local dimension d >= 3;
(iii) uses the box only through the gap of the unweighted H_B and the step <W^2> >= gamma <W>^2/<H_B>.

**What is not excluded.** Gaps of weighted or smaller boxes as input, other shapes, direction-dependent K_jk H_j H_k, box operators that are not linear in the P_e, higher powers of H, semidefinite programs,
the detectability lemma, and criteria for one H only. The theorem does not determine the true optimal threshold; the Heisenberg ferromagnet gives only about pi^2/(2 l^2) as a lower bound for it.

**The bound (a) is weak for small l.** At D = 2, l^2 times the bound is about 0.478 for l = 3, 2.27 for l = 10 and 6.177 for l = 100, against the limit 7.11.

**OPEN.**
- Criteria required only for isotropic H (the same projector in every direction, for example the AKLT model). Lemma 2 uses different projectors in different directions, so (a) is not proved there.
- Criteria required only for translation invariant H with d = 2.
- The rate of convergence in (c); (b) gives none.

## 7. What is taken from earlier work, and what is new

- In [1] (not refereed): Lemma 1, also with a translation invariant test model; the two-edge form of Lemma 2, without translation invariance; the lower bound 1/((8D-6) T_D) as l -> infinity for arbitrary non-negative weights, and for every l >= 2 its discrete form with the torsion sum of the box; the lower bound 1/(2 D T_D) for smooth direction-independent profiles, where the spin-1/2 Heisenberg model alone suffices as test;
  the values of 1/(2 D T_D) and their large-D form; the comparison with product weights (0.11 % at D = 2, factor pi e/8 for large D); that the best product weights are attained.
- In [1] and [2]: the constant for product weights and the O(1/l) shift between site and bond weights.
- New, to our knowledge: identity (3), which needs no transverse differences; the translation invariant test model for Lemma 2; the matching construction with weights that are not products; hence the sharp constant.

## References
[1] Variational optimal finite-size spectral gap criteria, a Saint-Venant torsional rigidity barrier, and sharp thresholds on Euclidean, honeycomb, triangular, and kagome lattices. Preprint, 2026. doi 10.5281/zenodo.25245377.
[2] Sharp high-dimensional threshold in the product-weighted Knabe spectral-gap criterion. Preprint, 2026. arXiv 2612.35848.
[3] Quantitatively improved finite-size criteria for spectral gaps. arXiv 2112.07756. (Origin of the weighting method in dimension D >= 2.)
