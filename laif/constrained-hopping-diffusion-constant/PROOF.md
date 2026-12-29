# When is the spin-wave diffusion constant of a constrained hopping process exact?

Numbers in square brackets refer to the list at the end.
Labels: PROVED (written proof here, using cited standard theorems where named), CLASSICAL, NUMERICAL, OPEN.

## 0. Setting

**Model.** Sites V = Z^d x S with a finite set S of sites per cell and distinct positions r(v) in R^d, periodic under lattice translations. A configuration eta has eta_v = 1 (particle) or 0 (empty) at each site. E is a translation-invariant set of bonds e = {v,w} of bounded length. On e the two occupations are exchanged at rate c_e(eta) >= 0, a local function that does not depend on eta_v, eta_w. So hops v->w and w->v have equal rates and the uniform measure is reversible. Generator: L g = Sum_e c_e (g(eta^e) - g(eta)), eta^e = eta after the exchange.
A *k-site gate* is a hop whose rate depends on at most k-2 further sites, the control sites. Only such single hops are treated. For three sites this is no loss: with one particle or one hole on three sites, every transition is a single exchange. For four and more sites gates that move two particles at once are excluded.
*Parity*: the family of rates is unchanged under an inversion r -> const - r that maps V to V.
<.> = Bernoulli measure of density rho (each site occupied independently with probability rho), 0 < rho < 1. chi1 = rho(1-rho), chi = |S| chi1, omega_v = eta_v - rho.
Fix a direction u. E_0 = one bond from each translation class.

**Embedding and current.** An embedding is h(v) = u.r(v) + a_s, with one constant a_s for each site s of the cell. Put
 A_e = (h_w-h_v)(eta_v-eta_w), J^h = Sum_e c_e A_e = L(Sum_v h_v eta_v).
A_e is the change of Sum h eta in the exchange. J^h, the total current, is a formal translation-invariant sum of local functions, J^h = Sum_x tau_x j (tau_x = translation). "J^h = 0" means that all coefficients of its expansion in products of occupations vanish.

**Diffusion constant.** D is defined by the standard variational formula [2,3,4]
 (1) D(rho) = inf over local g of (1/(2chi)) Sum_{e in E_0} < c_e [A_e - nabla_e Gamma_g]^2 >,
 Gamma_g = Sum_x tau_x g, nabla_e f = f(eta^e) - f(eta).
A change of the constants a_s only changes g by a function of single occupations, so D does not depend on the embedding. Simple exclusion on Z with rate 1 has D = 1.
All statements below are theorems about the number (1). That (1) is the coefficient of the macroscopic diffusion equation is a separate theorem for each model. It is known for classes of models with rates bounded below [3,4] and for some constrained models [5]; it is not proved here. [1] defines D by the decay of the autocorrelation of one site, "Assuming the dynamics is diffusive".
Ergodicity (one component of configurations that carries full probability) is not used in any proof. If it fails, the average in (1) runs over all components, with one trial function for all of them.

**Spin-wave value D1.** This is (1) with g restricted to sums of single occupations. As <c_e(eta_v-eta_w)^2> = 2 chi1 cbar_e with the mean rate cbar_e = <c_e>,
 (2) D1(rho) = min over a of (1/|S|) Sum_{e in E_0} cbar_e (h_w-h_v)^2.
It is the coefficient of k^2 in the lowest band of the quadratic spin-wave Hamiltonian, which is the graph Laplacian with weights cbar_e, if this network is connected. For one site per cell the constant a drops out, D1 = Sum_{E_0} cbar_e (u.(r_w-r_v))^2, and this is the value used in [1] (triangular chain, triangular lattice, L1R1 chain, eq. (15) there). For several sites per cell [1] gives no formula; (2) is the natural extension.
A minimiser h_rho exists. It is harmonic: Sum_w cbar_{vw}(h_w-h_v) = 0 for every v.
Always D <= D1.

**Lemma 1 (when the correction vanishes; equivalence CLASSICAL [6], constants PROVED).** Let 0<rho<1, h an embedding, st(h) the value of (1) at g=0,
 N = Sum_x \<j tau_x j>, En = (1/2) Sum_{e in E_0} <c_e (nabla_e J^h)^2>.
(a) If J^h = 0, then D = D1 = st(h) at every density.
(b) If J^h != 0, then N > 0, En > 0 and D(rho) <= st(h) - N^2/(chi En).
Hence D(rho) = D1(rho) if and only if J^h = 0 for h = h_rho; otherwise D <= D1 - N^2/(chi En).
*Proof.* A_e(eta^e) = -A_e(eta), so <c_e A_e nabla_e f> = -2<c_e A_e f>. Expanding the square, the value of (1) at g is
 st(h) + (1/(2chi)) [ 4 Sum_x <(tau_x j) g> + Sum_{E_0} <c_e (nabla_e Gamma_g)^2> ].
The first sum is finite: a term c_eA_e whose bond lies outside the support of g has mean zero given the variables of g.
(a) The first sum is 0 for all g, so g=0 is optimal and D = st(h). As D <= D1 <= st(h), all three agree. Nothing here depends on rho.
(b) For g = -tj the bracket is -4tN + 2t^2 En, with minimum -2N^2/En at t = N/En (if N>0, En=0 were possible, (1) would be negative). N>0: write J^h = Sum_[X] k_X Sum_x omega_{X+x}, sum over translation classes of finite non-empty sets, omega_X the product over X; there is no constant term as <c_eA_e>=0. By orthogonality N = Sum_[X] k_X^2 chi1^|X|, which is zero only if J^h=0. QED
Credits: that the mean-field value is exact for gradient models, and in general not for others, is argued without rigour in [15], Section V. Explicit upper bounds below the mean-field value from trial functions on several sites were computed for another constrained model on the square lattice in [16], Section 4.

**Meaning.** J^h is the drift of the centre of mass Sum_v h_v eta_v. A polynomial of degree at most m in the occupations vanishes if and only if it vanishes on all configurations with at most m particles. So for k-site gates D = D1 if and only if, in the embedding h_rho, no cluster of at most k-1 particles in empty space has a drifting centre of mass.

## 1. One site per cell

**Theorem 1 (PROVED).** One site per cell, any dimension, bonds and control sites of bounded range, any number of three-site gates, parity. Then for all rho and u
 D(rho) = D1(rho) = Sum_{e in E_0} cbar_e(rho) (u.(r_w-r_v))^2.
*Proof.* Write c_e = a_e + Sum_q b_{e,q} eta_q. The product eta_p eta_q appears in J with coefficient F(p|q)+F(q|p), where
 (3) F(p|q) = Sum_w b_{pw,q} (h_w-h_p)
is the extra drift of a particle at p caused by one at q. Parity and translations together give the inversion about the midpoint of p and q. It exchanges p and q and reverses displacements, so F(q|p) = -F(p|q). The coefficient of eta_p alone is Sum_w a_{pw}(h_w-h_p) = 0, since the bonds from p to p+i and to p-i are translates of each other. So J=0; use Lemma 1. QED
On a finite torus, large against the range, the same computation gives J=0 in every configuration, so the statement holds there for every particle number and separately in every closed set of configurations, with averages over that set.

**The triangular chain.** For rate 1/2 per hop Theorem 1 gives 3(1-rho). This value was obtained by a mean-field computation in [13], whose authors suspect it to be exact (Section 1) and ask for a proof (Section 7). There D is read off from the lowest excitation energy at small momentum; what is proved here is the value of the variational formula (1).

## 2. Several sites per cell

**Theorem 2 (criterion; PROVED).** Three-site gates, any cell, h = h_rho, F from (3), K(p,q) = F(p|q)+F(q|p). Then D(rho) = D1(rho) if and only if
 (4) K(p,q) = 0 for all pairs p != q: the extra drifts within each pair are opposite.
Otherwise D <= D1 - N^2/(chi En) with N = chi1^2 Sum K(p,q)^2, sum over translation classes of pairs.
*Proof.* The quadratic part of J^h is Sum over pairs of K(p,q) eta_p eta_q, and in the variables omega the coefficients of the products omega_p omega_q are the same. The coefficient of omega_v is <J^h omega_v>/chi1 = Sum_w cbar_{vw}(h_w-h_v) = 0, as h_rho is harmonic. So J^h = Sum K(p,q) omega_p omega_q; use Lemma 1. QED

**Theorem 3 (sufficient symmetry; PROVED).** Let the network with rates cbar_e be connected. If for every pair p,q with F(p|q) or F(q|p) != 0 some symmetry of the rates inverts space about the midpoint of the pair and exchanges p and q, then D = D1 at every density.
*Proof.* The minimiser with Sum_s a_s = 0 is unique. For an inversion symmetry I, v -> const - h_rho(Iv) is again such a minimiser, so h_rho(Iv) = const - h_rho(v). The computation of Theorem 1 then gives (4). QED
With one site per cell parity provides all these inversions. With several sites per cell it does not.

**Triangle rule.** On a set of triangles, a hop along an edge of a triangle is allowed (rate 1) if and only if the third site is empty. Here K(p,q) = - Sum_w (2h_w - h_p - h_q), sum over the third sites w of the triangles that contain the bond {p,q}. So D = D1 if and only if for every bond these third sites balance about the midpoint of the bond, in the embedding h_rho. This holds on the triangular chain and the triangular lattice.

## 3. Parity alone is not sufficient

**Theorem 4 (two-site chain; PROVED).** Chain ... A_x B_x A_{x+1} B_{x+1} ... with unit spacing, nearest-neighbour hops with rates
 c(A_x,B_x) = 1 + (1-A_{x+1}) + (1-B_{x-1}), c(B_x,A_{x+1}) = 1
(the letters also denote the occupations). These are three-site gates with parity (inversion about every bond midpoint), and all rates lie between 1 and 3. For 0<rho<1
 D1 = (3-2rho)/(2-rho), 1 <= D <= D1 - rho(1-rho)/((2-rho)^2 (7-2rho)) < D1.
*Proof.* Mean rates 3-2rho and 1, two resistors in series: D1 = 2(3-2rho)/(4-2rho), and h(B_x)-h(A_x) = delta = 1/(2-rho). By (3), K(A_x,A_{x+1}) = -delta, K(B_x,B_{x+1}) = delta, and K(A_x,B_{x-1}) = -delta+delta = 0. So J = -delta G, G = Sum_x (a_x a_{x+1} - b_x b_{x+1}), a = A-rho, b = B-rho, and N = 2 delta^2 chi1^2.
Exchange of A_0,B_0: nabla G = (b_0-a_0)(a_{-1}+a_1+b_{-1}+b_1), rate 3-2rho-a_1-b_{-1}. With <a^3> = chi1(1-2rho): <c (nabla G)^2> = 2chi1[4chi1(3-2rho) - 2chi1(1-2rho)] = 4chi1^2(5-2rho).
Exchange of B_0,A_1: nabla G = (b_0-a_1)(a_0+a_2+b_{-1}+b_1), rate 1: 8chi1^2.
So En = delta^2 chi1^2(14-4rho), and with chi = 2chi1 Lemma 1 gives the correction delta^2 chi1/(7-2rho).
Lower bound: (1) is monotone in the rates, all rates are at least 1, and with all rates 1 the model is simple exclusion with D=1. QED
Nothing is frozen here: for each particle number on a ring every configuration can be reached. The failure does not depend on the reading of the spin-wave value for a cell: with the drawn positions instead of h_rho one would get 2-rho, which is larger than D1.
At rho=1/2: D1 = 4/3 and D <= 4/3 - 1/54.

**Theorem 5 (kagome lattice, all densities; PROVED).** The kagome lattice consists of triangles that share corners: each site belongs to two triangles, each bond to one. Triangle rule, bond length 1, three sites per cell. It has inversion symmetry about sites and hexagon centres and sixfold rotations. For 0<rho<1 and every u
 D1 = 1-rho, D <= 4(1-rho)^2/(4-rho) < 1-rho.
(In the time unit of [1], rate 1/2 per hop, both are halved.)
*Proof.* The four neighbours of a site lie in opposite pairs, so h = u.r is harmonic. Six bonds per cell, each of three directions twice, Sum over the three directions of (u.d)^2 = 3/2: D1 = (1/3)(1-rho)*3.
Let R_w be the vector from the centre of a triangle to its corner w: |R_w|^2 = 1/3, Sum_w R_w = 0. For the bond opposite to w, K = -3u.R_w. So J = -3 Sum_triangles Sum_w (u.R_w) omega_p omega_q, with p,q the other two corners.
N: Sum_w (u.R_w)^2 = 1/2 in each triangle, two triangles per cell, N = 9chi1^2.
En: exchange p,q in the triangle {p,q,w}. The other triangles at p and q are {p,p1,p2}, {q,q1,q2}, with corner vectors R', R''. The five sites w,p1,p2,q1,q2 are distinct and nabla J = -3(omega_q-omega_p) Y,
 `Y = u.(R_q-R_p) omega_w + u.R'_{p2} omega_{p1} + u.R'_{p1} omega_{p2} - u.R''_{q2} omega_{q1} - u.R''_{q1} omega_{q2}`.
The rate is 1-rho-omega_w, so <c(nabla J)^2> = 18chi1^2 [(1-rho) Sigma - (1-2rho)(u.(R_q-R_p))^2], Sigma = sum of the squared coefficients of Y. Sum over the six bonds of a cell: (u.(R_q-R_p))^2 gives 3. The six bonds form one orbit under rotations by 60 degrees, so each of the other four terms gives 6|R|^2/2 = 1, and Sigma gives 7. Hence En = 9chi1^2[7(1-rho)-3(1-2rho)] = 9chi1^2(4-rho). With chi = 3chi1 the correction is 3chi1/(4-rho), and (1-rho) - 3rho(1-rho)/(4-rho) = 4(1-rho)^2/(4-rho). QED

**Remark (no ergodicity).** On kagome six particles on one hexagon can never move: every triangle at the hexagon contains two of them. Such hexagons have positive density for every rho in (0,1). So the system is not ergodic and the autocorrelation of one site does not decay to zero; the definition of D in [1] does not apply directly. Here D is the number (1).

**Credit.** The link between frozen clusters and vanishing diffusion is known: [15], Section II, states without proof that "In order for the bulk diffusion to vanish, there must be frozen clusters in the system" (the converse direction to the one shown here), and that clusters spanning a finite system with hard walls would make D vanish above a critical density. For the two models studied there it states that D does not vanish in an infinite system at any density below 1; for a third model the question whether diffusion stops at some density is left open (Section VIII). Here is a model where it does.

**Theorem 6 (freezing; PROVED, percolation facts cited).** Triangle rule on kagome. Then
 D(rho) = 0 for 0.6527... = 1 - 2 sin(pi/18) <= rho < 1,
while D1 = 1-rho > 0 for rho<1.
*Proof.* Step 1, picture. Kagome sites are the edges of the honeycomb lattice H, triangles are its vertices. A particle on the edge s of H hops to an edge s' with common vertex x if and only if s is the only occupied edge at x.
Step 2, blocked vertices. Let K_n be the union of all subgraphs of H with at most n edges, all occupied, in which every vertex has degree at least 2 (for example occupied cycles). Vertices of K_n are blocked. C_n(x) = connected component of x in H without the blocked vertices. *An allowed hop at x leaves K_n unchanged, and x is not blocked*: before the hop exactly one edge at x is occupied, so x is in none of the subgraphs and the particle that leaves was not in one; the reverse hop is allowed too, so none is created.
Step 3, trial function. If x is not blocked and |C_n(x)| <= n, let m_n(x) be the mean of u.r over the vertices of C_n(x). For an edge s with an unblocked endpoint x of this kind put g_s = (u.r(s) - m_n(x)) eta_s, otherwise g_s = 0. Two unblocked endpoints of s lie in the same component, so g_s is well defined; it is local and translation covariant. Let g be the sum of g_s over the edges of one cell, so Gamma_g = Sum_s g_s. Take an allowed hop at x from s to s'. By step 2 all m_n are unchanged, and x is an unblocked endpoint of both edges. If |C_n(x)| <= n, then nabla Gamma_g = u.r(s') - u.r(s) = A_e. Otherwise g_s = g_{s'} = 0 before and after, and nabla Gamma_g = 0. Therefore
 (5) D(rho) <= (1/(2chi)) Sum_{E_0} < c_e A_e^2 ; |C_n(x_e)| > n >, x_e = common vertex of the two edges.
Step 4, limit. Let C(x) be the component when all finite subgraphs are used. If C(x) is finite, its boundary vertices are blocked by finitely many finite subgraphs, so C_n(x) = C(x) for large n. By dominated convergence D <= (1/(2chi)) Sum <c_eA_e^2 ; C(x_e) infinite>.
Step 5, percolation. Let T be the triangular lattice whose vertices are the hexagons of H. Call a bond of T open if the edge of H that it crosses is empty; bonds are open independently with probability 1-rho. If a hop at x is allowed, two edges at x are empty and the three hexagons at x lie in one open cluster Q. If Q is finite, the edges of H between Q and its complement are occupied, and each vertex of H meets an even number of them, so 0 or 2. They form disjoint cycles, one of which encloses Q and hence x. Its vertices are blocked, so C(x) is finite. So D(rho)=0 whenever bond percolation on T with parameter 1-rho has no infinite cluster. The critical value is 2 sin(pi/18) [7,8], and at the critical value there is no infinite cluster [9,10]. QED

**Theorem 7 (lower bound, and D > 0 at small density; PROVED).** For every model of Section 0 let zeta be a configuration on a torus V_L and
 s_L(zeta) = min_f Sum_e c_e(zeta)(h_w-h_v-f(w)+f(v))^2, sum over bonds with both ends empty in zeta. Then
 (6) limsup_L <s_L> / ((1-rho)^2 |V_L|) <= D(rho) <= D1(rho).
The left side is the conductance seen by one particle when all others are held fixed. For one site per cell, the setting of [14], bounds of this kind also follow from its general principle (Theorem 3.7), with a test flow that moves one particle at a time. On kagome with the triangle rule there are C, rho_1 > 0 with D(rho) >= 1 - C rho > 0 for 0 < rho < rho_1.
*Proof of (6).* For local g and large L, the value of (1) at g is (1/(2chi1|V_L|)) Sum_e <c_e(A_e - nabla_e G)^2> on the torus, G = sum of the translates of g. Exchanges with one particle on e correspond to pairs (zeta,e), zeta = the other particles; the probability of eta is rho/(1-rho) times that of zeta, and both positions of the particle give the same square. With f_zeta(v) = G(zeta+v) the value is
 (1/((1-rho)^2|V_L|)) < Sum_e c_e(zeta)(h_w-h_v-f_zeta(w)+f_zeta(v))^2 > >= <s_L>/((1-rho)^2|V_L|). QED
*Proof for kagome.* Given zeta, call a bond open if its triangle contains no particle of zeta. For every divergence-free flow theta on the open bonds, Schwarz gives s_L >= (Sum theta_e d_e)^2/Sum theta_e^2 with d_e = u.(r_w-r_v), hence <s_L> >= \<Sum theta d>^2/\<Sum theta^2>.
Start with theta0_e = d_e. It is divergence-free since u.r is harmonic, and Sum theta0^2 = |V_L|. A site is bad if one of its triangles contains a particle; a bond with a good end is open. Let P run over the connected components of the subgraph induced by the sites at graph distance at most 7 from bad sites. For small rho the sizes of the P have exponential tails uniformly in L, and their density is O(rho) (counting of paths, dependence of finite range). If some P has diameter > L/4 put theta=0; the probability of this tends to 0. Otherwise lift each P to the plane and fill its holes: P^. The sets P^ are disjoint or nested; keep the maximal ones. The outer boundary of P^ has distance 8 from the bad sites. The cycles of kagome are generated by triangles and hexagons, so this boundary is connected through steps of length at most 6 [11], and S(P), the sites within distance 6 of it, is a connected set of good sites.
Remove theta0 from all bonds with both ends in P^. Divergences arise only at sites of P^ next to the outer boundary, which lie in S(P), and their sum is the total flux of theta0 into P^, which is 0. Cancel them by a flow on a spanning tree of S(P), at most C|S(P)| on each bond. Now all bonds that are not open carry 0; each bond lies in boundedly many S(P). The difference theta - theta0 is a sum of divergence-free flows in contractible sets, so Sum theta d = Sum theta0 d = |V_L|. And <Sum theta^2> <= |V_L| + C<Sum_P |S(P)|^3> <= |V_L|(1+C rho). So D >= (1-C rho)/(1-rho)^2. QED

**Corollary (PROVED).** On kagome the infimum of the densities at which D vanishes lies in (0, 0.6527...]. Near rho=0, (1-D)/rho is asymptotically at least 7/4, against 1 for the spin-wave value.
OPEN: the value of this infimum, whether D is zero everywhere above it, and how D vanishes there.

**Remark (other graphs).** Steps 2 to 4 hold for particles on the edges of any connected periodic graph, if a hop at a vertex requires all other edges at this vertex to be empty. So D=0 at every density at which the unblocked vertices have only finite components; if every vertex lies in a finite subgraph of minimum degree 2, this is the case for rho close to 1 (a long path of unblocked vertices is exponentially unlikely), in every dimension. If all vertices have degree 3, the rule is the triangle rule for the triangles formed by the three edges at a vertex.
- Three dimensions, with parity: the graph known as the (10,3)-b net, where every vertex lies on a ring of 10 edges (stated without proof here, not used elsewhere).
- Ladder graph (two legs and rungs): D1 = 1-rho, but D=0 at every density 0<rho<1, because an occupied square cuts the ladder and such squares occur on both sides of every point. This is an effect of the quasi-one-dimensional shape.

## 4. Classification for gates with more control sites

One site per cell and parity throughout. [X] = class of the finite set X under translations. X is *centrosymmetric* if some inversion maps it to itself.

**Theorem 8 (PROVED).** Let i<->j be a bond with u.(r_j-r_i) != 0 and C a set of m-1 control sites. The hop has rate Prod_{c in C} eta_c (all control sites occupied) or Prod_{c in C} (1-eta_c) (all empty). Add the mirror gate and, if wished, any parity-symmetric set of gates with at most three sites. Then D = D1 if and only if
 (7) both C+{i} and C+{j} are centrosymmetric.
Explicitly, in units s = (j-i)/m with i=0, j=m:
- m odd: C = {2,4,...,2p} + {m-2,m-4,...,m-2q} with p+q=m-1, p,q>=0; s must be a lattice vector.
- m even: C = {2,4,...,m-2} + {y,y-2,...,y-(m-2)}, y any lattice position for which all points are distinct; 2s must be a lattice vector. For m=2 this is C={y}, any three-site gate.

*Proof.* The added gates give no current (Theorem 1). With holes instead of particles J only changes sign. With A = C+{i}, B = C+{j}, the gate and its mirror give J = u.(r_j-r_i) ([A]-[B]-[-A]+[-B]), where [X] stands for the sum of the products over all translates of X. So J=0 if and only if [A]=[B], or [A]=[-A] and [B]=[-B].
If A+t=B, then a-t is in A for every a in A except i. Going down by t can stop only at i, so A={i,i+t,...,i+(m-1)t}, and B is a progression too. Both are centrosymmetric. So (7) is necessary and sufficient.
List. Let s1, s2 be the inversions that preserve A and B, with centres c1, c2. c1 != c2: otherwise s1 would preserve {i,j}, the symmetric difference of A and B, while i is in A and j is not. So s2 s1 is a translation by t = 2(c2-c1) != 0. Join the points of A by s1 and those of B by s2; a fixed point gets a loop. Points of C have both kinds of link, i only s1, j only s2. A component without i and j would be finite and invariant under t, impossible. So there is one path from i to j, or two paths, from i and from j, each ending in a loop.
m even: |A| and |B| are even, so they do not contain their centres and there are no loops. The path is i, y, i+t, y-t, i+2t, ... with m+1 points and ends at j = i+(m/2)t. So t=2s, which is the list.
m odd: A and B contain their centres, so there are two paths, c1, c1+t, c1-t, c1+2t, ... with a points and c2, c2-t, c2+t, ... with b points, a+b=m+1. The last point of the first path is i=c1-(a-1)t/2 for a odd and j=c1+at/2 for a even; that of the second is j=c2+(b-1)t/2 for b odd and i=c2-bt/2 for b even. a and b have the same parity, so one end is i, the other j, and j-i = (a+b-1)t/2 = mt/2. So t=2s; the path with i is {0,2,...,2p}, the path with j is {m,m-2,...,m-2q}. Conversely A is then centrosymmetric about p and B about p+1. QED

**Corollary (one hop with two control sites k,l; PROVED).** Rate f(eta_k,eta_l) on i<->j, any f >= 0, plus mirror. Let u.(r_j-r_i) != 0. Put gamma = f(1,1)-f(1,0)-f(0,1)+f(0,0). D = D1 if and only if gamma=0, or, up to reflection, translation and scaling along a line, the hop is 0<->3 with controls {1,2} or {2,4}.
*Proof.* f = affine + gamma eta_k eta_l. The affine part consists of three-site gates. For the rest take m=3 in Theorem 8: (p,q) = (1,1), (2,0), (0,2). QED

**General sets of gates (PROVED).** Expand all rates in products of occupations. For fixed m the coefficient of eta_C, |C|=m-1, on the bond {v,w} is regarded as a flow, coefficient times u.(r_w-r_v), from [C+{v}] to [C+{w}] on the graph of translation classes of m-point sets. The coefficient of [X] in J is the net flow out of [X]. So D=D1 if and only if this flow has zero divergence for every m. By parity the divergence at [-X] is minus that at [X]; it vanishes at centrosymmetric classes, and only the others give conditions.

**The four-site chains of [1] (PROVED).** Hop between j and j+1 at rate c = Gamma_ab/2, a,b = occupations of j-1 and j+2, Gamma_01=Gamma_10. Controls {-1,2} for the hop 0<->1 are not in the list above, so D < D1 if and only if Gamma_00-Gamma_01-Gamma_10+Gamma_11 != 0. The coupling in [1], eq. (18), is proportional to the same number, and the leading correction there to its square.
Bound. Write c = M + al (omega_a+omega_b) + ga omega_a omega_b (M, al, ga depend on rho; ga = gamma/2, gamma as above). Then J = ga G up to sign, G = Sum_x (omega_x omega_{x+1} omega_{x+3} - omega_x omega_{x+2} omega_{x+3}); the terms of lower degree cancel. N = 2ga^2 chi1^3. The exchange of 0,1 gives nabla G = (omega_1-omega_0) Y up to sign,
 Y = 2 w_{-1}w_2 + w_{-3}w_{-2} - w_2w_3 - w_{-3}w_{-1} - w_2w_4 - w_{-2}w_{-1} + w_3w_4 (w=omega).
<Y^2> = 10chi1^2, <w_{-1}Y^2> = <w_2Y^2> = 6chi1^2(1-2rho), <w_{-1}w_2Y^2> = 4chi1^2(1-2rho)^2. So
 En = ga^2 chi1^3 Q, Q = 10M + 12al(1-2rho) + 4ga(1-2rho)^2, D <= D1 - 4ga^2 chi1^2/Q.

| chain | rule | D1 | Q | D <= D1 minus | D/D1 at rho=1/2 |
|---|---|---|---|---|---|
| OR | a or b | rho(2-rho)/2 | 4-rho^2 | chi1^2/(4-rho^2) | <= 43/45 |
| XOR | exactly one | chi1 | 2+2chi1 | 2chi1^2/(1+chi1) | <= 3/5 |
| XNOR | both or none | 1/2-chi1 | 3-2chi1 | 4chi1^2/(3-2chi1) | <= 3/5 |

(Time unit of eq. (15) of [1]; the OR values in Fig. 4 there are larger by a factor 2. D/D1 does not depend on this.) These are upper bounds only. For XOR and XNOR [1] reports slower than diffusive spreading, that is D=0.
**The chain proposed in [15], Section VIII (PROVED).** Hop between j and j+1 at rate 1 if j-1 or j+2 is empty, otherwise 0. The authors expect D to differ from the mean-field value. This is so: the chain is the OR chain with particles and holes exchanged and rates doubled, hence D1 = 1-rho^2 and
 D <= 1-rho^2 - 2 rho^2(1-rho)^2/((1+rho)(3-rho)) < D1 for 0<rho<1.

## 5. Numerical cross-checks (NUMERICAL, not used in the proofs)
- Theorems 4 and 5, four-site chains: N, En and D1 by summation over all configurations of a small torus agree with the formulas.
- Two-site chain, rings of 5 to 9 cells, half filling: D/D1 = 0.9915, 0.9900, 0.9891, 0.9885, 0.9880; the bound for the infinite chain is 0.9861.
- Kagome, 12 sites: lower bound (6) without the limit, exact value on this torus, bound of Theorem 5: 0.914, 0.963, 0.965 at rho=0.02; 0.607, 0.819, 0.831 at 0.1; 0.231, 0.564, 0.600 at 0.25.
- Theorem 8: all one-dimensional gates in a window, m=2,...,5: vanishing current, (7) and the lists agree.

## References
- [1] Exact results on the hydrodynamics of certain kinetically-constrained hopping processes. arXiv 2507.17806 (2025).
- [2] Nonlinear diffusion limit for a system with nearest neighbor interactions. II. (1993).
- [3] Diffusive limit of lattice gas with mixing conditions. Asian J. Math. 1 (1997).
- [4] Hydrodynamic limit for lattice gas reversible under Bernoulli measures. IMA Volumes in Mathematics and its Applications (1996).
- [5] Hydrodynamic limit for a particle system with degenerate rates. Ann. Inst. Henri Poincare Probab. Stat. (2009).
- [6] On the Green-Kubo formula and the gradient condition on currents. Ann. Appl. Probab. 28, 2727 (2018).
- [7] Exact critical percolation probabilities for site and bond problems in two dimensions. J. Math. Phys. (1964).
- [8] Bond percolation on honeycomb and triangular lattices. Adv. Appl. Probab. (1981).
- [9] Percolation theory for mathematicians. Birkhauser (1982).
- [10] Inhomogeneous bond percolation on square, triangular and hexagonal lattices. Ann. Probab. (2013).
- [11] Boundary-connectivity via graph theory. Proc. Amer. Math. Soc. (2012).
- [12] Jamming percolation and glass transitions in lattice models. Phys. Rev. Lett. 96, 035702 (2006).
- [13] A kinetically constrained model exhibiting non-linear diffusion and jamming. J. Stat. Mech. (2025). arXiv 2412.05231.
- [14] A Thomson-type variational principle for diffusion coefficients. arXiv 2606.04636 (2026).
- [15] Hydrodynamics in kinetically constrained lattice-gas models. Phys. Rev. E 95, 022124 (2017). arXiv 1612.00182.
- [16] Bulk diffusion in a kinetically constrained lattice gas. J. Phys. A: Math. Theor. (2018), doi 10.1088/1751-8121/aaac89. arXiv 1711.10616.
