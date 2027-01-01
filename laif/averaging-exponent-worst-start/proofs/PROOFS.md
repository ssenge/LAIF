# Proofs

Reference numbers are those of the [README](../README.md).

Notation. phi_p(s) = |s|^{p-1} sgn s, th_p = 1/(p-1), p' = p/(p-1), n = |V|. A is nonempty and proper. w = w_A^(p), W_p(A) = max w >= 1.
C, c > 0 depend on the exponents only. At a vertex x off A with w = w_A^(p),

    sum_{y~x} phi_p(w_x-1-w_y) = 0,   sum_y phi_p(w_x-w_y) = sum_y b_xy,   b_xy = phi_p(d)-phi_p(d-1), d = w_x-w_y.     (0)

[3] is used for its general proofs (Section 1, Theorem A, Theorem B, Lemma 3, and the bounds (T4.2), (T4.4) and (LB) quoted there), [2] for its Theorem 1.
Comparison: v <= 1+S_p v off A, v <= 0 on A gives v <= w ([3, 1]). v >= 1+S_p v off A, v >= 0 on A gives v >= w (the iterates w^k of [3, 1] stay below v).

## Theorem 1 (1 < p < q < 2: counterexample)

**Graph G_l.** l >= 2, m = ceil(l^p). Layers V_0, ..., V_{2l} of m vertices, consecutive layers completely joined. Write V_i = {(i,a) : a <= m}. Each far vertex (l+j,a), 2 <= j <= l, has one more edge, to (l,a).
n = (2l+1)m, of order l^{1+p}. A = V_0.

**(a)** For every p > 1, W_p(A) <= (3*2^{th_p}+5) l^2.
**(b)** For 1 < p < q < 2 and l >= l_0(p,q), W_q(A) >= c l^{2+gamma}, gamma = (q-p)(2-q)/(q-1).

*Idea (heuristic).* The long edges are too few to matter for p: a long edge at slope g carries (lg)^{p-1}, and the l^{1+p} of them together carry at most the order of the short edges. For q > p they carry l^{q-p} times more than the short edges. They take the flux over, so the slope g of the far half drops. For q < 2 a short edge at slope g is a source of strength about g^{q-2}, which grows when the slope drops. So the far half produces more flux, and this flux has to pass the near half, which has no long edges. For q = 2 the source does not depend on g, and the effect is gone (gamma = 0).

*Proof of (a).* A function x constant on layers, s_i = x_i-x_{i-1}. Take x_0 = 0, s_i = s+2(l-i) for 1 <= i <= l with s = ceil(3*2^{th_p} l+1), and x_{l+j} = x_l+y_j, y_j = j(2l+1-j), so s_{l+j} = 2l+2-2j. By comparison it is enough that the left side of (0) is >= 0 off A.
- 0 < i < l: it is m[phi(s_i-1)-phi(s_{i+1}+1)] = 0, since s_i = s_{i+1}+2.
- i = l+j, 1 <= j < l: the short edges give 0 in the same way, the long edge gives phi(y_j-1) >= 0. For j = l the short edges give m phi(s_{2l}-1) = m > 0.
- i = l: needed is m phi(s_l-1) >= m phi(2l+1) + sum_{j=2}^l phi(y_j+1). As y_j+1 <= 3l^2, the right side is at most m(3l)^{p-1}+l(3l^2)^{p-1} = m(3l)^{p-1}+l^p(3l)^{p-1} <= 2m(3l)^{p-1} <= m phi(s_l-1).

So w <= x <= l s+l(l-1)+l(l+1) <= (3*2^{th_p}+5)l^2. QED

*Proof of (b).* phi = phi_q. Let g = floor((q-1) l^{1-(q-p)}). Since 0 < q-p < 1, 1 <= g <= l/4 for l >= l_0. Take slope G for 1 <= i <= l, and s_{l+j} = min(g, l-j) for 1 <= j <= l, y_j = s_{l+1}+...+s_{l+j} <= gl. By comparison the left side of (0) has to be <= 0 off A.
- 0 < i < l: m[phi(G-1)-phi(G+1)] < 0.
- i = l+j, 1 <= j < l: put s = s_{l+j} in [1,g]. Then s_{l+j+1} >= s-1, so the short edges give at most m[phi(s-1)-phi(s)] <= -m(q-1)s^{q-2} <= -m(q-1)g^{q-2}. The long edge gives at most (gl)^{q-1}. For j = 1 there is no long edge and this term is 0. The sum is <= 0 if g l^{q-1} <= (q-1)m, which holds by the choice of g and m >= l^p.
- i = 2l: s_{2l} = 0, so the sum is at most -m+(gl)^{q-1} <= -m+(q-1)m g^{q-2} <= 0.
- i = l: needed is m phi(G-1) <= m phi(g+1)+Sigma, Sigma = sum_{j=2}^l phi(y_j+1). As y_j is nondecreasing and ceil(l/2) <= l-g, y_j >= g ceil(l/2) >= gl/2 for the at least l/2 values l/2 <= j <= l. So Sigma >= (l/2)(gl/2)^{q-1} >= (l/4)(gl/2)^{q-1}. Hence G = 1+((l/4)(gl/2)^{q-1}/m)^{1/(q-1)} is allowed.

With m <= 2l^p, G >= c g l^{1-(p-1)/(q-1)} >= c l^{2-(q-p)-(p-1)/(q-1)} = c l^{1+gamma}, because 1-(p-1)/(q-1) = (q-p)/(q-1). So W_q >= Gl >= c l^{2+gamma}. QED

**Times.** Let T_p(eps), T_p^const(eps) be as in [2]; T^const takes boundary values constant on the boundary.

**Corollary 1.** 1 < p < q < 2, 0 < eps <= 1/2, l >= l_0(p,q).
(i) On G_l with boundary V_0: T_q^const(eps) >= c n^{gamma/(1+p)} T_p^const(eps)/log(2/eps).
(ii) There are graphs with a **single boundary vertex** and T_q(eps) >= c n^{gamma/(2p)} T_p(eps)/log(2/eps), suprema over all starts and all boundary values.
So Question 6.1 has the answer no for 1 < p < q < 2 at accuracy 1/2, in the version with boundary, also for constant boundary values.

*Proof.* (i) [2, Theorem 1]: T_q^const(eps) >= T_q^const(1/2) >= c|I|W_q >= c|I|l^{2+gamma}, and T_p^const(eps) <= C|I|(W_p log(2/eps)+log(2|I|)) <= C|I| l^2 log(2/eps).
(ii) l >= 3. Replace V_0 by one vertex beta (the boundary) and V_1 by m^2 vertices, each joined to beta and to one vertex of V_2, so that each vertex of V_2 has m neighbours in V_1. The rest is as before. A vertex of V_1 has one neighbour on each side and a vertex of V_2 has m on each side, so for functions constant on layers the equations at the layers 1, ..., 2l are the same up to a positive factor. So (a) and (b) hold unchanged.
n = 1+m^2+(2l-1)m <= C l^{2p}. Boundary data on one vertex are constant, so T = T^const. QED

## Theorem 2 (upper bounds for all pairs)

For nonempty proper A let Phi_r(A) be the least constant with sum_x deg(x) h_x^r <= Phi_r(A) E_r(h), E_r(h) = sum_edges |h_x-h_y|^r, for all h >= 0 with h = 0 on A. h = 1_x gives Phi_r(A) >= 1.

**Theorem 2.** For all graphs, all A and p < q, W_q(A) <= C log(en) W_p(A)^a with
a = 1 if p <= 2 <= q;  a = q'/2 if p < q <= 2;  a = 2/p' if 2 <= p < q.

**Step 1.** Phi_p(A) <= C W_p(A)^{p/2} for p <= 2, and Phi_p(A) <= C W_p(A)^{p-1} for p >= 2.
*Proof.* p <= 2: this is the proof of [3, Theorem B(i), 1 < p <= 2]. It uses of h and w only h >= 0, h = 0 on A, and 1 <= w_A <= H off A, so it applies with H = W_p(A) to every such h. If h has zeros off A: R_e is symmetric in the two ends, so orient an edge from an end with h > 0; R_e = 0 if both vanish, and (*) is trivial at h_u = 0.
p >= 2: the discrete Picone inequality (with equality on edges that end in A) and (0) give E_p(h) >= sum_{x not in A} (h_x^p/w_x^{p-1}) sum_y b_xy, and b_xy >= 2^{2-p}, w <= W_p. QED

**Step 2.** Phi_q(A) <= C Phi_p(A)^{q/p} for p < q.
*Proof.* Put X = sum deg h^q and use k = h^{q/p} in the inequality for p. As |k_x-k_y| <= (q/p) max(h_x,h_y)^{q/p-1}|h_x-h_y|, Hoelder gives
X <= Phi_p (q/p)^p sum_edges max(h_x,h_y)^{q-p}|h_x-h_y|^p <= C Phi_p X^{1-p/q} E_q(h)^{p/q}. Solve for X. QED

**Step 3.** W_q(A) <= C log(en) Phi_q(A)^{rho}, rho = 2/q for q >= 2 and rho = 1/(q-1) for q <= 2.
*Proof.* w = w_A^(q), s >= 1, psi(x) = e^{q w_x/s}-1, h = e^{w/s}-1. Both vanish on A. Multiply the second equation of (0) by psi and sum:

    sum_edges L_xy = sum_{x not in A} psi(x) sum_y b_xy,   L_xy = phi_q(w_x-w_y)(psi(x)-psi(y)) >= 0.

For an edge let d = |w_x-w_y|, tau = d/s, and M = e^{q max(w_x,w_y)/s}. Then L = d^{q-1}M(1-e^{-q tau}) >= (1-1/e) d^{q-1} M min(1,tau), and |h_x-h_y|^q <= M min(1,tau)^q <= C s^{1-q} L. So E_q(h) <= C s^{1-q} sum L.
Let X = sum_{x not in A} deg(x) e^{q w_x/s}. Claim: sum L <= C s^{max(q-2,0)/2} X for s >= C.
- q <= 2: b_xy <= 2^{2-q}.
- q > 2: b_xy <= C(1+d^{q-2}), and psi <= M at both ends. Let e > 0 be small. If d <= s, then d^{q-2} <= e d^q/s + (s/e)^{(q-2)/2} (distinguish d^2 >= s/e and d^2 < s/e). If d > s >= 1/e, then d^{q-2} <= d^{q-1}/s <= e d^{q-1}. So psi b <= C e L + C_e s^{(q-2)/2} psi, and for small e the first term is absorbed.

Hence E_q(h) <= C s^{-1/rho} X: for q >= 2 the exponent is 1-q+(q-2)/2 = -q/2, for q <= 2 it is 1-q. Also e^{q w/s} = (1+h)^q <= 2^{q-1}(1+h^q), so X <= C(n^2+Y), Y = sum deg h^q.
The definition of Phi_q gives Y <= C Phi_q s^{-1/rho}(n^2+Y). With s = K Phi_q^rho and K large (s is then as large as needed, as Phi_q >= 1) this gives Y <= n^2. So max h <= n^{2/q} and W_q = s log(1+max h) <= C s log(en). QED

*Theorem 2* follows by inserting: the exponent of W_p is (2/q)(q/p)(p/2) = 1, or (1/(q-1))(q/p)(p/2) = q'/2, or (2/q)(q/p)(p-1) = 2/p'. QED

**Corollary 2.** Let a be as in Theorem 2.
(i) 1/kappa_q <= C log(en) kappa_p^{-a}. For p <= 2 <= q: kappa_p <= C log(en) kappa_q.
(ii) p <= 2 <= q, constant boundary values, 0 < eps <= 1/2: T_q^const(eps) <= C log(en) log(2/eps) T_p^const(eps).
(iii) p <= 2 <= q, no boundary, worst start: T_q(G,1/2) <= C log(en) T_p(G,1/2).

*Proof.* (i) 1/kappa_q <= 2 max_A min(W_q(A),W_q(V\A)) and max_A min(W_p(A),W_p(V\A)) <= 1/kappa_p by [3, Theorem A]. Insert Theorem 2. (ii) [2, Theorem 1] and T_p^const(eps) >= T_p^const(1/2).
(iii) Let c be a generalized median of f for p ([3, Section 1]). Then (f-c)_+ and (f-c)_- vanish on sets with W_p <= 1/kappa_p. By steps 1 and 2, sum deg|f-c|^q <= C kappa_p^{-q/2}(E_q((f-c)_+)+E_q((f-c)_-)) <= C kappa_p^{-q/2}E_q(f). So the constant Phi_q of [3], which takes the infimum over constants c and is written Phi_q* here, is at most C kappa_p^{-q/2}.
The quoted bounds (T4.2), (T4.4) of [3] give T_q(G,1/2) <= C n log(en) (Phi_q*)^{2/q} <= C n log(en)/kappa_p, and T_p(G,1/2) >= c n/kappa_p is (LB) there. QED

## Theorem 3 (no boundary, 1 < p < q < 2)

**Graph D_l.** Two copies of G_l with the layers V_0 identified, layers V_{-2l}, ..., V_{2l}; n = (4l+1)m.

**Theorem 3.** kappa_p(D_l) >= c l^{-2} and kappa_q(D_l) <= C l^{-2-gamma}. So kappa_q <= C n^{-gamma/(1+p)} kappa_p. Hence T_q(D_l,1/2) >= c n l^{2+gamma}.

*Proof.* q: let f = w_{V_0}^(q) on the right, and its mirror image with the opposite sign on the left. The w of D_l is the w of G_l on each side. By symmetry S_q f = 0 = f on V_0, and |S_q f-f| = 1 elsewhere. osc f = 2W_q(G_l). So kappa_q <= 1/(2W_q) <= C l^{-2-gamma}. The time bound is (LB) of [3].
p: by [3, Theorem A], 1/kappa_p <= 2 max_B min(W_p(B),W_p(V\B)). One of B, V\B contains at least m/2 vertices of V_0. As W_p decreases when the set grows, it is enough that W_p(B) <= C l^2 for B in V_0, |B| >= m/2.
Supersolution: 0 on B, x_1+1 on V_0\B, x_{|i|} on V_i, with the increments s_i, i >= 2, of Theorem 1(a) and x_1 = 2+3^{th_p}(s_2+1).
On V_0\B: S_p = x_1, as all neighbours are in V_1 and V_{-1}. On V_i, |i| >= 2, the computation of Theorem 1(a) uses only increments s_i with i >= 2 and is unchanged (l >= 3). On V_1 the left side of (0) is at least
(m/2)phi(x_1-1)-(m/2)2^{p-1}-m phi(s_2+1) >= (m/2)[phi(x_1-1)-3(s_2+1)^{p-1}] >= 0, as s_2 >= 1. The maximum is <= C l^2. QED

## Theorem 4 (no boundary, 1 < p < q < 2: the consensus time)

Here T_p(G,1/2) is the expected number of updates until max - min <= 1/2, from the worst start in [-1,1]^V. The centre of the graph is made heavy, so that it acts as a boundary for p.

**Graph H_l.** Take two copies of the one-vertex-boundary graph of Corollary 1(ii), identify their vertices beta, and attach M = C_* m^2 l^2 leaves to beta (C_* depends on p only, integer, fixed below). V is all vertices, with no boundary.
I' = the 2(m^2+(2l-1)m) vertices that are neither beta nor leaves. n = 1+M+|I'| <= C l^{2p+2}.

**Theorem 4.** Let 1 < p < q < 2 and l >= l_0. Then T_p(H_l,1/2) <= C n l^2 and T_q(H_l,1/2) >= c n l^{2+gamma}. So T_q(H_l,1/2) >= c n^{gamma/(2p+2)} T_p(H_l,1/2).

*Proof, q.* Let f = w_beta^(q) on one copy, -w_beta^(q) on the other, and 0 at beta and the leaves. S_q f = 0 = f at the leaves, and at beta by symmetry. Elsewhere |S_q f-f| = 1. So kappa_q <= 1/(2W_q) <= C l^{-2-gamma} by Corollary 1(ii), and (LB) gives the bound.

*Proof, p.* Let d = deg(beta) = M+2m^2. All other edges number at most C l m^2, so |E| <= 2d for C_* large. An epoch starts with oscillation R and ends when it is <= R/2. The oscillation and E = E_p never increase. At the start E <= |E|R^p <= 2d R^p.

(1) *Energy.* An update of beta by g lowers E by at least (p(p-1)/2) d g^2 R^{p-2}: F(t) = sum_v |t-f_v|^p has F'' >= p(p-1)d R^{p-2} on the range of f because p <= 2, and the new value minimizes F.

(2) *Stage 1: beta and the leaves come close.* Use windows of length K_1 = ceil(4n log n). With probability >= 1/4 all leaves are updated and beta is updated at most N_1 = C log n times (union bound, Markov). Call the window good then.
In a good window either beta moves by more than R/8 in total, and by (1) and Cauchy-Schwarz E drops by at least c d R^p/N_1. This happens at most C N_1 times per epoch.
Or beta moves by at most R/8 in total. Then at the end every leaf holds a value that beta had in the window, so beta and the leaves lie in an interval [a,b] of length <= R/8.

(3) *Stage 2: the drift is small.* If beta and the leaves lie in [a,b], an update of beta lands in [a-g,b+g], g = R(2m^2/M)^{1/(p-1)}. Indeed at x = b+g >= min f the leaves give sum phi(f_v-x) <= -M g^{p-1}, the other 2m^2 neighbours give at most 2m^2 R^{p-1}, and the total is <= 0. The same holds below. Leaves only copy beta. So after N updates of beta the interval has grown by at most Ng on each side.

(4) *Stage 2: the rest follows.* Run K_2 = C_2 n l^2 steps after stage 1. With probability >= 3/4 beta is updated at most N = 4C_2 l^2 times (Markov; K_2 an integer). Choose C_* so large that Ng <= R/16. This is possible as 2(p-1) <= 2, so that (2m^2/M)^{1/(p-1)} = (2/(C_* l^2))^{1/(p-1)} <= (2/C_*)^{1/(p-1)} l^{-2}.
As long as this holds, beta <= b' = b+R/16. By monotonicity of S_p, f on I' stays below the process with the same updates, beta frozen at b', started from max f on I'. This is the process of [2, Theorem 1] on I' with boundary beta and constant boundary value. The values lie in a range of length at most 17R/16, so [2] is used with eps = 1/17.
Its maximal hitting function is that of Theorem 1(a) on each copy, so W_p <= C l^2, and log(2|I'|) <= C l^2. A step hits I' with probability |I'|/n, so the expected number of global steps until it is within R/16 of b' is <= C n(W_p+log(2|I'|)+1) <= C n l^2, with C independent of M.
For C_2 large it is within R/16 at time K_2 with probability >= 7/8 (the distance to the limit never increases). The same holds from below with a' = a-R/16. So with probability >= 1/2 all values lie in [a'-R/16, b'+R/16], of length <= R/8+R/4 < R/2, and the epoch is over.
C_2 is fixed before C_*, so there is no circle.

(5) *Count.* If stage 2 fails, start again with stage 1. The number of stage 2 runs in an epoch has mean <= 2, and the number of good windows is at most C log n plus the number of stage 2 runs. So an epoch lasts at most C n log n * log n+C n l^2 <= C n l^2 steps in expectation, as log n <= C log(2l). From oscillation <= 2 to 1/2 two epochs are enough. QED
