# Periods of parallel chip-firing on directed graphs: proofs

## 0. Model and conventions
The conjectures are those of [1] = arXiv:2407.15889, called the source below. [2] is E. Prisner, Parallel chip firing on digraphs, Complex Systems 8, 1994.
- Simple digraphs; an orientation of G picks one direction per edge. In each round every vertex with at least d(v) = outdeg(v) chips fires **once**, all at the same time. (The source says "exceeds its out-degree" in one sentence; its introduction and its examples use "at least". We use "at least".)
- Period T: the smallest T with c_t = c_{t+T} for all t >= t_0. Round 0 is the first periodic round.
- "We will therefore assume that all graphs are strongly connected ... unless otherwise stated." The source nevertheless treats K_{a,b}, b > a, through the period of an induced K_{a,a}, so its orientations of K_{a,b} need not be strongly connected. Below it is always said whether an orientation is strong.
- tau(n), tau(a,b): "the maximum possible period of a parallel chip-firing game on an orientation of" K_n, respectively K_{a,b} "with a <= b".
- **Conjecture 3.8.** "It holds that tau(n) = Theta((n-1)!)."
- **Conjecture 3.13.** "It holds that tau(a,b) = Theta(a!)." No quantifier on b beyond a <= b.
- **Conjecture 5.1.** "For any directed graph D, the quantity T_c(D) is stable for very large c. That is, there exists some T and c_0 such that T is a possible period of any parallel chip-firing game on D with c chips for all c >= c_0."

Notation. L = Laplacian, L_uu = d(u), L_uw = -1 for u -> w. pi_v = number of spanning arborescences directed to v. By the matrix tree theorem every (n-1)-minor of L is +- some pi_v (delete row v and any column), and pi L = 0. For D strong all pi_v > 0. Put

    g(D) = gcd of all pi_v,   k = pi/g(D) (primitive positive kernel vector),   k*(D) = max_v k_v.

For D not strong, k*(D) in the upper bounds of Sections 1 and 2 means the largest k*(S) over the sink components S, with k* = 1 for a single vertex.

**Lemma 1** (see also [2, Corollary 3.3]). D strong. In a game that does not die out (some vertex keeps firing) the firing counts in a period are m k with an integer m >= 1, and T >= m k* >= k*(D). Every game with more than sum(d(v)-1) chips does not die out.
Proof. Counts f satisfy fL = 0 as chips return, so f = m k; a vertex fires at most once per round. With that many chips some vertex always has d(v). QED

**Lemma 2.** For a prime p: p | g(D) iff the left kernel of L mod p has dimension ("corank") at least 2. (All (n-1)-minors vanish.)

Sources. If a strong orientation of K_{a',b'} is extended to K_{a,b} by new vertices whose edges to the old part all point to the old part, and the new vertices get no chips, they never fire. So the periods of the small orientation occur on the big, non-strong one.

---
## 1. Complete graphs: periods longer than (n-1)! by an exponential factor

**Theorem A.** For every n >= 4 there is a strong tournament on n vertices with g = 1 on which every game that does not die out has

    T >= (n-2)/(n-1)^2 * [ (n/2)^(n-1) + (n/2 - 1)^(n-1) ]        (n even),
    T >= ((n-1)/2)^(n-2) + ((n-3)/2)^(n-2)                          (n odd).

Hence tau(n)/(n-1)! >= c n^(-3/2) (e/2)^n for a constant c > 0, and tau(n) is not O((n-1)!).
On the other side k*(D) <= (n/2)^(n-1) for every tournament D, so **max_D k*(D) is (n/2)^(n-1) up to a factor O(n)**.

Construction. q >= 3 odd, d = (q-1)/2. C_q: vertices Z_q, i -> i+1,...,i+d. For n even take q = n-1 and add x_1 with 0 -> x_1 and x_1 -> all of Z_q \ {0}. For n odd take q = n-2, add x_1 in the same way and then x_2 with x_1 -> x_2 and x_2 -> all of Z_q. Both are strong.

*Step 1: pi of C_q.* All pi_v are equal to N = (1/q) prod (d - S(z)) over z^q = 1, z != 1, S(z) = z + ... + z^d. Write y = z^(d+1); then z = z^(q+1) = y^2, and z -> y permutes the q-th roots of unity other than 1. S = (y - y^2)/(y^2 - 1), so

    d - S = ((d+1) y^2 - y - d)/(y^2 - 1) = ((d+1) y + d)/(y + 1).

Since prod(1+y) = 1 and prod over all y^q = 1 of ((d+1)y + d) = (d+1)^q + d^q (factor q at y = 1),

    N = ((d+1)^q + d^q)/q^2.

N is odd. gcd(N,q) = 1: for p | q, p divides (d+1)+d = q but not d, so the lifting lemma gives v_p((d+1)^q + d^q) = 2 v_p(q).

*Step 2: one vertex has count N.* x_1 is reached only from 0, and x_2 only from x_1 (only from 0). So an arborescence directed to the last vertex is an arborescence of C_q directed to 0 plus forced edges: pi(last) = N. Hence g | N.

*Step 3: no prime p | N divides g.* p is odd and p does not divide q, so x^q - 1 is separable over F_p and L(C_q) is diagonalizable with characters h_i = z^i as eigenvectors. As p | N some z != 1 has d = S(z). Let h_i = z^i: L(C_q) h = 0 and sum h = 0. By Step 1 a root satisfies y = -d/(d+1) (if p | d+1 there is none), so z = y^2 is the only root besides 1, and the left kernel of L(C_q) is K_0 = span(1, (z^-i)).
Let f be a left kernel vector of the whole tournament mod p, and f' its restriction to Z_q.
 - n even. Column x_1: (q-1) f(x_1) = f(0). Columns w != 0 of Z_q: (f' L(C_q))_w = f(x_1). Column 0: (f'L(C_q))_0 = -f(0) = -(q-1) f(x_1). Multiply by h_w and add: 0 = f(x_1)(0 - h_0) - (q-1) f(x_1) h_0 = -q f(x_1). So f(x_1) = 0, f(0) = 0, f' in K_0 with f'_0 = 0: dimension 1.
 - n odd. Let t = f(x_2). Column x_2: f(x_1) = q t. Column x_1: f(0) = q f(x_1) = q^2 t. Columns w != 0: (f'L)_w = (q+1) t; column 0: (f'L)_0 = t - q^2 t. Pairing with h: 0 = -(q+1)t + (1-q^2)t = -q(q+1) t. If p | q+1 = 2(d+1), then p | d+1 and q^2 N = d^q is not 0 mod p, a contradiction. So t = 0 and again the dimension is 1.
By Lemma 2, g = 1.

*Step 4: size.* Let v be in Z_q. n even: an arborescence of C_q to v plus one of the q-1 out-edges of x_1: pi_v >= (q-1) N. n odd: choose an arborescence of C_q to v, one of q out-edges of x_2, and for x_1 either one of q-1 edges into Z_q or the edge to x_2; no cycle arises, as x_2 does not point to x_1. So pi_v >= q * q * N = (d+1)^q + d^q. Insert q and use Lemma 1. With (n-1)! = n!/n and n! <= e sqrt(n) (n/e)^n the ratio for even n is at least (2(n-2)/(e sqrt(n) (n-1)^2)) (e/2)^n, and similarly for odd n.

*Upper bound.* pi_v <= prod_{w != v} d(w) (one out-edge per vertex), the n-1 factors have sum at most n(n-1)/2, so AM-GM gives (n/2)^(n-1). For a non-strong tournament apply this to its sink component. QED

Exact ratios k*/(n-1)! of this family: 0.56 (n=6), 1.03 (n=12), 1.47 (14), 2.18 (16), 3.33 (18).

---
## 2. Conjecture 3.13

### 2.1 The square case
**Theorem B1.** Let A >= 4 be even. There is a strong orientation of K_{A,A} on which every game that does not die out has

    T >= (A-2)^2 / (2 A^2 (A-1)^3) * (A/2)^(2A-1).

For every orientation D of K_{A,A} (any A), k*(D) <= (A^2/(2A-1))^(2A-1) < e (A/2)^(2A-1). So for even A, max_D k*(D) is (A/2)^(2A-1) up to a factor O(A^3), and tau(A,A)/(A!)^2 >= (e/2)^(2A) / poly(A).

Construction. a = A-1 odd, d = A/2 = (a+1)/2. Base B: l_i, r_i (i in Z_a), l_i -> r_(i+j) for 0 <= j < d, and r_k -> l_i for all other pairs. Out-degrees: d for l, d-1 for r. Add x on the r-side and y on the l-side: l_0 -> x, x -> l_i (i != 0), r_0 -> y, y -> r_k (k != 0), x -> y.

*Step 1: pi of B.* For z^a = 1, z != 1, the character block of L(B) is [[d, -S(z)], [S(1/z), d-1]] with S(z) = 1+z+...+z^(d-1) (the complementary sum is -S). With y = z^d, z = y^2: S(z) = 1/(1+y), S(1/z) = y/(1+y), so S(z) + S(1/z) = 1 and

    Delta(z) = d(d-1) + y/(1+y)^2 = (1/4)(a^2 - ((1-y)/(1+y))^2).

prod over y != 1 of (a(1+y) -+ (1-y))/(1+y) = ((a+1)^a + (a-1)^a)/(2a) for both signs, hence prod Delta = (a N_a)^2 with **N_a = (d^a + (d-1)^a)/a^2**, an odd integer prime to a (as in Section 1, now with d + (d-1) = a). The sum of all pi_v is the product of the nonzero eigenvalues, a * prod Delta (trace at z = 1 is d + d-1 = a). Since d pi_l = (d-1) pi_r: pi_l = (d-1) rho, pi_r = d rho, rho = a N_a^2.

*Step 2: pi_y - pi_x = 2(4d^2 - 5d + 2) N_a^2.* Over Q let f be the kernel vector of the whole orientation, with restriction f' to B. The column equations are a f_x = f(l_0), (a-1) f_y = f(r_0) + f_x, and

    f' L(B) = f_x (1_l - (a+1) e_{l_0} + e_{r_0}) + f_y (1_r - a e_{r_0}).        (1)

Let E(f) = d f(l_0) - (d-1) f(r_0); it vanishes on the kernel vector of B. Put sigma = sum over z != 1 of 1/Delta(z). Solving (1) by characters, and replacing S by 1/2 in sums as Delta(z) = Delta(1/z), the solutions U, V for the two right-hand sides have

    E(V) = d a sigma/2,      a E(U) = -1 - d a^2 sigma/2.

From f(l_0) = a f_x and f(r_0) = (a-1) f_y - f_x: f_x E(U) + f_y E(V) = E(f) = (2d^2-1) f_x - 2(d-1)^2 f_y. So f_x e_1 + f_y e_2 = 0 with e_1 = E(U) - (2d^2-1), e_2 = E(V) + 2(d-1)^2, and

    a(e_1 + e_2) = -1 - a(2d^2-1) + 2a(d-1)^2 = -2(4d^2 - 5d + 2).

So (pi_x, pi_y) = lambda (e_2, -e_1). Here lambda = rho: deleting x and eliminating y gives pi_x = (a-1) det(L' + (a/(a-1)) e_{r_0} b^T) with L' = L(B) + e_{l_0} e_{l_0}^T, det L' = pi_{l_0}(B) = (d-1) rho, b = e_{r_0} - 1_r/a. The determinant lemma needs b^T s with L' s = e_{r_0}. Pairing with pi(B) gives s(l_0) = d/(d-1), so L(B) s = e_{r_0} - (d/(d-1)) e_{l_0}, and characters give b^T s = d sigma/(2(d-1)). With a-1 = 2(d-1) this yields pi_x = rho (2(d-1)^2 + a d sigma/2) = rho e_2. Therefore pi_y - pi_x = -rho(e_1+e_2) = 2 rho (4d^2-5d+2)/a = 2(4d^2-5d+2) N_a^2.

*Step 3: no prime p | N_a divides g.* p is odd, prime to a, and Delta(z) = 0 in F_p-bar for some z != 1. As S(z)S(1/z) = y/(1+y)^2 is not 0, p divides neither d nor d-1, hence not a+1 = 2d. Delta(z) = 0 fixes y + 1/y, so the roots are z and 1/z, and these differ (y = 1 would give a^2 = 0, y = -1 is impossible for odd a). The blocks have rank 1 there, and rank 1 at z = 1. So the left and right kernels of L(B) mod p have dimension 3. Right kernel vectors: h(l_i) = alpha z^i, h(r_k) = beta z^k with alpha/beta = S(z)/d, and the same with 1/z; the two ratios (1/(1+y))/d and (y/(1+y))/d differ. Pair (1) with h (sum of h over each side is 0):

    0 = -(a+1) f_x alpha + (f_x - a f_y) beta      for both (alpha, beta).

So (a+1) f_x = 0 and f_x = a f_y, that is f_x = f_y = 0. Then f(l_0) = f(r_0) = 0 and f' is in the left kernel of L(B). On its two non-constant characters f(l_i) = gamma z^i, f(r_k) = delta z^k, gamma/delta = -S(z^(+-1))/d up to exchanging z and 1/z, again two different ratios, so the two conditions are independent and the dimension is 3 - 2 = 1. By Lemma 2, p does not divide g.

*Step 4.* By Steps 2 and 3, g divides 2(4d^2 - 5d + 2) = 2A^2 - 5A + 4 <= 2A^2. For v = r_k, adding one of a-1 edges x -> l_i and one of a-1 edges y -> r_j to an arborescence of B gives pi_v >= (a-1)^2 d rho, and rho >= d^(2a)/a^3. So k* >= (A-2)^2 (A/2)^(2A-1) / (2A^2 (A-1)^3).

*Upper bound.* k* <= prod_{w != v} d(w), 2A-1 factors of sum at most A^2. A non-strong orientation has at most one sink component with more than one vertex, a K_{a',b'} with a',b' <= A. There the bound is (a'b'/(a'+b'-1))^(a'+b'-1); the base is increasing in a' and b' and at least 1, so this is at most the bound for A. QED

For odd A the same order up to polynomial factors follows from the next even number below, by sources (Section 0); these orientations are not strong.

### 2.2 All a <= b

**Theorem B2.** For all 2 <= a <= b there is a strong orientation of K_{a,b} on which every game that does not die out has

    T >= (a-1)! (b-1)!/(b-a)!.

In particular tau(a,a) >= ((a-1)!)^2, and for b > a the bound is larger than for b = a.
Proof. Let x_1,...,x_a be the vertices on one side. On the other side take y_1,...,y_(a-1) and b-a+1 further vertices z. Edges: x_i -> y_i and x_k -> y_i for k >= i+2; y_i -> x_j for j < i and y_i -> x_(i+1); x_k -> z for k >= 2; z -> x_1. Every pair is joined once and d(y_i) = i, d(z) = 1. It is strong: x_i -> y_i -> x_(i+1) leads up, x_a -> z -> x_1 leads back, and every y_i and z has an in- and an out-edge.
Let f > 0 be the kernel vector: d(w) f(w) = sum_{x -> w} f(x). For a vertex w of the second side, a share f(x_k)/d(w) goes from x_k through w to each out-neighbour of w. In equilibrium the flow from {x_1..x_i} to {x_(i+1)..x_a} equals the flow back. Up: only x_i -> y_i -> x_(i+1), since y_m with an out-neighbour above x_i has m >= i, and its only in-neighbour among x_1..x_i is then x_i with m = i. This flow is f(x_i)/i. Down: for k > i, all of x_k's flow through the b-a+1 vertices z and through y_1,...,y_(i-1) with an edge from x_k ends in {x_1..x_i}; here m <= i-1 gives k >= m+2, so all these edges are present, and y_m has all out-neighbours in x_1..x_(m+1). So the flow back is at least (b-a+i) f(x_(i+1)). Hence f(x_i) >= i (b-a+i) f(x_(i+1)) for i = 1..a-1, and f(x_1)/f(x_a) >= (a-1)! (b-1)!/(b-a)!. For the primitive vector f(x_a) >= 1. Use Lemma 1. QED

### 2.3 a fixed, b to infinity
**Theorem B3.** (i) Let m_1,...,m_(a-1) be pairwise coprime positive integers, a >= 2, and b = (a-1)(1 + sum m_i). Some strong orientation of K_{a,b} has k* >= prod m_i.
(ii) So for fixed a >= 2, tau(a,b) >= (1-o(1)) (b/(a-1)^2)^(a-1) as b -> infinity; for a = 2, tau(2,b) >= b-1 for every b >= 2, with strong orientations.
(iii) For all a <= b and every orientation D of K_{a,b}, k*(D) <= a Lambda^a b^(a-1), Lambda = lcm(1,...,a).
So for fixed a the largest k* is of order exactly b^(a-1).

Proof. (i) Put m_a = 1. For each i take (a-1) m_i right vertices y with l_i -> y and y -> l_j for all j != i. Column y: (a-1) f_y = f(l_i). Column l_j: (a-1) m_j f(l_j) = sum_{i != j} m_i f(l_i). So m_i f(l_i) = C for all i. For an integral vector C is a multiple of m_1...m_(a-1), and f(l_a) = C.
(ii) Take m_i = 1 + a!(t+i), t maximal. They are pairwise coprime: a common prime divides a!(i-j), so it is at most a and divides a!, a contradiction. All m_i are b/(a-1)^2 - O_a(1). The bounded number of left-over right vertices become sources. (If b is exactly (a-1)(1 + sum m_i) the orientation is strong.) For a = 2 no left-over occurs: m_1 = b-1.
(iii) D strong: eliminate the right side. f on the left side is the kernel vector of the weighted digraph with weights w(l,l') = sum over y with l -> y -> l' of 1/d(y); the out-weight of l is at most b. Times Lambda the weights are integers, so the tree counts f(l) <= (Lambda b)^(a-1) form an integral kernel vector. Then Lambda f is integral on the right side too, as f(y) = sum_{l -> y} f(l)/d(y) <= a max f. Otherwise pass to the sink component. QED

### 2.4 Readings of Conjecture 3.13
By B2 with strong orientations for all 2 <= a <= b, the order a! does not hold under any of these readings: constants uniform in all a <= b; a >= 2 fixed and b -> infinity with constants that depend on a; a = b -> infinity; b = b(a) any function with b(a) >= a. In the last two cases T/a! >= ((a-1)!)^2/a!, which is unbounded. For even a = b, B1 gives the larger lower bound (a/2)^(2a) up to polynomial factors, which is also the order of the largest k*.
Only the lower bound tau(a,b) = Omega(a!) of the source stays true.

---
## 3. Conjecture 5.1 holds
Let D be strong with n >= 2 vertices, v a vertex with pi_v maximal, r_w = pi_w/pi_v <= 1, Delta the maximum of indegree + outdegree, P = prod_{w != v} d(w). L_v = L without row and column v is invertible, its inverse is nonnegative; let h = 1 L_v^(-1) >= 0, h_v = 0, that is d(w)h_w - sum_{x -> w} h_x = 1 for w != v. Put

    c_0 = ceil( d(v) + sum_{x -> v} (Delta h_x + 1) ) <= Delta n^2 P,      C = n c_0 P.

**Theorem C.** (i) For every c >= c_0 the game with c chips on v and none elsewhere has period exactly k*(D).
(ii) In every game with c >= C chips, v fires in every round from some round on, and the period is a multiple of k*(D).
(iii) So for c >= C the smallest possible period is k*(D), and the whole set P_c of possible periods satisfies P_c subset P_(c+1) and is constant for large c.
(iv) For D strong every game has T <= (3 n^3 Delta^2 P^2)^(n-1).
(v) Every digraph D, strong or not: k*(S), for any sink component S (1 if S is a single vertex), is a possible period for all c >= c_0(S); the smallest possible period and the set P_c are constant for large c.

Proof. Let u_t be the vector of firing counts before round t. u_(t+1) = F(u_t), F(u)_w = u_w + [s_0(w) + sum_{x->w} u_x - d(w) u_w >= d(w)]. **F is monotone** (if u_w < u'_w then F(u)_w <= u_w+1 <= u'_w; if u_w = u'_w the bracket can only grow), F(u+k) = F(u)+k, and F grows with s_0.

(i) Claim: v fires in every round, and e_t(w) = t r_w - u_t(w) satisfies 0 <= e_t(w) <= Delta h_w + 1 for w != v; e_t(v) = 0. Induction on t. *v fires:* it holds c + sum_{x->v} (t r_x - e_t(x)) - d(v) t = c - sum_{x->v} e_t(x) >= d(v) chips. *Lower bound:* if w fires then u_(t+1)(w) <= (1/d(w)) sum_{x->w} u_t(x) <= t r_w; if not, u does not change. *Upper bound:* w holds d(w) e_t(w) - sum_{x->w} e_t(x) chips. If e_t(w) <= Delta h_w, then e_(t+1)(w) <= Delta h_w + r_w <= Delta h_w + 1. If e_t(w) > Delta h_w, then w holds more than Delta(d(w)h_w - sum_{x->w} h_x) - indeg(w) = Delta - indeg(w) >= d(w) chips, so it fires and e does not grow.
Now u_(k*) <= k by the lower bound, with u_0 = 0. So y_j = F^(j k*)(0) - j k is nonincreasing in j, and bounded below by the upper bound on e. It is constant from some j on, so the period divides k*. Since v always fires, T = m k_v = m k*. So T = k*.
Bound on c_0: (L_v^(-1))_(yx) = (number of spanning forests with roots v, x and y in the tree of x)/pi_v <= P. So h_x <= (n-1)P and c_0 <= Delta(1 + (n-1)^2 P) <= Delta n^2 P.

(ii) Some vertex y has at least c_0 P chips. Take a path from y to v with distinct vertices; fire y, then the next vertex, and so on, each as often as its chips from this supply allow. By iterated floors v gets at least c_0 chips. This sequential legal firing vector s, of length j, satisfies s <= F^j(0) by monotonicity, and after it v holds at least c_0 chips. So u_(j+t)(v) >= s(v) + t by (i) and monotonicity in the chips. So v misses at most j rounds in all, hence none in the periodic part. T = m k_v.

(iv), bounded range. Let c >= C and consider the periodic part. In any window of j <= T rounds, w fires U_j(w) >= j r_w - E_w times, E_w = Delta h_w + 1 (E_v = 0): compare with the game where v always fires and the others start empty. The remaining T-j rounds give the same bound and the total is T r_w, so U_j(w) <= j r_w + E_w. So the chips of w change by at most B_w = d(w)E_w + sum_{x->w} E_x in any window. Each w that does not always fire has at some time fewer than d(w) chips; from each w that always fires remove a constant number of chips, so that its minimum is d(w), which changes no firing. Then each w takes at most d(w)+B_w+1 <= 3 Delta^2 n P values, and the total is constant, so T <= (3 Delta^2 n P)^(n-1). For c < C there are at most C^(n-1) configurations, and C <= Delta n^3 P^2.

(iii) (That a game with period k* stays possible when a chip is added is also in [2, Corollary 3.3].) The smallest period is k* by (i), (ii). Adding a chip to v in the periodic part of a game with c >= C changes no firing, so P_c subset P_(c+1). By (iv) all P_c lie in one finite set.

(v) Vertices outside sink components stop firing (fL = 0 forces f = 0 there), and the sink components then evolve independently. All chips on the vertex v of S: the other vertices never receive a chip, so (i) applies. For a single vertex S put c_0(S) = C(S) = 1. Vertices outside the sink components hold fewer than d(w) chips once they have stopped. So for c >= sum(d(w)-1) + sum_S C(S) some sink component S has at least C(S) chips from some round on, so the period, an lcm over sink components, is at least k*(S) >= min over S; this minimum is attained. Adding a chip to S as in (iii) gives P_c subset P_(c+1), and the periods are bounded by the product of the bounds (iv) over the sink components. QED

Readings of Conjecture 5.1: "some T is a possible period for all c >= c_0": proved, T = k*. "T_c(D) = smallest possible period" or "largest possible period" or "set of possible periods" is eventually constant: proved. The reading "every game with c >= c_0 chips has the same period T" does not hold for non-strong D (two sink components with different k*) and **open** for strong D; there we prove that k* divides every period.

**Corollary.** tau(n) <= n^((2+o(1)) n^2), from (iv) with Delta = n-1, P <= (n/2)^(n-1). In the same way tau(a,b) is finite, with the explicit bound (iv) for N = a+b vertices.

---
## 4. Open
- The true order of tau(n). Proved: c (n/2)^(n-1)/n <= tau(n) <= n^((2+o(1))n^2). For games with at least C chips the smallest period is at most (n/2)^(n-1), but games with few chips can be longer than k*: over all configurations with at most 15 (n=4) or 16 (n=5) chips the longest periods are 7 (k* = 4) and 24 (k* = 19).
- Whether for strong D and many chips every period equals k*. No exception in 4743 random strong digraphs on 3 to 7 vertices, 6 starts each, 300n chips.
- tau(a,b) for b = C a, C > 1, near the product bound: our lower bound there is B2. In B3 the constants depend on a.

## 5. Checks
`check.py` (exact, 30 s; uses `lib.py`, `explore_lib.py`): Theorem A for n = 4..25 (pi, g = 1, both bounds; simulation for n <= 7); B1 for A = 4..16 (pi of the base, the identity for pi_y - pi_x, g | 2A^2-5A+4, bounds); B2 for 2 <= a <= b <= 9; B3(i) for seven weight vectors; the formulas pi_x = rho e_2, pi_y = -rho e_1 to 9 digits; B3(iii) on random orientations; Theorem C(i) on more than 15000 random strong digraphs with 2 to 6 vertices, with c = c_0. Theorem C(ii), (iv), (v) are not covered by the script.
