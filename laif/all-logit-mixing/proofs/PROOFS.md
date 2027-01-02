# All-logit against one-logit on graphical coordination games

## 0. Setting

G = (V,E) connected, n = |V| >= 2, m = |E|. Strategies 0, 1. Payoffs of the source, with
D0 = a-d > 0 and D1 = b-c > 0. By symmetry let D1 >= D0 (1 is risk dominant if D1 > D0).
"Zero field" means D0 = D1; then time is scaled so that D0 = D1 = 1 (replace beta by beta D0).
Edge cost k(1,1) = 0, k(0,0) = D1-D0, k(0,1) = k(1,0) = D1. It has the same differences in the player's
own strategy as minus the payoff, so both dynamics are unchanged if the payoff is replaced by -k. Put

- H(x) = sum over edges uv of k(x_u,x_v). One-logit: reversible, pi_1 = e^{-beta H}/Z_1. In zero field H(x) is the cut size.
- K(x,y) = sum over edges uv of k(y_u,x_v) + k(y_v,x_u). All-logit: P(x,y) = e^{-beta K(x,y)}/T(x), T(x) = sum_y e^{-beta K(x,y)}.
  K is symmetric, so the chain is reversible with pi_a = T/Z_a, Z_a = sum_{x,y} e^{-beta K(x,y)} <= 4^n.

H >= 0 = H(1), K >= 0 = K(1,1), where 1 is the all-1 profile and 0 the all-0 profile. E(x) := min_y K(x,y).

**Time unit.** t_one, t_all count steps: one step of one-logit updates one uniform player, one step of all-logit
updates all. One-logit "in rounds" is t_one/n. t_one = 1/(1-lambda_2) (the spectrum of one-logit is nonnegative).
For all-logit, t_all = 1/(1-max(lambda_2,-lambda_min)) is the absolute relaxation time and t'_all = 1/(1-lambda_2) <= t_all.
tmix is at distance 1/4. Standard: (t-1) ln 2 <= tmix <= 1 + t ln(4/pi_min).

**Barriers.** h_1(x,y) = min over single-flip paths of the maximal H; h_a(x,y) = min over walks of the maximal K of a step.
Gamma_one = max_{x != 1} [h_1(x,1) - H(x)], Gamma_all = max_{x != 1} [h_a(x,1) - E(x)].
(As 1 is a ground state, this equals the usual max_{x,y} [h(x,y) - energy(x) - energy(y)] + min energy.)

## 1. Statements

**Theorem 1 (barriers, all D1 >= D0 > 0, all connected G).** Gamma_one <= Gamma_all <= 2 Gamma_one.
If G is bipartite, Gamma_all = Gamma_one.
- The converse is false: the triangle in zero field has Gamma_one = Gamma_all = 2 and is not bipartite.
- The constant 2 is attained, not only approached. For k >= 2 even let F_k be k triangles sharing one vertex
  (F_2 is the bowtie, 5 vertices). In zero field Gamma_one(F_k) = k and Gamma_all(F_k) = 2k.

**Theorem 2 (zero field).** Gamma_one = cutwidth(G) and Gamma_all = cutwidth(G x K_2), where G x K_2 is the bipartite double cover.

**Theorem 3 (all beta >= 0).**
(a) 2^{-n} e^{beta Gamma_one} <= t_one <= 2n 4^n e^{beta Gamma_one};
    2 * 4^{-n} e^{beta Gamma_all} <= t'_all <= t_all <= 8^n e^{beta Gamma_all}.
(b) t_one/(n 16^n) <= t_all <= 32^n t_one^2.
(c) tmix_all <= 1 + M 32^n (1 + tmix_one/ln 2)^2 with M = ln(4^{n+1}) + 2 beta D1 m.
(d) Zero field: t_one <= 2n^2 Z_1 e^{beta Gamma_one} and t_all <= 2(2n+1)^2 Z_a e^{beta Gamma_all}, with Z_1 <= 2^n, Z_a <= 4^n.
    Hence t_one/(n^2 8^n) <= t_all <= 2(2n+1)^2 16^n t_one^2.

The exponent 2 cannot be lowered: for F_k, k even, t_all >= c_n t_one^2 for all beta, with c_n = 2*4^{-n}/(2n 4^n)^2.
In particular (1/beta) ln t -> Gamma for both chains, and the same for tmix.

**Theorem 4 (all beta, polynomial factor, D1 >= D0 > 0).** Let t_one(G x K_2) be the relaxation time of one-logit on the
double cover (2n players, in steps). Then t_one(G x K_2)/(2n) <= t_all(G) <= t_one(G x K_2)/2.
If G is bipartite: **t_one(G)/n <= t_all(G) <= t_one(G)**.

**Theorem 5 (complete graph, zero field).** Gamma_one = floor(n^2/4), Gamma_all = ceil((n-1)^2/2), with difference
floor((n-2)^2/4). So for all n >= 2, beta >= 0
- 2^{-n} e^{beta floor(n^2/4)} <= t_one <= 2n^2 2^n e^{beta floor(n^2/4)},
- 2*4^{-n} e^{beta ceil((n-1)^2/2)} <= t_all <= 2(2n+1)^2 4^n e^{beta ceil((n-1)^2/2)},
- t_all/t_one >= e^{beta floor((n-2)^2/4)} / (n^2 8^n).

**Answer to the question of the source.** No in general: on K_n with n >= 4, all-logit is slower by a factor exponential in
beta n^2, as soon as beta n exceeds a constant (45 is enough, and about 4 ln 8 for large n), even with one all-logit round counted as one step and one
single update also counted as one step. The same holds for tmix, since tmix_one <= 1 + t_one(ln(2^{n+2}) + beta n^2/4).
On bipartite graphs the relaxation time of all-logit is at most that of one-logit, both in steps; for tmix this holds up to the factor ln(4/pi_min).
For a fixed graph the growth rate in beta is at most doubled, and the factor 2 is needed. For fixed beta and growing graphs the relation is different, see Theorem 6.
Curie-Weiss units of the source: a-d = 2, so beta here is twice the source's beta. The source's own Theorem A.5,
Omega(e^{beta n(n-2)}/4^n) in its units, already has the larger exponent; what is missing there is the matching
comparison with one-logit.

## 2. Three facts

**F1 (submodularity).** k(0,1)+k(1,0) > k(0,0)+k(1,1), so H and K are submodular (meets and joins coordinatewise):
K(x or x', y or y') + K(x and x', y and y') <= K(x,y) + K(x',y'), and likewise for H.

**F2 (projection).** K(x,x) = 2H(x), and with a = x and y, b = x or y: **H(a) + H(b) <= K(x,y)**.
Proof: F1 for (x,y) and (y,x), with K(x,y) = K(y,x), gives K(a,a)+K(b,b) <= 2K(x,y).

**F3.** If p, p' differ in exactly one vertex u, then K(p,p') = H(p)+H(p').
Proof: edges not at u contribute 2k to both sides. An edge uv gives k(p'_u,p_v)+k(p'_v,p_u) = k(p'_u,p'_v)+k(p_u,p_v).

**Double cover.** K(x,y) is the energy H of the profile (x,y) on G x K_2 (x on one side, y on the other, edges (u,0)(v,1)
for uv in E). A single-flip path of pairs (x_t,y_t) gives an all-logit walk using only steps {x_t,y_t}: consecutive
pairs share a coordinate; in a run of pairs sharing one coordinate keep the first and the last. So the height does not increase.
Conversely a walk w_0,w_1,w_2,... gives the pairs (w_0,w_1),(w_2,w_1),(w_2,w_3),...; between two of them one
coordinate changes while the other is fixed, and then K is a sum of separate terms of the changed vertices. Flip first the
vertices that lower K, then the others: the height stays at most the maximum of the two ends. Call this (*).

## 3. Theorem 1, lower inequality

Let g = Gamma_one > 0 be attained at x; let S be the single-flip component of x in {H < H(x)+g}. Then 1 is not in S.
No x' in S has H(x') < H(x): otherwise h_1(x',1) >= H(x)+g > H(x')+g. So H >= H(x) on S, and every profile outside S
adjacent to S has H >= H(x)+g.

Take an optimal walk x = w_0, w_1, ..., 1, with heights <= E(x)+Gamma_all. By (*) it gives a single-flip path of pairs from
(x,w_1), which we extend to start at (x,x) and to end at (1,1); by (*) the heights stay <= max(2H(x), E(x)+Gamma_all)
<= 2H(x)+Gamma_all, because E(x) <= K(x,x) = 2H(x) and K(1,1) = 0. Let a_t = x_t and y_t, b_t = x_t or y_t. Each flip changes
exactly one of a_t, b_t, by one vertex. Both start at x in S and end at 1 outside S. When the first of them leaves S, it
has H >= H(x)+g and the other, still in S, has H >= H(x). By F2, 2H(x)+g <= H(a_t)+H(b_t) <= K(x_t,y_t) <= 2H(x)+Gamma_all. QED

## 4. Theorem 1, upper inequality

Write g = Gamma_one. Profiles are identified with the sets of their ones.

**Lemma M (monotone paths).** Let a be a profile, and among the minimizers of H over the subsets of a let c be one that is minimal
under inclusion. Then there is a path c = z_0, z_1, ..., z_r = 1 (V) in which every step adds one vertex, and H(z_s) <= h_1(c,1).

Proof (the argument known for cutwidth). Consider all sequences X_0 = c, ..., X_r = V with |X_{i+1} \ X_i| <= 1 and
H(X_i) <= h_1(c,1); single-flip paths are examples. Take one with sum_i (H(X_i)+1) minimal, and among these with sum_i |X_i| minimal.
- |X_{i+1} \ X_i| = 1: otherwise X_{i+1} is a subset of X_i; then delete X_i if i >= 1, and if i = 0, X_1 is a subset of c,
  so delete X_1 (X_2 \ c is contained in X_2 \ X_1). Both lower the first sum. (If X_1 = V, then c = V and the path is trivial.)
- H(X_i or X_{i+1}) >= H(X_{i+1}): otherwise replace X_{i+1} by the union (for X_{i+1} = V they are equal).
- So by F1 H(X_i and X_{i+1}) <= H(X_i). Replacing X_i, i >= 1, by this intersection is allowed and does not raise the first sum,
  so minimality of the second gives X_i subset of X_{i+1}. For i = 0 the intersection is a subset of c with H <= H(c), so it equals c
  by the choice of c. QED

**Claim.** For each pair W = (x,y) != (1,1) there is a single-flip path of pairs from W to (1,1) with K <= K(W)+2g.
With y a minimizer of K(x,.) and the double cover remark, the claim gives h_a(x,1) <= E(x)+2g, which is the theorem.

Induction on the value K(W) (finitely many values): it suffices to reach (1,1), or some W' with K(W') < K(W), at height <= K(W)+2g.
Let a = x and y, b = x or y. Take c and z_0, ..., z_r from Lemma M for this a, so H(z_s) <= H(c)+g, and H >= H(c) on subsets of a.
For a pair P = (p,q) let W v P = (x or p, y or q). By F1, K(W v P) <= K(W) + K(P) - K(x and p, y and q), and the last term is
bounded by F2.

If p = q: K(P) = 2H(p), and K(x and p, y and p) >= H(a and p) + H(b and p).
If q and p differ in one vertex v, let p- be the smaller one. K(P) = H(p)+H(q) by F3. The meet of (x and p) and (y and q) is
a and p-, and their join is b and p, or b and q. So in both cases, with {p1,p2} = {p,q},

(1) K(W v P) <= K(W) + [H(p1) - H(a and p-)] + [H(p2) - H(b and p2)].

Let t be the first index with H(b and z_t) < H(c), if there is one.

*No such t.* All brackets with p, q among the z_s are <= (H(c)+g) - H(c) = g. So W v (z_s,z_s), with the intermediate pairs
W v (z_s,z_{s+1}), is a path from W (c is a subset of a) to (1,1) with K <= K(W)+2g.

*t exists.* Then t >= 1, since b and c = c. Let d = b and z_t, so H(d) < H(c), and c is a subset of d. Let u_s = z_s or d for 0 <= s <= t-1.
As the path increases, z_s and d = z_s and b. F1 for z_s and d gives

(2) H(u_s) <= H(z_s) + H(d) - H(z_s and b) < H(z_s) <= H(c)+g.

F1 for z_s and (b and u_s), with union u_s and intersection z_s and b, gives

(3) H(u_s) - H(b and u_s) <= H(z_s) - H(z_s and b) <= g.

The vertex added from z_{t-1} to z_t lies in b (b and z changes there), hence in d, so u_{t-1} = z_t. Now go
W = W v (z_0,z_0) -> ... -> W v (z_{t-1},z_{t-1}) -> W v (z_t,z_t) = W v (u_{t-1},u_{t-1}) -> ... -> W v (u_0,u_0) = W v (d,d),
with the intermediate pairs as before. In (1) each first bracket is <= g, because H(p1) <= H(c)+g (for the u_s by (2)) and
a and p- is a subset of a. Each second bracket is <= g: for z_s, s < t, by the choice of t, and for u_s by (3). So K <= K(W)+2g on this path.
At its end W' = W v (d,d), K(W') <= K(W) + 2H(d) - H(a and d) - H(d) <= K(W) + H(d) - H(c) < K(W). QED

## 5. Bipartite graphs, and sharpness

**Bipartite.** Let V = A + B. Then G x K_2 is two disjoint copies of G, and K(x,y) = H(p)+H(q) with p = (x_A,y_B), q = (y_A,x_B).
Given (x,y), move p to 1 at height H(p)+Gamma_one with q fixed, then q to 1 with H(1) = 0 in the first copy. The height is
<= K(x,y)+Gamma_one, so Gamma_all <= Gamma_one. With section 3, equality.

**F_k, k even, zero field.** Let v be the common vertex. The order (k/2 triangles' pairs, v, the other pairs) has cuts
at most k: inside the j-th pair, j <= k/2, the cut is 2j, after it also 2j, and the second half is symmetric. So h_1(0,1) <= k. Conversely, on a
path from 0 to 1 take a step at which v flips. A triangle has cut 2 unless its three values agree, and they
cannot agree both before and after the flip. So the two cuts add up to at least 2k, and one of them is >= k. Hence h_1(0,1) = k. In F_k x K_2 the two copies (v,0), (v,1) are joined by 2k edge-disjoint paths
(each triangle gives a hexagon through both). On a path of pairs from (0,0) to (1,1) there is a moment at which the two copies of v
have different values, and then each of the 2k paths contains a cut edge: K >= 2k. So h_a(0,1) >= 2k. By section 6, Gamma_one = h_1(0,1) = k and
Gamma_all = h_a(0,1) >= 2k, and Theorem 1 gives equality. QED

For the triangle: Gamma_one = Gamma_all = 2 by Theorem 5.

## 6. Theorem 2 (zero field)

Now H(0) = 0 = min H. Let 0 = z_0, ..., z_r = 1 be a path of height h_1(0,1). For every x, x or z_t is a path from x to 1, and by F1
H(x or z_t) <= H(x)+H(z_t)-H(x and z_t) <= H(x)+h_1(0,1). So Gamma_one = h_1(0,1). In the same way, for pairs of height
h_a(0,1) from (0,0) to (1,1) and W = (x,y) with K(x,y) = E(x), K(W v Z_t) <= E(x)+h_a(0,1), so Gamma_all = h_a(0,1), which is the
barrier between all-0 and all-1 on G x K_2 by (*). On any graph, connected or not, Lemma M with a = c = 0 gives
a monotone optimal path between all-0 and all-1, that is, a linear order of the vertices whose largest cut is the barrier. This is the cutwidth. QED

For zero field this gives short proofs of both inequalities of Theorem 1: a_t = x_t and y_t is a path from 0 to 1 with H(a_t) <= K(x_t,y_t) by F2,
and K(z_t,z_{t+1}) = H(z_t)+H(z_{t+1}) <= 2 Gamma_one by F3.

## 7. Theorem 3

Write w(x,y) = e^{-beta K(x,y)}, Q_a = w/Z_a. For one-logit, Q_1(x,x') = 1/(n Z_1 (e^{beta H(x)}+e^{beta H(x')})), which lies between
e^{-beta max(H(x),H(x'))}/(2nZ_1) and e^{-beta max(H(x),H(x'))}/(nZ_1). Dirichlet form: D(f) = sum over unordered edges of Q (f(x)-f(y))^2.

**Lower bounds.** For a set S, 1-lambda_2 <= Q(S,S^c)/(pi(S)pi(S^c)) <= 2Q(S,S^c)/min(pi(S),pi(S^c)).
One-logit: let x attain Gamma_one, S its component in {H < H(x)+Gamma_one}. Then 1 is in S^c, H(1) = 0, so min(pi(S),pi(S^c)) >= e^{-beta H(x)}/Z_1.
There are at most n2^{n-1} edges out of S, each with max H >= H(x)+Gamma_one. So 1-lambda_2 <= 2^n e^{-beta Gamma_one}.
All-logit: let x attain Gamma_all, S the set reachable from x by steps with K < E(x)+Gamma_all. T(x) >= e^{-beta E(x)}, T(1) >= 1, and at most
|S||S^c| <= 4^{n-1} ordered pairs leave S, each with K >= E(x)+Gamma_all. So 1-lambda_2 <= 2*4^{n-1}e^{-beta Gamma_all}.

**Upper bounds in (a).** Var(f) <= sum_x pi(x)(f(x)-f(1))^2. Join x to 1 by an optimal simple path, of length <= 2^n. By Cauchy-Schwarz
Var(f) <= 2^n max_e [sum_{x: e on path} pi(x)/Q(e)] D(f).
One-logit: pi(x) = e^{-beta H(x)}/Z_1 <= 2n e^{beta Gamma_one} Q_1(e), so t_one <= 2n 4^n e^{beta Gamma_one}.
All-logit: pi(x) <= 2^n e^{-beta E(x)}/Z_a <= 2^n e^{beta Gamma_all} Q_a(e), so t'_all <= 8^n e^{beta Gamma_all}.
Smallest eigenvalue: <(I+P)f,f> = (1/2) sum over ordered (x,y) of Q_a(x,y)(f(x)+f(y))^2. Along the path x = w_0, ..., w_r = 1, r <= 2^n-1,
f(x) = sum_{i<r} (-1)^i (f(w_i)+f(w_{i+1})) + (-1)^r (1/2)(f(1)+f(1)), which uses the loop at 1, with Q_a(1,1) = 1/Z_a. These are at most 2^n terms, so as before
sum_x pi(x)f(x)^2 <= 8^n e^{beta Gamma_all} <(I+P)f,f>. Hence 1+lambda_min >= 8^{-n}e^{-beta Gamma_all}.

**(b), (c).** (b) combines (a) with Theorem 1: t_all <= 8^n e^{2 beta Gamma_one} <= 8^n (2^n t_one)^2, and
t_all >= 2*4^{-n}e^{beta Gamma_one} >= 2*4^{-n} t_one/(2n4^n). For (c): E(x) is at most the mean of K(x,y) over uniform y, which is <= 2 D1 m, so
pi_a(x) >= e^{-2 beta D1 m}/4^n; insert this and t_one <= 1+tmix_one/ln 2. For F_k: t_all >= 2*4^{-n}e^{2 beta Gamma_one} and (a).

**(d), one-logit.** Let z_0, ..., z_n be the monotone path of section 6 and join x to 1 by x or z_s. An edge e of this path that is not a loop
flips the vertex number s, so e determines s. Let r in {s-1,s} be the index where H(x or z_r) is the maximum over e. By F1,
e^{-beta H(x)} <= e^{beta Gamma_one} e^{-beta H(x or z_r)} e^{-beta H(x and z_r)}, and e with x and z_r determines x. Summing over x,
sum_{x: e on path} pi(x) <= e^{beta Gamma_one} Z_1 e^{-beta max}/Z_1 <= 2n Z_1 e^{beta Gamma_one} Q_1(e). The length is <= n. So t_one <= 2n^2 Z_1 e^{beta Gamma_one}.

**(d), all-logit.** Let Z_0, ..., Z_{2n} be a monotone path of pairs from (0,0) to (1,1) with K(Z_s) <= Gamma_all. For a pair W = (x,y) the
edges {W v Z_s}, s = 0..2n, contain a walk from x to 1 (section 2), and each s is used at most once. Write
pi_a(x) = sum_y w(x,y)/Z_a and use for the mass w(x,y)/Z_a this walk. By F1, w(W) <= e^{beta Gamma_all} w(W v Z_s) w(W and Z_s), and for
fixed s the two pairs on the right determine W. So for fixed s the mass sent through an ordered pair e is <= e^{beta Gamma_all} Z_a Q_a(e).
With at most 2n+1 terms in each walk, and 2n+1 values of s,
Var(f) <= (2n+1)^2 e^{beta Gamma_all} Z_a * sum over ordered pairs of Q_a(e)(f(x)-f(y))^2 = 2(2n+1)^2 Z_a e^{beta Gamma_all} D(f).
For lambda_min use the alternating sum and the loop at 1, which is the term s = 2n with coefficient 1/2; the same bound holds
with f(x)+f(y). The consequences follow as in (b), with Z_1 <= 2^n, Z_a <= 4^n. QED

## 8. Theorem 4

Let nu(x,y) = w(x,y)/Z_a. It is the Gibbs measure of one-logit on G x K_2, and both marginals are pi_a. Let E_A, E_B be the conditional
expectations in L^2(nu) given y and given x (resampling one side). For a function f of x, E[f(x) | y] = (Pf)(y). So on mean-zero functions
||E_A E_B|| = ||P|| = c := 1 - 1/t_all, and for two projections that are not zero on these functions, as here, the norm of E_A + E_B is 1+c. So the smallest value of
(I-E_A)+(I-E_B) on mean-zero functions is 1-c = 1/t_all.
Let P_i be the projection that resamples player i of G x K_2. For i in one side the P_i commute and their product is E_A (or E_B), so
I-E_A <= sum_{i in A}(I-P_i) <= n(I-E_A). One-logit on G x K_2 is (1/(2n)) sum_i P_i. Hence its gap g satisfies
1/t_all <= 2n g <= n/t_all, which is the statement with t_one(G x K_2) = 1/g.
If G is bipartite, G x K_2 is two disjoint copies of G, each updated with probability 1/2 per step, so t_one(G x K_2) = 2 t_one(G). QED

## 9. Theorem 5 (zero field)

Gamma_one: the cut of a set of size i is i(n-i), all sizes occur on a path from 0 to 1, so h_1(0,1) = max_i i(n-i) = floor(n^2/4).

Gamma_all = h_a(0,1) on K_n x K_2. For |x| = i, |y| = j, s = i+j, counting ordered pairs u != v with x_u != y_v,
K(x,y) = i(n-j)+(n-i)j - |x symmetric difference y| >= ns - 2ij - s.
*Lower bound.* A single-flip path of pairs passes s = n-1. There K >= (n-1)^2 - 2ij >= (n-1)^2 - 2 floor((n-1)^2/4) = ceil((n-1)^2/2).
*Upper bound.* Add ones alternately to x and y on disjoint supports until s = n. Then K = phi(s) := (n-1)s - 2 floor(s^2/4), and
phi(s+1)-phi(s) = n-1-2 floor((s+1)/2) is >= 0 for s <= n-2 and <= 0 for s = n-1. So the maximum is phi(n-1) = ceil((n-1)^2/2).
At s = n the pair is (C, complement of C). For the second half take such a path ending at (complement of C, C) (exchange the roles of
x and y), and run its global complement backwards: it goes from (C, complement of C) to (1,1), and K is invariant under the global flip.

Difference: n even n^2/2-n+1-n^2/4 = (n-2)^2/4; n odd (n-1)^2/2-(n^2-1)/4 = (n-1)(n-3)/4 = floor((n-2)^2/4).
The bounds on t are Theorem 3(a),(d). QED

## 9a. Theorem 6 (fixed beta, bounded degree, zero field)

**Theorem 6.** For every beta > 0 there are constants D, A and c > 0 and connected graphs G with n -> infinity vertices and degrees at most D such that

  t_one(G) <= A n  and  t_all(G) >= e^{c n}.

So for no beta > 0 and no finite p does a bound t_all(G) <= C n^k t_one(G)^p hold for all connected G. The same is true for the mixing times, since
tmix_one <= 1 + t_one ln(4/pi_min) = O(n^2) and tmix_all >= (t_all - 1) ln 2. At fixed beta and bounded degree the order e^{O(n)} is the largest possible, by Theorem 3(d).
The degree bound D has to depend on beta: if D tanh(beta/2) < 1, a changed neighbour moves the law of a resampled vertex by at most tanh(beta/2), so both chains
contract in the Hamming distance, and t_all is bounded.

In this section s = +-1 stands for the strategies, and pi_F(s) ~ exp((beta/2) sum_{uv in E(F)} s_u s_v) on a graph F. Put t = tanh(beta/2).

**Idea.** Hubs are coupled along paths, and triangles hang on every hub. The triangles have no effect on the law of the hubs in G. In the double cover they join the two copies
of each hub and lock them together, and locked pairs see twice the coupling. Between the two critical couplings one-logit is fast and all-logit is slow.

### Construction
Let l be odd, theta = t^l, K = artanh(theta), and let d = ceil(1/theta)-1 be the largest integer with d theta < 1. Let H be a connected simple d-regular graph on N vertices
all of whose adjacency eigenvalues, except one simple eigenvalue d, have modulus at most lambda = 2 sqrt(d-1)+1. For d >= 3 such graphs exist for infinitely many N: a union of d/2 random permutations (d even) or of d random perfect matchings (d odd, N even) has this
eigenvalue property with probability tending to 1 [F]. It is a simple graph with probability bounded away from 0, so both hold together for large N, and if lambda < d, which the condition K(d-lambda) > ln 2 below ensures, then d is a simple eigenvalue and H is connected. Apart from standard tools this is the only result used from outside. As l -> infinity, theta -> 0, d theta -> 1 and lambda/d -> 0, so
K(d-lambda) -> 1 > ln 2. Fix l with d >= 3 and K(d-lambda) > ln 2. Then fix M such that with J = 2M artanh(t^3)

(1) R := 2(1+e^{-2J}) e^{-K(d-lambda)} < 1.

G: the vertices of H (hubs); each edge of H is replaced by a path with l edges; M triangles are hung on each hub u (two new vertices a, b and the edges ua, ub, ab).
G is connected with degrees at most D = d+2M, and n = N(1+2M+d(l-1)/2).

### t_all(G) >= e^{cn}
Let x be distributed as pi_a and let y be the next state. The law of (x,y) is proportional to e^{-beta K(x,y)}, the Ising model on G x K_2 with x on one side and y on the other.
Let s and s' be the restrictions of x and y to the hubs, and sum out all other vertices of G x K_2. A path with l edges between u and w in H lifts, as l is odd, to one
path from (u,0) to (w,1) and one from (u,1) to (w,0). Summing out the interior of a path with l edges gives the coupling K between its ends, since tanh K = t^l. A
triangle at u lifts to a hexagon through (u,0) and (u,1), that is, two paths with 3 edges between them, each with coupling artanh(t^3). So with A_H the adjacency matrix
of H, the law of (s,s') is proportional to

  W(s,s') = exp(J s.s' + K s^T A_H s').

Write m(s) for the mean of s. Splitting s and s' into their means and the parts orthogonal to the constants, s^T A_H s' <= d N m(s) m(s') + lambda N. If m(s) m(s') <= 0,
this is at most lambda N. The sum of e^{J s.s'} over all s, s' is (2e^J+2e^{-J})^N, and the normalising sum is at least W(+,+) = e^{(J+Kd)N}. Hence

(2) P(m(s) m(s') <= 0) <= R^N.

Let S be the set of states x with m(s) >= 0. The flow of all-logit from S to its complement is at most R^N by (2). Also pi_a(m(s) = 0) <= R^N, so by the global flip
pi_a(S) >= 1/2 and pi_a(S^c) >= (1-R^N)/2. So 1-lambda_2 <= 4R^N/(1-R^N), and t_all(G) >= R^{-N}(1-R^N)/4. As N is proportional to n, this is at least e^{cn} for
a suitable c > 0 and large n. QED

### t_one(G) <= A n
**Hub marginal.** In the Ising model on G a triangle at u contributes a factor that does not depend on s_u, by the global flip of the triangle. So the law mu of the hubs is the Ising model on H with
the coupling K: mu(s) ~ exp(K sum_{uw in E(H)} s_u s_w).

**Dobrushin.** In mu, flipping s_w changes the conditional probability of s_u = + by at most sup_h (1/2)|tanh(h+K)-tanh(h-K)| = tanh K = theta for neighbours u, w. The row and
column sums are at most alpha = d theta < 1. Under the usual coupling (same vertex, optimal coupling of the new spins) the expected Hamming distance contracts by 1-(1-alpha)/N per
step, so the heat-bath chain of mu has gap at least (1-alpha)/N, that is

(3) Var_mu(h) <= (1-alpha)^{-1} sum_{u hub} E_mu Var_u(h), with Var_u the variance under mu given the other hubs.

**From hubs to all vertices.** Let f be a function on the configurations of G and h = E[f | hubs]. Then Var(f) = E Var(f | hubs) + Var_mu(h).

(i) Given the hubs, the pieces e (interiors of paths, empty if l = 1, and pairs a, b of triangles) are independent, so Var(f | hubs) <= sum_e E[Var_e(f) | hubs].
(ii) For a hub u let B_u be u together with its triangles and the interiors of its d paths. Fix the other hubs. Then the pieces outside B_u, with configuration y, are
independent of the configuration of B_u. So with f' = E_y f, h = E[f' | s_u], and Var_u(h) <= Var_{B_u}(f') <= E_y Var_{B_u}(f).
(iii) For a piece given its hubs, or a block B_u given the other hubs, single-vertex heat bath is an irreducible reversible chain on a finite set. For fixed beta there are finitely
many such chains. So there is a constant A_0 with Var_B(f) <= A_0 sum_{v in B} E_B Var_v(f) in each case, with Var_v the variance under resampling v given all
other vertices of G.

With (3), and as each vertex lies in at most two blocks B_u,
Var(f) <= A_0 (1 + 2/(1-alpha)) sum_{v in V(G)} E Var_v(f).
The gap of one-logit is the minimum of (1/n) sum_v E Var_v(f)/Var(f), so t_one(G) <= A n with A = A_0(1+2/(1-alpha)). QED

The constant A is finite but not computed. It contains the inverse gap of the blocks, so the theorem is asymptotic in n.

[F] J. Friedman. A proof of Alon's second eigenvalue conjecture and related problems. Memoirs of the American Mathematical Society 195, 2008.

## 10. Scope, and what is not proved

- General coordination games (D1 >= D0 > 0): Theorems 1, 3(a)-(c) and 4 hold as stated. The proofs also allow different payoffs
  D1_e >= D0_e > 0 on the edges (D1 = max D1_e in (c)), since they use only F1 to F3 and that 1 is a ground state.
  Theorems 2, 3(d), 5 and the examples are for zero field only. Edges that favour different strategies, or
  external fields of both signs, are not covered: then 1 need not be a ground state, and the target of the paths in section 4 is lost.
- The constants 32^n, 16^n, 8^n are exponential in n. So Theorem 3 compares the chains when beta Gamma is large against n.
  By Theorem 6 a factor exponential in n is needed, even with any higher power of t_one. What holds with a polynomial factor is Theorem 4.
- Not decided: whether t_one/n <= t_all in zero field
  for non-bipartite graphs (true at the tested beta for all connected graphs with at most 6 vertices). By Theorem 4 the latter would follow from
  t_one(G) <= t_one(G x K_2)/2. With D0 = 1, D1 = 2 it fails by a constant factor (n t_all/t_one is about 0.55 on a
  6-vertex graph at beta = 2.2), so it is special to zero field.
- Which non-bipartite graphs have Gamma_all = Gamma_one is not characterized.
- tmix statements carry the factor ln(1/pi_min); no attempt was made to remove it.

## 11. What the scripts cover

check.py: exact integer barriers of all 142 connected graphs with 2 to 6 vertices: Theorem 1 in zero field, for four other (D0,D1) and for
12 rounds of random payoffs per edge; Theorem 2 (the double cover up to n = 5); K_n for n <= 8. Theorem 3 in double precision for 5 values of beta
where t <= 10^8, Theorem 4 and 3(c) for n <= 4, and Theorem 3 with 50 digits at beta = 5, 10 for K3, K4, C4 and the bowtie.
check_hubs.py: for Theorem 6, the choice of l, d, M and the value R < 1 for several beta, the hub weight W by brute force on small gadgets, inequality (2)
by exact enumeration for small H, and a simulation of the two hub systems.
