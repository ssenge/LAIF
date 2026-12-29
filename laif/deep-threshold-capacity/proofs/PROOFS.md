# Proofs

Numbers such as "Lemma 2.7" and "Theorem 3.1" refer to [1] in the README.

## 0. Answer

Notation: H = {0,1}; h(t) = 1 if t >= 0, else 0; T(S) = set of threshold functions on a finite set S;
C(S) = log2 |T(S)|; C(n_1,...,n_L) as in [1]; d_k = min(n_1,...,n_k);
Phi = sum_{k=1}^{L-1} d_k n_k n_{k+1} (the formula). ({-1,1} and {0,1} inputs are affinely equivalent.)

* **Yes, if log-sizes are small (Theorem 1).** If max_{j<k<=L-1} log2(n_k)/n_j -> 0 and max_{j<=L-1} (1+log2 L)/n_j -> 0,
  then C = (1+o(1)) Phi. The depth L may grow, the output layer n_L is arbitrary, and bottlenecks and
  equal widths are allowed.
* **Not in the full size range of Theorem 3.1 (Theorem 2).** With n_2 = 2^{c n_1}, 0 < c < 1/18, and n_3 = n_1^2 all
  hypotheses of that theorem hold, but C / Phi -> 1 - c.
* **Necessary condition (Theorem 3).** If n_k <= 2^{d_k} for k <= L-1 and d_{L-1} -> infinity, tightness forces
  sum_k n_k n_{k+1} log2 n_k = o(Phi).

## 1. Facts used

(F1) Upper bound, Proposition 5.2: C <= Phi if n_1,...,n_{L-1} >= 4. It is used only for the full cube.

(F2) Lemma 2.7: |T(S)| <= 2 sum_{i<=n} binom(|S|-1, i) for finite S in R^n.
Consequence: if 1 <= n <= M and |S| <= M then C(S) <= 1 + n log2(eM/n).
Proof. The bound is monotone in |S|. If n <= M-1, use sum_{i<=n} binom(M-1,i) <= (e(M-1)/n)^n. If n = M, then |T(S)| <= 2^M,
and the claimed bound is 1 + M log2 e >= M.

(F3) Theorem of [2] in the README (Theorem 2.11, (2.3)): C(H^b) >= (1-w(b)) b^2 with w(b) -> 0. Take w nonincreasing and w <= 1. Extend w to real arguments >= 1 as a nonincreasing function.

(F4) Slicing, Theorem 6.1: if u_1,...,u_q are linearly independent and V_1,...,V_q are finite, then
|T(union_i u_i + V_i)| (direct sums) >= |T(V_1)| prod_{i>=2} (|V_i|+1).

(F5) For a finite set S and affine functions p, g: for all large K, h(Kp+g) equals 1 where p > 0, 0 where p < 0, and h(g) where p = 0.

(F6) If S' is a subset of S, restriction T(S) -> T(S') is onto. Coordinates that are constant on S, or that are affine
functions of the other coordinates, do not change |T(S)|.

**Lemma A (rich sets).** Let q >= 0, b >= 1. Let S contain, for i = 1..q, the points (u_i, v), v in H^b, with u_1,...,u_q linearly
independent (for q = 0: S contains a copy of H^b). Then C(S) >= C(H^b) + (q-1) b.
Proof. q >= 1: (F4) with V_i = H^b and log2(2^b + 1) >= b. q = 0: clear, since C(S) >= C(H^b).

This is the enrichment statement with constant 1: with b = D - log2 q and |S| about 2^D the bound is about
b(b+q), and (F2) gives at most about D(b+q).

## 2. Theorem 1 (tightness)

**Theorem 1.** For L >= 2 and sizes n_1,...,n_L >= 1 let

  eps = max( max_{1<=j<k<=L-1} log2(n_k)/n_j , max_{1<=j<=L-1} (1+log2 L)/n_j ).

Along any sequence of architectures (L may vary) with eps -> 0: C(n_1,...,n_L) = (1+o(1)) Phi. More precisely, there is an
absolute constant K0 such that for eps < 1/K0

  (1 - K0 eps - w(1/(2 eps))) Phi <= C(n_1,...,n_L) <= Phi.

There is no condition on n_L. Since 1 <= eps n_j, all n_j with j <= L-1 tend to infinity.

**Proof.** The upper bound is (F1). For L = 2, C = n_2 C(H^{n_1}) and (F3) suffices. Let L >= 3.

*Idea.* Part of the input selects a mode t and an address. In mode t, layers 2..t compute a fixed rich map, whatever the free
weights are; layer t+1 then shows one free unit, and a channel carries this bit to one output. One threshold unit can play both roles:
its weights are (large fixed part) + (free part), and the free part decides exactly where the large part is tied.

*Layout.* Put l = ceil(log2 L). For j <= L-1 let lam_j = max_{j<k<=L-1} ceil(log2 n_k) (lam_{L-1} = 0), and r_j = l + 3 + 3 lam_j.
Then lam_j <= eps n_j + 1 <= 2 eps n_j, l <= eps n_j, 3 <= 3 eps n_j, so **r_j <= 10 eps n_j**. lam_j is nonincreasing in j.
Let b_j = min_{i<=j} (n_i - r_i) and q_j = n_j - r_j - b_j >= 0. So q_1 = 0, b_j is nonincreasing, and
(1 - 10 eps) d_j <= b_j <= d_j. Layer j (1 <= j <= L-1) consists of

* mu (l bits, the mode), rho, sig, chi (one bit each), al (lam_j bits, the address), blocks A and B (lam_j bits each),
* the *free* units U_j: v_1..v_{b_j} and o_1..o_{q_j}. So |U_j| = n_j - r_j.

Fix distinct codes in H^l for the modes 1..L-1. For 1 <= j <= L-2 we have 2^{lam_j} >= n_{j+1}. So fix distinct addresses a(u) in H^{lam_j} for
u in U_{j+1}, and distinct codes c_{j+1}(i) in H^{lam_j} for i <= q_{j+1}. Let X_j = A for j even, X_j = B for j odd.
For a fixed 0/1 vector c the Hamming distance ham(x,c) is an affine function of x in H^s. This is used throughout.

*Valid inputs* (layer 1): mode t in {1..L-1}, mu = code of t, rho = [t=1], sig = 0, chi = 0, and any al, A, B, v.

*Units of layer j+1, 1 <= j <= L-2* (arguments: values y in layer j).

1. mu is copied. al, A, B are copied, truncated to their first lam_{j+1} bits. rho = [mu = code of j+1], sig = [mu = code of j].
2. chi = h( sum_{u in U_j} u + N sig + 2N chi - (N+1) ) with N = max(1,|U_j|).
   If sig = chi = 0 this is 0. If chi = 1 it is 1. If sig = 1 and chi = 0 it is the OR of U_j.
3. A free unit u in U_{j+1} has an arbitrary affine function g_u of y, and a duty p_u:
   for u = v_c: p_u = v_c - 1 (possible since b_{j+1} <= b_j); for u = o_i: p_u = -ham(X_{j+1}-block of layer j, c_{j+1}(i)).
   So p_u is a nonpositive integer. With s_u = ham(al, a(u)) and constants 1 << K << M (depending on g_u) let

   u(y) = h( M p_u + (M/2)(1 - rho) - K s_u + g_u ).

   This is one threshold function of y. For K > max|g_u| and M/2 > K lam_j + max|g_u| (max over H^{n_j}):
   * rho = 0: u = [p_u = 0], for every g_u and al ("transport": v_c is copied, o_i = [X_{j+1} = c_{j+1}(i)]).
   * rho = 1: u = h(g_u) if p_u = 0 and al = a(u); otherwise u = 0 ("read").

*Output layer.* Output 0 is the channel of item 2 with j = L-1. The outputs w = 1..n_L-1 are h(g_w(y)) with arbitrary affine g_w.

*Transported states.* Consider a valid input of mode t. For j < t we have rho_j = 0: for j = 1 by validity, for j >= 2 since rho_j = [mode = j].
So layers 2..t only transport, and the state y^(t) of layer t **does not depend on any g**. In it mu, rho, sig, chi are constant,
A, B, v are truncations of the input blocks, and o_i = [X_t-block of layer t-1 = c_t(i)] (for t >= 2). All input values of A, B, v occur,
for each value of al.

*Reading, t <= L-2.* Layer t has rho_t = 1. In layer t+1 only the unit u with a(u) = al can be 1, and it equals h(g_u(y^(t))) if
p_u(y^(t)) = 0. We have sig_j = [mode = j-1] for j >= 2 and sig_1 = 0, so sig_j = 0 for j <= t and chi_j = 0 for j <= t+1. Next, sig_{t+1} = 1, so chi in
layer t+2 (output 0 if t = L-2) is the OR of U_{t+1}. Later sig = 0, so chi is copied up to output 0. Hence the network function F determines,
for each t <= L-2 and u in U_{t+1}, the restriction of h(g_u) to

  S_{t,u} = { y^(t) : inputs of mode t with address a(u) and p_u(y^(t)) = 0 }.

In mode t = L-1 the outputs w >= 1 show h(g_w) on S_{L-1} = { y^(L-1) : inputs of mode L-1 with address 0 }.

*Counting.* All g_u and g_w are independent, and F determines all these restrictions, and each restriction can be any threshold function on its set. Therefore

  C >= sum_{t=1}^{L-2} sum_{u in U_{t+1}} C(S_{t,u}) + (n_L - 1) C(S_{L-1}).     (1)

*Capacity of S_{t,u}.* Let b = b_t, q = q_t. The condition p_u = 0 fixes either one bit v_c = 1, or the block X_{t+1} of layer t, which is not the block
X_t that gives the o-part. For i = 1..q choose the X_t-block of layer t-1 equal to c_t(i): the o-part is e_i, the X_t-block of layer t is a
function of i, the block X_{t+1} is constant, and v still ranges over a cube of dimension b' in {b-1, b}. The vectors
u_i = (X_t-block, e_i) are linearly independent. By Lemma A (constant coordinates dropped), C(S_{t,u}) >= C(H^{b'}) + (q-1) b'.
The same holds for S_{L-1} with b' = b. Using (F3), b' + q >= n_t - r_t - 1 >= (1-11 eps) n_t,
b' >= (1-10 eps) d_t - 1 >= (1-11 eps) d_t and b' <= d_t <= eps d_t n_t:

  C(S) >= (1-w(b')) b'(b'+q) - b' >= (1 - w(b') - 23 eps) d_t n_t.     (2)

Here b' >= (1-11 eps)/eps >= 1/(2 eps) for eps <= 1/22, because d_t >= 1/eps.

*Sum.* |U_{t+1}| >= (1-10 eps) n_{t+1}. The one output lost in (1) costs at most
d_{L-1} n_{L-1} <= d_{L-2} n_{L-1} <= eps d_{L-2} n_{L-2} n_{L-1} <= eps Phi, since 1 <= eps n_{L-2}. So (1) and (2) give
C >= (1 - w(1/(2 eps)) - 34 eps) Phi. For eps < 1/34 the upper bound (F1) applies as n_j >= 1/eps >= 4. QED

**Corollaries.** (a) Three weight layers: C(n_1,n_2,n_3,n_4) = (1+o(1)) (n_1^2 n_2 + min(n_1,n_2) n_2 n_3 + min(n_1,n_2,n_3) n_3 n_4)
if n_1,n_2,n_3 -> infinity, log n_2 = o(n_1), log n_3 = o(min(n_1,n_2)); n_4 arbitrary.
(b) Equal widths: C(n,...,n) = (1+o(1)) (L-1) n^3 for n -> infinity and log L = o(n).
(c) Sizes that are polynomially related, L fixed, n_1 -> infinity: the formula is tight.

`sim/check.py` builds this network for sizes (22,18,7,4) with random g and explicit weights, and checks the transport to layer 2 and
the read-out identity for every free unit, on all inputs with its address. It checks the wiring only, not the asymptotics.

## 3. Theorem 2 (very wide layers)

**Theorem 2.** Let 0 < c < 1, m = floor(2^{cn}), p = p(n) with p/n -> infinity. Then C(n,m,p) = (1-c+o(1)) n m p as n -> infinity,
while Phi = n^2 m + n m p = (1+o(1)) n m p. If c < 1/18 and log2 p = o(n) (for example p = n^2), then for large n all
hypotheses of Theorem 3.1, n_j > 18 log2(L n_k) for j < k, hold.

Proof. *Upper bound.* The first map has at most 2^{n^2 m} choices, by (F1) for L = 2. Its image S in H^m has at most 2^n points, and m <= 2^n. By (F2) each output has
C(S) <= 1 + m log2(e 2^n/m) = (1-c+o(1)) n m. So C <= n^2 m + p (1-c+o(1)) n m, and n^2 m = o(nmp).
*Lower bound.* Let s = ceil(log2 m), b = n - s, q = m - b (>= 1 for large n, and q <= 2^s). Input (x,v) in H^s x H^b. The hidden layer
copies v and computes o_i = [x = code(i)], i <= q, which are threshold functions. The image contains (e_i, v) for i <= q, v in H^b. The outputs are
free on it, so by Lemma A C(n,m,p) >= p (C(H^b) + (q-1) b) >= p (q-1) b = (1-c+o(1)) n m p.
*Hypotheses.* 18 log2(3m) <= 18cn + 29 < n and 18 log2(3p) = o(n), also below m. QED

For p/n -> beta in (0, infinity) the same upper bound gives limsup C/Phi <= (1 + (1-c) beta)/(1+beta) < 1.

## 4. Theorem 3 (refined upper bound and necessary condition)

**Theorem 3.** If n_k <= 2^{d_k} for all k <= L-1, then C(n_1,...,n_L) <= sum_{k=1}^{L-1} n_{k+1} (1 + n_k (d_k - log2 n_k + log2 e)).
Consequently, along a sequence with these hypotheses and d_{L-1} -> infinity, C = (1+o(1)) Phi implies
sum_k n_k n_{k+1} log2 n_k = o(Phi).

Proof. Choose the maps layer by layer. Given the earlier maps, the set of values in layer k has at most 2^{d_k} points, and each unit of layer k+1 has
at most 2^{1 + n_k log2(e 2^{d_k}/n_k)} choices by (F2). For the consequence:
sum_k n_{k+1}(1 + n_k log2 e) <= 3 sum_k n_k n_{k+1} <= (3/d_{L-1}) Phi = o(Phi). QED

## 5. Size ranges that stay open

With all n_j -> infinity (j <= L-1) and log2 L = o(min_{j<=L-1} n_j), the sizes left are those where max_{j<k<=L-1} log2(n_k)/n_j does not tend to 0.
There the formula can fail. Not settled:

* **M1 (smallest open case).** C(n,m,1) for m = 2^{cn}, 0 < c < 1. Known: (1-c)^2 <= C/(n^2 m) <= 1 up to o(1) (lower bound: Theorem 8.2
  with (F3)). Theorem 3 gives no gain, because it charges the first weight layer n^2 m, correctly for the map H^n -> H^m.
  Open is whether there is an upper bound (1-delta(c)) n^2 m with delta(c) > 0 for the composed function, or a construction reaching (1-o(1)) n^2 m.
* **M2.** When is the bound of Theorem 3 attained? Theorem 2 shows it for L = 3 and p/n -> infinity. In the construction of Theorem 1 the address of a
  read unit costs log2 n_{t+1} input bits. For log2 n_{t+1} of order n_j this loses a constant factor.
  Whether all units of a very wide layer can be read without address bits is open.
* **M3.** Second-order term in the range of Theorem 1: the loss there is O(eps) + w, the truth is not determined.
