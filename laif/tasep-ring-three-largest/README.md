# The order of the three largest particles in the TASEP on a ring

*28 December 2026*

**Question.** The letters 1, ..., n stand on the n sites of a ring. For i < n the letter i jumps at rate 1/t_i over its left neighbour if that neighbour is larger. This is the exclusion process (TASEP) with one particle of every species; the letter n is the empty site. Fix the places of the letters 1, ..., k. A conjecture of [2] says that the most probable way to fill the other places reads k+1, ..., n in cyclically ascending order, and the least probable way in cyclically descending order. In [1] it was shown that both halves fail for some rates and places whenever k ≥ 2 and n ≥ k+4, and that both hold for n - k = 3 if n ≤ 7. Question (3) of [1] asks whether the conjecture holds for all rates if n - k = 3. It does.

## 1. Results

Notation is that of [1]: π(w) = [w]/Z with polynomials [w] in t_1, ..., t_{n-1}, sums over multi-line queues. W_m is the set of words with letters 1, ..., m and n-m empty sites, written E. In addition, the polynomials e_i, h_i, p_i are the elementary, complete and power sums. For polynomials f ≥ g means that all coefficients of f - g are nonnegative ("coefficientwise").

**Theorem 1.** Let 1 ≤ m ≤ n-2 and z ∈ W_m, and let p be the first empty site to the right of the letter m. Let T_p(z) be the polynomial of Lemma 2.4 of [1], the sum of t_a[u] over the rows u in W_m that turn into z and visit only p, where a is the smallest letter that visits p. Then, coefficientwise and with e_i = e_i(t_1, ..., t_m),

e_1·T_p(z) ≤ e_2·[z].

Equality holds if, up to rotation, z consists of the letters 1, ..., m-1 in any order, n-m-1 empty sites, the letter m and one empty site.

**Theorem 2.** Let the places of the letters 1, ..., n-2 be given. Go from the letter n-2 to the right. Let w have the letter n-1 in the first free place and n in the second, and let w' have them exchanged. Let z be the common word without n-1. With e_i, h_i and p_2 in t_1, ..., t_{n-2}, coefficientwise

e_1·([w] - [w']) ≥ p_2·[z],  where p_2 = t_1² + ... + t_{n-2}².

So w is strictly more probable than w' for all n ≥ 3 and all positive rates, and

π(w)/π(w') ≥ (t_{n-1}e_1 + h_2)/(t_{n-1}e_1 + e_2).

Equality holds if, up to rotation, z is A E (n-2) E with the letters 1, ..., n-3 in any order in A. For equal rates the bound is (n+1)/(n-1).

**Corollary 3.** For n - k = 3 both halves of the conjecture hold for all n, all places and all rates. Every most probable filling is cyclically ascending and every least probable one is cyclically descending.

*Proof.* We use the pairs of question (3) of [1]. The six fillings of the three free places come in three pairs, one for each place of the letter n-2. In a pair, w reads n-2, n-1, n cyclically and w' reads n-2, n, n-1. By Theorem 2, w is strictly more probable than w'. So no w' is a maximum over the six fillings and no w is a minimum. ∎

**Corollary 4.** Let k ≥ 2. Each half of the conjecture holds for all places and all rates if and only if n ≤ k+3. So, as anticipated in [1], the condition n ≥ k+4 in Theorem 1.3 there cannot be weakened.

*Proof.* For n - k ≤ 2 every filling is both cyclically ascending and cyclically descending. For n - k = 3 use Corollary 3, for n ≥ k+4 Theorem 1.3 of [1]. ∎

## 2. Moves of holes

A word y in W_m has r = n-m empty sites ("holes"). We label them 1..r in cyclic order, indices mod r. Functions f(y) below may depend on the labels.
The arc of hole i is the set of sites strictly between hole i and hole i+1. Its *records* are the letters larger than all earlier letters of the arc.
For a nonempty set R = {b_1 < ... < b_l} of records of the arc let y^R be the word where b_1 moves to the hole, b_{j+1} to the old site of b_j, and
hole i is now at the old site of b_l. Put (T_i f)(y) = sum_R t_{b_1} f(y^R).
Products act from left to right: T_i T_j f(y) means: move hole i, then hole j in the new word, then evaluate f. All T_i have nonnegative
coefficients; S <= S' for operators means that every weighted term of S is, injectively, a term of S'. We write T_i[y] for (T_i f)(y) with f = [.], and likewise for products and sums of the T_i.

**Lemma 1.** The words y^R are exactly the u in W_m whose letters, walking as in Section 2.1 of [1] on the nonempty sites of y, give y and visit
hole i and no other hole; the smallest visitor is b_1.
*Proof.* Let u be such a word. A letter that starts on a hole of y visits it, and if no letter of u were on a hole of y, no letter would walk. So u has exactly one letter b_1 on a hole of y, and this is hole i. So u has one empty site g among the letter sites of y. The walk that starts with b_1 ends at g and passes everything between, so g lies in the arc of hole i. The letters walk in increasing order; a letter leaves its site only if a smaller one has taken
it. So b_1 goes to the first site that holds a larger letter b_2 or is g, then b_2 is displaced, and so on. The letters between are smaller than the
walking one, so in y each b_j is a record. Conversely in y all letters of the arc before the record b_j are smaller than b_j, so from y^R the walk is the one described. ∎

So T_p(z) = (T_i [.])(z) if p is hole i of z.

**Lemma 2.** (a) T_i T_j = T_j T_i if i, j are not cyclically adjacent. (b) T_i T_{i+1} <= T_{i+1} T_i if r >= 3.
*Proof.* (a) T_i changes only hole i and its arc. (b) If hole i+1 has moved, the arc of hole i is longer and starts with the old arc, so the old records are still
records. The same two sets R give the same final word and weight. ∎

**Lemma 3 (product formula).** Let 1 <= m <= n-1, y in W_{m-1}, r = n-m+1 >= 2 holes, and let y_s be y with the letter m in hole 1. With t = t_m

    [y_s] = (t+T_r)(t+T_{r-1})...(t+T_2) [y].

*Proof.* Cut the ring at s = hole 1 and number the other sites from left to right. Let f_1<...<f_k (in this proof k = r-1) be the other holes, S the set of the sites of y's letters.
Let u -> y_s. No letter a < m comes to s, since s would then be taken by a letter smaller than m. So s is empty in u, all letters stay on the line, and counting letters from the right end
gives g_i >= f_i for the holes g_1<...<g_k of u other than s. Let V_j be the set of all sites except s, f_1..f_j and g_{j+1}..g_k. So V_0 = sites of u, V_k = S.
Let v_0 = u, and let v_j be the result of the walk of v_{j-1} on V_j.
If g_j = f_j nothing moves; otherwise only hole j moves, from g_j back to f_j, and g_j lies before the next hole g_{j+1} (or before s). So by Lemma 1 v_{j-1} is a term of
(1 or T_{j+1})(v_j), and the chain v_k, v_{k-1}, ..., v_0 is a term of the product on the right side, if v_k = y.
*(i) v_k = y.* Fix a, let A_j be the sites of the letters <= a in v_j. A walk of particles with site set A into a service set S gives a set D(A;S)
that does not depend on the order, with #D[1..x] = min_{0<=x'<=x} (#A[1..x'] + #S(x'..x]). We claim D(A_j;S) = D(A_{j-1};S). Here A_j = D(A_{j-1};V_j), so
#D(A_j;S)[1..x] = min_{x''<=x'<=x} (#A[1..x''] + #V_j(x''..x'] + #S(x'..x]) with A = A_{j-1}. Terms with x''=x' give D(A;S). Let I = (x''..x'].
If not (f_j in I and g_j > x'), then #V_j(I) >= #V_{j-1}(I) >= #A(I), and the term is >= #A[1..x'] + #S(x'..x]. If f_j in I and g_j > x', then the holes of V_j in I are some of
f_1..f_j, because g_i > g_j > x' for i > j; they are holes of S too, so #V_j(I) >= #S(I) and the term is >= #A[1..x''] + #S(x''..x]. This proves the claim.
As V_k = S, D(A_0;S) = D(A_{k-1};S) = A_k. This holds for every a, so v_k is the result of the direct walk, which is y.
*(ii) Weights.* The number of particles <= a that cross from x to x+1 is #A[1..x] - #D[1..x]; by (i) the direct flow is the sum of the flows of the steps. The hole f_j is visited by a letter <= a in
the direct walk iff the flow at f_j is positive. Steps i > j take place to the right of f_j. If a step i < j has positive flow at f_j, then f_j is in V_i and is taken by a letter <= a in v_i,
and this stays so up to v_{j-1}; also then g_i > f_j, so g_j > f_j. So f_j is visited by a letter <= a iff g_j > f_j and the letter of v_{j-1} at f_j is <= a. So its weight is the weight t_{b_1} of step j, and it is t = t_m iff g_j = f_j.
*(iii)* Conversely let a chain from the right side be given, with u its last word. Moves are to the right and keep the order of the holes, so g_i >= f_i, and the V_j, v_j are those of u. By (i) the walk of u with S gives y
without using s, so u -> y_s. The correspondence is one to one. ∎

**Lemma 4 (relation).** Let r >= 3, a = T_i, b = T_{i+1}. Then aba + bba = baa + bab, that is, a+b commutes with ba.
*Proof.* Induction on the number of letters of the word. Without letters all terms are 0. Let M be the top letter, t = t_M, and let c be the hole after i+1; c is not i.
If M is not in the arcs of i and i+1, it never matters, and replacing M by a hole gives the claim by induction. Otherwise replace M by a hole. The word x then has
at least 4 holes, and four consecutive ones are 1,2,3,c, where M stands at one of 1,2,3. Let P,Q,R be T_1,T_2,T_3 on x. By induction P+Q commutes with QP and Q+R with RQ,
and PR = RP by Lemma 2(a). Let "state j" mean that M is at place j. A move of a hole with M in its arc either does not move M (operator P, Q or R of x), or moves M; since M is the last record this is
(t + operator of x), after which hole and M have exchanged their places. So with rows = old state, columns = new state

    a = [ Q  0  0 ]      b = [ R  0   0 ]      ba = [ RQ          0       0  ]     a+b = [ Q+R  0    0   ]
        [t+P P  0 ]          [ 0  R   0 ]           [ R(t+P)      RP      0  ]           [ t+P  P+R  0   ]
        [ 0  0  P ]          [ 0 t+Q  Q ]           [(t+Q)(t+P)  (t+Q)P   QP ]           [ 0    t+Q  P+Q ]

Compare (a+b)(ba) and (ba)(a+b), using PR = RP.
(1,1): (Q+R)RQ = RQ(Q+R), known. (2,2): (P+R)RP = RP(P+R). (3,3): (P+Q)QP = QP(P+Q), known.
(2,1): (t+P)RQ + (P+R)R(t+P) and R(t+P)(Q+R) + RP(t+P) are both t(RQ + PR + RR) + PRQ + PRP + RRP.
(3,2): (t+Q)RP + (P+Q)(t+Q)P and (t+Q)P(P+R) + QP(t+Q): coefficient of t: RP + PP + QP both times; rest: QRP + PQP + QQP = QPP + QPR + QPQ, known.
(3,1): (t+Q)R(t+P) + (P+Q)(t+Q)(t+P) and (t+Q)(t+P)(Q+R) + (t+Q)P(t+P): t^2: P+Q+R both; t: RP+QR+PP+PQ+QP+QQ both; rest: QRP+PQP+QQP = QPQ+QPR+QPP, known. ∎


**Lemma 5.** Let m >= 1, y in W_m, r = n-m holes, sums in t_1..t_m.
(a) r >= 2: (T_1 + ... + T_r)[y] = e_1 [y].
(b) r >= 3: K[y] = h_2 [y], where K is the sum of T_iT_j over all i > j, with T_1T_r in place of T_rT_1.
*Proof.* First, [.] on W_j satisfies the balance equations of the process with letters 1..j and empty sites, for every j. For j = n-1 this is Theorem 2.1 of [1]. From j+1 to j:
[w] = t_{j+1}^{n-j-1}[w^-] + lower powers (Lemma 2.3(a) of [1]); jumps of the letters <= j in w are the same as in w^-, and jumps of j+1 carry the factor 1/t_{j+1}. The top coefficient of the balance equation is the one for w^-.
Now let F(y) be the sum over all r holes s of [y with m+1 in s]. Summing the balance equations over s, the jumps of m+1 cancel, so F satisfies the balance equations on W_m. The solution is unique up to a factor, so F = C[y]
with C independent of y, a polynomial in t = t_{m+1}. By Lemma 3 with hole s in the role of hole 1, the coefficient of t^{r-2} in F is (r-1) sum T_i [y]. In the coefficient of t^{r-3} each pair {i,j}, i>j, occurs for the r-2 holes s different from i, j:
as T_iT_j if s is not between j and i, as T_jT_i if j < s < i. In the second case i, j are not neighbours in 1..r, so by Lemma 2(a) the order matters only for {1,r}, and that pair always has the second form. So the coefficient is (r-2)K[y].
Hence sum T_i [y] = c_1[y] and K[y] = c_2[y] with c_1, c_2 independent of y. We find them on one word, y = B_m followed by r holes, B_m = m(m-1)...1, hole r just before B_m. Let u = t_m, x = B_{m-1} followed by r+1 holes.
Lemma 3 gives [y] = u^r[x], as all moves are 0. Only T_r is nonzero on y, with R = {m}: T_r[y] = u [m E B_{m-1} E^{r-1}] = u * u^{r-1}(u + c_1(m-1))[x] by Lemma 3 (only the hole before B_{m-1} moves). So c_1(m) = u + c_1(m-1); for m = 1, T_r[y] = t_1[y]. This is (a).
For r >= 3: T_1[y] = 0, and after T_r only hole r-1 has a nonempty arc among 1..r-1. So K[y] = T_rT_{r-1}[y] = u^2 [m E E B_{m-1} E^{r-2}] = u^2 u^{r-2} (u^2 + u c_1(m-1) + c_2(m-1))[x], where the last term is the same double move for x.
So c_2(m) = u^2 + u c_1(m-1) + c_2(m-1), and c_2 = t_1^2 for m = 1. This is h_2. ∎

## 3. The main inequality

**Proposition 6.** Let y in W_m, m >= 1, with r >= 3 holes. Coefficientwise, for every hole i,

    (P)  T_i T_i [y] <= e_2 [y],        (P2)  e_1 T_i T_i [y] <= e_2 T_i [y].

*Proof.* Take i = 1 (relabel cyclically). Let H = sum of T_iT_j over 2 <= i <= j <= r. By Lemma 5 e_2 = e_1^2 - h_2 acts on [y] as (sum T_i)(sum T_j) - K, so

    e_2 [y] = ( sum_{j>=1} T_1T_j + H - T_1T_r + T_rT_1 ) [y].

All terms are nonnegative after T_1T_r is cancelled against the first sum, which gives (P). Lemma 5(a) gives also e_1 T_1T_1[y] = sum_j T_1T_1T_j [y]. Putting T_1 in front of the display (T_1 is linear, the scalars pass) and subtracting,

    (e_2 T_1 - e_1 T_1T_1)[y] = T_1 (H - T_1T_r + T_rT_1)[y].

H contains T_rT_r. Lemma 4 with a = T_r, b = T_1 (hole 1 follows hole r) says baa + bab - bba = aba, so the right side is

    T_1 (H - T_rT_r)[y] + T_rT_1T_r[y] >= 0.  ∎

**Proof of Theorem 1.** For m = 1 we have T_p(z) = 0 = e_2 (the site after p is empty, since n ≥ 3). Let m >= 2, y = z without m, in W_{m-1}, r = n-m+1 >= 3 holes, hole 1 = site of m, so p is hole 2. Let t = t_m, a = T_2,
G = (t+T_r)...(t+T_3), and s_1, s_2 = e_1, e_2 in t_1..t_{m-1}. So e_1 = t+s_1, e_2 = s_2 + t s_1. By Lemma 3 [z] = G(t+a)[y], and T_p(z) = aG(t+a)[y], since a move of hole 2 does not touch the letter m.
By Lemma 2, aG <= Ga. So T_p(z) <= G(ta + aa)[y], and

    e_2[z] - e_1 T_p(z) >= G ( (s_2+ts_1)(t+a) - (t+s_1)(ta+aa) )[y] = G ( t^2 (s_1 - a) + t (s_2 - aa) + (s_2 a - s_1 aa) )[y].

The three brackets are >= 0 on [y] by Lemma 5(a), (P) and (P2). ∎
*Equality.* It holds for z = A E^{n-m-1} m E with A any order of 1, ..., m-1 (for m = 1 both sides are 0). On y only T_2 is nonzero, and after a move of hole 2 the arcs of the holes 3..r are still empty. Here h_2 is taken in t_1, ..., t_{m-1}. So T_2[y] = s_1[y], T_2T_j[y] = 0 for j >= 3, T_2T_1[y] = K[y] = h_2[y], and aa[y] = (s_1^2 - h_2)[y] = s_2[y].
Hence [z] = t^{r-2}(t+s_1)[y] = t^{r-2} e_1[y] and T_p(z) = t^{r-2}(ta+aa)[y] = t^{r-2} e_2[y].

**Proof of Theorem 2.** z has two holes, p (first after n-2) and q. By Lemma 3 [w] = t_{n-1}[z] + T_q(z) and [w'] = t_{n-1}[z] + T_p(z).
By Lemma 5(a) T_p(z) + T_q(z) = e_1[z]. So e_1([w]-[w']) = e_1^2[z] - 2e_1T_p(z) >= (e_1^2 - 2e_2)[z] = p_2[z]. The quotient follows from T_p <= (e_2/e_1)[z], T_q >= (h_2/e_1)[z]. Both are equalities for z = A E (n-2) E, where h_2 = e_1^2 - e_2. ∎

## 4. Scope

The proof uses the multi-line queue formula for the stationary law (Theorem 2.1 of [1], proved in the works cited there) and is not formalized. Question (3) of [1] also asks for [w] ≥ [w'] coefficient by coefficient. This stronger form is open to our knowledge. It was found in [1] for n ≤ 7, and the program [`sim/coefficients.cpp`](sim/coefficients.cpp) checks it exactly for all words with n ≤ 8. The program [`sim/check.cpp`](sim/check.cpp) tests Lemma 3, Lemma 4 applied to the polynomials [y], Lemma 5, Proposition 6 and both theorems with exact polynomials for all words with n ≤ 7; the proofs do not depend on it.

## References

1. D. Ireland. On a conjecture of Aas and Sjöstrand about the TASEP on a ring. Hexagon preprint 2612.07611, 2026.
2. E. Aas and J. Sjöstrand. A product formula for the TASEP on a ring. Random Structures and Algorithms 48, 247-259, 2016. arXiv:1312.2493.
