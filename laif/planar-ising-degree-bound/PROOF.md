# Critical temperature of planar Ising lattices with maximum degree q: upper constant 3/sqrt(2)

## 1. Definitions
- G: simple connected graph drawn in the plane without crossings, periodic under two independent translations, finitely many vertices and edges per cell, maximum degree at most q.
- Ising model: weight exp(K sum_{xy in E} s_x s_y), s_x = +-1, K = J/(k_B T) > 0; Theta = 1/K = k_B T/J; t = tanh K < K.
- m(K) = lim <s_0>^+_Lambda, the magnetisation with plus boundary, Lambda growing to G. T_c(G)/J (units with k_B = 1) = sup{Theta : m > 0 for some choice of the vertex 0}. "No order at Theta" means m = 0 for every vertex.
- M(q) = sup T_c(G)/J over all such G. All couplings are equal and ferromagnetic.
- SAW: self-avoiding walk (no vertex twice). Its weight is t^(length).
- For a kernel A(x,y) >= 0 on a vertex set, |A| is the operator norm on l^2. If A <= B entrywise, |A| <= |B|. Schur test: |A| <= sqrt(r c), r and c the largest row and column sum.

**Main theorem (PROVED, using one cited theorem, W below).** limsup_{q->infinity} M(q)/sqrt(q) <= 3/sqrt(2) = 2.1213...

Previous upper constants: sqrt(8) = 2.8284..., which follows from the bound sqrt(8q-16) + 7.75 for the adjacency spectral radius of planar graphs of maximum degree q >= 10 ([1], Theorem 5.2; the sum over all walks bounds the sum over SAWs in Lemma 2), and 1 + sqrt(2) = 2.4142... from a preprint that is not peer reviewed [2]; Section 4 proves the latter again.
Lower constant: sqrt(e) = 1.6487, from the same preprint [2] (cited, not improved here).

## 2. From order to self-avoiding walks
**Lemma 1 (PROVED).** <s_0>^+_Lambda <= sum of t^|w| over SAWs w that start at 0 and make exactly one step out of Lambda, the last one.
Proof. Contract the outside of Lambda to one vertex g (parallel edges allowed). Then <s_0>^+ = <s_0 s_g> = Z(0,g)/Z(empty), where Z(A) = sum of t^|F| over edge sets F whose odd-degree vertices are exactly A.
Every F in Z(0,g) contains a SAW w from 0 to g; F minus w is an even set. Hence Z(0,g) <= sum_w t^|w| Z(empty). In G, w is a SAW in Lambda followed by one edge leaving Lambda. QED

**Lemma 2 (PROVED).** Let C_G(x,y) = sum of (lambda/q)^(|w|/2) over the SAWs from x to y. Suppose that for some lambda' > lambda there is X with |C_H| <= X (at lambda') for every finite subgraph H of G. Then G has no order when t <= sqrt(lambda/q).
Proof. SAWs from 0 of length l stay in the ball B_l, whose size is at most c(1+l)^2 because G is periodic. Let C_l be the part of C (at lambda) with length l, inside the finite graph induced on B_l. Its norm is at most (lambda/lambda')^(l/2) X.
By Cauchy-Schwarz, sum_y C_l(0,y) <= sqrt(|B_l|) |C_l| <= sqrt(c) (1+l) (lambda/lambda')^(l/2) X. This is summable in l. The SAWs in Lemma 1 have length at least dist(0, G minus Lambda), which tends to infinity, so m = 0. QED

So the main theorem follows from a statement on finite planar graphs, without periodicity:

**Theorem A (PROVED, with W).** For every lambda < 2/9 there are q0 and X such that |C_G| <= X for every finite simple planar graph G of maximum degree at most q, for all q >= q0.

*Theorem A implies the main theorem.* Let Theta0 > 3/sqrt(2) and Theta >= Theta0 sqrt(q). Then t < K = 1/Theta <= sqrt(lambda/q) with lambda = 1/Theta0^2 < 2/9. Take lambda' between lambda and 2/9 and apply Lemma 2. So M(q) <= Theta0 sqrt(q) for all large q. QED

**Corollary (PROVED, with W).** The number of n-step SAWs from a vertex of a periodic planar graph of maximum degree q grows at most like ((3/sqrt(2) + o(1)) sqrt(q))^n, o(1) for q -> infinity uniformly in the graph. (Same estimate of sum_y C_l(0,y).)
Periodicity matters here: regular tilings of the hyperbolic plane have growth of order q. Theorem A holds for their finite pieces as well, but the balls are too large for Lemma 2.

## 3. Splitting a planar graph
**Lemma 3 (PROVED).** The edges of a finite simple planar graph split into T and F, where every vertex has at most 18 edges in F, and T is oriented so that every vertex has at most two outgoing edges.
Proof. Call a vertex big if its degree is at least 19. Let n be the number of vertices, B the number of big ones. 19B <= 2|E| < 6n gives 3B < n. Let s be the number of small vertices with at least three big neighbours. The graph of the edges between small and big vertices is bipartite and planar,
so 3s <= 2(s+B), s <= 2B < n - B. Hence some small v has at most two big neighbours. Put its edges to big neighbours into T, directed away from v, and its other edges into F; delete v; repeat with the remaining graph (degrees taken anew).
A vertex x receives an F-edge from a deleted neighbour only while x has degree at most 18, and each such edge lowers the degree. When x is deleted itself, its remaining edges are counted in the same 18. QED

Call y a *parent* of x and x a *child* of y if x -> y in T. Every vertex has at most 2 parents and at most q children. From now on t = sqrt(lambda/q). U = kernel of steps to a parent, D = kernel of steps to a child. By Schur |tU|, |tD| <= sqrt(2q) t = s, where
s = sqrt(2 lambda). Also |tF| <= 18 t.

*Heights.* A walk in T is a word in U and D; its height starts at 0, U adds 1, D subtracts 1. An **excursion** is a SAW in T of positive length that starts and ends at height 0 and has negative height in between.
Its word is tau = D tau_1 ... tau_k U with k >= 0 and excursion words tau_i, in a unique way. |tau| = m is half the length. The number of words with |tau| = m is the Catalan number Cat(m-1), so for lambda < 1/4
 w := sum_tau lambda^|tau| satisfies w = lambda/(1-w), w = (1 - sqrt(1-4 lambda))/2 < 1/2.
Let E be the kernel of all excursions, E_tau that of word tau. A piece of a SAW is a SAW, so E_tau <= tD E_{tau_1} ... E_{tau_k} tU entrywise.

**Lemma 4 (PROVED).** Let P be the kernel of all SAWs in T and suppose |E| <= x < 1 and s/(1-x) < 1. Then |P| <= (1-x)^(-1) (1 - s/(1-x))^(-2), and for 18 t |P| < 1, |C_G| <= |P|/(1 - 18 t |P|).
Proof. Let R = sum_{k>=0} E^k, |R| <= 1/(1-x). Cut a word at the first visits to each new maximal height and, after the last visit to the maximum, at the last visits to each lower height. Between the cuts there are sequences of excursions.
So P <= sum_{i,j} (R tU)^i R (tD R)^j. Cutting a SAW of G at its F-edges gives C_G <= sum_j P (tF P)^j. QED

So everything rests on the norm of E.

## 4. The old constant 1 + sqrt(2) again
**Proposition 5 (PROVED).** Theorem A holds with (sqrt(2)-1)^2 = 0.1715... in place of 2/9. Hence limsup M(q)/sqrt(q) <= 1 + sqrt(2).
Proof. In a SAW in T join every D directly followed by U to one letter V. The kernel V(u,u') = t^2 (number of common children of u and u'), u != u', has row and column sums at most lambda, since after the step down only one other parent is left. So P is bounded by the sum over
all words in U, D, V without factor DU, with |tU|, |tD| <= s, |V| <= lambda. The generating function of these words is 1/(1 - U - D - V + DU). Scale the lengths by z (U, D by z, V by z^2) and put y = z sqrt(lambda): the denominator is 1 - 2 sqrt(2) y - y^2 + 2 y^2 = 1 - 2 sqrt(2) y + y^2,
with first zero y = sqrt(2) - 1. The coefficients are nonnegative, so the series converges for z = 1 if sqrt(lambda) < sqrt(2) - 1. The F-edges are added as in Lemma 4. QED

## 5. Each fixed excursion word costs only lambda^m
Schur gives |E_tau| <= (2 lambda)^m, m = |tau|: every U offers two parents. The next proposition removes the factor 2^m. This is where planarity is used beyond Lemma 3.

**W (CITED).** For every r there is c(r) such that the vertices of every finite planar graph have a linear order in which every v has at most c(r) vertices in W_r(v) = {z : some path of length <= r from v to z has z as its smallest vertex}.
(Weak colouring numbers of planar graphs are bounded: [5], Theorem 1.6, with c(r) = binom(r+2,2)(2r+1). Paths of length 0 count, so v lies in W_r(v). The order may depend on G and r. Only c(r) < infinity is used.)

**Lemma 6 (PROVED).** Fix an excursion word tau, |tau| = m, and vertices u, z. The SAWs of word tau that start at u and pass z at a time strictly between start and end have total weight at most 2m (4 lambda)^m / q. The same holds for those that end at a given u'.
Proof. Let z be passed after i steps, at height -d, 1 <= d <= m. The first part has (i+d)/2 letters D and (i-d)/2 letters U. Read it backwards from z: each D becomes a step to a parent (2 choices), each U a step to a child (q choices).
The second part, read forwards from z, has (2m-i-d)/2 letters D and (2m-i+d)/2 letters U. So there are at most 2^(m+d) q^(m-d) such walks, each of weight (lambda/q)^m. This is at most 4^m lambda^m / q. Sum over fewer than 2m values of i. The second claim follows by reversal. QED

**Proposition 7 (PROVED, with W).** Let lambda < 1/4 and tau be an excursion word, |tau| = m. For every eps > 0 there is q1 such that for all q >= q1 and all finite planar G with maximum degree at most q, |E_tau| <= lambda^m + eps.

Proof. We show by induction on m the stronger claim S(tau): for every eps in (0,1) and q >= q1(tau, eps), the SAWs of word tau can be divided into *good* and *other* ones such that the kernel H of the good ones has all row and column sums at most lambda^m + eps, and the kernel of the other ones has norm at most eps.
Then |E_tau| <= lambda^m + 2 eps.

Let tau = D tau_1 ... tau_k U, |tau_i| = m_i, m = 1 + sum m_i, and assume S(tau_i) for all i (nothing to assume if k = 0). Apply it with a small eps'. Let A be the kernel of those SAWs of word tau all of whose pieces tau_i are good.
A SAW of word tau outside A has a piece that is not good, so the kernel of these has norm at most sum_i s^2 eps' prod_{j != i} (2 lambda)^(m_j) <= k eps' (as 2 lambda < 1).

(a) *Threshold.* Let delta > 0. A pair (u,u') is heavy if A(u,u') >= delta or A(u',u) >= delta. A SAW in A is good if its pair of ends is heavy.

(b) *The remaining SAWs in A, with light ends, have small norm.* Take the order of W with r = 2m, and let z be the smallest vertex of the SAW, u and u' its ends. If z is strictly between them, then z lies in W_r(u) and in W_r(u'), each with at most c(r) elements.
By Lemma 6 the kernel of these SAWs has row and column sums at most c(r) 2m (4 lambda)^m / q. If z = u', then u' lies in W_r(u): this part has entries below delta, at most c(r) nonzero entries per row, and column sums at most (2 lambda)^m <= 1, so its norm is at most sqrt(c(r) delta). The case z = u is the transpose.
Total: at most 2 sqrt(c(r) delta) + O_m(1/q).

(c) *Row sums of the good kernel.* Fix u. A good SAW from u is rho followed by a last step up to u', where rho leads from u to a vertex b', and u' is a parent of b' not on rho such that (u,u') is heavy. All pieces tau_i lie in rho, so whether rho followed by the step to u' belongs to A depends on rho only.
Let e(rho) in {0,1,2} be the number of possible u'. Then
 row sum <= t sum_rho weight(rho) + t sum_{rho : e(rho) = 2} weight(rho).
In the first sum the first step has at most q choices, and after it come good pieces, so it is at most t * t q * prod_i (lambda^(m_i) + eps') = lambda prod_i (lambda^(m_i) + eps') <= lambda^m + O_m(eps').

(d) *The second sum is O(1/q).* All rows and columns of A have sum at most (2 lambda)^m <= 1, so u has at most h = 2/delta heavy partners, hence at most h^2 pairs {u',u''} occur as the two parents of b'. Fix one pair. Each rho in question avoids u' and u'', ends at b', and b' is adjacent to both u' and u''.
Suppose three such rho had pairwise only u in common. Their end points b'_1, b'_2, b'_3 are different from u and hence from each other; u' and u'' are different from u and lie on none of the three rho. So there are six different vertices.
The three rho and the six edges b'_j u', b'_j u'' of G give nine paths from {b'_1, b'_2, b'_3} to {u, u', u''}, pairwise disjoint except for common ends: a subdivision of K_{3,3} in a planar graph, impossible.
So a maximal family of such rho that are disjoint apart from u has at most two members. Let Z be the set of their vertices other than u, |Z| <= 2(2m-1). By maximality every such rho contains a vertex of Z. Then rho followed by the step to u' is a SAW of word tau from u which passes a vertex of Z strictly between its ends.
By Lemma 6 the total weight is at most |Z| 2m (4 lambda)^m / q. Sum over at most h^2 pairs: O_{m,delta}(1/q).

(e) *Column sums.* Read backwards, an excursion word is again an excursion word, and "heavy" is symmetric in u and u'. So (c) and (d) can be repeated with the walk read backwards from u'. In (d), u' is now the common start, and the pair {u',u''} is replaced by the two parents of b (the second vertex of the SAW), both heavy partners of u'. In (c), the first step backwards goes to one of at most q children, the pieces have column sums at most lambda^(m_i) + eps', and the last step goes to a parent of b.

Choice of constants: first eps' so that k eps' and the error in (c) are below eps/3, then delta so that 2 sqrt(c(r) delta) < eps/3, then q1 so that all terms O(1/q) are below eps/3. QED

*Where the factor 2 went.* If b' could reach two heavy partners u', u'' of u, the three vertices u, u', u'' would be joined through many separate b', which planarity forbids. Two choices of a parent therefore occur only with ends that are light, and light pairs are sparse.

## 6. Summing over all words: proof of Theorem A
Fix lambda < 2/9. Then 1 - w > s = sqrt(2 lambda): at lambda = 2/9 we have w = 1/3 and s = 2/3, equality; for smaller lambda, w and s are smaller. Choose eta > 0 with
 c := 2 lambda/(1 - w - 2 eta)^2 < 1 and w + 2 eta < 1.

*Finitely many words.* For a sequence sigma = (tau_1, ..., tau_k), k >= 0, let |sigma| = sum |tau_i|. The sum over all sequences of lambda^|sigma| is 1/(1-w) < infinity. Choose N such that the part with |sigma| >= N is at most (1-c) eta/(8 lambda). Let S be the finite set of excursion words with |tau| <= N.
Put n_tau = |E_tau|, x = sum_{tau in S} n_tau, and let kappa be the sum of prod_i n_{tau_i} over all sequences from S with |sigma| >= N. For fixed N, kappa is a continuous function of the numbers n_tau near n_tau = lambda^|tau|, because there sum n_tau < 1.
By Proposition 7, for all large q: x <= w + eta and kappa <= (1-c) eta/(2 lambda). (Both are increasing in the n_tau, so upper bounds for the n_tau suffice.)

*All other words.* The depth of an excursion is its largest |height|. Let L_n be the norm of the kernel of all excursions of depth at most n whose word is not in S; L_0 = 0. Let D sigma U be such a word of depth at most n+1. Either all tau_i lie in S, and then |sigma| >= N; or some tau_i is not in S, and all tau_i have depth at most n. Hence
 L_{n+1} <= s^2 [ kappa + 1/(1 - x - L_n) - 1/(1 - x) ],
as long as x + L_n < 1. If L_n <= eta, the mean value theorem gives L_{n+1} <= 2 lambda kappa + 2 lambda L_n/(1 - w - 2 eta)^2 <= (1-c) eta + c eta = eta. So L_n <= eta for all n. G is finite, so all excursions have bounded depth, and |E| <= x + eta <= w + 2 eta.

Now s/(1 - |E|) <= sqrt(c) < 1. Lemma 4 bounds |P| by a constant that depends only on lambda, and then |C_G| <= 2|P| as soon as 36 t |P| <= 1, that is for all large q. QED

## 7. What is not proved
1. **CONJECTURED:** the walk method should give the constant 2 (all lambda < 1/4). Proposition 7 holds there word by word, and the sum over words converges. What fails is the control of very deep excursions: an error at depth n+1 is only bounded by 2 lambda/(1-w)^2 times the error at depth n, and this factor exceeds 1 for lambda > 2/9.
 Theorem A itself may fail there: |C_G| need not stay bounded, since steps up may really have two choices when no return is asked for. For periodic graphs only the excursions matter, so another norm would be needed as well.
2. **CONJECTURED:** lim M(q)/sqrt(q) = sqrt(e). Reason: when many vertices b_1, ..., b_n share two neighbours u and v, planarity lets only consecutive b_i interact directly, so they form a chain. Self-avoiding walks give the chain the factor (1+w/2)/(1-w/2), the exact Ising chain gives e^w; w = lambda e^w has a solution
 only for lambda <= 1/e. A proof would need a bound for all planar strips between u and v, and an argument with true correlations in place of walks.
3. The lower constant sqrt(e) is **CITED** [2], not improved. One simple attempt does not help:

**Lemma 8 (PROVED).** In an infinite Ising chain with alternating couplings x, y >= 0 the sum of all correlations with a given spin is e^(x+y)/cosh(x-y). So for given x+y equal couplings are best.
Proof. With a = tanh x, b = tanh y the sum is 1 + (a + b + 2ab)/(1 - ab) = (1+a)(1+b)/(1-ab). Now 1 + tanh x = e^x/cosh x and 1 - ab = cosh(x-y)/(cosh x cosh y). QED

4. q0 in Theorem A is not computed. For small q the theorem says nothing.

## 8. Checks (NUMERICAL, not part of any proof)
- sim/check.py: Catalan count of excursion words up to m = 7; w = 1/3 at lambda = 2/9; the word sum in Proposition 5; Lemma 3 on four random triangulations with 1500 vertices (at most 2 parents, at most 18 F-edges); Lemma 8; the walk bound for correlations on a graph with 6 spins; the recursion v -> lambda e^v behind the lower bound at q = 10^5.
- sim/check_words.py: walks counted from the definition on small planar graphs: Lemma 3, Lemma 6, |E_tau|/lambda^m for m <= 3 (largest value 1.000), growth of the SAW kernel for at most 6 steps.
All passed.

References: see README.md.
