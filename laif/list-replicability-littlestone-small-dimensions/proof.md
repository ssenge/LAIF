# Proof: list replicability at small Littlestone dimension

Numbers in square brackets refer to the reference list of the root README. [691] is the source of the definition and of the family of laws in Section 2.

## 1. Definitions and result

Let X be a nonempty countable set and H a nonempty class of functions X -> {0,1}. For a law P on X x {0,1} put err_P(f) = P(f(x) != y). P is *realizable* if err_P(h) = 0 for some h in H.

A learner A (possibly randomized, possibly improper) is *(eps, L)-list replicable* for H if for every delta in (0,1) there is a finite n such that for every realizable P there is a set Lambda of at most L functions with

- P[A(S) in Lambda] >= 1 - delta for S ~ P^n, and
- err_P(f) <= eps for every f in Lambda.

LR_eps(H) is the least such L, and LR(H) = sup over eps in (0,1) of LR_eps(H). This is Definition 1.1 of [691].

A query tree is shattered by H if every root-to-leaf path is realized by a member of H. Ldim(H) is the largest depth of a complete shattered tree, with Ldim(empty) = -1. We write rk for Ldim. For a class A write A[x,b] = {h in A : h(x) = b}. If rk(A) = r >= 0, then for every x at least one of A[x,0], A[x,1] has rank below r.

Let V(d) = sup LR(H) over all nonempty countable X and all H with Ldim(H) = d. Put

    t(k) = k^2 + floor((k+1)^2 / 4),
    e_0 = e_1 = 1,  e_(j+1) = t(e_j) for j >= 1,  so e_1, ..., e_5 = 1, 2, 6, 48, 2904,
    U(d) = e_0 + e_1 + ... + e_d,  so U(0), ..., U(5) = 1, 2, 4, 10, 58, 2962.

The sequence e_j is nondecreasing.

**Theorem.** (Theorems 1 and 2 of the README.) For every d >= 0,

    2^d <= V(d) <= U(d).

In particular V(1) = 2, V(2) = 4, 8 <= V(3) <= 10, 16 <= V(4) <= 58 and 32 <= V(5) <= 2962. The upper bound holds for LR_eps(H) for every eps in (0,1) and every H with Ldim(H) = d. It is attained by a deterministic learner with sample size C_d eps^(-1) log(2/delta), where C_d depends only on d, and with a list that does not depend on delta. For fixed H and eps, one learner serves every delta.

Section 5 gives a self-contained proof of the bound LR(H) <= 1 + floor(m/2) for a class with m members, 2 <= m < infinity (Proposition 4 of the README, due to [694]).

**Comparison.** Theorem 1.2 of [691] gives 2^(d-1) <= V(d) <= 8d 2^(36d) for d >= 1, and [693] gives V(d) <= (d+2)^d. For finite classes, Theorem 25.7 and Section 25.3 of [692] give the upper bound a_(d-1) + 1 with a_0 = 1 and a_(j+1) = a_j (2 a_j + 1), that is 2, 4, 22, 904 for d = 1, ..., 4; the values 2 and 4 are exact there. For all countable domains, iterating the recursion of [693] gives the sum of (r+1)^r over 0 <= r <= d, that is 3, 12, 76, 701, 8477 for d = 1, ..., 5, as stated in [692]. The bound U(d) = 2, 4, 10, 58, 2962 for d = 1, ..., 5 holds for all countable domains. From d = 6 on the earlier sum is smaller (126126 against U(6) = 10545934). The lower bound 2^d is known in substance; see the remark at the end of Section 2.

## 2. Lower bound: V(d) >= 2^d

Let m = 2^(d+1) - 1, X = {0,1}^m, H = {h_1, ..., h_m} with h_i(x) = x_i.

**Dimension.** A shattered tree of depth s needs 2^s distinct functions, so Ldim(H) <= floor(log2 m) = d. Conversely any 2^k coordinates can be split into two halves by one x, so by induction any 2^d of the functions shatter a tree of depth d. Hence Ldim(H) = d.

**A continuous family of laws [691, Section 5].** Let D be the simplex of v in R^m with v_i >= 0 and sum 1. For nonempty S in [m] let P_S be uniform on {(x,y) : x_i = y for all i in S}, a set of 2^(m-|S|+1) <= 2^m pairs. For v in D let

    w_S(v) = |S| * max(0, min_{i in S} v_i - max_{i not in S} v_i)   (empty maximum = 0),   P_v = sum_S w_S(v) P_S.

For t in (0,1], the set {i : v_i >= t} equals S on a set of t of length w_S(v)/|S|. Integrating the size of this set over t gives sum_S w_S(v) = sum_i v_i = 1. Every S of positive weight contains each index i that maximizes v_i, so err_{P_v}(h_i) = 0 and P_v is realizable. Every such S also lies in supp(v). The map v -> P_v is continuous.

**Disjoint supports conflict.** Let v, v' in D have disjoint supports, and let x_i = 0 for i in supp(v) and x_i = 1 otherwise. Then P_v(x,0) >= 2^(-m) and P_{v'}(x,1) >= 2^(-m). So no f has error below 2^(-m) under both laws.

**Conclusion.** Put eps = 2^(-m-1) and let A be (eps, L)-list replicable for H. Take delta < 1/(L+1) and the corresponding n. For each f in {0,1}^X (a finite set) let q_f(v) = P[A(S) = f] for S ~ P_v^n, a continuous function on D, and let

    s_f(v) = max(0, q_f(v) - delta).

If s_f(v) > 0, then f is in the list of P_v, since functions outside it have total probability at most delta. So at most L of the numbers s_f(v) are positive, and each such f has err_{P_v}(f) <= eps. At least one is positive, because some f in the list has q_f(v) >= (1-delta)/L > delta. If v, v' have disjoint supports, no f has both s_f(v) > 0 and s_f(v') > 0.

Let Sigma = {u in R^m : sum |u_i| = 1}, an (m-1)-sphere. Write u = u^+ - u^- with u^+, u^- >= 0 of disjoint supports and let |.| be the sum norm. Define Psi: Sigma -> R^F, F = {0,1}^X, by

    Psi(u)_f = |u^+| s_f(u^+/|u^+|) - |u^-| s_f(u^-/|u^-|),

where a term with |u^+| = 0 or |u^-| = 0 is 0. Psi is continuous (the s_f are bounded) and odd. The two terms are never both nonzero for the same f, so Psi(u) is nonzero and has at most 2L nonzero coordinates.

Suppose m > 2L. Choose a linear map T: R^F -> R^(m-1) whose columns are in general position. As 2L <= m-1, any 2L columns are linearly independent, so T Psi(u) != 0 for all u. Then T Psi is a continuous odd map from an (m-1)-sphere to R^(m-1) without a zero, which contradicts the Borsuk-Ulam theorem. Hence L >= m/2, and since m = 2^(d+1) - 1 is odd, L >= 2^d. So LR(H) >= 2^d. ∎

*Remark.* This lower bound is known in substance. The value 1 + floor(m/2) for m coordinate projections is due to [694]. For d >= 1 and m = 2^(d+1) - 2 the dimension is still d and this value is 2^d. At d = 2, six projections already give 4, and at d = 3, fourteen projections give 8 [692]. The proof above is included to keep the text self-contained.

## 3. Upper bound: combinatorial part

Fix H with rk(H) = d >= 1. (For d = 0 the class is a single function and LR = 1.) "Subclass" means nonempty subset of H.

**Partition trees.** A finite query tree partitions a subclass A into the nonempty classes that reach its leaves. For s >= 0 let p_s(A) in {1, 2, ..., infinity} be the least number of nonempty leaf classes in a finite tree all of whose leaf classes have rank at most s.

(a) If B is a subset of A, then p_s(B) <= p_s(A): use the same tree.

(b) If a finite tree partitions A into A_1, ..., A_k, then p_s(A) <= p_s(A_1) + ... + p_s(A_k): attach trees at the leaves.

(c) p_0(A) = |A|, since classes of rank 0 are the singletons and finitely many distinct functions are separated by a finite tree.

(d) **Centre.** Let s >= 1, rk(A) <= s and p_(s-1)(A) >= 3. Then for every x exactly one label b has rk(A[x,b]) = s. Two such labels would give rk(A) >= s+1. No such label would give p_(s-1)(A) <= 2 by querying x. Call the function x -> b the *centre* c_A. If all members of A have the same value at x, then c_A(x) is this value.

(e) Let B be a subset of A with rk(A) <= s and p_(s-1)(B) >= 3. Then p_(s-1)(A) >= 3 and c_B = c_A, because rk(B[x,b]) = s implies rk(A[x,b]) = s.

Put p_s(empty) = 0. Then (a) and (b) also hold when some of the classes are empty.

**Lemma A.** Let s >= 1 and k >= 1, and write p = p_(s-1). Let B be a subclass of a subclass A. Let a finite tree partition A into nonempty classes A_1, ..., A_k' with k' <= k, all of rank at most s. Let a finite tree T partition B into at most k nonempty leaf classes, all of rank at most s, and let S be a leaf class of T with the largest value p(S). If p(B) > t(k), then p(S ∩ A_i) >= 3 for some i. For this i, p(S) >= 3, p(A_i) >= 3 and c_S = c_{A_i}.

*Proof.* Suppose first that p(B) is infinite. By (b) for the tree T some leaf class has infinite p, so p(S) is infinite. The tree of A partitions S into the classes S ∩ A_i, so by (b) some p(S ∩ A_i) is infinite.

Now let p(B) be finite, and suppose that p(S ∩ A_i) <= 2 for all i. We show p(B) <= t(k).

*Each A_i has at most one large intersection.* Fix i and run T on D = B ∩ A_i, which has rank at most s. At each node at most one of the two classes into which the current class is split has rank s, since two of them would give rank at least s+1. So at most one leaf class L of T has rk(L ∩ A_i) = s. If it exists, call it the main leaf class of i. For every other leaf class L the rank of L ∩ A_i is at most s-1, so p(L ∩ A_i) <= 1.

*Counting.* Let M be the set of all i whose main leaf class is S, and let mu = |M|. For i in M we have p(S ∩ A_i) <= 2 by assumption, and for all other i we have p(S ∩ A_i) <= 1. As there are at most k indices, (b) gives

    p(S) <= 2 mu + (k - mu) = k + mu.

By the choice of S, every leaf class L has p(L) <= p(S) <= k + mu. If L is the main leaf class of no i, then all p(L ∩ A_i) <= 1, and (b) gives p(L) <= k.

If mu = 0, then every leaf class has p(L) <= p(S) <= k, so p(B) <= k^2 <= t(k) by (b).

Let mu >= 1. Each i has at most one main leaf class, so the leaf classes other than S that are main for some i belong to different indices i outside M. There are at most k - mu of them. Together with S, at most k - mu + 1 leaf classes have p(L) > k, and each of these exceeds k by at most mu. As T has at most k leaf classes, (b) gives

    p(B) <= k^2 + mu (k + 1 - mu) <= k^2 + floor((k+1)^2 / 4) = t(k),

because the integer mu (k + 1 - mu) is at most (k+1)^2 / 4. This contradicts p(B) > t(k).

So p(S ∩ A_i) >= 3 for some i. By (a), p(S) >= 3 and p(A_i) >= 3. By (e), applied to S ∩ A_i in S and to S ∩ A_i in A_i, c_S = c_{S ∩ A_i} = c_{A_i}. ∎

**Phases.** For a subclass A let phi(A) = 0 if rk(A) = d. Otherwise let phi(A) be the largest j in {1, ..., d} with p_(d-j)(A) <= e_j. This exists because rk(A) <= d-1 gives p_(d-1)(A) = 1 = e_1. By (a), if B is a subset of A then phi(B) >= phi(A).

To each subclass A we assign a finite set G(A) of functions and one function F(A) in G(A).

- *phi(A) = 0.* Let g(x) = b if rk(H[x,b]) = d (at most one such b), and g(x) = 0 if there is no such b. Put F(A) = g, G(A) = {g}.
- *phi(A) = j with 1 <= j < d.* Let s = d-j >= 1. Fix a tree that partitions A into at most e_j classes A_i of rank at most s. Let G(A) be the set of centres c_{A_i} over those i with p_(s-1)(A_i) >= 3. Let S be the first class with the largest value p_(s-1)(A_i), and let F(A) = c_S. By maximality of j, p_(s-1)(A) > e_(j+1) = t(e_j), so Lemma A with B = A, k = e_j and the fixed tree in both roles gives p_(s-1)(S) >= 3. So F(A) is defined and lies in G(A).
- *phi(A) = d.* By (c), |A| <= e_d. Let G(A) = A and let F(A) be the lexicographically least member of A for a fixed enumeration of X.

**Lemma 1.** Let A be a subclass with phi(A) = j.
1. |G(A)| <= e_j.
2. If all members of A have the same value at x, every f in G(A) has this value at x.
3. If B is a subclass of A with phi(B) = j, then F(B) is in G(A).

*Proof.* (1) is clear. (2) For j = 0: if A is contained in H[x,b], then rk(H[x,b]) = d, so g(x) = b. For 1 <= j < d use (d) for A_i. For j = d it is clear. (3) For j = 0 it is clear, and for j = d, F(B) is in B, which is contained in A = G(A). Let 1 <= j < d and s = d-j. As phi(B) = j < d, p_(s-1)(B) > e_(j+1) = t(e_j). F(B) = c_S for a class S with the largest value of p_(s-1) in the fixed partition of B. Lemma A with k = e_j, the fixed tree of A and the fixed tree T of B gives an i with p_(s-1)(A_i) >= 3 and c_S = c_{A_i}. So F(B) = c_{A_i} is in G(A). ∎

**The case d = 2 explicitly.** Phase 0: rank 2, output g. Phase 1: rank 1 and at least three members, output the function that sends x to the one label taken at x by at least two members; it does not change when A shrinks within this phase. Phase 2: one or two members, output one of them. Along a decreasing chain of subclasses this gives at most 1 + 1 + 2 = 4 different functions.

**The case d = 3 explicitly.** Phase 0: rank 3, output g. Phase 1: rank at most 2, and no single query splits A into two classes of rank at most 1; output the centre of A, one function. Phase 2: A has at least 7 members and is of rank at most 1 or is split by one query into two classes of rank at most 1; output the centre of the larger part, so at most 2 functions. Phase 3: at most 6 members, output one of them. This gives at most 1 + 1 + 2 + 6 = 10 different functions.

## 4. Upper bound: the learner

For a finite sample S let H_S be the set of h in H consistent with S. Write phi(S), G(S), F(S) for phi(H_S), G(H_S), F(H_S). If H_S is empty, put phi(S) = d, G(S) = {0}, F(S) = 0; for realizable P this has probability 0. By Lemma 1(2), F(S) is consistent with S whenever H_S is nonempty.

The set H_S, and hence phi(S), G(S) and F(S), depends only on the set of sample points in S, not on their order or multiplicity. This is used in Steps 2 and 4.

**What is used.** Apart from this, the argument uses only that phi takes values in {0, ..., d} and does not decrease when the class shrinks, that F(A) is in G(A), Lemma 1, and e_j <= E for all j. Section 5 uses it with other phases.

**Constants (depending only on d).** Let E = e_d, the largest of the numbers e_j, and gamma = 1/(2(E+1)). Choose an integer N >= 2 with (1-gamma)^(N-1) <= 1/(8E). Let kappa = 1/(120 N E) and K = ceil(d/kappa). Given eps, let n_0 = ceil(ln(2E)/eps) and n_i = N^i n_0 for 0 <= i <= K.

Fix a realizable P. Let S_i denote a sample of size n_i, taken as a prefix of S_(i+1). Define, for 0 <= i < K,

    r_i = P[phi(S_i) != phi(S_(i+1))],     p_i(f) = P[F(S_(i+1)) = f].

**Learner.** Given a sample of size n, let R = floor(n / (n_1 + ... + n_K)). If R = 0, output 0. Otherwise use disjoint parts of the sample to form, for each i < K, R independent copies of S_(i+1). Let r'_i be the observed frequency of phi(S_i) != phi(S_(i+1)), and p'_i(f) the observed frequency of F(S_(i+1)) = f. Take the least i with r'_i <= 2 kappa and output a function f that maximizes p'_i(f), with a fixed tie rule. If there is no such i, output 0. This is one deterministic map on samples of all sizes. It depends on H and eps, but not on delta.

The outputs F(S) take countably many values, as there are countably many finite samples. By Hoeffding's inequality and the Dvoretzky-Kiefer-Wolfowitz inequality (applied to an enumeration of these values), there is an absolute constant c such that for R >= c kappa^(-2) log(2K/delta) the following event has probability at least 1 - delta:

    (Est)  |r'_i - r_i| <= kappa and |p'_i(f) - p_i(f)| <= kappa for all i < K and all f.

This holds for a sample size n = C_d eps^(-1) log(2/delta) with a suitable C_d, since n_1 + ... + n_K is at most 1/eps times a constant that depends only on d.

Call i *stable* if r_i <= 3 kappa. Let

    Lambda = {f : there is a stable i < K with p_i(f) >= 1/(2E)}.

Lambda depends on P and eps but not on delta.

**Step 1: on (Est) an index is selected and it is stable.** Along the prefixes, phi(S_i) is nondecreasing with values in {0, ..., d}, so the sum over i < K of E[phi(S_(i+1)) - phi(S_i)] is at most d. Hence some i has r_i <= d/K <= kappa, and then r'_i <= 2 kappa. The selected i has r_i <= 3 kappa.

**Step 2: a stable i has a function with p_i(f) >= 3/(4E).** Split S_(i+1) into N independent blocks T_1, ..., T_N of size n_i. The sample points are exchangeable, and phi depends only on the set of sample points, so the pair (phi(T_l), phi(S_(i+1))) has the same law as (phi(S_i), phi(S_(i+1))). Hence P[phi(T_l) != phi(S_(i+1))] <= 3 kappa for each l. So with probability at least 1 - 3 N kappa >= 7/8 all blocks have the phase of S_(i+1), and then Lemma 1(3) gives F(S_(i+1)) in G(T_1) ∩ ... ∩ G(T_N).

Let W = {f : P[f in G(S_i)] >= 1 - gamma}. As |G| <= E always, |W| (1-gamma) <= E, so |W| < E+1 and |W| <= E. The probability that some f in G(T_1) outside W lies in all of G(T_2), ..., G(T_N) is at most E (1-gamma)^(N-1) <= 1/8. So F(S_(i+1)) is in W with probability at least 3/4, and some f in W has p_i(f) >= 3/(4E).

On (Est) the output f therefore has p_i(f) >= 3/(4E) - 2 kappa >= 1/(2E) for a stable i. So the output is in Lambda with probability at least 1 - delta.

**Step 3: every f in Lambda has err_P(f) <= eps.** F(S_(i+1)) is consistent with S_(i+1), so (1 - err_P(f))^(n_(i+1)) >= p_i(f) >= 1/(2E). If err_P(f) > eps, the left side is below exp(-eps n_0) <= 1/(2E), a contradiction.

**Step 4: |Lambda| <= U(d).** Let i be stable. Take two disjoint, hence independent, blocks T_1, T_2 of size n_i inside S_(i+1). As in Step 2, H_S depends only on the set of sample points, so each block has the phase of S_(i+1) except with probability at most 3 kappa. So T_1 and T_2 have equal phases with probability at least 1 - 6 kappa. Write q_j = P[phi(S_i) = j]. Then

    1 - 6 kappa <= P[phi(T_1) = phi(T_2)] = sum_j q_j^2 <= max_j q_j,

because sum_j q_j = 1. As 1 - 6 kappa > 1/2, there is a unique phase j(i) with P[phi(S_i) = j(i)] >= 1 - 6 kappa, and then P[phi(S_(i+1)) = j(i)] >= 1 - 9 kappa.

Fix a phase j, let a be the least stable index with j(a) = j, and let Lambda_j be the set of f with p_i(f) >= 1/(2E) for some stable i with j(i) = j. Take such f and i. Then i >= a, so S_(i+1) contains N disjoint blocks T_1, ..., T_N of size n_a, since N n_a <= n_(i+1). Each T_l is distributed like S_a, and a is stable. Let

    pi(f) = P[phi(S_a) = j and f in G(S_a)].

With probability at least 1 - 9 kappa - 6 N kappa >= 1 - 15 N kappa, the sample S_(i+1) and all blocks have phase j, and then F(S_(i+1)) is in every G(T_l) by Lemma 1(3). Therefore

    1/(2E) <= p_i(f) <= pi(f)^N + 15 N kappa = pi(f)^N + 1/(8E).

If pi(f) < 1 - gamma, the right side is at most 1/(8E) + 1/(8E), a contradiction. So pi(f) >= 1 - gamma for every f in Lambda_j. Summing over f and using |G(S_a)| <= e_j when phi(S_a) = j,

    |Lambda_j| (1 - gamma) <= e_j.

Since (e_j + 1)(1 - gamma) >= e_j + 1 - 1/2 > e_j, we get |Lambda_j| <= e_j. Every f in Lambda is in some Lambda_j with 0 <= j <= d, so |Lambda| <= e_0 + ... + e_d = U(d). ∎

Sections 2 to 4 prove the theorem. For d = 2 both bounds are 4.

## 5. Classes with few members

**Proposition (Theorem E of [694]).** Let H be a class with m members, 2 <= m < infinity, on a nonempty countable set X. Then LR(H) <= 1 + floor(m/2).

*Proof.* Let D = floor(m/2) >= 1. For a subclass A define phi, G and F as follows.

- *|A| > m/2.* Let phi(A) = 0. Let g(x) = 1 if more than m/2 members of H have the value 1 at x, and g(x) = 0 otherwise. Put F(A) = g and G(A) = {g}.
- *|A| <= m/2.* Let phi(A) = D + 1 - |A|, a number in {1, ..., D}. Let F(A) be the lexicographically least member of A for a fixed enumeration of X, and G(A) = {F(A)}.

If B is a subset of A, then |B| <= |A|, so phi(B) >= phi(A). Lemma 1 holds with e_0 = ... = e_D = 1. (1) is clear. (2) Let all members of A have the value b at x. If |A| > m/2, then more than m/2 members of H have the value b at x, so g(x) = b. If |A| <= m/2, then F(A) is a member of A. (3) Let B be a subclass of A with phi(B) = phi(A). In phase 0, F(B) = g is in G(A). In the other phases |B| = |A|, so B = A.

Section 4 applies with D in place of d and with E = 1. The list has at most e_0 + ... + e_D = 1 + floor(m/2) members, for every eps in (0,1). ∎

**Consequence.** If LR(H) >= 9, then H has at least 16 members. This holds in every Littlestone dimension, in particular at dimension 3. By [694] the bound is attained by m coordinate projections. The 16 coordinate projections have the value 9, and their Littlestone dimension is 4.

## 6. Scope

The theorem concerns total binary classes on countable domains and realizable laws. The learner is improper, needs unrestricted computation, and C_d is very large. For d >= 3 the two bounds do not meet. U(d) grows doubly exponentially; from d = 6 on the earlier bound obtained by iterating the recursion of [693] is smaller, and the exponential order for large d is due to [691].
