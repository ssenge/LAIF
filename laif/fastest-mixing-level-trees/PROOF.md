# Proof: fastest mixing chains on trees that never stay at an inner vertex

The numbers [1] to [5] are those of the reference list in [`README.md`](README.md).  

## 0. Setting and results

Rooted tree with n >= 1 levels of edges; a vertex of level i < n has m_i >= 1 children. M_k = m_0...m_{k-1} is the number of vertices of level k (M_0 = 1). Weights pi_k > 0 on the vertices of level k (not normalized). A chain P is reversible for pi and moves along edges or stays; it is given by the edge weights q_x = pi(x)P(x,x^-) >= 0 (x not the root, x^- its parent), subject to: the sum of the weights of the edges at x is at most pi(x). mu(P) = max(lambda_2, -lambda_N). The level of x is |x|. In cos(pi/(2n+1)), exp(2 pi i/m_0) and t = pi/(2n+1), pi is the number 3.14159... and i the imaginary unit; everywhere else pi is the law and i an index.  

**Level totals.** Pi_k = M_k pi_k. For a level-symmetric chain (weight q_k on all edges between levels k-1 and k) put Q_k = M_k q_k. The constraints are Q_k >= 0, Q_1 <= Pi_0, Q_k + Q_{k+1} <= Pi_k (1 <= k < n), Q_n <= Pi_n. The m_i enter only through the Pi_k. The chain that never stays at an inner vertex is  

    Q*_1 = Pi_0,   Q*_{k+1} = Pi_k - Q*_k,   so Q*_{k+1} = Pi_k - Pi_{k-1} + ... + (-1)^k Pi_0.   (0.1)

P* exists iff all Q\*\_k >= 0 and Q\*\_n <= Pi_n. If P* exists, put p_k = Q\*\_k/Pi_k (probability of the step up from level k) and r_k = 1 - p_k. For k < n, r_k is the probability of a step down; at a leaf r_n is the probability to stay. We have  

    p_1 = Pi_0/Pi_1,    p_{k+1} = r_k Pi_k/Pi_{k+1}.   (0.2)

Suppose that all Q\*\_k > 0. Let lambda* be the top eigenvalue and f > 0 the eigenvector (unique up to a factor, see Section 1) of the walk P* on levels 1..n killed at level 0, that is of  

    lambda f_k = p_k f_{k-1} + r_k f_{k+1} (1 <= k <= n),  f_0 = 0,  f_{n+1} := f_n,   (0.3)

nu = -lambda_N(P*), kappa = 1 - lambda*, d_k = f_k - f_{k-1}, and w_n = 0, w_{k-1} = d_k^2 - w_k. In the uniform case Pi_k = M_k.  

**Theorem 1 (characterization).** Let m_0 >= 2 and let P* exist.  
(a) If some Q\*\_k = 0, then P* minimizes neither lambda_2 nor mu.  
(b) Let all Q\*\_k > 0 and Q\*\_n < Pi_n. P* minimizes lambda_2 among all reversible chains on the tree iff w_k >= 0 for 0 <= k <= n-1. In that case it is the only minimizer, also if some w_k = 0. If Q\*\_n = Pi_n, the same holds with "for some w_n >= 0 all numbers w_{k-1} = d_k^2 - w_k are >= 0".  
(c) Let all Q\*\_k > 0. If nu <= lambda*, P* minimizes mu iff w_k >= 0 for 0 <= k <= n-1, and then it is the only minimizer. If nu > lambda*, it does not minimize mu. The second case contains Q\*\_n = Pi_n, where nu = 1.  
(d) If any fastest mixing chain never stays at an inner vertex, then P* is fastest mixing. So (a) to (c) decide for which level-regular trees with m_0 >= 2 there is a fastest mixing chain that never stays at an inner vertex.  

**Theorem 2 (the two ends of the spectrum).** Let m_0 >= 2, Pi_1 >= 2 Pi_0 and Pi_1 <= Pi_2 <= ... <= Pi_n. Then P* exists, all Q\*\_k > 0, and -lambda_N(P*) <= lambda_2(P*) = lambda*, with equality iff p_1 = ... = p_n = 1/2. Consequently P* is fastest mixing iff all w_k >= 0, and then it is the only fastest mixing chain. This covers the uniform law for all m_0 >= 2, m_i >= 1.  

**Theorem 3 (sufficient conditions).** Let m_0 >= 2, Pi_1 >= 2Pi_0.  
(a) If p_k <= 1/2 for 1 <= k <= n-1 (that is Pi_k >= 2Q\*\_k), and Q\*\_n <= Pi_n, then P* exists and is the only minimizer of lambda_2.  
(b) If in addition Pi_n >= Pi_{n-1}, then P* is the only fastest mixing chain.  
(c) If p_k <= 1/2 for all 1 <= k <= n, then P* is the only fastest mixing chain and -lambda_N(P*) <= cos(pi/(2n+1)) <= lambda_2(P*).  

**Corollary A (uniform law).** If m_i >= 2 for 0 <= i <= n-2 and m_{n-1} >= 1 (m_0 >= 2 also for n = 1), then P* is the only fastest mixing chain. This includes all m_i >= 2.  

**Theorem 4 (uniform law, single-child levels).** Let pi = 1.  
(a) m_0 = 1: P* is not fastest mixing, for every n >= 1. For m_0 >= 2: P* is fastest mixing iff all w_k >= 0.  
(b) If m_0 = 2, m_1 = ... = m_j = 1 for some j >= 1, and m_i >= 2 for j < i <= n-2, then P* is the only fastest mixing chain.  
(c) If m_0 >= 2, m_i = 1 and p_i <= 1/3 for some 1 <= i <= n-2, P* is not fastest mixing. This holds in particular if m_i = 1 and m_{i-1} >= 3 for some 1 <= i <= n-2.  
(d) n = 3, m_0 >= 2: P* is fastest mixing iff m_1 >= 2 or m_0 = 2. (m_2 plays no role.)  
(e) n = 4, m_0 >= 2: P* is fastest mixing iff one of these holds: m_1, m_2 >= 2; or (m_0,m_1) = (2,1); or m_1 = 2, m_2 = 1 and m_0 >= 2m_3 + 2.  

**Theorem 5 (conditions on the weights).** In [2, Section 7.2.2] it is stated that m_0 pi_1 > 2 pi_0 and 2 m_i pi_{i-1} pi_{i+1} > m_{i-1} pi_i^2 for i = 1, ..., k, with k <= n-1, suffice for the optimality of certain values on the first k+1 levels. We take k = n-1, as in [1, (1.2)], so that all levels are covered. The denominator of the formula in [2] is read as the product of the m_j, as in [1]; then the chain is P*. In level totals the conditions are  

    Pi_1 > 2 Pi_0,    2 Pi_{i-1} Pi_{i+1} > Pi_i^2  (1 <= i <= n-1).   (0.4)

They make P* the only fastest mixing chain for n <= 2, and the only minimizer of lambda_2 for n = 3. For n >= 3 the following examples satisfy (0.4) and suggest that a further hypothesis may be needed for mu:  
 n = 3: Pi = (2,5,7,5): P* exists and minimizes lambda_2, but -lambda_N(P*) > lambda_2(P*) and P* does not minimize mu.  
 n = 4: Pi = (1,3,5,5,9): mu(P*) = lambda_2(P*), and P* minimizes neither lambda_2 nor mu.  
 n >= 5: Pi = (2,5,7,5,3,1) and its continuations: the flows (0.1) do not give a chain.  
A sufficient set of conditions is (0.4) together with p_k <= 1/2 for 3 <= k <= n-1 and Pi_n >= Pi_{n-1}; then P* is the only fastest mixing chain. The strict inequalities (0.4) are not necessary (uniform law, m = (5,2)).  

Any Pi can be realized with any m, by pi_k = Pi_k/M_k; for example m = (2,1,...,1).  

## 1. Reduction to the levels

**Averaging.** For a chain with edge weights q, <(I-P)g,g>_pi = E_q(g) = sum_x q_x |g(x)-g(x^-)|^2. This is linear in q, so lambda_2 (a maximum of Rayleigh quotients over g orthogonal to 1 in l^2(pi)), -lambda_N and mu are convex in q. They are invariant under automorphisms, which are transitive on every level. Averaging a chain over the automorphisms gives a level-symmetric chain with no larger lambda_2, -lambda_N, mu. So a level-symmetric chain is a minimizer among all chains iff it is one among the level-symmetric ones. If a chain never stays at an inner vertex, neither does its average, and the average is P* by (0.1). This gives Theorem 1(d).  

**Sectors.** Let Q be level-symmetric with loops l_0 = Pi_0-Q_1, l_k = Pi_k-Q_k-Q_{k+1}, l_n = Pi_n-Q_n. Let S(Q) be the symmetric matrix on 0..n with S_{k,k-1} = Q_k/sqrt(Pi_k Pi_{k-1}), S_{kk} = l_k/Pi_k, and S_j its block on j+1..n. In the coordinates sqrt(Pi_k) g_k, S is P on functions that are constant on levels, and S_j is P on functions that vanish outside the subtrees at the children of a vertex v of level j, equal g_k c_i on level k of the i-th subtree, with sum c_i = 0 (possible iff m_j >= 2). Every eigenvalue of P comes from S or from some S_j with m_j >= 2: if an eigenfunction g is not constant on levels, there is an automorphism s that exchanges two subtrees at children of one vertex v and fixes the rest, with g o s != g; take v of the largest possible level j; then g is constant on the levels of each subtree at a child of v, and g - g o s is an eigenfunction of the second type.  
Hence for **m_0 >= 2** and all level-symmetric Q:  

    lambda_2 = top eigenvalue of B(Q) := S_0(Q).   (1.1)

Indeed B occurs; the S_j, j >= 1, are principal submatrices of B; and the second eigenvalue of S is at most the top eigenvalue of its principal submatrix B of codimension 1. Also, for all m,  

    -lambda_N = top eigenvalue of S^-(Q), which has the off-diagonal entries of S and the diagonal -l_k/Pi_k,   (1.2)

because conjugation with (-1)^k turns -S into S^-, and I + S^- is entrywise nonnegative, so blocks have no larger top eigenvalue.  

If all Q_k > 0, then B and I + S^- are irreducible and nonnegative; their top eigenvalues are simple with positive eigenvectors. For P* these are f in (0.3), f_k > 0 for k >= 1, and h_k > 0 with  

    nu h_0 = h_1,  nu h_k = p_k h_{k-1} + r_k h_{k+1} (1 <= k <= n),  h_{n+1} := -h_n.   (1.3)

**The increments.** Multiplying (0.3) by Pi_k: kappa Pi_k f_k = Q\*\_k d_k - Q\*\_{k+1} d_{k+1} for k < n, and kappa Pi_n f_n = Q\*\_n d_n. (kappa > 0, since kappa sum Pi_k f_k^2 = sum Q\*\_k d_k^2 > 0.) So  

    Q*_k d_k = kappa sum_{j>=k} Pi_j f_j,   hence d_k > 0;   kappa f_k = p_k d_k - r_k d_{k+1} (k < n).   (1.4)

In particular, for k < n: if p_k <= 1/2 then d_{k+1} < d_k.   (1.5)  

## 2. Proof of Theorem 1

(a) If Q\*\_k = 0 for some k, P* is reducible and lambda_2 = mu = 1. The chain with small positive weights on all edges has lambda_2 < 1 and mu < 1.  

(b) *Sufficiency and uniqueness.* Let zeta = exp(2 pi i/m_0) and f(x) = zeta^j f_{|x|} for x in the j-th subtree at the root, f(root) = 0. As m_0 >= 2, f is orthogonal to 1 in l^2(pi). With w(x) = w_{|x|} we have |f(x)-f(x^-)|^2 = w(x)+w(x^-), so for every chain P on the tree  
   E_q(f) = sum_x w(x) (pi(x) - pi(x)P(x,x)) <= sum_x w(x) pi(x),  
with equality for P*: inner vertices have no loop; at the leaves w_n = 0, or there is no loop. So <Pf,f> >= <P\*f,f> = lambda* |f|^2 and lambda_2(P) >= lambda* = lambda_2(P*).  
If lambda_2(P) = lambda*, then f attains the maximum of the Rayleigh quotient and is an eigenfunction, (I-P)f = kappa f. At a vertex x of level k >= 1 this says q_x d_k - sum_y q_y d_{k+1} = kappa pi_k f_k (y the children of x), and P* satisfies the same equations. As d_k > 0 by (1.4), induction from the leaves upward gives q_x = q\*\_x for all x. This does not use w_k > 0.  

*Necessity.* By Section 1 we may minimize over the polyhedron K of level-symmetric Q. Near P* all Q_k > 0, the top eigenvalue of B(Q) is simple, and lambda_2(Q) = max_g [1 - (sum_k Q_k (g_k-g_{k-1})^2)/sum Pi_k g_k^2], g_0 = 0. So lambda_2 is differentiable at P* and, with sum Pi f^2 = 1, its derivative in Q_k is -d_k^2. (So f alone gives the derivative. The multiplicity of lambda_2(P*) on the tree, at least m_0 - 1, is harmless: all sectors other than B stay below B for every level-symmetric Q, by (1.1).) lambda_2 is convex, so P* is a minimizer on K iff -grad lies in the normal cone of K at P*, which is generated by the gradients of the active constraints. Active are "Q_1 <= Pi_0" and "Q_k+Q_{k+1} <= Pi_k" for 1 <= k < n, and "Q_n <= Pi_n" iff Q\*\_n = Pi_n; the constraints Q_k >= 0 are not active. This means d_k^2 = w_{k-1}+w_k with w >= 0, and w_n = 0 if Q\*\_n < Pi_n.  

(c) (kappa > 0 by (1.4), so lambda* < 1.) If nu > lambda*, take P_eps = (1-eps)P* + eps I. Then -lambda_N(P_eps) = nu - eps(1+nu) and lambda_2(P_eps) = lambda* + eps kappa, so mu decreases for small eps.  
If nu < lambda*, then Q\*\_n < Pi_n, since otherwise nu = 1, and mu = lambda_2 in a neighbourhood of P* in K. By convexity local and global minimizers agree, and (b) gives the claim. For uniqueness: if mu(P) = mu(P*) = lambda* for some chain P, then lambda_2(P) <= lambda*, so P = P* by (b).  
If nu = lambda*: as lambda* < 1, we have nu < 1, so Q\*\_n < Pi_n, since otherwise P* has no loops and nu = 1. By (1.2), nu(Q) is the top eigenvalue of S^-(Q), simple near P*, with  
   1 - nu(Q) = min_g [sum_k Q_k(g_k-g_{k-1})^2 + 2 sum_k l_k g_k^2]/sum_k Pi_k g_k^2.  
As dl_k/dQ_k = dl_{k-1}/dQ_k = -1, with h normalized by sum Pi h^2 = 1 we get d nu/dQ_k = -(h_k-h_{k-1})^2 + 2h_k^2 + 2h_{k-1}^2 = (h_k+h_{k-1})^2 =: e_k^2. The subdifferential of max(lambda_2, nu) at P* is the segment between the two gradients. So P* minimizes mu iff for some theta in [0,1] the numbers W_n = 0, W_{k-1} = theta d_k^2 - (1-theta) e_k^2 - W_k are all >= 0. Put u_n = 0, u_{k-1} = e_k^2 - u_k. Then W_k = theta w_k - (1-theta) u_k. Step 1 of Section 4 shows h_0 > h_1 > ... > h_n > 0 (it uses only that all Q\*\_k > 0 and nu < 1), so e_1 > ... > e_n > 0, and downward induction gives 0 < u_k <= e_{k+1}^2 for k < n. If all W_k >= 0, then theta > 0, because theta = 0 would give W_{n-1} = -u_{n-1} < 0, and w_k >= (1-theta)u_k/theta >= 0 for k < n. Conversely, if all w_k >= 0, take theta = 1. Uniqueness follows as in the case nu < lambda*.  
If Q\*\_n = Pi_n, there are no loops, nu = 1 > lambda*, and the first case applies. QED  

## 3. Proof of Theorem 3(c) (comparison with the simple walk)

Let t = pi/(2n+1), so 0 < nt < pi/2, and p_k <= 1/2 for all k.  
*Upper bound for nu.* c_k = cos(kt) is positive and decreasing on 0..n, c_1 = cos(t) c_0, and c_{n+1} = -c_n because cos((n+1/2)t) = 0. As c_{k-1} >= c_{k+1} for 1 <= k <= n,  
   p_k c_{k-1} + r_k c_{k+1} <= (c_{k-1}+c_{k+1})/2 = cos(t) c_k.  
So c is a positive supersolution of (1.3) for cos t. Pairing with the positive eigenvector h in the weights Pi (the operator in (1.3) is symmetric there) gives nu <= cos t.  
*Lower bound for lambda\*.* s_k = sin(kt) is increasing on 0..n, s_0 = 0, s_{n+1} = s_n. As s_{k-1} <= s_{k+1}, p_k s_{k-1} + r_k s_{k+1} >= (s_{k-1}+s_{k+1})/2 = cos(t) s_k. Pairing with f > 0 gives lambda* >= cos t.  
(All p_k are positive: p_1 = Pi_0/Pi_1 and r_k >= 1/2 in (0.2).)  
*Weights.* By (1.5) d_1 > ... > d_n > 0. Downward induction: w_{n-1} = d_n^2 > 0, and if 0 < w_k <= d_{k+1}^2 with k >= 1, then w_{k-1} = d_k^2 - w_k lies in (0, d_k^2). So all w_k > 0 for k < n. As nu <= lambda*, every chain has mu(P) >= lambda_2(P) >= lambda* = mu(P*), with equality only for P = P* by Theorem 1(b). (Here p_n <= 1/2, so Q\*\_n < Pi_n.) QED  

**Theorem 3(a).** The proof of w_k > 0 used p_k <= 1/2 only for k <= n-1. Existence and positivity of Q*: 0 < p_k <= 1/2 for k < n, so Q\*\_{k+1} = r_k Pi_k > 0. With w_n = 0 the sufficiency part of Theorem 1(b) applies also if Q\*\_n = Pi_n. **Theorem 3(b)** follows from (a) and the lemma of Section 4, because p_k + p_{k+1} <= 1 for k <= n-2, and p_n = r_{n-1}Pi_{n-1}/Pi_n <= r_{n-1}.  

**Corollary A.** Pi_k = M_k, p_1 = 1/m_0 <= 1/2, p_{k+1} = r_k/m_k <= 1/2 whenever m_k >= 2. So p_k <= 1/2 for k <= n-1, and Pi_n >= Pi_{n-1}. For n >= 2 use Theorem 3(b), for n = 1 use 3(c). If m_{n-1} >= 2 too, 3(c) suffices.  

## 4. Proof of Theorem 2

**Lemma (dominance).** Let P* exist with all Q\*\_k > 0, p_1 <= 1/2 and p_k + p_{k+1} <= 1 for 1 <= k < n. Then nu <= lambda*, with equality iff all p_k = 1/2.  

By (0.2), p_{k+1} <= r_k is the same as Pi_{k+1} >= Pi_k (r_k > 0), and p_1 <= 1/2 is Pi_1 >= 2Pi_0. Under the hypotheses of Theorem 2, inductively 0 < p_1 <= 1/2 and 0 < p_{k+1} <= r_k < 1, so P* exists with all Q\*\_k > 0. Theorem 2 follows from the lemma and Theorem 1; if nu = lambda*, all p_k = 1/2 and Theorem 3(c) gives the optimality, with all w_k > 0.  

*Proof.* n = 1: lambda* = r_1 and (1.3) gives nu h_0 = h_1, nu h_1 = p_1 h_0 - r_1 h_1, so nu is the larger root of x^2 + r_1 x - p_1 = (x+1)(x-p_1), nu = p_1 <= r_1. Let n >= 2. All p_k lie in (0,1), since p_{k+1} <= 1 - p_k and p_k <= 1 - p_{k+1}. As r_n > 0, there is a loop at the leaves, so nu < 1.  

**Step 1 (the swap).** *nu is the top eigenvalue of the walk with p and r exchanged:*  

    lambda a_k = r_k a_{k-1} + p_k a_{k+1} (1 <= k <= n),  a_0 = 0,  a_{n+1} := a_n.   (4.1)

Let h > 0 be as in (1.3). Multiplying (1.3) by Pi_k gives (1-nu)Pi_k h_k = Q\*\_{k+1}(h_k-h_{k+1}) - Q\*\_k(h_{k-1}-h_k) for k < n (second term absent for k = 0). So h_0 > h_1 > ... > h_n > 0. Put phi_k = h_{k-1} - h_{k+1} for 1 <= k <= n (with h_{n+1} = -h_n); phi_k > 0. From (1.3), for 2 <= k <= n-1,  
   nu phi_k = [p_{k-1}h_{k-2} + r_{k-1}h_k] - [p_{k+1}h_k + r_{k+1}h_{k+2}] = p_{k-1} phi_{k-1} + r_{k+1} phi_{k+1}.  
For k = 1 the first bracket is h_1, and nu phi_1 = h_1 - p_2 h_1 - r_2 h_3 = r_2 phi_2 (for n >= 2). For k = n the second bracket is nu h_{n+1} = -nu h_n = -p_n h_{n-1} + r_n h_n, and  
nu phi_n = p_{n-1}(h_{n-2}-h_n) + h_n + p_n h_{n-1} - r_n h_n = p_{n-1} phi_{n-1} + p_n phi_n.  
So phi > 0 is an eigenvector for nu of the tridiagonal matrix T with T_{k,k-1} = p_{k-1}, T_{k,k+1} = r_{k+1}, diagonal (0,...,0,p_n). T is nonnegative and irreducible, so nu is its top eigenvalue. The matrix A of (4.1) has A_{k,k-1} = r_k, A_{k,k+1} = p_k and the same diagonal. The products of opposite entries agree, T_{k,k+1}T_{k+1,k} = r_{k+1}p_k = A_{k,k+1}A_{k+1,k}, so A and T have the same characteristic polynomial.  

**Step 2 (an identity).** Let lambda be any number, f a solution of lambda f_k = p_k f_{k-1} + r_k f_{k+1} and a one of lambda a_k = r_k a_{k-1} + p_k a_{k+1} for 1 <= k <= n, with f_{n+1} = f_n and a_{n+1} = a_n. Put p_{n+1} = r_n, r_{n+1} = 1 - p_{n+1} = p_n and  
   v_k = (r_k - p_k)(f_k a_k - f_{k-1}a_{k-1}) - lambda (f_k a_{k-1} - f_{k-1} a_k),   1 <= k <= n+1.  
Then v_{n+1} = 0 and  
   v_k = v_{k+1} - 2(1 - p_k - p_{k+1})(f_{k+1}a_{k+1} - f_k a_k).   (4.2)  
Check: (r_{k+1}-p_{k+1}) - 2(1-p_k-p_{k+1}) = -(r_k-p_k), so (4.2) says  
   (r_k-p_k)(f_{k-1}a_{k-1} - f_{k+1}a_{k+1}) = lambda a_k (f_{k+1}+f_{k-1}) - lambda f_k (a_{k+1}+a_{k-1}),  
and inserting the two equations for lambda a_k and lambda f_k on the right gives the left side.  

**Step 3.** Suppose nu > lambda*. Take lambda = nu. Let a be the positive eigenvector of (4.1), a_0 = 0. Let f be defined by f_n = f_{n+1} = 1 and downward by the equation in Step 2.  
*f_k > 0 for 0 <= k <= n:* otherwise let j be the largest index with f_j <= 0. Then g = (f_{j+1},...,f_n) > 0 satisfies B_j g >= nu g entrywise, where B_j is the walk (0.3) on the levels j+1..n killed at j. Pairing with the positive top eigenvector of B_j gives top(B_j) >= nu > lambda*, but B_j is a principal block of (0.3), so top(B_j) <= lambda*. Contradiction.  
*f and a are nondecreasing on 0..n+1, strictly on 0..n:* if f_{k+1} >= f_k > 0, then f_{k-1} = (nu f_k - r_k f_{k+1})/p_k <= (nu - r_k)f_k/p_k < f_k as nu < 1. The same with p and r exchanged for a.  
So all factors f_{k+1}a_{k+1} - f_k a_k in (4.2) are >= 0, and 1-p_k-p_{k+1} >= 0. Hence v_1 <= 0. But a_0 = 0 gives  
   v_1 = (r_1-p_1) f_1 a_1 + nu f_0 a_1 > 0,  
as r_1 >= p_1, nu > lambda* > 0 and f_0 > 0. Contradiction. So nu <= lambda*.  

**Step 4 (equality).** Let nu = lambda*. Now f is the eigenvector of (0.3), f_0 = 0 = a_0, both strictly increasing on 0..n as before, and v_1 = (r_1-p_1)f_1a_1 >= 0, v_1 <= 0. So p_1 = 1/2 and, by (4.2), p_k + p_{k+1} = 1 for 1 <= k <= n-1, so all p_k = 1/2. Conversely, if all p_k = 1/2, (0.3) and (4.1) agree. QED  

## 5. Proof of Theorem 4

Pi_k = M_k, nondecreasing; p_{k+1} = r_k/m_k.  

(a) m_0 = 1: for n = 1 the chain P* swaps the two vertices, mu = 1, not minimal. For n >= 2, Q\*\_1 = Pi_0 = Pi_1, so Q\*\_2 = 0 and P* is reducible, mu = 1, not minimal. For m_0 >= 2 use Theorem 2 (Pi_1 = m_0 >= 2).  

(b) p_1 = 1/2, so p_2 = ... = p_{j+1} = 1/2 as long as these indices are <= n, and later p_{k+1} = r_k/m_k <= 1/2 for m_k >= 2. So p_k <= 1/2 for k <= n-1 and Theorem 3(b) applies.  

(c) Let a = p_i <= 1/3, m_i = 1, k = i+1, so 2 <= k <= n-1, Pi_k = Pi_i, p_k = 1-a, r_k = a. Suppose all w_j >= 0. By (1.4), as f is strictly increasing and Pi nondecreasing,  
   kappa f_k/d_k = Q\*\_k f_k / sum_{j>=k} Pi_j f_j < p_k/(n-k+1),  
   d_{k+1}/d_k = (p_k - kappa f_k/d_k)/a > (1-a)(1 - 1/(n-k+1))/a.  
*k = n-1:* d_n/d_{n-1} > (1-a)/(2a) >= 1, so w_{n-2} = d_{n-1}^2 - d_n^2 < 0, a contradiction.  
*k <= n-2:* d_{k+1}/d_k > 2(1-a)/(3a). As p_{k+1} = a/m_k <= a < 1/2, (1.4) gives d_{k+2} < p_{k+1}d_{k+1}/r_{k+1} <= a d_{k+1}/(1-a). As w_{k-1} >= 0 and w_{k+2} >= 0, w_k <= d_k^2 and w_{k+1} <= d_{k+2}^2. So  
   d_{k+1}^2 = w_k + w_{k+1} <= d_k^2 + d_{k+2}^2 < d_{k+1}^2 [9a^2/(4(1-a)^2) + a^2/(1-a)^2],  
that is 4(1-a)^2 < 13a^2, or 4(1-2a) < 9a^2. For a <= 1/3 the left side is >= 4/3 and the right side <= 1. Contradiction. So some w_j < 0, and (a) applies.  
If m_{i-1} >= 3, then p_i = r_{i-1}/m_{i-1} <= 1/3 (with r_0 = 1).  

(d) m_1 >= 2: Corollary A. m_1 = 1, m_0 = 2: (b) with j = 1. m_1 = 1, m_0 >= 3: (c) with i = 1.  

(e) m_1, m_2 >= 2: Corollary A. m_1 = 1: m_0 >= 3 fails by (c); if m_0 = 2, then p_1 = p_2 = 1/2, p_3 = 1/(2m_2) <= 1/2, so Theorem 3(b) applies for every m_2. There remains m_1 >= 2, m_2 = 1: p_2 = (1-1/m_0)/m_1. This is <= 1/3, and P* fails by (c), unless m_1 = 2 and m_0 >= 4. (For m_1 = 2, m_0 = 2, 3 the condition m_0 >= 2m_3+2 also fails.) So let m = (m_0,2,1,m_3), m_0 >= 4. Then p_1, p_2 <= 1/2, p_3 = (1+1/m_0)/2, and d_1 > d_2 > d_3 by (1.5). w_2 = d_3^2 - d_4^2. If d_3 >= d_4, the d_k are nonincreasing and all w_k >= 0; if d_3 < d_4, w_2 < 0. By (1.4), d_4 <= d_3 iff (2p_3-1)d_3 <= kappa f_3, and kappa f_3/d_3 = p_3/(1 + m_3 f_4/f_3). So  
   P* fastest mixing  iff  1 + m_3 f_4/f_3 <= (m_0+1)/2.  
As f_4 > f_3, this forces 2m_3 < m_0 - 1, that is m_0 >= 2m_3+2. Conversely let m_0 >= 2m_3+2. From kappa f_4 = p_4 d_4, f_3/f_4 = 1 - kappa/p_4, with p_4 = (1-1/m_0)/(2m_3). The test function 1 on levels 1..4 gives kappa <= Q\*\_1/(Pi_1+...+Pi_4) = 1/(m_0(5+2m_3)). So kappa/p_4 <= 2m_3/((m_0-1)(5+2m_3)) < 1/(m_0-1), and m_3 f_4/f_3 < m_3(m_0-1)/(m_0-2) <= (m_0-1)/2. QED  

Examples: (4,2,1,1) works, (4,2,1,2) does not; (3,1,m_2) fails for every m_2.  

## 6. Proof of Theorem 5

*Level totals.* M_{i-1}M_{i+1} = M_i^2 m_i/m_{i-1}, so 2 m_i pi_{i-1}pi_{i+1} > m_{i-1}pi_i^2 is 2Pi_{i-1}Pi_{i+1} > Pi_i^2.  
*n <= 2, n = 3.* Let x = Pi_1/Pi_0 > 2. p_1 = 1/x < 1/2. (0.4) for i = 1 says Pi_2/Pi_1 > x/2, so p_2 = (1-1/x)Pi_1/Pi_2 < 2(x-1)/x^2 <= 1/2, because (x-2)^2 >= 0. For n <= 2 use Theorem 3(c). For n = 3, P* exists: let y = Pi_2/Pi_1 > x/2 and Pi_3/Pi_2 > y/2; then p_3 < 2(1-p_2)/y with p_2 = (1-1/x)/y, so p_3 < 2(y-1+1/x)/y^2. Since 1/x < 1/2 this is < (2y-1)/y^2 <= 1. Then use Theorem 3(a). The same formula p_2 <= 1/2 shows that for n = 2 the conditions (0.4) are contained in those of Theorem 3(c).  
*Sufficient set.* For every n >= 2, (0.4) gives p_1 < 1/2 and p_2 <= 1/2 as above. With p_k <= 1/2 for 3 <= k <= n-1 and Pi_n >= Pi_{n-1}, Theorem 3(b) applies.  
*n = 3, Pi = (2,5,7,5).* Here (0.4) reads 5 > 4, 28 > 25, 50 > 49. Q* = (2,3,4), and only the leaves have loops, r_3 = 1/5. With s = 37/40, exact pivots of the tridiagonal matrices show lambda_2(P*) < s < -lambda_N(P*), and mu(P') < s for P' = 0.997 P* + 0.003 I. (lambda_2(P*) = 0.91745..., -lambda_N(P*) = 0.92616...)  
*n = 4, Pi = (1,3,5,5,9).* 3 > 2, 10 > 9, 30 > 25, 90 > 25. Q* = (1,2,3,2). Let P' have Q' = (1,2,299/100,201/100), which satisfies all constraints. With s = 97239137/10^8, exact pivots show -lambda_N(P*) < s < lambda_2(P*) and mu(P') < s. (The reason is d_4 > d_3, so w_2 < 0.) An example with a larger gain, for lambda_2 only: Pi = (2,5,7,5,2), Q* = (2,3,4,1), Q' = (2,3,19/5,6/5), lambda_2(P') < 0.9307 < lambda_2(P*). In this example -lambda_N is above 0.9307 for both chains.  
*n >= 5.* Pi = (2,5,7,5,3,1): 5 > 4, 28 > 25, 50 > 49, 42 > 25, 10 > 9, so (0.4) holds. Q\*\_4 = 1, Q\*\_5 = Pi_4 - Q\*\_4 = 2 > 1 = Pi_5. For n = 5 the leaves would leave with probability 2; for n > 5, Q\*\_6 = Pi_5 - Q\*\_5 = -1 < 0, and Pi_6, Pi_7, ... can be chosen large enough for (0.4). QED  
The exact computations are in sim/exact.py (rational arithmetic; a symmetric tridiagonal matrix is below s iff all pivots of s - matrix are positive).  

**Two levels.** For n = 2, Case 2 of [2, Section 7.2.1] (2Pi_0 < Pi_1 and Pi_1^2 >= 2Pi_0Pi_2) gives q_0 = pi_0/m_0 and q_1 = (3m_0pi_1-2pi_0)pi_2/(2m_0(m_1pi_2+pi_1)). For the uniform law and m = (5,2) this is q_0 = 1/5, q_1 = 13/30, and the row of a level-1 vertex would sum to at least 1/5 + 26/30 = 16/15 > 1. For m = (3,1) it is q_0 = 1/3, q_1 = 7/12, which is a chain with lambda_2 = 0.8566..., while P* has q_1 = 2/3 and mu(P*) = lambda_2(P*) = 0.8538... . This hints at a possible gap in the formula of Case 2 for the uniform law. By Corollary A the optimum is P* in both examples; for m = (5,2) its weight on the lower edges is 2/5.  

## 7. Numerical cross-check

The proofs above and the exact arithmetic in sim/exact.py carry all claims. As a cross-check only, sim/check.py draws random weights on trees with up to 17 vertices, computes the optimum of mu or lambda_2 by a semidefinite program with one variable per edge, and compares it with the criterion of Theorem 1. One run with the seeds 1, 2, 3 treated 39192 cases. In all of them except 41 the two agree at solver tolerance. In these 41 cases the criterion says that P* is not optimal, and the gain found by the solver is below 2e-7, the tolerance used. The program prints each of them and computes with 60 digits that lambda_2 decreases in the direction given by the negative w_k, as the criterion says. Cases close to a tie are skipped and counted.  
