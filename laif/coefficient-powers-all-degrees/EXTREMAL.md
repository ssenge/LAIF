# What an exception must look like: few distinct zeros

Notation as in [`ABOVE_TWO.md`](ABOVE_TWO.md): E, T_p, the compact families Q_V and D_p.

- Theorem 1: if v is in E, v > 2, and T_v Phi has a multiple zero at -1 for a function Phi of the limit class, then Phi has only finitely many distinct zeros.
- Theorem 2: for Phi in Q_V and 2+eps ≤ v ≤ 3 their number is at most D(eps,V).
- Corollary 3: [2,oo) is contained in E if no multiple zero occurs for functions with at most D(eps) distinct zeros.
- Theorem 4: a first exception in degree n has at most floor(n/2)+1 distinct zeros.
- Proposition 5: its coefficients satisfy that a_k^(p-1) is an exponential polynomial in k built on the multiple zeros.
- Proposition 6: an explicit class of coefficient sequences, in all degrees, that works for all p ≥ 2.

## 0. Setting

Phi(X) = X^m g(X)h(1/X) = sum_{k in Z} b_kX^k, g = e^{alpha X}prod(1+t_iX), h = e^{beta X}prod(1+s_iX), with alpha, beta ≥ 0, t_i, s_i > 0, all sums finite. Zeros: -1/t_i and -s_i.
From the bounds in `ABOVE_TWO.md`, Section 5: b_k ≤ C^{|k|+1}/|k|!, locally uniformly over the family. Fix p > 1. Put

c_k = b_k^{p-1}, L(u) = sum_k (-1)^k c_k u_k for u = sum u_kX^k, B_j = L(X^jPhi) = sum_k (-1)^k c_k b_{k-j}, Psi(X) = sum c_kX^k, A = T_pPhi = sum b_k^pX^k.

All sums converge absolutely, |B_j| ≤ C_R R^{-|j|} for every R, and on C\{0}

(0.1) F(z) := Psi(-1/z)Phi(z) = sum_j B_j z^{-j}.

F is not identically 0, being a product of two nonzero analytic functions on a connected set. B_0 = A(-1).

**First-order fact.** Let p in E, and let A have a zero of multiplicity mu ≥ 2 at -1. Then

(0.2) L(Phi) = 0; L(Phi/(1+t_iX)) = 0 and L(Phi/(1+s_i/X)) = 0 for all i; L(X Phi) = 0 if alpha > 0; L(Phi/X) = 0 if beta > 0.

Proof. The first is A(-1) = 0. Replace one t_i by t_i+eps, |eps| < t_i, of either sign. The new function is Phi+eps u, u = X Phi/(1+t_iX), and is again in the class, so its image under T_p is a locally uniform limit of X^{-l}·(real-rooted polynomials), and has only real zeros (Hurwitz). As p > 1,
T_p(Phi+eps u) = A+eps p A_1+o(eps) locally uniformly on C\{0}, A_1 = sum b_k^{p-1}u_kX^k (coefficients outside the support of b stay 0). If A_1(-1) != 0, the equation A = -eps p A_1+o(eps) near -1 has a nonreal solution for at least one sign of eps, as mu ≥ 2. So L(u) = 0, and Phi/(1+t_iX) = Phi-t_iu. The others are the same, with e^{(alpha+eps)X} for alpha > 0. ∎

(If t_i = 0 were moved, only eps > 0 is allowed; that gives a sign and no equation. This is why alpha > 0 is needed for L(XPhi) = 0.)

## 1. Finitely many distinct zeros

**Theorem 1.** Let v in E, v > 2, and let Phi be as in Section 0 with T_vPhi having a multiple zero at -1. Then the sets {t_i} and {s_i} are finite.

Proof. Take p = v. Consider

H(z) = sum_{j≥0} (-z)^jB_j,

an entire function by the bound on B_j. For z = t_i the function Phi/(1+t_iX) is analytic on C\{0}, its Laurent coefficients are sum_{j≥0}(-t_i)^jb_{k-j} (expansion for |X| < 1/t_i), and exchanging the absolutely convergent sums gives H(t_i) = L(Phi/(1+t_iX)) = 0.
Suppose {t_i} is infinite. As sum t_i < oo, the zeros t_i of H accumulate at 0, so H = 0 and **B_j = 0 for all j ≥ 0**.

(a) {s_i} infinite too. By X -> 1/X, B_j = 0 for all j ≤ 0. So F = 0, a contradiction.

(b) {s_i} finite. Now F(z) = sum_{j≥1}B_{-j}z^j is analytic at 0, and Phi(z) = e^{beta/z}R(z), where R has at most a pole at 0 and R is not 0. By (0.1) Psi(-1/z) = e^{-beta/z}F(z)/R(z) near 0, F/R meromorphic at 0 and not 0. With X = -1/z:

(1.1) Psi(X) = kappa X^r e^{beta X}(1+O(1/X)) as |X| -> oo, kappa != 0, r an integer.

If beta = 0, Psi has a pole or a removable singularity at oo, so c_k = 0 for large k. But g has infinitely many zeros, so b_k > 0 for all large k. Contradiction.
If beta > 0, Psi grows like e^{beta X} for X -> +oo. But c_k ≤ (C^{k+1}/k!)^{v-1} for k ≥ 0, so sum_{k≥0}c_kX^k has order at most 1/(v-1) < 1, and the part k < 0 is bounded near oo. Contradiction.
The case of infinite {s_i} follows by X -> 1/X. ∎


**Theorem 2.** For eps > 0, V > 0 there is D = D(eps,V) such that for every v in E∩[2+eps,3] and Phi in Q_V with D_v(Phi) = 0, Phi has at most D distinct zeros.

Proof. Otherwise there are such (v_l,Phi_l) with more than l distinct zeros; by symmetry and a subsequence, the number of distinct t_i of Phi_l tends to infinity, v_l -> v, Phi_l -> Phi in Q_V. E is closed, so v in E, and D_v(Phi) = 0 by continuity. The functions H_l of the last proof converge locally uniformly to H (the bounds on B_j are uniform on Q_V).
H_l has the distinct zeros t_i of Phi_l in [0,1]. If H were not 0, it would have finitely many zeros in |z| ≤ 2, and Hurwitz's theorem would bound the number of zeros of H_l in |z| ≤ 1. So H = 0: B_j = 0 for all j ≥ 0, for the pair (v,Phi).
By Theorem 1 Phi has finitely many distinct zeros. F(z) = sum_{j≥1}B_{-j}z^j is analytic at 0.  
- g not a polynomial: then alpha > 0, so b_k > 0 for all large k, and part (b) above applies word for word. Contradiction.  
- g a polynomial, h not: beta > 0. The support of (b_k), (c_k) is bounded above, so Psi(-1/z) has at most a pole at 0, while Phi has an essential singularity there. So F has an essential singularity at 0. Contradiction.  
- both polynomials: the support of (b_k) is [i0,i1]; i0 = i1 is impossible as A(-1) = 0. The coefficient B_{i1-i0} = (-1)^{i1}c_{i1}b_{i0} is not 0, against B_j = 0 for j ≥ 0. ∎

**Corollary 3.** For eps > 0 let V(eps) be from Theorem B of `ABOVE_TWO.md` and D(eps) = D(eps,V(eps)); let delta3 > 0 be such that [3-delta3,3] is in E (Theorem C there). Suppose that for every eps > 0 and every v in [2+eps,3-delta3] no function

&emsp;Phi = e^{alpha X+beta/X} prod_{i≤D(eps)}(1+t_iX)^{m_i}, alpha, beta ≥ 0, t_i > 0, m_i ≥ 0 integers,

has a multiple zero of T_vPhi at -1. Then [2,oo) is contained in E.

Proof. If [2,3] is not in E, let v be the supremum of the p in (2,3) that are not in E. Then 2 < v ≤ 3-delta3, and v is in E, as (v,3] is in E and E is closed. Put eps = (v-2)/2. There are p_l -> v, not in E, with 2+eps < p_l < v. By Corollary B1 of `ABOVE_TWO.md` there are Phi_l in Q_V, with the same V = V(eps), and D_{p_l}(Phi_l) = 0.
A limit Phi in Q_V has D_v(Phi) = 0 with v in E. By Theorem 2 it has at most D(eps) distinct zeros, and up to a factor const·X^l it is of the stated form. Contradiction. So [2,3] is in E, and E is closed under addition. ∎

So the infinite-dimensional compact family is replaced, for each choice of multiplicities, by one with at most D(eps)+2 real parameters. D(eps) is not computed.

## 2. Second order: at most about half of the zeros are distinct

Now a polynomial f = sum a_kX^k = C prod_{i=1}^d (X+r_i)^{m_i} of degree n, all r_i > 0 distinct. Let p > 1, and suppose T_p maps every polynomial of degree n with positive coefficients and real zeros to a real-rooted one, and that T_pf has a zero of multiplicity mu ≥ 2 at -1. This holds in two cases: if p is in E; and, after scaling X, for f and p = p₊ from Theorem 6 of `SMALL_DEGREES.md`, where n is the least degree with an exception p ≥ 2. In the second case T_{p₊} maps degree n to real-rooted polynomials, since every p > p₊ does. Put g = prod(X+r_i)^{m_i-1}, c = n-d = deg g,

&emsp;U = g·{polynomials of degree ≤ d}, dim U = d+1; N(u,w) = sum_{k=0}^n (-1)^k a_k^{p-2}u_kw_k on R^{n+1}.

The proof of (0.2) for the moves of the r_i stays in degree n, so it needs only the present hypothesis. It gives L = 0 on U (f/(X+r_i) and f span U), and N(f,u) = L(u). So f is in the radical of N on U.

**Theorem 4.** c ≥ floor((n+1)/2)-1, that is **d ≤ floor(n/2)+1**.

Proof. Move the zeros: for real W_1..W_d move one copy of r_i to r_i+eps W_i. f_eps = f+eps u+eps^2u_2+O(eps^3), u = sum W_i f/(X+r_i), u_2 = sum_{i<j}W_iW_jf/((X+r_i)(X+r_j)) in U. So L(u) = L(u_2) = 0, and with A_eps = T_pf_eps, which is smooth in eps,

(2.1) A_eps(-1) = (p(p-1)/2) N(u,u) eps^2 + O(eps^3).

Let x = X+1. By Weierstrass preparation A_eps = G_eps(x)(x^mu+e_1x^{mu-1}+...+e_mu) near x = 0, with G_0(0) != 0 and G, e_j smooth in eps, e_j(0) = 0; the mu roots are real for all small eps of both signs. Sum of squares of the roots = e_1^2-2e_2 ≥ 0, and e_1 = O(eps), so e_2 ≤ C eps^2 for both signs of eps; hence e_2'(0) = 0, e_2 = O(eps^2), and all roots are O(eps), e_j = O(eps^j).

*mu ≥ 3.* A_eps(-1) = G_eps(0)e_mu = O(eps^3), so N(u,u) = 0 for all u in U_0 := g·{deg ≤ d-1}. With f in the radical and U = U_0+Rf, N = 0 on U. N is nondegenerate on R^{n+1} with at most floor(n/2)+1 positive and floor((n+1)/2) negative squares, so d+1 = dim U ≤ floor((n+1)/2).

*mu = 2.* Let sg = ±1 be the sign of G_0(0). Real roots: 4e_2 ≤ e_1^2. e_1 = eps l(u)+O(eps^2), l linear in W. For l(u) = 0 (2.1) gives sg·N(u,u) ≤ 0. So sg·N ≤ 0 on a subspace of U_0 of codimension ≤ 1, and, adding the radical vector f, on a subspace U_1 of U with dim U_1 ≥ d.
The form sg·N on R^{n+1} is positive definite on a coordinate subspace of dimension P ≥ floor((n+1)/2) (the k with (-1)^k = sg). The two subspaces meet only in 0, so d+P ≤ n+1, d ≤ n+1-floor((n+1)/2) = floor(n/2)+1. ∎

For a first exception this improves d ≤ n-3 (Theorem 6 of `SMALL_DEGREES.md`) for every n ≥ 9, the first open degree: d ≤ 5 for n = 9 and d ≤ 6 for n = 10. For large n the zeros of a first exception have average multiplicity at least about 2.

## 3. The coefficients of an extremal polynomial

**Prop. 5.** In the situation of Section 2 there are real polynomials q_i, deg q_i ≤ m_i-2 (q_i = 0 if m_i = 1), with

(3.1) a_k^{p-1} = e(k) := sum_i q_i(k) r_i^k, k = 0,...,n.

Let mu = 2, sg as above, kappa_i the coefficient of k^{m_i-2} in q_i. Then  
(i) sg·kappa_i·(-1)^{M_i} ≥ 0 for m_i ≥ 2, M_i = sum of the m_j with r_j ≤ r_i;  
(ii) if p is in E, also sg·e(-1) ≤ 0 and sg·(-1)^n e(n+1) ≤ 0.

Proof. L vanishes on all multiples of g of degree ≤ n. The functionals on polynomials of degree ≤ n that do so have dimension c, and u -> (q(θ)u)(-r_i), θ = X d/dX, deg q ≤ m_i-2, are such functionals, c independent ones in total (Hermite interpolation). So L is a combination of them, and (q(θ)X^k)(-r_i) = (-1)^k q(k)r_i^k gives (3.1).  
(i) Split two copies of r_i into r_i±eps: f_eps = f-eps^2 f/(X+r_i)^2. So A_eps(-1) = -p eps^2 L(f/(X+r_i)^2)+O(eps^4), e_1 = O(eps^2), and 4e_2 ≤ e_1^2 gives sg·L(f/(X+r_i)^2) ≥ 0. By (3.1) only the term i contributes, with value kappa_i(m_i-2)!(-r_i)^{m_i-2}C prod_{j≠i}(r_j-r_i)^{m_j}.  
(ii) f(1+eps X), eps > 0, has the coefficients a_k+eps a_{k-1}, k ≤ n+1; the top one contributes eps^p a_n^p = o(eps). So T_p of it at -1 is eps p B_1+o(eps), and real zeros need sg·B_1 ≤ 0. The functional u -> sum(-1)^ke(k)u_k vanishes on all multiples of g, in particular on Xf: 0 = B_1+(-1)^{n+1}e(n+1)a_n. Same for f(1+eps/X): 0 = B_{-1}-e(-1)a_0 and sg·B_{-1} ≤ 0. ∎

Check: n = 4, f = (1+X)^4. (3.1) says that 1, 4^s, 6^s, 4^s, 1 (s = p-1) lie on a parabola: 4^s-1 = 3(6^s-4^s). This is the condition 2-2·4^p+6^p = 0 for the double zero of T_pf at -1.

In particular an extremal f always has a zero of multiplicity ≥ 2, and if all multiplicities are ≤ 2, a_k^{p-1} is a real combination of the r_i^k over the double zeros, with coefficients whose signs are given by (i).

## 4. An explicit class in all degrees

**Prop. 6.** Let n ≥ 1, s_1,...,s_l ≥ 1 real (l ≥ 0), w_0,...,w_n > 0 with w_k^2 ≥ 2w_{k-1}w_{k+1}, a_k = w_k prod_i binom(n,k)^{s_i}. Then sum a_k^pX^k has only real zeros for every real p ≥ 2.

Proof. sum binom(n,k)^{ps_i}X^k is real-rooted because ps_i ≥ 2, for all n and all real exponents ≥ 2, by Theorem 1.1 of [3] in the README. (w_k^p)^2 ≥ 2^p w_{k-1}^pw_{k+1}^p ≥ 4w_{k-1}^pw_{k+1}^p, so sum w_k^pX^k is real-rooted by the classical theorem of Hutchinson and Kurtz (strict inequality; equality by a limit). Coefficientwise products of real-rooted polynomials with positive coefficients are real-rooted (Malo). ∎

Here sum a_kX^k itself is not claimed to be real-rooted, so the class is not contained in the class of f that defines E.
