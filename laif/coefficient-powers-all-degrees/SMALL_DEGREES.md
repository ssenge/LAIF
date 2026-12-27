# Exponents at least 2 up to degree 11, and the shape of a first exception

Notation. f(X) = sum_{j=0}^n a_j X^j, all a_j > 0, all zeros real (hence negative). T_p f = sum a_j^p X^j.
Steps marked [cert] are computer algebra with exact integer polynomials or interval arithmetic.

## Theorem 5

Let f have degree n, positive coefficients and only real zeros. Then T_p f has n distinct negative zeros if
n ≤ 8 and p ≥ 2; n = 9 and p ≥ 2.2441; n = 10 and p ≥ 2.5076; n = 11 and p ≥ 2.7362.
(That T_p f has only real zeros for p = 2, 3, ... is classical in every degree.)

n = 1 is trivial. For n = 2 the discriminant is a_1^{2p} - 4 (a_0a_2)^p > 0, because a_1^2 ≥ 4 a_0a_2 and p > 1. Let n ≥ 3.

### Step 0. Quantities
For 1 ≤ k ≤ n-1 let t_k = (a_{k-1}/a_{k+1})^{1/2} and c_i = c_i^{(k)} = a_{k+i} t_k^i / a_k (c_i = 0 if k+i is outside 0..n). Define

&emsp;S_k(f,p) = sum_i (-1)^i c_i^p = (-1)^k T_p f(-t_k^p) / (a_k^p t_k^{kp}).  

Let x_j = a_{j-1}a_{j+1}/a_j^2 (1 ≤ j ≤ n-1). Newton: x_j ≤ X_j := j(n-j)/((j+1)(n-j+1)) < 1. Let X = max_j X_j.
Then c_0 = 1, c_1 = c_{-1} = x_k^{1/2}, and for i ≥ 1

&emsp;c_{±(i+1)} / c_{±i} = x_k^{1/2} x_{k±1} ... x_{k±i} < 1.      (1)  

**If S_k(f,p) > 0 for all 1 ≤ k ≤ n-1, then T_p f has n distinct negative zeros.** Since a_{j-1}/a_j is increasing in j,
t_1 < t_2 < ... < t_{n-1}. T_p f is positive at 0, has sign (-1)^k at -t_k^p, and sign (-1)^n near -∞: n sign changes.

### Step 1. The flow f(X+e)
Let f_e(X) = f(X+e), e ≥ 0. It has positive coefficients and real zeros. S_k is unchanged when f is replaced by
C f(sX), C,s > 0. As e → ∞, f_e(eX)/f_e(0) = prod_i (X + (r_i+e)/e)/((r_i+e)/e) → (1+X)^n. So S_k(f_e,p) → S_k((1+X)^n,p).
If S_k(f_e,p) is nonincreasing in e, then

&emsp;S_k(f,p) ≥ S_k((1+X)^n,p).      (2)  

Now d a_j/de = (j+1)a_{j+1} = lam_j a_j with lam_j = (j+1)a_{j+1}/a_j, lam_n = 0. Hence d(log c_i)/de = mu_i with

&emsp;mu_i = lam_{k+i} - lam_k + i (lam_{k-1} - lam_{k+1})/2,   mu_0 = 0,  mu_1 = mu_{-1} = delta_k/2,  
&emsp;delta_j = lam_{j-1} + lam_{j+1} - 2 lam_j   (1 ≤ j ≤ n-1),  
&emsp;dS_k/de = p sum_i (-1)^i c_i^p mu_i.      (3)  

The second difference of mu at i is delta_{k+i}. So for i ≥ 1 (and mirrored, with delta_{k-l}, for -i)

&emsp;mu_i = (i/2) delta_k + sum_{l=1}^{i-1} (i-l) delta_{k+l}.      (4)  

**Lemma 1.** delta_j ≥ 0. *Proof.* Let g = f^{(j-1)}, of degree m = n-j+1 ≥ 2, with zeros -s_i, and let P_q = sum_i s_i^{-q}. At 0:
g'/g = P_1 = lam_{j-1}, and u = g''/g' = P_1 - P_2/P_1 = lam_j > 0, and g'''/g'' = u + u'/u = lam_{j+1}. With psi = g'/g, u = psi + psi'/psi:
delta_j = u'/u - psi'/psi = (log(u/psi))', and u/psi = 1 + psi'/psi^2 has derivative (psi psi'' - 2 psi'^2)/psi^3 = 2(P_1P_3 - P_2^2)/P_1^3 ≥ 0
by Cauchy-Schwarz (psi' = -P_2, psi'' = 2P_3). ∎

So all mu_i ≥ 0.

### Step 2. Two families of polynomial inequalities [cert]
With constants α, K depending on n (delta_j and x_j are 0 outside 1..n-1):

    (Q) x_j x_{j±1}^2 (delta_j + delta_{j±1}) ≤ α delta_j   (minus sign: 2 ≤ j ≤ n-1; plus sign: n/2 ≤ j ≤ n-2)
    (A) x_k x_{k+1}^2 (delta_k+delta_{k+1}) + x_k x_{k-1}^2 (delta_k+delta_{k-1}) ≤ K delta_k   (n/2 ≤ k ≤ n-1)

| n | α | K | X | 2X^5+α X^2 |
|---|---|---|---|---|
| 3..8 | 1 | 1 | ≤ 16/25 | ≤ 0.625 |
| 9 | 1 | 1.16 | 2/3 | 0.708 |
| 10 | 1 | 1.32 | 25/36 | 0.806 |
| 11 | 6/5 | 1.45 | 5/7 | 0.985 |

Proof (computer algebra, exact). Everything in (Q) and (A) at index j involves only a_{j-2}, a_{j-1}, .... Let l = j-2 (for (Q) with + and small
j the same window is used). f^{(l)} has degree m = n-l and only negative zeros -1/z_i, z_i > 0, so a_{l+i} = const·binom(n,l+i) e_i(z)/binom(m,i).
Multiply each inequality by its positive denominators (delta_j a_{j-1}a_ja_{j+1} is a polynomial in the a's). By symmetry in z order
z_1 ≤ z_2 ≤ ..., and substitute (with t_0 > 0) z_1 = t_0, z_2 = t_0+t_1, ..., with t_i ≥ 0. In every case the resulting polynomial
(right side minus left side) has only nonnegative integer coefficients. Script `sim/cert.py`.

### Step 3. Monotonicity
Let k ≥ n/2 and T_i^{±}(p) = c_{±i}^p mu_{±i} ≥ 0, and T_i = T_i^+ + T_i^-.

**(B) T_{i+1}^{±}(p) ≤ T_i^{±}(p) for i ≥ 2, p ≥ 2.** By (1) and p ≥ 2 it suffices to take p = 2. Let c_{i+1} be nonzero, that is k+i+1 ≤ n (otherwise trivial) and
D = (c_{i+1}/c_i)^2 = x_k x_{k+1}^2 ... x_{k+i}^2 ≤ X^5. By (4), mu_{i+1} = ((i+1)/2) delta_k + sum_{l=1}^{i} (i+1-l) delta_{k+l}.
(Q) at j = k+i-1 gives D delta_{k+i} ≤ α X^2 delta_{k+i-1}, because the factors of D left over are
x_k (prod_{l=1}^{i-2} x_{k+l}^2) x_{k+i-1} ≤ X^2. Compare with mu_i in (4): the coefficient of delta_{k+l} for 0 ≤ l ≤ i-2 is at most (3/2) D ≤ (3/2)X^5 times
the one in mu_i, and that of delta_{k+i-1} is at most 2D + α X^2 ≤ 2X^5 + α X^2 ≤ 1. The minus side is the same with the minus case of (Q). ∎

**(C) T_2(p) ≤ T_1(p)** for p ≥ 2 if K = 1, and for p ≥ p_0 := 2 + 2 ln K/(3 ln(1/X)) in general. By (1), (c_{±2}/c_1)^2 = x_k x_{k±1}^2 ≤ X^3; by (4),
T_1(2) = c_1^2 delta_k and mu_{±2} = delta_k + delta_{k±1}. So (A) says T_2(2) ≤ K T_1(2), and
T_2(p) ≤ (c_1 X^{3/2})^{p-2} T_2(2) ≤ X^{3(p-2)/2} K T_1(p) ≤ T_1(p). ∎

By (3), dS_k/de = p(-T_1 + T_2 - (T_3-T_4) - (T_5-T_6) - ...) ≤ 0. So (2) holds for k ≥ n/2. For k < n/2 apply (2) to the reversed polynomial
X^n f(1/X), whose S_{n-k} equals S_k(f). So (2) holds for all k. The values p_0 are 2.24404 (n=9), 2.50759 (n=10), 2.73620 (n=11), rounded up.

### Step 4. The binomial [cert]
S_k((1+X)^n, p) > 0 for all 1 ≤ k ≤ n-1, all p ≥ 2, 2 ≤ n ≤ 11. For p in [2,12] the interval is covered by arb boxes with positive enclosures.
For p ≥ 12, S_k ≥ 1 - sum_{i odd} c_i^p, which increases in p and is positive at 12. Script `sim/base.py`.
(At p = 2 the minimum over n ≤ 8 is 1/70, for n = 8 and k = 4; over n ≤ 11 it is about 0.0021.) With (2) and Step 0, Theorem 5 follows. ∎

By-product: (2) is an extremal property of (1+X)^n among all real-rooted f of degree n, in the stated ranges.

## Theorem 6 (shape of a first exception, every degree)

Let C'(n) be the statement: T_p f has n distinct real zeros for every f of degree n as above and every real p ≥ 2. Let C'(m) hold for all m < n and let C'(n) fail. Then there are p₊ ≥ 2 (the largest exponent at which
C'(n) fails), rho > 0 and f of degree n with distinct zeros -r_1..-r_d of multiplicities m_1..m_d, such that T_{p₊} f has only real zeros,
-rho is a multiple zero, and with g = prod_i (X+r_i)^{m_i-1} (degree n-d)

&emsp;sum_j (-1)^j rho^j a_j^{p₊-1} g_{j-s} = 0   for s = 0,1,...,d.      (5)  

Moreover, for n ≥ 3: (i) d ≤ n-3, so f has multiple zeros. (ii) T_{p₊-1} f has at least d nonreal zeros (at least d+1 if d is odd).

*Proof.* Let B = {(f,p): p ≥ 2, T_p f does not have n distinct real zeros}. Classical fact (Kurtz): if b_j > 0 and b_j^2 > 4 b_{j-1}b_{j+1} for all j then
sum b_j X^j has distinct real zeros. With Newton's inequality p is bounded on B. Let p₊ = sup, (f_k,p_k) in B, p_k → p₊. Normalize the smallest r to 1, order the zeros, and pass to a subsequence
where all consecutive ratios converge in [1,∞]. If some ratio tends to ∞, the zeros split into groups. After rescaling X to one group,
f_k tends, up to constants, to X^i h(X) with deg h = m < n, and T_{p_k} f_k to X^i T_{p₊}h, whose m nonzero zeros are real and simple by C'(m). So T_{p_k}f_k
has m simple real zeros at that scale, and n distinct real ones in total, for large k: a contradiction. So f_k → f of degree n, and (f,p₊) in B since "n distinct real zeros"
is an open condition. A nonreal zero of T_{p₊}f would persist for p slightly above p₊. So all zeros are real, and one, x_0 = -rho, has multiplicity mu ≥ 2.

Move one copy of r_i to r_i+e (e of either sign), that is, replace f by f + e f/(X+r_i). Then T_{p₊}f changes at x_0 by p₊ e L(f/(X+r_i)) + O(e^2), L(h) = sum a_j^{p₊-1} h_j x_0^j. If L(f/(X+r_i)) ≠ 0, choose the sign of e so that
the local equation is (x-x_0)^mu = -c|e|(1+o(1)), c > 0. It has a nonreal root near x_0 (mu even: no real root; mu ≥ 3 odd: one real root), which persists for larger p: a contradiction.
So L(f/(X+r_i)) = 0 for all i, and L(f) = T_{p₊}f(x_0) = 0. The span of f and the f/(X+r_i) is {g h : deg h ≤ d} (partial fractions). This is (5).

(ii) By (i), d < n. Let A(Y) = sum_j a_j^{p₊-1} rho^j Y^{n-j}. By (5) the polynomial A(Y) g(-Y), of degree 2n-d and with nonzero constant term, has d+1 consecutive zero coefficients, at Y^{n-s}, 0 ≤ s ≤ d.
By Descartes' rule a real polynomial with 2q consecutive zero coefficients between nonzero ones has at least 2q nonreal zeros. g has only real zeros, so they belong to A.

(i) Let α_j = a_j^{p₊-1}rho^j. It is positive and satisfies on 0..n the linear recurrence of order n-d with characteristic roots r_i of multiplicity m_i - 1, and
α_j^2/(α_{j-1}α_{j+1}) ≥ (1/X_j)^{p₊-1} ≥ 1/X_j > 1. d = n: a_0 = 0, impossible. d = n-1: α is geometric, impossible. d = n-2:
α_j = c_1 s_1^j + c_2 s_2^j or (c_1+c_2 j)s^j. If the terms are both nonnegative the sequence is log-convex or geometric or, in the second form, covered by the next case with κ → 0. Otherwise, up to
reversal, α_j = C q^j sinh(κ(tau-j)) (or C q^j (tau-j)), tau > n. At j = 1 the ratio α_1^2/(α_0α_2) = sinh^2 y/(sinh^2 y - sinh^2 κ),
y = κ(tau-1) > (n-1)κ, is less than (n-1)^2/((n-1)^2-1), since sinh((n-1)κ) ≥ (n-1) sinh κ. But it must be at least 1/X_1 = 2n/(n-1), and
(n-1)^3 < 2n^2(n-2) for n ≥ 3: a contradiction. (After reversal use j = n-1.) ∎

