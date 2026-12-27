# Proofs

T_p f = sum a_j^p X^j for f = sum a_j X^j. "Property S" means: all zeros of the polynomial are real and simple. D = x d/dx.

Classical facts used.
- (MS) Malo-Schur: if sum a_jX^j has positive coefficients and only real zeros and sum b_jX^j is real with only real zeros, then sum a_jb_jX^j has only real zeros or is 0.
- (PS) Polya-Schur, Schur-Szego: a sequence l_k > 0 is a multiplier sequence if and only if sum_k binom(n,k) l_k X^k has only real zeros for every n. For one n this property gives: sum g_k l_k X^k is real-rooted for every real-rooted g of degree at most n with positive coefficients. Then l is called an n-multiplier.
- (j+kappa), kappa ≥ 0, is a multiplier sequence, as sum (j+kappa)g_jX^j = Xg' + kappa g.
- Reversing the order of the coefficients preserves real-rootedness, so an n-multiplier may also be applied as l_{n-j}.
- Newton's inequalities, Hurwitz' theorem, and: b_j > 0 and b_j^2 > 4b_{j-1}b_{j+1} for all inner j imply property S (Kurtz).

## 1. A cone of multiplier sequences

Let K be the set of functions Phi that are continuous on Re w ≥ 0, analytic in Re w > 0, real on (0,oo), with |Phi(w)| ≤ C(1+|w|)^{3-e} for some C and some 0 < e ≤ 2, and with Re Phi(i xi) ≤ 0 for all real xi. K is a convex cone and contains Phi(w) = w.

**Lemma 1.** Let Phi be in K. If w_1..w_N > 0 are distinct and sum v_k = 0 (v real), then  
&emsp;sum_{k,l} v_k v_l Phi(w_l)/(w_k+w_l) ≤ 0.  

Proof. V(w) = sum v_k/(w+w_k) = O(|w|^{-2}) as sum v_k = 0. Close the contour in the right half-plane, where V(-w) has the poles w_l with residue -v_l:
(1/2pi i) int_{iR} V(w)V(-w)Phi(w)dw = sum_l v_l V(w_l) Phi(w_l), the left side of the claim. On the axis V(w)V(-w) = |V(i xi)|^2, so the sum is (1/2pi) int |V(i xi)|^2 Re Phi(i xi) d xi ≤ 0 (it is real). ∎

Consequence: let Phi be in K, beta > -1, v(x) = sum_{k≥1} v_k x^k a real polynomial, v(r) = 0, r > 0, and Phi(D+beta)v := sum Phi(k+beta)v_kx^k. Lemma 1 with w_k = k+beta and the weights v_kr^k gives  
&emsp;int_0^r v · Phi(D+beta)v · x^{2beta-1}dx ≤ 0.   (1)

**Theorem A.** Let beta ≥ -1/2, Phi in K, and Phi(i+beta) > 0 for i = 1..n. Then sum_{k≤n} binom(n,k) X^k / prod_{i≤k}Phi(i+beta) has property S. If Phi(i+beta) > 0 for all i ≥ 1, then 1/prod_{i≤k}Phi(i+beta), k ≥ 0, is a multiplier sequence.

Proof. Let Q(x) = sum (-1)^k binom(n,k)x^k/prod_{i≤k}Phi(i+beta) and v = DQ. Comparing coefficients, Phi(D+beta)v = x(v-nQ). Suppose Q(r) = Q'(r) = 0, r > 0. Then v(0) = v(r) = 0, and by (1)  
&emsp;0 ≥ int_0^r x^{2beta}v^2dx - n int_0^r x^{2beta+1}QQ'dx.  
For beta > -1/2 the second term is + n(beta+1/2) int_0^r x^{2beta}Q^2dx > 0; for beta = -1/2 it is + (n/2)Q(0)^2 > 0. This is a contradiction, so Q has no multiple positive zero. The functions Phi_t(w) = (1-t)w + t Phi(w), 0 ≤ t ≤ 1, are in K and positive at the points i+beta. At t = 0, Q is a multiple of the Laguerre polynomial L_n^{(beta)}, with n simple positive zeros. The coefficients are continuous in t, and the first and the last do not vanish, so the number n of positive zeros is constant. The last sentence is (PS). ∎

For beta = 0 and Phi(w) = w^s, 1 ≤ s ≤ 2, this is a theorem of [1]; there the homotopy runs in the exponent s.

**Lemma 0.** g of degree n ≥ 1 with positive coefficients and property S, l an n-multiplier. Then sum g_j l_j X^j has property S.

Proof. Let G = sum g_jl_jX^j have a multiple zero x_0 (< 0). Move one zero -r_i of g to -(r_i+e), e of either sign. G changes by e H_i, H_i = sum (g/(X+r_i))\_j l_j X^j, and stays real-rooted. If H_i(x_0) != 0, then near x_0
the equation is (x-x_0)^mu = -e c(1+o(1)), c != 0, mu ≥ 2, which has a nonreal root for one sign of e. So H_i(x_0) = 0 for all i. The g/(X+r_i) span all polynomials of degree < n (simple zeros), so also the constant 1: l_0 = 0, a contradiction. ∎

**Theorem B.** Let -1/2 ≤ c_1 < c_2 < ... < c_m, s_i real, S_i = s_1+...+s_i. If 1 ≤ S_1 ≤ S_2 ≤ ... ≤ S_m (that is, s_1 ≥ 1 and all other s_i ≥ 0), or if all S_i lie in [1,2], then prod_i Gamma(k+1+c_i)^{-s_i}, k ≥ 0, is a multiplier sequence.

Proof. *All S_i in [1,2].* Up to a constant factor the sequence is 1/prod_{i≤k}Phi(i+c_1) with Phi(w) = prod_i (w+c_i-c_1)^{s_i}, analytic in Re w > 0, positive on (0,oo), of growth S_m ≤ 2, and continuous up to the axis since s_1 ≥ 1. For xi > 0 let th_i = arg(i xi + c_i - c_1); pi/2 = th_1 > th_2 > ... > th_m > 0. By summation by parts arg Phi(i xi) = sum_{i<m} S_i(th_i-th_{i+1}) + S_m th_m, which lies in [th_1, 2th_1] = [pi/2, pi]. So Phi is in K; use Theorem A with beta = c_1.

*S nondecreasing, S_1 ≥ 1.* Let m_i = max(1, ceil(S_i)-1). It is nondecreasing in i, and S_i lies in [m_i, 2m_i]. Write S_i = (S_i-m_i+1) + 1 + ... + 1 with m_i terms, all in [1,2]. For l = 1, ..., m_m, the l-th terms, taken from the first index i with m_i ≥ l on, are the partial sums of a sequence of the first kind, with smallest shift c_i ≥ -1/2. A product of multiplier sequences is a multiplier sequence. ∎

Related multiplier sequences: f(k+c)/k! with Bernstein functions f, also by an energy identity for Laguerre polynomials [2]; (k+c)^s/k! [3]; quotients of two gamma functions [4].

## 2. Gamma and linear factors

**Theorem C.** Let p ≥ 2, n ≥ 1, C, r > 0, and  
&emsp;a_k = C r^k binom(n,k) prod_i Gamma(k+1+c_i)^{-s_i} prod_j Gamma(n-k+1+d_j)^{-t_j}, 0 ≤ k ≤ n,  
with finitely many c_i, d_j ≥ -1/2 and s_i, t_j ≥ 0, where s_i ≥ 1/p if c_i < 0, and t_j ≥ 1/p if d_j < 0. Then sum a_k^p X^k has only real zeros.

Proof. a_k^p = const r^{pk} binom(n,k) A_k B_{n-k}, A_k = k!^{-(p-1)} prod Gamma(k+1+c_i)^{-p s_i}, B likewise. The factors with c_i < 0 are multiplier sequences by Theorem B (one exponent p s_i ≥ 1).
The other factors with k!^{-(p-1)} have shift 0 first, with exponent ≥ p-1 ≥ 1, and then nonnegative exponents: Theorem B again. So sum binom(n,k)A_k r^{pk}X^k is real-rooted; reversing the
order of the coefficients, applying B, and reversing back keeps this. ∎

Special cases, for all p ≥ 2 and all n:

- s = t = empty: (1+X)^n ([1]).
- Jacobi type, alpha, gamma ≥ -1/2: a_k = binom(n+alpha,n-k) binom(n+gamma,k), with sum a_kX^k = (1-X)^n P_n^{(alpha,gamma)}((1+X)/(1-X)); includes the Narayana polynomials (alpha = gamma = 1, up to a constant)
 and type B (binom(n,k)^2).
- Laguerre type, alpha ≥ -1/2: a_k = binom(n+alpha,n-k)/k!.

**Theorem D.** Let n ≥ 1, C, r > 0, kappa_i, kappa'\_i ≥ 1 (finitely many, repetitions allowed), a_j = C r^j binom(n,j) prod_i(j+kappa_i) prod_i(n-j+kappa'\_i). Then T_p f is real-rooted for all real p ≥ 2, with property S if all kappa_i, kappa'\_i > 1.

Proof. By Hurwitz let all kappa > 1. Order kappa_1 ≤ ... ≤ kappa_N, p = 2+M+th, M ≥ 0 integer, 0 ≤ th < 1, eps_i = floor(i th) - floor((i-1)th) in {0,1}, e_i = th - eps_i. Consider  
&emsp;Phi(w) = w^{1+th} prod_i ((w+kappa_i-1)/(w+kappa_i))^{e_i}.  
It is analytic in Re w > 0, continuous up to the axis, positive on (0,oo), of growth 1+th < 3. For xi > 0 its argument at i xi is (1+th)pi/2 + S, S = sum e_i d_i, d_i = int_{kappa_i-1}^{kappa_i} xi/(xi^2+x^2)dx.
d_i is nonincreasing in i and 0 < d_i < pi/2. The partial sums E_i = e_1+...+e_i = i th - floor(i th) lie in [0,1). Summation by parts (d_{N+1} = 0): S = sum_i E_i(d_i-d_{i+1}) in [0, pi/2). So the argument is in [pi/2, 3pi/2).
By Theorem A, l_j = j!^{-(1+th)} prod_i (j+kappa_i)^{e_i} (a constant times 1/prod_{i≤j}Phi(i)) is a multiplier sequence and sum binom(n,j)l_jX^j has S. Define l' in the same way from the kappa'\_i. Then, up to C^p r^{pj} and a constant,  
&emsp;a_j^p = binom(n,j) · l_j · l'\_{n-j} · (j!(n-j)!)^{-M} · prod(j+kappa_i)^{2+M+eps_i} · prod(n-j+kappa'\_i)^{2+M+eps'\_i}.  
The exponents 2+M+eps are positive integers. All further factors are multipliers; use (PS), reversal and Lemma 0. ∎

## 3. One zero different from the others

**Lemma 2.** Let m ≥ 1, 0 < kappa ≤ 1, 1 ≤ s ≤ 2, l_i = ((i+1+kappa)/(i+1)!)^s. Then sum_{i≤m} binom(m,i) l_i X^i has property S.

Proof. Put U(x) = sum (-1)^i binom(m,i) (l_i/l_0) x^i, v = DU. As l_{i-1}/l_i = Phi0(i+kappa) with Phi0(w) = (w(w+1-kappa)/(w+1))^s: Phi0(D+kappa)v = x(v-mU).
Let N(w) = (w+1)/(w+1-kappa). Then N Phi0 = (w/(w+1))^s (w+1-kappa)^{s-1}(w+1), of growth s ≤ 2, continuous on Re w ≥ 0 (for kappa = 1 the factor N has a pole at 0, but the product is continuous there), and for w = i xi, xi > 0, its argument is
s pi/2 + (s-1)[arctan(xi/(1-kappa)) - arctan(xi)], in [s pi/2, (2s-1)pi/2], inside [pi/2, 3pi/2]. So Lemma 1 applies with beta = kappa. Suppose U(r) = U'(r) = 0, r > 0. Applying N(D+kappa) = 1 + kappa(D+1)^{-1} to the equation,  
&emsp;0 ≥ R := int_0^r x^{2kappa-1} v · N(D+kappa)[x(v-mU)] dx.  
(D+1)^{-1}g = x^{-1}int_0^x g, and int_0^x (y^2U' - m yU)dy = x^2U - (m+2)J, J(x) = int_0^x yU dy. Hence N(D+kappa)[x(v-mU)] = x(v-mU) + kappa xU - kappa(m+2)J/x.
Let I = int_0^r x^{2kappa}U^2, E = int_0^r x^{2kappa-2}UJ. By parts, with U(r) = 0: int x^{2kappa}vU = -(kappa+1/2)I and int x^{2kappa-1}U'J = -I-(2kappa-1)E. So  
&emsp;R = int_0^r x^{2kappa}v^2 + (m-kappa)(kappa+1/2) I + kappa(m+2)[I + (2kappa-1)E].  
Since J' = xU: E = int x^{2kappa-3}JJ' = r^{2kappa-3}J(r)^2/2 + ((3-2kappa)/2)H, H = int_0^r x^{2kappa-4}J^2. So E ≥ 0 and H ≤ 2E/(3-2kappa); with E^2 ≤ I H this gives E ≤ 2I/(3-2kappa).
If kappa ≥ 1/2 the last bracket is ≥ I; if kappa < 1/2 it is ≥ I(1+2kappa)/(3-2kappa) > 0. As m ≥ kappa, R > 0, a contradiction. So U has no multiple positive zero, for any s in [1,2].
At s = 1, l_i = (i+1+kappa)/(i+1)!: 1/(i+1)! gives a Laguerre polynomial with property S, and (i+1+kappa) keeps it (Lemma 0). The coefficients are continuous in s and do not vanish, so U has m simple positive zeros for all s in [1,2]. ∎

**Theorem E.** For all n ≥ 2, c > 0 and real p ≥ 2, T_p((X+1)^{n-1}(X+c)) has n distinct real zeros.

Proof. n = 2: (1+c)^{2p} ≥ (4c)^p > 4c^p. Let n ≥ 3.

*Step 0.* T_p(1+X)^n has S: with p = 2+M+th, binom(n,j)^p = binom(n,j) · j!^{-(1+th)}(n-j)!^{-(1+th)} · (j!(n-j)!)^{-M} · const; Theorem A and Lemma 0.

*Step 1 (extremal exponent).* Fix n, B = {(c,p): c > 0, p ≥ 2, T_p f not S}, closed because S is an open condition in fixed degree. Suppose B is not empty. By Newton and the criterion b_j^2 > 4b_{j-1}b_{j+1} => S, p is bounded on B.
Let p₊ = sup p. A sequence in B with p -> p₊ has c in a compact subset of (0,oo): for c -> 0, f -> X(1+X)^{n-1}, and T_pf has n-1 simple zeros near those of T_p(1+X)^{n-1} (Step 0) and one more, real, near 0; c -> oo is the same after
reversal, f -> c (X+1)^{n-1}(X+1/c). So (c₊,p₊) in B for some c₊ > 0, and c₊ != 1 by Step 0. By reversal and scaling, c₊ < 1 is allowed. For p > p₊ S holds, so T_{p₊}f is real-rooted with a multiple zero -rho, rho > 0.
Let L(h) = sum_j a_j^{p₊-1}h_j(-rho)^j. Moving c₊ to c₊+e changes T_{p₊}f(-rho) by p₊e L((X+1)^{n-1}) + O(e^2). If L((X+1)^{n-1}) != 0, one sign of e gives a nonreal zero (as in Lemma 0), which persists for p slightly larger than p₊:
a contradiction. So L(f/(X+c)) = 0. Also L(f) = 0 and L(Xf') = 0 (multiple zero), and Xf' = nf - (n-1)f/(X+1) - c f/(X+c), so L(f/(X+1)) = 0. As c != 1, (X+1)(X+c), X+1, X+c span the polynomials of degree ≤ 2. So L(X^l(X+1)^{n-2}) = 0, l = 0,1,2.

*Step 2 (drop the index j = 0).* Let al_j = a_j^{p₊-1}rho^j > 0. Then S_l := sum_i (-1)^i binom(n-2,i) al_{i+l} = 0 for l = 0,1,2. Let m = n-1 and W(X) = sum_{i=0}^m binom(m,i) al_{i+1}X^i. Then W(-1) = S_1 - S_2 = 0 and W'(-1) = m S_2 = 0. So W has a multiple zero.

*Step 3.* a_j = binom(n-1,j-1) + c binom(n-1,j) = ((1-c)/n) binom(n,j)(j+kappa), kappa = cn/(1-c) > 0. If kappa > 1, Theorem D gives S for T_{p₊}f directly, a contradiction. Let kappa ≤ 1. Write p₊-1 = s+M, 1 ≤ s < 2, M ≥ 0 integer. Up to a constant  
&emsp;al_{i+1} = rho^i · ((i+1+kappa)/(i+1)!)^s · ((i+1+kappa)/(i+1)!)^M · (m-i)!^{-(p₊-1)}.  
By Lemma 2, Theorem B, (PS) and Lemma 0 W has property S, against Step 2. ∎

(Dropping j = 0 replaces the shift kappa by 1+kappa; this is what makes small kappa accessible.)

## 4. A criterion

**Theorem F.** Let f = sum a_jX^j be real-rooted of degree n, a_j > 0, a_j = binom(n,j)q(j), q a real polynomial without zeros in Re z ≥ -1, positive on [0,oo). Let A_q(xi) be the continuous argument, 0 at xi = 0, of q(i xi - 1)/q(i xi).
If -pi/2 ≤ A_q(xi) ≤ pi for all xi > 0, then T_p f has property S for all real p ≥ 2.

Proof. p = 2+M+th as before. Phi(w) = w^{1+th}(q(w-1)/q(w))^e with e = th if th ≤ 2/3 and e = th-1 if th > 2/3 satisfies the regularity conditions in the definition of K (q(w-1)/q(w) -> 1 at infinity). Its argument at i xi is (1+th)pi/2 + e A_q.
For e = th it lies in [pi/2, pi/2+3th pi/2], for e = th-1 in [(3th-1)pi/2, pi]; both are inside [pi/2, 3pi/2]. So by Theorem A sum binom(n,j) j!^{-(1+th)}q(j)^e X^j has S. Now
a_j^p = const · binom(n,j) · j!^{-(1+th)}q(j)^e · (n-j)!^{-(1+th)} · (j!(n-j)!)^{-M} · q(j)^{p-e}, where p-e is an integer ≥ 2, and q(j) is an n-multiplier because sum binom(n,j)q(j)X^j = f is real-rooted. (PS) and Lemma 0. ∎

**Corollary G.** Let n ≥ 2, 3/(2n+1) ≤ c ≤ (2n+1)/3. Then T_p((X+1)^{n-2}(X+c)^2) is real-rooted for all p ≥ 2 (property S for strict inequalities).

Proof. By reversal and Step 0 of Theorem E (for c = 1) let c < 1, and by Hurwitz c > 3/(2n+1). n(n-1)q(z) = z(z-1) + 2cz(n-z) + c^2(n-z)(n-z-1) has leading coefficient (1-c)^2, sum of zeros -2A, A = (c(2n-1)-1)/(2(1-c)) > 1, and discriminant
(1-c)^2(c^2-2c(2n-1)+1) < 0, as 1/(2n-1) ≤ 3/(2n+1) < c < 1. So the zeros are -A+-iB, B > 0, and q > 0 on R. A_q = d_+ + d_-, d_+- = int_{A-1}^A (xi+-B)/(x^2+(xi+-B)^2)dx, with 0 < d_+ < pi/2, |d_-| < pi/2. So -pi/2 < A_q < pi. ∎

## References

1. Z. Kabluchko and A. Marynych. Real-rootedness of Σ_k binom(n,k)^γ z^k and Σ_k z^k/(k!)^γ. arXiv:2611.40129, 2026.
2. S. Schubr. Multiplier sequences from Bernstein functions and Laplace exponents. Preprint, 2026. doi:10.5281/zenodo.25554535.
3. S. Schubr. Fractional-power multiplier sequences: k^s/k! exactly for s>=1/2, (k+c)^s/k! exactly for s+2c>=1/2, and k^s/Gamma(k+a) for a<=5. Preprint, 2026. doi:10.5281/zenodo.25079507.
4. S. Schubr. Which gamma ratios are multiplier sequences. Preprint, 2026. doi:10.5281/zenodo.25029119.
